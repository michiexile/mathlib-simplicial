/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Artinian.Module
public import MathlibSimplicial.TDA.PersistenceBarcode

/-!
# Crawley-Boevey's theorem: barcodes of pointwise finite-dimensional persistence modules

`BarcodeDecomposition.exists_of_finite` decomposes persistence modules over a *finite* linear order,
and this is enough for filtrations with finitely many steps. This file proves the general theorem:
over any linear order, every persistence module `V` with all `V t` finite-dimensional has a barcode
decomposition (`BarcodeDecomposition.exists_of_finiteDimensional`). There can be infinitely many
bars, of all types: open, closed, half-open, unbounded. The barcode is unique
(`BarcodeDecomposition.exists_equiv_bar_eq`).

W. Crawley-Boevey proved this in 2015 for orders with a countable dense subset. M. Botnan and
Crawley-Boevey removed that condition in 2020. The proof here is a direct one, organized to need
as little machinery as possible.

## Splitting off one bar

Suppose `V t₀ ≠ 0`. Because `V t₀` is finite-dimensional, there is a smallest nonzero image
`A = im (V s → V t₀)` and a largest kernel `N = ker (V t₀ → V u)` that does not contain `A`. Choose
`x₀ ∈ A \ N` and a functional `g` with `g x₀ = 1` that vanishes on `N` (`exists_vector_dual`). The
bar consists of the `s ≤ t₀` with nonzero image in `V t₀` and the `u ≥ t₀` at which `x₀` has not
died. To split it off we need

* a *compatible* family of preimages `x s` of `x₀`, for `s ≤ t₀` in the bar;
* a *compatible* family of functionals on `V u` that extend `g`, for `u ≥ t₀` in the bar.

The functionals are easy: a functional on `V t₀` that vanishes on everything that dies later extends
to the direct limit of the `V u` (`exists_dual_forward`). The preimages are the difficult part,
since inverse limits of nonempty sets can be empty. For finite-dimensional spaces, vectors of `V s`
are the same as functionals on the dual of `V s`, and duality turns the preimages into the easy case
(`exists_lift_backward`). This is why finite dimension is needed.

The result is a family of vectors `x t` (a *strand*, `IsStrand`) and a family of functionals `p t`
whose kernels form a complementary persistence module (`exists_strand`).

## Splitting off all bars

A `PartialDecomposition` consists of a set of strands and a complement of their span. By Zorn's
lemma there is a maximal one, and by the first part its complement is zero. The condition in Zorn's
lemma is that increasing chains of partial decompositions have upper bounds. We take the union of
the strands and the intersection of the complements; at each time `t` the complements in `V t`
become constant, because the dimension can only decrease finitely often.

## Uniqueness

The bars through a given time `t₀` are finite in number, so the uniqueness theorem for finite
families applies to them. Every bar passes through some `t₀`.

## Main declarations

* `CategoryTheory.Functor.exists_strand`: splitting off a bar.
* `BarcodeDecomposition.exists_of_finiteDimensional`: **Crawley-Boevey's theorem**.
* `BarcodeDecomposition.exists_equiv_bar_eq`: uniqueness.
* `PreAbstractSimplicialComplex.persistentHomology_exists_barcodeDecomposition_of_finiteDimensional`

The stability and isometry theorems in this library are still stated for finite barcodes.

## References

* W. Crawley-Boevey, *Decomposition of pointwise finite-dimensional persistence modules*, J. Algebra
  Appl. 14 (2015).
* M. B. Botnan, W. Crawley-Boevey, *Decomposition of persistence modules*, Proc. Amer. Math. Soc.
  148 (2020).
-/

@[expose] public section

open CategoryTheory Module

universe v w

variable {k : Type*} [Field k]

/-! ### Compatible families of functionals and of vectors -/

/-- Let `G` be a directed system of vector spaces and `g` a functional on `G i₀` that vanishes on
everything that becomes zero later. Then `g` extends to a compatible family of functionals. -/
theorem Module.exists_compatible_dual {J : Type*} [Preorder J] [IsDirectedOrder J] {G : J → Type*}
    [∀ j, AddCommGroup (G j)] [∀ j, Module k (G j)] (f : ∀ i j, i ≤ j → G i →ₗ[k] G j)
    [DirectedSystem G (f · · ·)] {i₀ : J} (g : G i₀ →ₗ[k] k)
    (hg : ∀ j (h : i₀ ≤ j) x, f i₀ j h x = 0 → g x = 0) :
    ∃ q : ∀ j, G j →ₗ[k] k, q i₀ = g ∧ ∀ i j (h : i ≤ j) x, q j (f i j h x) = q i x := by
  classical
  have : Nonempty J := ⟨i₀⟩
  have h₁ : g ∈ (LinearMap.ker (DirectLimit.of k J G f i₀)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    obtain ⟨j, hj, e⟩ := DirectLimit.of.zero_exact (LinearMap.mem_ker.1 hx)
    exact hg j hj x e
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at h₁
  obtain ⟨q, hq⟩ := h₁
  exact ⟨fun j ↦ q ∘ₗ DirectLimit.of k J G f j, hq, fun i j h x ↦
    congrArg q DirectLimit.of_f⟩

namespace CategoryTheory.Functor

variable {T : Type*} [LinearOrder T] (V : T ⥤ ModuleCat.{v} k)

/-- The structure map of a persistence module, as a linear map. -/
abbrev structureMap {s t : T} (h : s ≤ t) : V.obj s →ₗ[k] V.obj t := (V.map (homOfLE h)).hom

theorem structureMap_comp_apply {s t u : T} (h₁ : s ≤ t) (h₂ : t ≤ u) (x : V.obj s) :
    V.structureMap h₂ (V.structureMap h₁ x) = V.structureMap (h₁.trans h₂) x :=
  V.map_homOfLE_apply_map_homOfLE h₁ h₂ x

/-- Extending a functional forward in time: if `g` vanishes on all vectors that die before leaving
`J`, it extends to a compatible family of functionals on `J`. -/
theorem exists_dual_forward {J : Set T} {t₀ : T} (h₀ : t₀ ∈ J) (g : V.obj t₀ →ₗ[k] k)
    (hg : ∀ u ∈ J, ∀ (h : t₀ ≤ u) x, V.structureMap h x = 0 → g x = 0) :
    ∃ q : ∀ u : J, V.obj u.val →ₗ[k] k, q ⟨t₀, h₀⟩ = g ∧
      ∀ (s u : J) (h : s.val ≤ u.val) x, q u (V.structureMap h x) = q s x := by
  let f : ∀ i j : J, i ≤ j → V.obj i.val →ₗ[k] V.obj j.val := fun i j h ↦ V.structureMap h
  have : DirectedSystem (fun j : J ↦ V.obj j.val) (f · · ·) :=
    ⟨fun i x ↦ V.map_homOfLE_refl_apply x, fun _ _ _ h h' x ↦ V.structureMap_comp_apply h h' x⟩
  exact exists_compatible_dual f (i₀ := ⟨t₀, h₀⟩) g fun j h x ↦ hg j j.property h x

/-- Lifting a vector backward in time: if `x₀` is in the image of every `V s` with `s ∈ J`, it has
a compatible family of preimages. This is the point where finite dimension is used. -/
theorem exists_lift_backward [∀ t, FiniteDimensional k (V.obj t)] {J : Set T} {t₀ : T} (h₀ : t₀ ∈ J)
    (x₀ : V.obj t₀) (hx₀ : ∀ s ∈ J, ∀ h : s ≤ t₀, x₀ ∈ LinearMap.range (V.structureMap h)) :
    ∃ y : ∀ s : J, V.obj s.val, y ⟨t₀, h₀⟩ = x₀ ∧
      ∀ (s u : J) (h : s.val ≤ u.val), V.structureMap h (y s) = y u := by
  let f : ∀ i j : Jᵒᵈ, i ≤ j → Dual k (V.obj i.ofDual.val) →ₗ[k] Dual k (V.obj j.ofDual.val) :=
    fun i j h ↦ (V.structureMap (show j.ofDual.val ≤ i.ofDual.val from h)).dualMap
  have : DirectedSystem (fun j : Jᵒᵈ ↦ Dual k (V.obj j.ofDual.val)) (f · · ·) :=
    ⟨fun i φ ↦ LinearMap.ext fun x ↦ congrArg φ (V.map_homOfLE_refl_apply x),
      fun _ _ _ h h' φ ↦ LinearMap.ext fun x ↦ congrArg φ (V.structureMap_comp_apply h' h x)⟩
  obtain ⟨q, hq₀, hq⟩ := exists_compatible_dual f (i₀ := OrderDual.toDual ⟨t₀, h₀⟩)
    (Dual.eval k (V.obj t₀) x₀) fun j h φ hφ ↦ by
      obtain ⟨y, rfl⟩ := hx₀ j.ofDual.val j.ofDual.property h
      exact LinearMap.congr_fun hφ y
  refine ⟨fun s ↦ (evalEquiv k (V.obj s.val)).symm (q (OrderDual.toDual s)), ?_, fun s u h ↦ ?_⟩
  · exact (LinearEquiv.symm_apply_eq _).2 hq₀
  · refine (LinearEquiv.eq_symm_apply _).2 (LinearMap.ext fun φ ↦ ?_)
    refine .trans ?_ (hq (OrderDual.toDual u) (OrderDual.toDual s) h φ)
    exact apply_evalEquiv_symm_apply k (V.obj s.val)
      (φ ∘ₗ V.structureMap h) (q (OrderDual.toDual s))

/-- Images of structure maps increase with the starting time. -/
theorem range_structureMap_mono {s t u : T} (h₁ : s ≤ t) (h₂ : t ≤ u) :
    LinearMap.range (V.structureMap (h₁.trans h₂)) ≤ LinearMap.range (V.structureMap h₂) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨V.structureMap h₁ x, V.structureMap_comp_apply h₁ h₂ x⟩

/-- Kernels of structure maps increase with the end time. -/
theorem ker_structureMap_mono {s t u : T} (h₁ : s ≤ t) (h₂ : t ≤ u) :
    LinearMap.ker (V.structureMap h₁) ≤ LinearMap.ker (V.structureMap (h₁.trans h₂)) := by
  intro x hx
  rw [LinearMap.mem_ker, ← V.structureMap_comp_apply h₁ h₂, LinearMap.mem_ker.1 hx, map_zero]

/-- A choice of a vector and a functional at time `t₀`, the starting point for splitting off a
bar. The vector `x₀` is in every nonzero image, and `g` vanishes on everything that dies before
`x₀`. -/
theorem exists_vector_dual (t₀ : T) [FiniteDimensional k (V.obj t₀)] [Nontrivial (V.obj t₀)] :
    ∃ (x₀ : V.obj t₀) (g : V.obj t₀ →ₗ[k] k), g x₀ = 1 ∧
      (∀ s (h : s ≤ t₀), LinearMap.range (V.structureMap h) ≠ ⊥ →
        x₀ ∈ LinearMap.range (V.structureMap h)) ∧
      ∀ u (h : t₀ ≤ u), V.structureMap h x₀ ≠ 0 → ∀ x, V.structureMap h x = 0 → g x = 0 := by
  -- `A` is the smallest nonzero image.
  let 𝒜 : Set (Submodule k (V.obj t₀)) :=
    {A | A ≠ ⊥ ∧ ∃ (s : T) (h : s ≤ t₀), LinearMap.range (V.structureMap h) = A}
  have hrefl : V.structureMap (le_refl t₀) = LinearMap.id :=
    LinearMap.ext V.map_homOfLE_refl_apply
  have h𝒜 : 𝒜.Nonempty := ⟨⊤, top_ne_bot, t₀, le_rfl, by rw [hrefl, LinearMap.range_id]⟩
  obtain ⟨A, ⟨hA, sA, hsA, rfl⟩, hmin⟩ := WellFounded.has_min wellFounded_lt 𝒜 h𝒜
  -- `N` is the largest kernel that does not contain `A`.
  let 𝒩 : Set (Submodule k (V.obj t₀)) :=
    {N | ¬ LinearMap.range (V.structureMap hsA) ≤ N ∧
      ∃ (u : T) (h : t₀ ≤ u), LinearMap.ker (V.structureMap h) = N}
  have h𝒩 : 𝒩.Nonempty := ⟨⊥, fun h ↦ hA (le_bot_iff.1 h), t₀, le_rfl, by
    rw [hrefl, LinearMap.ker_id]⟩
  obtain ⟨N, ⟨hN, uN, huN, rfl⟩, hmax⟩ := WellFounded.has_min wellFounded_gt 𝒩 h𝒩
  obtain ⟨x₀, hx₀, hx₀N⟩ := Set.not_subset.1 hN
  obtain ⟨g, hg, hgN⟩ := Submodule.exists_le_ker_of_notMem hx₀N
  refine ⟨x₀, (g x₀)⁻¹ • g, by simp [inv_mul_cancel₀ hg], fun s h hs ↦ ?_, fun u h hu x hx ↦ ?_⟩
  · rcases le_total s sA with hle | hle
    · have h₁ := V.range_structureMap_mono hle hsA
      by_contra hx
      exact hmin _ ⟨hs, s, h, rfl⟩ (lt_of_le_of_ne h₁ fun e ↦ hx (e ▸ hx₀))
    · exact V.range_structureMap_mono hle h hx₀
  · have h₁ : LinearMap.ker (V.structureMap h) ≤ LinearMap.ker (V.structureMap huN) := by
      rcases le_total u uN with hle | hle
      · exact V.ker_structureMap_mono h hle
      · have h₂ := V.ker_structureMap_mono huN hle
        by_contra h₃
        exact hmax _ ⟨fun h₄ ↦ hu (h₄ hx₀), u, h, rfl⟩ (lt_of_le_of_ne h₂ fun e ↦ h₃ e.ge)
    rw [LinearMap.smul_apply, LinearMap.mem_ker.1 (hgN (h₁ hx)), smul_zero]

/-- **Splitting off a bar.** If `V` is pointwise finite-dimensional and `V t₀ ≠ 0`, there are a
strand `x`, that is a family of vectors `x t` such that `x s` is sent to `x t` as long as `x s` is
not zero, and a family of functionals `p t` with `p t (x t) = 1` where `x t ≠ 0`, whose kernels are
preserved by the structure maps. -/
theorem exists_strand [∀ t, FiniteDimensional k (V.obj t)] (t₀ : T) [Nontrivial (V.obj t₀)] :
    ∃ (x : ∀ t, V.obj t) (p : ∀ t, V.obj t →ₗ[k] k), x t₀ ≠ 0 ∧
      (∀ s t (h : s ≤ t), x s ≠ 0 → V.structureMap h (x s) = x t) ∧
      (∀ t, x t ≠ 0 → p t (x t) = 1) ∧
      (∀ s t (h : s ≤ t) y, p s y = 0 → p t (V.structureMap h y) = 0) ∧
      ∀ t, x t = 0 → p t = 0 := by
  classical
  obtain ⟨x₀, g, hgx, himg, hker⟩ := V.exists_vector_dual t₀
  have hx₀ : x₀ ≠ 0 := by
    rintro rfl
    simp at hgx
  have hrefl := V.map_homOfLE_refl_apply (t := t₀)
  -- the times before `t₀` at which the bar is alive, and the lifts of `x₀`
  let D : Set T := {s | ∃ h : s ≤ t₀, LinearMap.range (V.structureMap h) ≠ ⊥}
  have hD : t₀ ∈ D := ⟨le_rfl, fun h ↦ hx₀ (by
    have : x₀ ∈ LinearMap.range (V.structureMap (le_refl t₀)) := ⟨x₀, hrefl x₀⟩
    rwa [h, Submodule.mem_bot] at this)⟩
  obtain ⟨y, hy₀, hy⟩ := V.exists_lift_backward hD x₀ fun s hs h ↦ himg s h hs.2
  -- the times after `t₀` at which the bar is alive, and the extensions of `g`
  let U : Set T := {u | ∃ h : t₀ ≤ u, V.structureMap h x₀ ≠ 0}
  have hU : t₀ ∈ U := ⟨le_rfl, by rwa [structureMap, hrefl]⟩
  obtain ⟨q, hq₀, hq⟩ := V.exists_dual_forward hU g fun u hu h x hx ↦ hker u h hu.2 x hx
  have hyx : ∀ s : D, ∀ h : s.val ≤ t₀, V.structureMap h (y s) = x₀ := fun s h ↦
    (hy s ⟨t₀, hD⟩ h).trans hy₀
  let x : ∀ t, V.obj t := fun t ↦ if h : t ≤ t₀ then (if hs : t ∈ D then y ⟨t, hs⟩ else 0)
    else V.structureMap (le_of_not_ge h) x₀
  let p : ∀ t, V.obj t →ₗ[k] k := fun t ↦ if h : t ≤ t₀ then g ∘ₗ V.structureMap h
    else (if hs : t ∈ U then q ⟨t, hs⟩ else 0)
  have x_le : ∀ t (h : t ≤ t₀) (hs : t ∈ D), x t = y ⟨t, hs⟩ := fun t h hs ↦ by
    simp only [x, dite_eq_left h, dite_eq_left hs]
  have x_le' : ∀ t (_ : t ≤ t₀) (_ : t ∉ D), x t = 0 := fun t h hs ↦ by
    simp only [x, dite_eq_left h, dite_eq_right hs]
  have x_gt : ∀ t (h : ¬ t ≤ t₀), x t = V.structureMap (le_of_not_ge h) x₀ := fun t h ↦ by
    simp only [x, dite_eq_right h]
  have p_le : ∀ t (h : t ≤ t₀), p t = g ∘ₗ V.structureMap h := fun t h ↦ by
    simp only [p, dite_eq_left h]
  have p_gt : ∀ t (_ : ¬ t ≤ t₀) (hs : t ∈ U), p t = q ⟨t, hs⟩ := fun t h hs ↦ by
    simp only [p, dite_eq_right h, dite_eq_left hs]
  have p_gt' : ∀ t (_ : ¬ t ≤ t₀) (_ : t ∉ U), p t = 0 := fun t h hs ↦ by
    simp only [p, dite_eq_right h, dite_eq_right hs]
  refine ⟨x, p, ?_, fun s t h hxs ↦ ?_, fun t hxt ↦ ?_, fun s t h z hz ↦ ?_, fun t hxt ↦ ?_⟩
  · rwa [x_le t₀ le_rfl hD, hy₀]
  · by_cases ht : t ≤ t₀
    · have hs := h.trans ht
      have hsD : s ∈ D := by
        by_contra hsD
        exact hxs (x_le' s hs hsD)
      have htD : t ∈ D := ⟨ht, fun e ↦ hsD.2 (le_bot_iff.1
        ((V.range_structureMap_mono h ht).trans e.le))⟩
      rw [x_le s hs hsD, x_le t ht htD]
      exact hy ⟨s, hsD⟩ ⟨t, htD⟩ h
    · rw [x_gt t ht]
      by_cases hs : s ≤ t₀
      · have hsD : s ∈ D := by
          by_contra hsD
          exact hxs (x_le' s hs hsD)
        rw [x_le s hs hsD, ← hyx ⟨s, hsD⟩ hs, V.structureMap_comp_apply]
      · rw [x_gt s hs, V.structureMap_comp_apply]
  · by_cases ht : t ≤ t₀
    · have htD : t ∈ D := by
        by_contra htD
        exact hxt (x_le' t ht htD)
      rw [p_le t ht, x_le t ht htD, LinearMap.comp_apply, hyx ⟨t, htD⟩ ht, hgx]
    · have htU : t ∈ U := ⟨le_of_not_ge ht, x_gt t ht ▸ hxt⟩
      rw [p_gt t ht htU, x_gt t ht]
      exact (hq ⟨t₀, hU⟩ ⟨t, htU⟩ (le_of_not_ge ht) x₀).trans (hq₀ ▸ hgx)
  · by_cases ht : t ≤ t₀
    · have hs := h.trans ht
      rw [p_le s hs] at hz
      rw [p_le t ht, LinearMap.comp_apply, V.structureMap_comp_apply]
      exact hz
    · by_cases htU : t ∈ U
      · rw [p_gt t ht htU]
        by_cases hs : s ≤ t₀
        · rw [p_le s hs] at hz
          rw [← V.structureMap_comp_apply hs (le_of_not_ge ht)]
          exact (hq ⟨t₀, hU⟩ ⟨t, htU⟩ (le_of_not_ge ht) _).trans (hq₀ ▸ hz)
        · have hsU : s ∈ U := ⟨le_of_not_ge hs, fun e ↦ htU.2 (by
            rw [← V.structureMap_comp_apply (le_of_not_ge hs) h, e, map_zero])⟩
          rw [p_gt s hs hsU] at hz
          exact (hq ⟨s, hsU⟩ ⟨t, htU⟩ h z).trans hz
      · rw [p_gt' t ht htU, LinearMap.zero_apply]
  · by_cases ht : t ≤ t₀
    · have htD : t ∉ D := fun htD ↦ one_ne_zero (α := k) (by
        rw [← hgx, ← hyx ⟨t, htD⟩ ht, ← x_le t ht htD, hxt, map_zero, map_zero])
      have : LinearMap.range (V.structureMap ht) = ⊥ := by
        by_contra e
        exact htD ⟨ht, e⟩
      rw [p_le t ht, LinearMap.range_eq_bot.1 this, LinearMap.comp_zero]
    · exact p_gt' t ht fun htU ↦ htU.2 ((x_gt t ht).symm.trans hxt)

/-- The persistence module given by a family of subspaces that is preserved by the structure
maps. -/
def stableSubfunctor (C : ∀ t, Submodule k (V.obj t))
    (hC : ∀ s t (h : s ≤ t), ∀ x ∈ C s, V.structureMap h x ∈ C t) : T ⥤ ModuleCat.{v} k where
  obj t := ModuleCat.of k (C t)
  map {s t} f := ModuleCat.ofHom ((V.map f).hom.restrict (hC s t (leOfHom f)))
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun x ↦
    Subtype.ext (V.map_homOfLE_refl_apply x.val))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x ↦
    Subtype.ext (V.structureMap_comp_apply (leOfHom f) (leOfHom g) x.val).symm)

/-- A **strand** of a persistence module: a family of vectors `x t` such that `x s` is sent to `x t`
unless `x s = 0`. A nonzero strand spans a copy of an interval module. -/
def IsStrand (x : ∀ t, V.obj t) : Prop :=
  ∀ s t (h : s ≤ t), x s ≠ 0 → V.structureMap h (x s) = x t

/-- Splitting off a bar from a stable family of subspaces. -/
theorem exists_strand_of_stable [∀ t, FiniteDimensional k (V.obj t)]
    (C : ∀ t, Submodule k (V.obj t))
    (hC : ∀ s t (h : s ≤ t), ∀ x ∈ C s, V.structureMap h x ∈ C t) {t₀ : T} (h₀ : C t₀ ≠ ⊥) :
    ∃ (x : ∀ t, V.obj t) (C' : ∀ t, Submodule k (V.obj t)), x t₀ ≠ 0 ∧ V.IsStrand x ∧
      (∀ t, x t ∈ C t) ∧ (∀ t, C' t ≤ C t) ∧
      (∀ s t (h : s ≤ t), ∀ x ∈ C' s, V.structureMap h x ∈ C' t) ∧
      (∀ t, x t ∈ C' t → x t = 0) ∧ ∀ t, C t ≤ Submodule.span k {x t} ⊔ C' t := by
  let W := V.stableSubfunctor C hC
  have : ∀ t, FiniteDimensional k (W.obj t) := fun t ↦
    inferInstanceAs (FiniteDimensional k (C t))
  have : Nontrivial (W.obj t₀) := Submodule.nontrivial_iff_ne_bot.2 h₀
  obtain ⟨x, p, hx₀, hx, hpx, hp, hp₀⟩ := W.exists_strand t₀
  let p' : ∀ t, C t →ₗ[k] k := p
  let x' : ∀ t, C t := x
  have hx' : ∀ t, (x' t).val ≠ 0 → x t ≠ 0 := fun t h e ↦ h (congrArg Subtype.val e)
  refine ⟨fun t ↦ (x' t).val, fun t ↦ (LinearMap.ker (p' t)).map (C t).subtype,
    fun e ↦ hx₀ (Subtype.ext e), fun s t h hs ↦ congrArg Subtype.val (hx s t h (hx' s hs)),
    fun t ↦ (x' t).property, fun t ↦ Submodule.map_subtype_le _ _, ?_,
      fun t ht ↦ ?_, fun t y hy ↦ ?_⟩
  · rintro s t h _ ⟨z, hz, rfl⟩
    exact ⟨_, hp s t h z hz, rfl⟩
  · obtain ⟨z, hz, e⟩ := ht
    by_contra hne
    have h₁ : p' t (x' t) = 1 := hpx t (hx' t hne)
    rw [← Subtype.ext e, LinearMap.mem_ker.1 hz] at h₁
    exact zero_ne_one h₁
  · have h₁ : p' t (⟨y, hy⟩ - p' t ⟨y, hy⟩ • x' t) = 0 := by
      by_cases hxt : x t = 0
      · have : p' t = 0 := hp₀ t hxt
        rw [this, LinearMap.zero_apply]
      · have : p' t (x' t) = 1 := hpx t hxt
        refine (LinearMap.map_sub (p' t) _ _).trans (sub_eq_zero.2 ?_)
        refine .trans ?_ (LinearMap.map_smul (p' t) _ _).symm
        rw [this, smul_eq_mul, mul_one]
    exact Submodule.mem_sup.2 ⟨p' t ⟨y, hy⟩ • (x' t).val,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), _,
      ⟨_, LinearMap.mem_ker.2 h₁, rfl⟩, add_sub_cancel _ _⟩

/-! ### Splitting off all bars -/

/-- A partial decomposition of a persistence module: a set of strands and a stable complement of
their span. -/
structure PartialDecomposition where
  /-- The strands. -/
  strands : Set (∀ t, V.obj t)
  /-- The complement. -/
  compl : ∀ t, Submodule k (V.obj t)
  isStrand : ∀ x ∈ strands, V.IsStrand x
  ne_zero : ∀ x ∈ strands, x ≠ 0
  stable : ∀ s t (h : s ≤ t), ∀ x ∈ compl s, V.structureMap h x ∈ compl t
  linearIndepOn : ∀ t, LinearIndepOn k (fun x : ∀ t, V.obj t ↦ x t) {x | x ∈ strands ∧ x t ≠ 0}
  isCompl : ∀ t, IsCompl (Submodule.span k ((fun x ↦ x t) '' strands)) (compl t)

namespace PartialDecomposition

variable {V}

/-- A partial decomposition is larger if it has more strands and a smaller complement. -/
instance : Preorder V.PartialDecomposition where
  le P Q := P.strands ⊆ Q.strands ∧ ∀ t, Q.compl t ≤ P.compl t
  le_refl P := ⟨subset_rfl, fun _ ↦ le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, fun t ↦ (h'.2 t).trans (h.2 t)⟩

instance : Nonempty V.PartialDecomposition :=
  ⟨{ strands := ∅
     compl := fun _ ↦ ⊤
     isStrand := fun _ h ↦ h.elim
     ne_zero := fun _ h ↦ h.elim
     stable := fun _ _ _ _ _ ↦ trivial
     linearIndepOn := fun t ↦ by
       have : {x : ∀ t, V.obj t | x ∈ (∅ : Set (∀ t, V.obj t)) ∧ x t ≠ 0} = ∅ := by
         ext; simp
       rw [this]
       exact linearIndepOn_empty k _
     isCompl := fun t ↦ by
       rw [Set.image_empty, Submodule.span_empty]
       exact isCompl_bot_top }⟩

/-- Chains of partial decompositions have upper bounds: take the union of the strands and the
intersection of the complements. The intersection is still a complement because at each time the
complements, being subspaces of a finite-dimensional space, become constant. -/
theorem bddAbove_of_isChain [∀ t, FiniteDimensional k (V.obj t)] {c : Set V.PartialDecomposition}
    (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) : BddAbove c := by
  have : Nonempty c := hne.to_subtype
  have hdir : ∀ P Q : c, ∃ R : c, P.val ≤ R.val ∧ Q.val ≤ R.val := fun P Q ↦ by
    rcases hc.total P.property Q.property with h | h
    exacts [⟨Q, h, le_rfl⟩, ⟨P, le_rfl, h⟩]
  have hdirS : Directed (· ⊆ ·) fun P : c ↦ P.val.strands := fun P Q ↦
    (hdir P Q).imp fun _ h ↦ ⟨h.1.1, h.2.1⟩
  refine ⟨{
    strands := ⋃ P : c, P.val.strands
    compl := fun t ↦ ⨅ P : c, P.val.compl t
    isStrand := fun x hx ↦ by
      obtain ⟨P, hP⟩ := Set.mem_iUnion.1 hx
      exact P.val.isStrand x hP
    ne_zero := fun x hx ↦ by
      obtain ⟨P, hP⟩ := Set.mem_iUnion.1 hx
      exact P.val.ne_zero x hP
    stable := fun s t h x hx ↦ by
      rw [Submodule.mem_iInf] at hx ⊢
      exact fun P ↦ P.val.stable s t h x (hx P)
    linearIndepOn := fun t ↦ by
      have e : {x : ∀ t, V.obj t | x ∈ ⋃ P : c, P.val.strands ∧ x t ≠ 0} =
          ⋃ P : c, {x | x ∈ P.val.strands ∧ x t ≠ 0} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        exact ⟨fun ⟨⟨P, hP⟩, h⟩ ↦ ⟨P, hP, h⟩, fun ⟨P, hP, h⟩ ↦ ⟨⟨P, hP⟩, h⟩⟩
      rw [e]
      refine linearIndepOn_iUnion_of_directed (fun P Q ↦ ?_) fun P ↦ P.val.linearIndepOn t
      obtain ⟨R, h₁, h₂⟩ := hdirS P Q
      exact ⟨R, fun x hx ↦ ⟨h₁ hx.1, hx.2⟩, fun x hx ↦ ⟨h₂ hx.1, hx.2⟩⟩
    isCompl := fun t ↦ ?_ }, fun P hP ↦ ⟨Set.subset_iUnion_of_subset ⟨P, hP⟩ subset_rfl,
      fun t ↦ iInf_le _ (⟨P, hP⟩ : c)⟩⟩
  rw [Set.image_iUnion]
  constructor
  · rw [Submodule.disjoint_def]
    intro v hv hv'
    rw [Submodule.span_iUnion, Submodule.mem_iSup_of_directed] at hv
    · obtain ⟨P, hP⟩ := hv
      exact Submodule.disjoint_def.1 (P.val.isCompl t).disjoint v hP
        ((Submodule.mem_iInf _).1 hv' P)
    · intro P Q
      obtain ⟨R, h₁, h₂⟩ := hdirS P Q
      exact ⟨R, Submodule.span_mono (Set.image_mono h₁), Submodule.span_mono (Set.image_mono h₂)⟩
  · -- choose a stage at which the complement at time `t` is as small as possible
    obtain ⟨_, ⟨P, rfl⟩, hP⟩ := WellFounded.has_min
      (wellFounded_lt (α := Submodule k (V.obj t))) (Set.range fun P : c ↦ P.val.compl t)
      (Set.range_nonempty _)
    have h₁ : P.val.compl t ≤ ⨅ Q : c, Q.val.compl t := le_iInf fun Q ↦ by
      obtain ⟨R, hPR, hQR⟩ := hdir P Q
      have h₂ := hPR.2 t
      by_contra h₃
      exact hP _ ⟨R, rfl⟩ (lt_of_le_of_ne h₂ fun e ↦ h₃ (e.symm.le.trans (hQR.2 t)))
    exact (P.val.isCompl t).codisjoint.mono
      (Submodule.span_mono (Set.subset_iUnion_of_subset P subset_rfl)) h₁

/-- A partial decomposition with nonzero complement is not maximal. -/
theorem not_isMax_of_compl_ne_bot [∀ t, FiniteDimensional k (V.obj t)]
    (P : V.PartialDecomposition) {t₀ : T} (h₀ : P.compl t₀ ≠ ⊥) : ¬ IsMax P := by
  classical
  obtain ⟨x, C', hx₀, hx, hxC, hC', hstab, hdisj, hsup⟩ :=
    V.exists_strand_of_stable P.compl P.stable h₀
  have hspan : ∀ t, x t ∈ Submodule.span k ((fun x ↦ x t) '' P.strands) → x t = 0 := fun t h ↦
    Submodule.disjoint_def.1 (P.isCompl t).disjoint _ h (hxC t)
  have hxP : x ∉ P.strands := fun h ↦
    hx₀ (hspan t₀ (Submodule.subset_span (Set.mem_image_of_mem (fun x ↦ x t₀) h)))
  let Q : V.PartialDecomposition :=
    { strands := insert x P.strands
      compl := C'
      isStrand := by
        rintro y (rfl | hy)
        exacts [hx, P.isStrand y hy]
      ne_zero := by
        rintro y (rfl | hy)
        exacts [fun h ↦ hx₀ (congrFun h t₀), P.ne_zero y hy]
      stable := hstab
      linearIndepOn := fun t ↦ by
        by_cases hxt : x t = 0
        · have e : {y | y ∈ insert x P.strands ∧ y t ≠ 0} = {y | y ∈ P.strands ∧ y t ≠ 0} := by
            ext y
            constructor
            · rintro ⟨rfl | hy, h⟩
              exacts [(h hxt).elim, ⟨hy, h⟩]
            · exact fun h ↦ ⟨.inr h.1, h.2⟩
          rw [e]
          exact P.linearIndepOn t
        · have e : {y | y ∈ insert x P.strands ∧ y t ≠ 0} =
              insert x {y | y ∈ P.strands ∧ y t ≠ 0} := by
            ext y
            constructor
            · rintro ⟨rfl | hy, h⟩
              exacts [.inl rfl, .inr ⟨hy, h⟩]
            · rintro (rfl | h)
              exacts [⟨.inl rfl, hxt⟩, ⟨.inr h.1, h.2⟩]
          rw [e, linearIndepOn_insert (fun h : x ∈ {y | y ∈ P.strands ∧ y t ≠ 0} ↦ hxP h.1)]
          exact ⟨P.linearIndepOn t, fun h ↦ hxt (hspan t
            (Submodule.span_mono (Set.image_mono (s := {y | y ∈ P.strands ∧ y t ≠ 0})
              fun y hy ↦ hy.1) h))⟩
      isCompl := fun t ↦ by
        rw [Set.image_insert_eq, Submodule.span_insert]
        constructor
        · rw [Submodule.disjoint_def]
          intro v hv hv'
          obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha
          have h₁ : r • x t ∈ P.compl t := Submodule.smul_mem _ _ (hxC t)
          have h₂ : w = 0 := Submodule.disjoint_def.1 (P.isCompl t).disjoint w hw
            ((Submodule.add_mem_iff_right _ h₁).1 (hC' t hv'))
          rw [h₂, add_zero] at hv' ⊢
          by_cases hr : r = 0
          · rw [hr, zero_smul]
          · rw [hdisj t ((Submodule.smul_mem_iff _ hr).1 hv'), smul_zero]
        · rw [codisjoint_iff, eq_top_iff, ← (P.isCompl t).sup_eq_top, sup_right_comm]
          exact sup_le le_sup_right ((hsup t).trans le_sup_left) }
  intro hmax
  exact hxP ((hmax (b := Q) ⟨Set.subset_insert _ _, hC'⟩).1 (Set.mem_insert _ _))

end PartialDecomposition

end CategoryTheory.Functor

/-! ### The decomposition theorem -/

namespace BarcodeDecomposition

variable {T : Type*} [LinearOrder T] (V : T ⥤ ModuleCat.{v} k)

/-- **Crawley-Boevey's theorem.** Every pointwise finite-dimensional persistence module over a
linear order has a barcode decomposition. There may be infinitely many bars, but only finitely many
of them contain a given time. -/
theorem exists_of_finiteDimensional [∀ t, FiniteDimensional k (V.obj t)] :
    ∃ S : Set (∀ t, V.obj t), Nonempty (BarcodeDecomposition S V) := by
  classical
  obtain ⟨P, hP⟩ := zorn_le_nonempty fun (c : Set V.PartialDecomposition) hc hne ↦
    Functor.PartialDecomposition.bddAbove_of_isChain hc hne
  have hC : ∀ t, P.compl t = ⊥ := fun t ↦ by
    by_contra h
    exact P.not_isMax_of_compl_ne_bot h hP
  have hspan : ∀ t, ⊤ ≤ Submodule.span k
      (Set.range fun x : {x : P.strands // x.val t ≠ 0} ↦ x.val.val t) := fun t ↦ by
    have h₁ := (P.isCompl t).sup_eq_top
    rw [hC t, sup_bot_eq] at h₁
    rw [← h₁]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : x t = 0
    · simp [h]
    · exact Submodule.subset_span ⟨⟨⟨x, hx⟩, h⟩, rfl⟩
  have hli : ∀ t, LinearIndependent k fun x : {x : P.strands // x.val t ≠ 0} ↦
      x.val.val t := fun t ↦
    (P.linearIndepOn t).comp
      (fun x : {x : P.strands // x.val t ≠ 0} ↦
        (⟨x.val.val, x.val.property, x.property⟩ : {x | x ∈ P.strands ∧ x t ≠ 0}))
      fun x y h ↦ Subtype.ext (Subtype.ext (by injection h))
  exact ⟨P.strands, ⟨{
    bar := fun x ↦ {t | x.val t ≠ 0}
    nonempty_bar := fun x ↦ Function.ne_iff.1 (P.ne_zero x.val x.property)
    basis := fun t ↦ Basis.mk (hli t) (hspan t)
    map_basis := fun s t h x ↦ by
      rw [Basis.mk_apply]
      refine (P.isStrand x.val.val x.val.property s t h x.property).trans ?_
      split_ifs with ht
      · rw [Basis.mk_apply]
      · exact not_not.1 ht }⟩⟩

variable {V} {ι κ : Type*}

/-- Only finitely many bars contain a given time. -/
theorem finite_bars_through [∀ t, FiniteDimensional k (V.obj t)] (D : BarcodeDecomposition ι V)
    (t : T) : Finite {i // t ∈ D.bar i} :=
  Module.Finite.finite_basis (D.basis t)

/-- The bars that contain `t₀`, `s` and `t` are the bars that contain the least and the greatest of
these times. -/
theorem card_bars_through (D : BarcodeDecomposition ι V) {s t : T} (h : s ≤ t) (t₀ : T) :
    Nat.card {i : {i // t₀ ∈ D.bar i} // s ∈ D.bar i.val ∧ t ∈ D.bar i.val} =
      Nat.card {i // min s t₀ ∈ D.bar i ∧ max t t₀ ∈ D.bar i} :=
  Nat.card_congr
    { toFun i := ⟨i.val.val, by
        rcases min_choice s t₀ with e | e <;> rw [e]
        exacts [i.property.1, i.val.property], by
        rcases max_choice t t₀ with e | e <;> rw [e]
        exacts [i.property.2, i.val.property]⟩
      invFun i :=
        have hi := (D.ordConnected_bar i.val).out i.property.1 i.property.2
        ⟨⟨i.val, hi ⟨min_le_right _ _, le_max_right _ _⟩⟩,
          hi ⟨min_le_left _ _, h.trans (le_max_left _ _)⟩,
          hi ⟨(min_le_left _ _).trans h, le_max_left _ _⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- **Uniqueness of infinite barcodes.** Two barcode decompositions of a pointwise
finite-dimensional persistence module have the same bars, with the same multiplicities. -/
theorem exists_equiv_bar_eq [∀ t, FiniteDimensional k (V.obj t)] (D : BarcodeDecomposition ι V)
    (E : BarcodeDecomposition κ V) : ∃ e : ι ≃ κ, ∀ i, E.bar (e i) = D.bar i := by
  classical
  have key : ∀ J : Set T, Nonempty ({i // D.bar i = J} ≃ {j // E.bar j = J}) := by
    intro J
    rcases J.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · have h₁ : IsEmpty {i // D.bar i = ∅} := ⟨fun i ↦ (D.nonempty_bar i.val).ne_empty i.property⟩
      have h₂ : IsEmpty {j // E.bar j = ∅} := ⟨fun j ↦ (E.nonempty_bar j.val).ne_empty j.property⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
    -- the bars through `t₀` form finite families with the same rank function
    have := D.finite_bars_through t₀
    have := E.finite_bars_through t₀
    have := Fintype.ofFinite {i // t₀ ∈ D.bar i}
    have := Fintype.ofFinite {j // t₀ ∈ E.bar j}
    have hfin : ∀ t, Finite {i // t ∈ D.bar i} := D.finite_bars_through
    have hfin' : ∀ t, Finite {j // t ∈ E.bar j} := E.finite_bars_through
    have hcount := multiset_map_eq_of_card_eq
      (A := fun i : {i // t₀ ∈ D.bar i} ↦ D.bar i.val)
      (B := fun j : {j // t₀ ∈ E.bar j} ↦ E.bar j.val)
      (fun i ↦ ⟨t₀, i.property⟩) (fun i ↦ D.ordConnected_bar i.val) (fun j ↦ ⟨t₀, j.property⟩)
      (fun j ↦ E.ordConnected_bar j.val) fun s t h ↦ by
        have hst : min s t₀ ≤ max t t₀ := (min_le_left _ _).trans (h.trans (le_max_left _ _))
        have e₁ := D.card_bars_through h t₀
        have e₂ := E.card_bars_through h t₀
        rw [e₁, e₂, ← D.finrank_range_map hst, ← E.finrank_range_map hst]
    have h₁ := congrArg (Multiset.count J) hcount
    rw [Multiset.count_map, Multiset.count_map, ← Finset.filter_val, ← Finset.filter_val,
      ← Finset.card_def, ← Finset.card_def, ← Fintype.card_subtype, ← Fintype.card_subtype] at h₁
    let f : {i // D.bar i = J} ≃ {i : {i // t₀ ∈ D.bar i} // J = D.bar i.val} :=
      { toFun i := ⟨⟨i.val, i.property.symm ▸ ht₀⟩, i.property.symm⟩
        invFun i := ⟨i.val.val, i.property.symm⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    let f' : {j // E.bar j = J} ≃ {j : {j // t₀ ∈ E.bar j} // J = E.bar j.val} :=
      { toFun j := ⟨⟨j.val, j.property.symm ▸ ht₀⟩, j.property.symm⟩
        invFun j := ⟨j.val.val, j.property.symm⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    exact ⟨f.trans ((Fintype.equivOfCardEq h₁).trans f'.symm)⟩
  refine ⟨(Equiv.sigmaFiberEquiv D.bar).symm.trans
    ((Equiv.sigmaCongrRight fun J ↦ (key J).some).trans (Equiv.sigmaFiberEquiv E.bar)), fun i ↦ ?_⟩
  exact ((key (D.bar i)).some ⟨i, rfl⟩).property

end BarcodeDecomposition

namespace PreAbstractSimplicialComplex

universe u

variable {ι : Type u} [LinearOrder ι] {T : Type*} [LinearOrder T] (k : Type u) [Field k]

/-- Persistent homology has a barcode as soon as the homology at each time is finite-dimensional,
even if the filtration has infinitely many steps. -/
theorem persistentHomology_exists_barcodeDecomposition_of_finiteDimensional
    (F : T →o PreAbstractSimplicialComplex ι) (n : ℕ)
    [∀ t, FiniteDimensional k ((persistentHomology (ModuleCat.of k k) F n).obj t)] :
    ∃ S : Set (∀ t, (persistentHomology (ModuleCat.of k k) F n).obj t),
      Nonempty (BarcodeDecomposition S (persistentHomology (ModuleCat.of k k) F n)) :=
  BarcodeDecomposition.exists_of_finiteDimensional _

end PreAbstractSimplicialComplex
