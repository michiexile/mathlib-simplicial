/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.AmbientChains
public import MathlibSimplicial.TDA.PersistenceBarcode
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Barcodes from reduced bases

This file proves the theorem behind the standard algorithm for persistent homology
(Edelsbrunner–Letscher–Zomorodian, Zomorodian–Carlsson).

Let `σ₀, σ₁, …` be the faces of a complex, listed in the order in which they enter a filtration,
with entry times `τ₀ ≤ τ₁ ≤ …`. A *reduced basis* (`ReducedBasis`) consists of a chain `vⱼ` for each
`j` such that

* `vⱼ` is a nonzero multiple of `σⱼ` plus a combination of earlier faces of the same dimension;
* the boundary of `vⱼ` is either `0` or equal to some `vᵢ`, and different `j` give different `i`.

Then the barcode in degree `n` has one bar for every `n`-dimensional face `σᵢ` for which `∂ vᵢ = 0`:
the bar starts at `τᵢ` and ends at `τⱼ` if `∂ vⱼ = vᵢ`, and never ends if there is no such `j`
(`ReducedBasis.persistenceBarcode_eq`). Bars with `τᵢ = τⱼ` are empty and have to be discarded.

In the language of the algorithm, `vⱼ` are the columns of the matrix `V`, and the condition on
boundaries says that the matrix `R = D V` is reduced. The algorithm itself is in
`MathlibSimplicial/TDA/Computation.lean`.

## Proof

For each `t`, the `vⱼ` with `τⱼ ≤ t` form a basis of the chains of the complex at time `t`, because
they differ from the faces by a triangular matrix. The cycles among them span all cycles, and those
that are boundaries of some `vⱼ` with `τⱼ ≤ t` span the boundaries. So the classes of the remaining
ones form a basis of homology. The same chain represents a basis vector as long as its bar lasts,
which is exactly what a barcode decomposition asks for.

## Main declarations

* `BarcodeDecomposition.ofCycles`: a barcode decomposition from chains that span cycles and
  boundaries at all times.
* `ReducedBasis`, `ReducedBasis.barcodeDecomposition`, `ReducedBasis.persistenceBarcode_eq`.
-/

@[expose] public section

open CategoryTheory Finset PreAbstractSimplicialComplex

universe u

variable {ι : Type u} [LinearOrder ι] {k : Type u} [Field k] {T : Type*} [LinearOrder T]

/-- Let `cls : Z → H` be a surjective linear map whose kernel is spanned by the `x i` with `i ∈ B`,
for a linearly independent family `x` such that the `x i` with `i ∈ A` span `Z`. Then the images of
the `x i` with `i ∈ A \ B` are a basis of `H`. We use it with `Z` the cycles, `H` the homology, and
the `x i` with `i ∈ B` spanning the boundaries. -/
theorem LinearIndependent.exists_basis_of_surjective {V H I J : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup H] [Module k H] {x : I → V} (hx : LinearIndependent k x) {A B : Set I}
    {Z : Submodule k V} (hA : Submodule.span k (x '' A) = Z) (cls : Z →ₗ[k] H)
    (hcls : Function.Surjective cls)
    (hB : ∀ z : Z, cls z = 0 ↔ z.val ∈ Submodule.span k (x '' B))
    (e : J → I) (he : Function.Injective e) (hJ : Set.range e = A \ B) :
    ∃ b : Module.Basis J k H, ∀ j (h : x (e j) ∈ Z), b j = cls ⟨x (e j), h⟩ := by
  have hAe : ∀ j, e j ∈ A \ B := fun j ↦ hJ ▸ Set.mem_range_self j
  have hmem : ∀ i ∈ A, x i ∈ Z := fun i hi ↦
    hA ▸ Submodule.subset_span (Set.mem_image_of_mem x hi)
  let y : J → Z := fun j ↦ ⟨x (e j), hmem _ (hAe j).1⟩
  have hy : LinearIndependent k y := LinearIndependent.of_comp Z.subtype (hx.comp e he)
  have hli : LinearIndependent k (cls ∘ y) := by
    refine hy.map (Submodule.disjoint_def.2 fun z hz hz' ↦ ?_)
    have h₁ : z.val ∈ Submodule.span k (x '' (A \ B)) := by
      have := Submodule.mem_map_of_mem (f := Z.subtype) hz
      rw [Submodule.map_span, ← Set.range_comp] at this
      rw [← hJ, ← Set.range_comp]
      exact this
    exact Subtype.ext (Submodule.disjoint_def.1 (hx.disjoint_span_image Set.disjoint_sdiff_left)
      z.val h₁ ((hB z).1 hz'))
  have hspan : ⊤ ≤ Submodule.span k (Set.range (cls ∘ y)) := by
    rintro h -
    obtain ⟨⟨z, hz⟩, rfl⟩ := hcls h
    have hz' := hz
    rw [← hA] at hz'
    induction hz' using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, hi, rfl⟩ := hw
      by_cases hiB : i ∈ B
      · rw [(hB _).2 (Submodule.subset_span (Set.mem_image_of_mem x hiB))]
        exact zero_mem _
      · obtain ⟨j, rfl⟩ : i ∈ Set.range e := hJ ▸ ⟨hi, hiB⟩
        exact Submodule.subset_span ⟨j, rfl⟩
    | zero => exact (map_zero cls).symm ▸ zero_mem _
    | add a b ha hb iha ihb =>
      exact (map_add cls ⟨a, hA ▸ ha⟩ ⟨b, hA ▸ hb⟩) ▸ add_mem (iha _) (ihb _)
    | smul r a ha iha =>
      exact (map_smul cls r ⟨a, hA ▸ ha⟩) ▸ Submodule.smul_mem _ r (iha _)
  exact ⟨.mk hli hspan, fun j h ↦ by rw [Module.Basis.mk_apply]; rfl⟩

namespace BarcodeDecomposition

section OfCycles

variable {F : T →o PreAbstractSimplicialComplex ι} {n : ℕ} {I : Type*} {x : I → Finset ι →₀ k}
  {born dead : T → Set I}

/-- A barcode decomposition of persistent homology from linearly independent chains `x i`. At time
`t`, those with `i ∈ born t` span the cycles, and those with `i ∈ dead t` span the boundaries. The
bar of `i` consists of the times at which `i` is born and not dead. -/
noncomputable def ofCycles (hx : LinearIndependent k x)
    (hborn : ∀ t, Submodule.span k (x '' born t) = (F t).ambientCycles k n)
    (hdead : ∀ t, Submodule.span k (x '' dead t) =
      ((F t).ambientChains k (n + 1)).map (ambientBoundary k)) :
    BarcodeDecomposition {i // {t | i ∈ born t \ dead t}.Nonempty}
      (persistentHomology (ModuleCat.of k k) F n) :=
  have H (t : T) := hx.exists_basis_of_surjective (hborn t) ((F t).ambientClass k n)
    ((F t).ambientClass_surjective k n) (B := dead t)
    (fun z ↦ by rw [ambientClass_eq_zero_iff, hdead t, Submodule.mem_map])
    (J := {i : {i // {t | i ∈ born t \ dead t}.Nonempty} // i.val ∈ born t \ dead t})
    (fun j ↦ j.val.val) (fun _ _ h ↦ Subtype.ext (Subtype.ext h))
    (Set.ext fun i ↦ ⟨by rintro ⟨j, rfl⟩; exact j.property, fun h ↦ ⟨⟨⟨i, t, h⟩, h⟩, rfl⟩⟩)
  have hcyc {t : T} {i : I} (h : i ∈ born t) : x i ∈ (F t).ambientCycles k n :=
    hborn t ▸ Submodule.subset_span (Set.mem_image_of_mem x h)
  { bar := fun i ↦ {t | i.val ∈ born t \ dead t}
    nonempty_bar := fun i ↦ i.property
    basis := fun t ↦ (H t).choose
    map_basis := fun s t h i ↦ by
      have hs := hcyc i.property.1
      have ht := ambientCycles_mono k n (F.monotone h) hs
      have hbt : i.val.val ∈ born t := by
        by_contra hi
        exact hx.notMem_span_image hi (hborn t ▸ ht)
      refine (congrArg ((persistentHomology (ModuleCat.of k k) F n).map (homOfLE h)).hom
        ((H s).choose_spec i hs)).trans ?_
      refine (homologyMap_ambientClass k n (F.monotone h) _).trans ?_
      split_ifs with hi
      · exact ((H t).choose_spec ⟨i.val, hi⟩ ht).symm
      · have : i.val.val ∈ dead t := by
          by_contra hd
          exact hi ⟨hbt, hd⟩
        refine (ambientClass_eq_zero_iff k).2 (Submodule.mem_map.1 ?_)
        rw [← hdead t]
        exact Submodule.subset_span (Set.mem_image_of_mem x this) }

end OfCycles

end BarcodeDecomposition

/-- The multiset of values of a family over a subtype is the filtered multiset. -/
theorem Multiset.map_univ_subtype_eq_filter {I α : Type*} [Fintype I] (A : I → α) (p : α → Prop)
    [DecidablePred p] [Fintype {i // p (A i)}] :
    (univ : Finset {i // p (A i)}).val.map (fun i ↦ A i.val) = (univ.val.map A).filter p := by
  have h : univ.filter (p ∘ A) = univ.map (Function.Embedding.subtype fun i ↦ p (A i)) := by
    ext i
    simp
  rw [Multiset.filter_map, ← Finset.filter_val, h, Finset.map_val, Multiset.map_map]
  rfl

/-- A **reduced basis** for a list `σ` of finite sets: chains `vⱼ` with leading term `σⱼ`, such that
every boundary `∂ vⱼ` is `0` or one of the `vᵢ`. See the docstring of the file. -/
structure ReducedBasis (k : Type u) [Field k] {m : ℕ} (σ : Fin m → Finset ι) where
  /-- The chains. -/
  v : Fin m → Finset ι →₀ k
  /-- `partner j = some i` if `∂ vⱼ = vᵢ`, and `partner j = none` if `∂ vⱼ = 0`. -/
  partner : Fin m → Option (Fin m)
  leading (j : Fin m) : ∃ a : k, a ≠ 0 ∧ ∃ w ∈ Finsupp.supported k k
    (σ '' {i | i < j ∧ (σ i).card = (σ j).card}), v j = Finsupp.single (σ j) a + w
  boundary_none {j : Fin m} : partner j = none → ambientBoundary k (v j) = 0
  boundary_some {i j : Fin m} : partner j = some i → ambientBoundary k (v j) = v i
  partner_partner {i j : Fin m} : partner j = some i → partner i = none
  card_partner {i j : Fin m} : partner j = some i → (σ j).card = (σ i).card + 1
  partner_injective {i j j' : Fin m} : partner j = some i → partner j' = some i → j = j'

namespace ReducedBasis

variable {m : ℕ} {σ : Fin m → Finset ι} (B : ReducedBasis k σ)

/-- Faces are combinations of the `vᵢ` with `i` at most the index of the face. -/
theorem single_mem_span {J : Set (Fin m)}
    (hJ : ∀ j ∈ J, ∀ i < j, (σ i).card = (σ j).card → i ∈ J) {j : Fin m} (hj : j ∈ J) :
    Finsupp.single (σ j) (1 : k) ∈ Submodule.span k (B.v '' J) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    obtain ⟨a, ha, w, hw, e⟩ := B.leading j
    have hw' : w ∈ Submodule.span k (B.v '' J) := by
      rw [Finsupp.supported_eq_span_single] at hw
      refine Submodule.span_le.2 ?_ hw
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ih i hi.1 (hJ j hj i hi.1 hi.2)
    have hs : Finsupp.single (σ j) (1 : k) = a⁻¹ • (B.v j - w) := by
      rw [e, add_sub_cancel_right, Finsupp.smul_single, smul_eq_mul, inv_mul_cancel₀ ha]
    rw [hs]
    exact Submodule.smul_mem _ _
      (sub_mem (Submodule.subset_span (Set.mem_image_of_mem _ hj)) hw')

theorem span_v_eq {J : Set (Fin m)} (hJ : ∀ j ∈ J, ∀ i < j, (σ i).card = (σ j).card → i ∈ J) :
    Submodule.span k (B.v '' J) = Finsupp.supported k k (σ '' J) := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨j, hj, rfl⟩
    obtain ⟨a, -, w, hw, e⟩ := B.leading j
    rw [e]
    refine add_mem (Finsupp.single_mem_supported k a (Set.mem_image_of_mem σ hj)) ?_
    refine Finsupp.supported_mono ?_ hw
    exact Set.image_mono fun i hi ↦ hJ j hj i hi.1 hi.2
  · rw [Finsupp.supported_eq_span_single]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact B.single_mem_span hJ hj

theorem linearIndependent_v (hσ : Function.Injective σ) : LinearIndependent k B.v := by
  have h₁ : LinearIndependent k fun j ↦ Finsupp.single (σ j) (1 : k) :=
    (Finsupp.linearIndependent_single_one k (Finset ι)).comp σ hσ
  rw [linearIndependent_iff_card_le_finrank_span]
  rw [linearIndependent_iff_card_eq_finrank_span] at h₁
  rw [h₁]
  have := FiniteDimensional.span_of_finite k (Set.finite_range B.v)
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨j, rfl⟩
  have := B.single_mem_span (J := Set.univ) (fun _ _ _ _ _ ↦ trivial) (Set.mem_univ j)
  rwa [Set.image_univ] at this

section Filtration

variable {F : T →o PreAbstractSimplicialComplex ι} {τ : Fin m → T}

/-- The filtration `F` adds the face `σ j` at time `τ j`. -/
structure Enumerates (F : T →o PreAbstractSimplicialComplex ι) (σ : Fin m → Finset ι)
    (τ : Fin m → T) : Prop where
  injective : Function.Injective σ
  monotone : Monotone τ
  mem_iff {t : T} {s : Finset ι} : s ∈ F t ↔ ∃ j, σ j = s ∧ τ j ≤ t

variable (h : Enumerates F σ τ)

/-- The indices of `n`-dimensional faces present at time `t`. -/
def present (σ : Fin m → Finset ι) (τ : Fin m → T) (n : ℕ) (t : T) : Set (Fin m) :=
  {j | (σ j).card = n + 1 ∧ τ j ≤ t}

include h in
theorem span_present (n : ℕ) (t : T) :
    Submodule.span k (B.v '' present σ τ n t) = (F t).ambientChains k n := by
  rw [B.span_v_eq (J := present σ τ n t) fun j hj i hij hc ↦
    ⟨hc.trans hj.1, (h.monotone hij.le).trans hj.2⟩]
  congr 1
  ext s
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨h.mem_iff.2 ⟨j, rfl, hj.2⟩, hj.1⟩
  · rintro ⟨hs, hc⟩
    obtain ⟨j, rfl, hj⟩ := h.mem_iff.1 hs
    exact ⟨j, ⟨hc, hj⟩, rfl⟩

include h in
/-- The `vⱼ` with `∂ vⱼ = 0` that are present at time `t` span the cycles. -/
theorem span_cycles (n : ℕ) (t : T) :
    Submodule.span k (B.v '' {j | j ∈ present σ τ n t ∧ B.partner j = none}) =
      (F t).ambientCycles k n := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx ↦ ?_
  · rintro _ ⟨j, hj, rfl⟩
    exact ⟨B.span_present h n t ▸ Submodule.subset_span (Set.mem_image_of_mem _ hj.1),
      B.boundary_none hj.2⟩
  · have hx₁ := hx.1
    rw [← B.span_present h n t] at hx₁
    have hU : present σ τ n t = {j | j ∈ present σ τ n t ∧ B.partner j = none} ∪
        {j | j ∈ present σ τ n t ∧ B.partner j ≠ none} := by
      ext j
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      tauto
    rw [hU, Set.image_union, Submodule.span_union] at hx₁
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx₁
    have hy0 : ambientBoundary k y = 0 := by
      have : Submodule.span k (B.v '' {j | j ∈ present σ τ n t ∧ B.partner j = none}) ≤
          LinearMap.ker (ambientBoundary k) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨j, hj, rfl⟩
        exact B.boundary_none hj.2
      exact this hy
    have hz0 : ambientBoundary k z = 0 := by
      have := LinearMap.mem_ker.1 hx.2
      rwa [map_add, hy0, zero_add] at this
    -- `∂` is injective on the span of the remaining `vⱼ`, so `z = 0`
    let N := {j | j ∈ present σ τ n t ∧ B.partner j ≠ none}
    have hN : ∀ j : N, ∃ i, B.partner j.val = some i :=
        fun j ↦ Option.ne_none_iff_exists'.1 j.property.2
    choose p hp using hN
    have hli : LinearIndependent k (fun j : N ↦ ambientBoundary k (B.v j.val)) := by
      have e : (fun j : N ↦ ambientBoundary k (B.v j.val)) = B.v ∘ p :=
        funext fun j ↦ B.boundary_some (hp j)
      rw [e]
      exact (B.linearIndependent_v h.injective).comp p fun j j' hjj ↦
        Subtype.ext (B.partner_injective (hp j) (hjj ▸ hp j'))
    rw [Set.image_eq_range] at hz
    obtain ⟨l, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := k)).1 hz
    have hl : l = 0 := by
      refine linearIndependent_iff.1 hli l ?_
      rw [Finsupp.linearCombination_apply, ← hz0, map_finsuppSum]
      exact Finsupp.sum_congr fun _ _ ↦ (map_smul _ _ _).symm
    rw [hl, Finsupp.sum_zero_index, add_zero]
    exact hy

include h in
/-- The `vᵢ` that are boundaries of some `vⱼ` present at time `t` span the boundaries. -/
theorem span_boundaries (n : ℕ) (t : T) :
    Submodule.span k (B.v '' {i | ∃ j ∈ present σ τ (n + 1) t, B.partner j = some i}) =
      ((F t).ambientChains k (n + 1)).map (ambientBoundary k) := by
  rw [← B.span_present h (n + 1) t, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, ⟨j, hj, hji⟩, rfl⟩
    exact Submodule.subset_span ⟨B.v j, Set.mem_image_of_mem _ hj, B.boundary_some hji⟩
  · rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    cases hp : B.partner j with
    | none => rw [B.boundary_none hp]; exact zero_mem _
    | some i =>
      rw [B.boundary_some hp]
      exact Submodule.subset_span (Set.mem_image_of_mem _ ⟨j, hj, hp⟩)

/-- The bar of index `i`: from `τᵢ` to `τⱼ` if `∂ vⱼ = vᵢ`, and from `τᵢ` to `∞` if there is no such
`j`. -/
def bar (τ : Fin m → T) (i : Fin m) : Set T :=
  {t | τ i ≤ t ∧ ¬ ∃ j, B.partner j = some i ∧ τ j ≤ t}

theorem bar_eq_Ico {i j : Fin m} (hj : B.partner j = some i) : B.bar τ i = Set.Ico (τ i) (τ j) :=
  Set.ext fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ not_le.1 fun h' ↦ h ⟨j, hj, h'⟩,
    fun h ⟨_, hj', h'⟩ ↦ h.not_ge (B.partner_injective hj' hj ▸ h')⟩

theorem bar_eq_Ici {i : Fin m} (hi : ∀ j, B.partner j ≠ some i) : B.bar τ i = Set.Ici (τ i) :=
  Set.ext fun _ ↦ and_iff_left fun ⟨j, hj, _⟩ ↦ hi j hj

/-- The indices of bars in degree `n`: the `n`-dimensional faces for which `∂ vᵢ = 0`. -/
abbrev BarIndex (n : ℕ) : Type :=
  {i : Fin m // B.partner i = none ∧ (σ i).card = n + 1}

/-- **The barcode decomposition of a reduced basis.** -/
noncomputable def barcodeDecomposition (n : ℕ) :
    BarcodeDecomposition {i : B.BarIndex n // (B.bar τ i.val).Nonempty}
      (persistentHomology (ModuleCat.of k k) F n) := by
  let born (t : T) : Set (B.BarIndex n) := {i | τ i.val ≤ t}
  let dead (t : T) : Set (B.BarIndex n) := {i | ∃ j, B.partner j = some i.val ∧ τ j ≤ t}
  refine BarcodeDecomposition.ofCycles (born := born) (dead := dead)
    (x := fun i : B.BarIndex n ↦ B.v i.val)
    ((B.linearIndependent_v h.injective).comp _ Subtype.val_injective) (fun t ↦ ?_) fun t ↦ ?_
  · rw [← B.span_cycles h n t]
    congr 1
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.val, ⟨⟨i.property.2, hi⟩, i.property.1⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi.2, hi.1.1⟩, hi.1.2, rfl⟩
  · rw [← B.span_boundaries h n t]
    congr 1
    ext y
    constructor
    · rintro ⟨i, ⟨j, hj, hjt⟩, rfl⟩
      exact ⟨i.val, ⟨j, ⟨by rw [B.card_partner hj, i.property.2], hjt⟩, hj⟩, rfl⟩
    · rintro ⟨i, ⟨j, hj, hji⟩, rfl⟩
      have := B.card_partner hji
      exact ⟨⟨i, B.partner_partner hji, by have := hj.1; omega⟩, ⟨j, hji, hj.2⟩, rfl⟩

include h in
/-- **The barcode from a reduced basis.** There is one bar for each `n`-dimensional face `σᵢ` with
`∂ vᵢ = 0`; bars that are empty, because birth and death coincide, are discarded. -/
theorem persistenceBarcode_eq [Finite ι] (n : ℕ) [DecidablePred (Set.Nonempty (α := T))] :
    persistenceBarcode k F n =
      ((univ.filter fun i ↦ B.partner i = none ∧ (σ i).card = n + 1).val.map (B.bar τ)).filter
        Set.Nonempty := by
  classical
  have := Fintype.ofFinite {i : B.BarIndex n // (B.bar τ i.val).Nonempty}
  rw [← barcode_eq_persistenceBarcode k (B.barcodeDecomposition h n)]
  have h₁ := Multiset.map_univ_subtype_eq_filter (fun i : B.BarIndex n ↦ B.bar τ i.val) Set.Nonempty
  have h₂ : (univ : Finset (B.BarIndex n)).val.map (fun i ↦ B.bar τ i.val) =
      (univ.filter fun i ↦ B.partner i = none ∧ (σ i).card = n + 1).val.map (B.bar τ) := by
    have h : univ.filter (fun i ↦ B.partner i = none ∧ (σ i).card = n + 1) =
        (univ : Finset (B.BarIndex n)).map (Function.Embedding.subtype _) := by
      ext i
      simp
    rw [h, Finset.map_val, Multiset.map_map]
    rfl
  rw [← h₂, ← h₁]
  rfl

end Filtration

end ReducedBasis
