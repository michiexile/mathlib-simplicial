/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Barcodes of persistence modules

A **persistence module** over a preorder `T` is a functor `V : T ⥤ ModuleCat k`: a vector space
`V t` for each `t`, and a linear map `V t → V u` for each `t ≤ u`, compatible with composition.
The **structure theorem** says that, under finiteness hypotheses, such a module splits as a
direct sum of *interval modules*: one copy of `k` on each *bar* (an interval of `T`), with the
identity map inside the bar and zero outside. The multiset of bars is the **barcode**.

## How the decomposition is stated

Rather than building direct sums of functors, we state the decomposition with *compatible bases*.
A `BarcodeDecomposition ι V` consists of
* a bar `bar i ⊆ T` for each index `i : ι`, and
* for each `t`, a basis of `V t` indexed by the bars alive at `t`, i.e. by `{i // t ∈ bar i}`,

such that for `s ≤ t` the structure map sends the basis vector of bar `i` at `s` to the basis
vector of bar `i` at `t` if the bar is still alive at `t`, and to `0` otherwise. This is exactly
an isomorphism with `⨁ᵢ k[bar i]`, written out in coordinates. It needs no categorical
direct sums, and it is how the theorem is used in practice: a choice of basis vectors, one per
bar, that persist and then die.

Bars are automatically intervals (`BarcodeDecomposition.ordConnected_bar`): a basis vector
that died cannot come back to life.

## Main results

* `BarcodeDecomposition.exists_of_finite`: **existence** for a finite linearly ordered index set
  and finite-dimensional `V t`. The bars are closed intervals `Set.Icc b d`.
* `BarcodeDecomposition.comp`, `BarcodeDecomposition.exists_of_iso_comp`: existence for any
  persistence module that is pulled back from a finite one along a monotone map `T → S` (a
  *discretization*). This covers persistent homology of finite filtrations over `ℝ`, whose bars
  are then the preimages of closed intervals, e.g. half-open intervals `[a, b)` of `ℝ`.
* `BarcodeDecomposition.finrank_range_map`: the rank of `V s → V t` is the number of bars
  containing both `s` and `t`.
* `BarcodeDecomposition.barcode_eq`, `BarcodeDecomposition.barcode_eq_of_iso`: **uniqueness**
  over a linear order. Any two barcode decompositions of isomorphic modules have the same
  barcode, because the rank function determines a finite multiset of intervals
  (`BarcodeDecomposition.multiset_map_eq_of_card_eq`).

## Proof of existence

By induction on the total dimension `∑ₜ dim V t`, for a stable family of subspaces `W t ≤ V t`.
Let `b` be the first index with `W b ≠ 0`, pick `x ≠ 0` in `W b`, and let `d` be the last index
at which the image of `x` is nonzero. Choose a functional `g` on `V d` with `g (x_d) = 1`. Then
`p t = g ∘ (V t → V d)` (for `t ≤ d`, and `0` after `d`) is a natural retraction onto the
interval module spanned by the images of `x`, so `W` is the direct sum of the bar `[b, d]` and
the stable family `W t ∩ ker (p t)`, which has smaller total dimension. Minimality of `b` is what
makes the retraction natural: nothing in `W` lives before `b`.

## Proof of uniqueness

The rank of `V s → V t` counts the bars containing `[s, t]`. Given finitely many intervals, any
nonempty `J ⊆ T` contains points `s ≤ t` such that, for each of the intervals `I`, `J ⊆ I` iff
`s, t ∈ I` (take the extreme points among one witness of `J ⊄ I` for each `I`). So the rank
function counts the bars containing any given `J`, and the multiplicity of each bar follows by
Möbius inversion over the finite poset of bars, i.e. by strong induction on the number of bars
strictly containing it.

## Implementation notes

* Structure maps are written `(V.map (homOfLE h)).hom`. Here `homOfLE h : s ⟶ t` is the unique
  morphism of the preorder category given by `h : s ≤ t`, and `.hom` turns a morphism of
  `ModuleCat` into the underlying linear map.
* `open scoped Classical in` before the structure lets us write `if t ∈ bar i then … else …`
  for arbitrary sets: membership in a `Set` is not decidable in general.
-/

@[expose] public section

open CategoryTheory Module Finset

universe v w

variable {k : Type*} [Field k] {T : Type*}

section MapLemmas

variable [Preorder T] (V : T ⥤ ModuleCat.{v} k)

/-- Composing two structure maps of a persistence module gives the structure map of the
composite inequality. -/
theorem CategoryTheory.Functor.map_homOfLE_apply_map_homOfLE {s t u : T} (h₁ : s ≤ t)
    (h₂ : t ≤ u) (x : V.obj s) :
    (V.map (homOfLE h₂)).hom ((V.map (homOfLE h₁)).hom x) =
      (V.map (homOfLE (h₁.trans h₂))).hom x := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← V.map_comp]
  rfl

/-- The structure map of `t ≤ t` is the identity. -/
theorem CategoryTheory.Functor.map_homOfLE_refl_apply {t : T} (x : V.obj t) :
    (V.map (homOfLE (le_refl t))).hom x = x := by
  rw [show homOfLE (le_refl t) = 𝟙 t from Subsingleton.elim _ _, V.map_id]
  rfl

end MapLemmas

open scoped Classical in
/-- A barcode decomposition of a persistence module `V : T ⥤ ModuleCat k`, with bars indexed by
`ι`: a nonempty bar `bar i ⊆ T` for each `i`, and for each `t` a basis of `V t` indexed by the
bars alive at `t`, such that each structure map `V s → V t` sends the basis vector of bar `i`
to the basis vector of bar `i` if `t ∈ bar i`, and to `0` otherwise.

Equivalently, `V` is isomorphic to the direct sum over `i` of the interval modules `k[bar i]`. -/
structure BarcodeDecomposition (ι : Type w) [Preorder T] (V : T ⥤ ModuleCat.{v} k) where
  /-- The bar with index `i`: the set of parameters at which it is alive. -/
  bar : ι → Set T
  nonempty_bar (i : ι) : (bar i).Nonempty
  /-- The basis of `V t`, indexed by the bars alive at `t`. -/
  basis (t : T) : Basis {i // t ∈ bar i} k (V.obj t)
  map_basis ⦃s t : T⦄ (h : s ≤ t) (i : {i // s ∈ bar i}) :
    (V.map (homOfLE h)).hom (basis s i) = if hi : t ∈ bar i.val then basis t ⟨i.val, hi⟩ else 0

namespace BarcodeDecomposition

section Preorder

variable [Preorder T] {V : T ⥤ ModuleCat.{v} k} {ι : Type w} (D : BarcodeDecomposition ι V)

/-- Bars are intervals: if a bar is alive at `s` and at `u`, it is alive in between. -/
theorem ordConnected_bar (i : ι) : (D.bar i).OrdConnected := by
  refine ⟨fun s hs u hu t ⟨hst, htu⟩ ↦ ?_⟩
  by_contra ht
  have h₁ := D.map_basis hst ⟨i, hs⟩
  rw [dite_eq_right ht] at h₁
  have h₂ := V.map_homOfLE_apply_map_homOfLE hst htu (D.basis s ⟨i, hs⟩)
  rw [h₁, map_zero, D.map_basis, dite_eq_left hu] at h₂
  exact (D.basis u).ne_zero _ h₂.symm

/-- The barcode: the multiset of bars. -/
def barcode [Fintype ι] : Multiset (Set T) :=
  (univ : Finset ι).val.map D.bar

/-- **Rank of the structure maps.** The rank of `V s → V t` is the number of bars alive at both
`s` and `t` (the persistent Betti number counts the bars born by `s` that survive to `t`). There may
be infinitely many bars in total. -/
theorem finrank_range_map {s t : T} (h : s ≤ t) [Finite {i // t ∈ D.bar i}] :
    finrank k (LinearMap.range (V.map (homOfLE h)).hom) =
      Nat.card {i // s ∈ D.bar i ∧ t ∈ D.bar i} := by
  let e : {j : {i // t ∈ D.bar i} // s ∈ D.bar j.val} ≃ {i // s ∈ D.bar i ∧ t ∈ D.bar i} :=
    { toFun j := ⟨j.val.val, j.property, j.val.property⟩
      invFun i := ⟨⟨i.val, i.property.2⟩, i.property.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have : Fintype {j : {i // t ∈ D.bar i} // s ∈ D.bar j.val} := Fintype.ofFinite _
  have hrange : LinearMap.range (V.map (homOfLE h)).hom =
      Submodule.span k (Set.range fun j : {j : {i // t ∈ D.bar i} // s ∈ D.bar j.val} ↦
        D.basis t j.val) := by
    apply le_antisymm
    · rw [LinearMap.range_eq_map, ← (D.basis s).span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, D.map_basis h i]
      split_ifs with hi
      · exact Submodule.subset_span ⟨⟨⟨i.val, hi⟩, i.property⟩, rfl⟩
      · exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨D.basis s ⟨j.val.val, j.property⟩, ?_⟩
      rw [D.map_basis h, dite_eq_left j.val.property]
  rw [hrange, finrank_span_eq_card (b := fun j : {j : {i // t ∈ D.bar i} // s ∈ D.bar j.val} ↦
      D.basis t j.val) ((D.basis t).linearIndependent.comp _ Subtype.val_injective),
    ← Nat.card_eq_fintype_card, Nat.card_congr e]

/-- Transport a barcode decomposition along an isomorphism of persistence modules. -/
noncomputable def ofIso {W : T ⥤ ModuleCat.{v} k} (e : V ≅ W) : BarcodeDecomposition ι W where
  bar := D.bar
  nonempty_bar := D.nonempty_bar
  basis t := (D.basis t).map (e.app t).toLinearEquiv
  map_basis s t h i := by
    simp only [Basis.map_apply, Iso.toLinearEquiv_apply, Iso.app_hom]
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← e.hom.naturality, ModuleCat.hom_comp,
      LinearMap.comp_apply, D.map_basis h i]
    split_ifs <;> simp

@[simp]
theorem barcode_ofIso [Fintype ι] {W : T ⥤ ModuleCat.{v} k} (e : V ≅ W) :
    (D.ofIso e).barcode = D.barcode :=
  rfl

/-- Pull a barcode decomposition back along a monotone map `π : T' → T`. The bars are the
preimages of the old bars; bars whose preimage is empty are dropped. -/
noncomputable def comp {T' : Type*} [Preorder T'] (π : T' →o T) :
    BarcodeDecomposition {i // (π ⁻¹' D.bar i).Nonempty} (π.monotone.functor ⋙ V) where
  bar i := π ⁻¹' D.bar i.val
  nonempty_bar i := i.property
  basis t := (D.basis (π t)).reindex
    { toFun i := ⟨⟨i.val, t, i.property⟩, i.property⟩
      invFun i := ⟨i.val.val, i.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  map_basis s t h i := by
    simp only [Basis.reindex_apply, Equiv.coe_fn_symm_mk, Set.mem_preimage]
    exact D.map_basis (π.monotone h) ⟨i.val.val, i.property⟩

theorem comp_bar {T' : Type*} [Preorder T'] (π : T' →o T) (i : {i // (π ⁻¹' D.bar i).Nonempty}) :
    (D.comp π).bar i = π ⁻¹' D.bar i.val :=
  rfl

end Preorder

/-! ### Existence -/

section Existence

variable [LinearOrder T] (V : T ⥤ ModuleCat.{v} k)

open scoped Classical in
/-- The inductive step of the existence proof, for a stable family of subspaces `W t ≤ V t`.
The basis vectors are given as a family `vec i t` that is linearly independent and spans `W t`
on the bars alive at `t`. -/
theorem exists_bars_of_stable [Finite T] [∀ t, FiniteDimensional k (V.obj t)]
    (W : ∀ t, Submodule k (V.obj t))
    (hW : ∀ ⦃s t : T⦄ (h : s ≤ t), ∀ x ∈ W s, (V.map (homOfLE h)).hom x ∈ W t) :
    ∃ (m : ℕ) (bar : Fin m → Set T) (vec : Fin m → (t : T) → V.obj t),
      (∀ i, (bar i).Nonempty) ∧
      (∀ t, LinearIndepOn k (fun i ↦ vec i t) {i | t ∈ bar i}) ∧
      (∀ t, Submodule.span k ((fun i ↦ vec i t) '' {i | t ∈ bar i}) = W t) ∧
      (∀ ⦃s t : T⦄ (h : s ≤ t) (i : Fin m), s ∈ bar i →
        (V.map (homOfLE h)).hom (vec i s) = if t ∈ bar i then vec i t else 0) := by
  have := Fintype.ofFinite T
  obtain ⟨N, hN⟩ : ∃ N, ∑ t, finrank k (W t) = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing W with | _ N ih =>
  by_cases hzero : ∀ t, W t = ⊥
  · -- Nothing left: the empty barcode.
    have he : ∀ t, {i : Fin 0 | t ∈ (Fin.elim0 : Fin 0 → Set T) i} = ∅ :=
      fun _ ↦ Set.eq_empty_of_isEmpty _
    refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun t ↦ ?_, fun t ↦ ?_, fun _ _ _ i ↦
      i.elim0⟩
    · rw [he]; exact linearIndepOn_empty k _
    · rw [he, Set.image_empty, Submodule.span_empty, hzero]
  push Not at hzero
  -- `b`: the first parameter where `W` is nonzero.
  set S := univ.filter fun t ↦ W t ≠ ⊥ with hS
  have hSne : S.Nonempty := by
    obtain ⟨t, ht⟩ := hzero
    exact ⟨t, mem_filter.2 ⟨mem_univ _, ht⟩⟩
  set b := S.min' hSne
  have hb : W b ≠ ⊥ := (mem_filter.1 (S.min'_mem hSne)).2
  have hbelow : ∀ t, t < b → W t = ⊥ := fun t ht ↦ by
    by_contra h
    exact absurd (S.min'_le t (mem_filter.2 ⟨mem_univ _, h⟩)) (not_le.2 ht)
  obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  -- `d`: the last parameter where the image of `x` is nonzero.
  set D := univ.filter fun t ↦ ∃ h : b ≤ t, (V.map (homOfLE h)).hom x ≠ 0
  have hDne : D.Nonempty :=
    ⟨b, mem_filter.2 ⟨mem_univ _, le_rfl, by rwa [V.map_homOfLE_refl_apply]⟩⟩
  set d := D.max' hDne
  obtain ⟨hbd, hxd⟩ := (mem_filter.1 (D.max'_mem hDne)).2
  have hdead : ∀ t (h : b ≤ t), ¬ t ≤ d → (V.map (homOfLE h)).hom x = 0 := fun t h htd ↦ by
    by_contra hne
    exact htd (D.le_max' t (mem_filter.2 ⟨mem_univ _, h, hne⟩))
  -- The retraction `p` onto the bar `[b, d]`.
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one k hxd
  let p : ∀ t, V.obj t →ₗ[k] k := fun t ↦
    if h : t ≤ d then g ∘ₗ (V.map (homOfLE h)).hom else 0
  have hp_le : ∀ t (h : t ≤ d) (y : V.obj t), p t y = g ((V.map (homOfLE h)).hom y) :=
    fun t h y ↦ by simp only [p, dite_eq_left h, LinearMap.comp_apply]
  have hp_gt : ∀ t, ¬ t ≤ d → p t = 0 := fun t h ↦ by simp only [p, dite_eq_right h]
  -- The images of `x`.
  let xvec : (t : T) → V.obj t := fun t ↦ if h : b ≤ t then (V.map (homOfLE h)).hom x else 0
  have hxvec : ∀ t (h : b ≤ t), xvec t = (V.map (homOfLE h)).hom x := fun t h ↦ dite_eq_left h
  have hxvecW : ∀ t (h : b ≤ t), xvec t ∈ W t := fun t h ↦ hxvec t h ▸ hW h x hxW
  have hpx : ∀ t (h₁ : b ≤ t) (h₂ : t ≤ d), p t (xvec t) = 1 := fun t h₁ h₂ ↦ by
    rw [hp_le t h₂, hxvec t h₁, V.map_homOfLE_apply_map_homOfLE, hg]
  -- The complement `W'`, stable and of smaller total dimension.
  let W' : ∀ t, Submodule k (V.obj t) := fun t ↦ W t ⊓ LinearMap.ker (p t)
  have hW' : ∀ ⦃s t : T⦄ (h : s ≤ t), ∀ y ∈ W' s, (V.map (homOfLE h)).hom y ∈ W' t := by
    intro s t h y ⟨hyW, hyp⟩
    refine ⟨hW h y hyW, ?_⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker] at hyp ⊢
    by_cases htd : t ≤ d
    · rw [hp_le t htd, V.map_homOfLE_apply_map_homOfLE, ← hp_le s (h.trans htd), hyp]
    · rw [hp_gt t htd, LinearMap.zero_apply]
  have hlt : ∑ t, finrank k (W' t) < N := by
    rw [← hN]
    refine Finset.sum_lt_sum (fun t _ ↦ Submodule.finrank_mono inf_le_left) ⟨b, mem_univ _, ?_⟩
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun heq ↦ ?_)
    have hx' : x ∈ W' b := heq ▸ hxW
    have h1 := hpx b le_rfl hbd
    rw [hxvec b le_rfl, V.map_homOfLE_refl_apply] at h1
    exact one_ne_zero (h1.symm.trans (LinearMap.mem_ker.1 hx'.2))
  have hW'out : ∀ t, t ∉ Set.Icc b d → W' t = W t := fun t ht ↦ by
    rcases lt_or_ge t b with htb | hbt
    · exact le_antisymm inf_le_left (by rw [hbelow t htb]; exact bot_le)
    · have htd : ¬ t ≤ d := fun htd ↦ ht ⟨hbt, htd⟩
      simp only [W', hp_gt t htd, LinearMap.ker_zero, inf_top_eq]
  -- Recurse on `W'`, then add the bar `[b, d]` in front.
  obtain ⟨m, bar', vec', hne', hli', hsp', hmap'⟩ := ih _ hlt W' hW' rfl
  let bar : Fin (m + 1) → Set T := Fin.cons (Set.Icc b d) bar'
  let vec : Fin (m + 1) → (t : T) → V.obj t := Fin.cons xvec vec'
  have hset_in : ∀ t, t ∈ Set.Icc b d →
      {i | t ∈ bar i} = insert 0 (Fin.succ '' {i | t ∈ bar' i}) := fun t ht ↦ by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [bar, ht, Fin.succ_ne_zero]
  have hset_out : ∀ t, t ∉ Set.Icc b d → {i | t ∈ bar i} = Fin.succ '' {i | t ∈ bar' i} :=
    fun t ht ↦ by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa [bar, Fin.succ_ne_zero] using ht
      · simp [bar]
  have hcomp : ∀ t, (fun i ↦ vec i t) ∘ Fin.succ = fun i ↦ vec' i t := fun t ↦ by
    funext i; simp [vec]
  have hli_succ : ∀ t, LinearIndepOn k (fun i ↦ vec i t) (Fin.succ '' {i | t ∈ bar' i}) :=
    fun t ↦ LinearIndepOn.image_of_comp _ _ (by rw [hcomp]; exact hli' t)
  have hsp_succ : ∀ t,
      Submodule.span k ((fun i ↦ vec i t) '' (Fin.succ '' {i | t ∈ bar' i})) = W' t :=
    fun t ↦ by rw [Set.image_image, ← hsp' t]; rfl
  have h0 : ∀ t, (0 : Fin (m + 1)) ∉ Fin.succ '' {i | t ∈ bar' i} := fun t ↦ by
    simp [Fin.succ_ne_zero]
  refine ⟨m + 1, bar, vec, fun i ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun s t h i hs ↦ ?_⟩
  · -- Bars are nonempty.
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact Set.nonempty_Icc.2 hbd
    · simpa [bar] using hne' j
  · -- Linear independence.
    by_cases ht : t ∈ Set.Icc b d
    · rw [hset_in t ht, linearIndepOn_insert (h0 t)]
      refine ⟨hli_succ t, fun hmem ↦ ?_⟩
      rw [hsp_succ t] at hmem
      have := hpx t ht.1 ht.2
      exact one_ne_zero (this.symm.trans (LinearMap.mem_ker.1 hmem.2))
    · rw [hset_out t ht]; exact hli_succ t
  · -- Spanning.
    by_cases ht : t ∈ Set.Icc b d
    · rw [hset_in t ht, Set.image_insert_eq, Submodule.span_insert, hsp_succ t]
      change k ∙ xvec t ⊔ W' t = W t
      refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
        (hxvecW t ht.1)) inf_le_left) fun w hw ↦ ?_
      refine Submodule.mem_sup.2 ⟨p t w • xvec t,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), w - p t w • xvec t,
        ⟨Submodule.sub_mem _ hw (Submodule.smul_mem _ _ (hxvecW t ht.1)), ?_⟩,
        add_sub_cancel _ _⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hpx t ht.1 ht.2, smul_eq_mul,
        mul_one,         sub_self]
    · rw [hset_out t ht, hsp_succ t, hW'out t ht]
  · -- The structure maps.
    revert hs
    refine Fin.cases (fun hs ↦ ?_) (fun j hs ↦ ?_) i
    · simp only [bar, vec, Fin.cons_zero] at hs ⊢
      rw [hxvec s hs.1, V.map_homOfLE_apply_map_homOfLE]
      split_ifs with ht
      · rw [hxvec t ht.1]
      · exact hdead t _ fun htd ↦ ht ⟨hs.1.trans h, htd⟩
    · simp only [bar, vec, Fin.cons_succ] at hs ⊢
      exact hmap' h j hs

/-- **Existence of barcodes** over a finite linear order: a persistence module of
finite-dimensional vector spaces indexed by a finite linearly ordered set has a barcode
decomposition with finitely many bars. The bars are closed intervals `Set.Icc b d`. -/
theorem exists_of_finite [Finite T] [∀ t, FiniteDimensional k (V.obj t)] :
    ∃ m : ℕ, Nonempty (BarcodeDecomposition (Fin m) V) := by
  classical
  obtain ⟨m, bar, vec, hne, hli, hsp, hmap⟩ :=
    exists_bars_of_stable V (fun _ ↦ ⊤) fun _ _ _ _ _ ↦ Submodule.mem_top
  have hli' : ∀ t, LinearIndependent k (fun i : {i // t ∈ bar i} ↦ vec i.val t) := fun t ↦ hli t
  refine ⟨m, ⟨{
      bar := bar
      nonempty_bar := hne
      basis := fun t ↦ Basis.mk (hli' t) ?_
      map_basis := fun s t h i ↦ ?_ }⟩⟩
  · refine (hsp t).symm.le.trans (Submodule.span_mono ?_)
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩
  · rw [Basis.mk_apply, hmap h i.val i.property]
    split_ifs
    · rw [Basis.mk_apply]
    · rfl

/-- **Existence of barcodes for discretizable modules.** If `V` is isomorphic to the pullback of
a pointwise finite-dimensional module `W` on a finite linear order `S` along a monotone map
`π : T → S`, then `V` has a barcode decomposition with finitely many bars. Its bars are
preimages under `π` of closed intervals of `S`. -/
theorem exists_of_iso_comp {S : Type*} [LinearOrder S] [Finite S] (W : S ⥤ ModuleCat.{v} k)
    [∀ s, FiniteDimensional k (W.obj s)] (π : T →o S) (e : π.monotone.functor ⋙ W ≅ V) :
    ∃ (κ : Type) (_ : Finite κ), Nonempty (BarcodeDecomposition κ V) := by
  obtain ⟨m, ⟨D⟩⟩ := exists_of_finite W
  exact ⟨_, inferInstance, ⟨(D.comp π).ofIso e⟩⟩

end Existence

/-! ### Uniqueness -/

section Uniqueness

variable [LinearOrder T]

/-- Given finitely many intervals `A i`, every nonempty set `J` contains two points `s ≤ t` such
that `J ⊆ A i` iff `s, t ∈ A i`, for every `i`. -/
theorem exists_subset_iff_mem_mem {ι : Type*} [Finite ι] {A : ι → Set T}
    (hA : ∀ i, (A i).OrdConnected) {J : Set T} (hJ : J.Nonempty) :
    ∃ s ∈ J, ∃ t ∈ J, s ≤ t ∧ ∀ i, J ⊆ A i ↔ s ∈ A i ∧ t ∈ A i := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨j₀, hj₀⟩ := hJ
  -- A witness of `J ⊄ A i` for each `i` (or `j₀` if `J ⊆ A i`).
  let w : ι → T := fun i ↦ if h : J ⊆ A i then j₀ else (Set.not_subset.1 h).choose
  have hwJ : ∀ i, w i ∈ J := fun i ↦ by
    by_cases h : J ⊆ A i
    · simp only [w, dite_eq_left h]; exact hj₀
    · simp only [w, dite_eq_right h]; exact (Set.not_subset.1 h).choose_spec.1
  have hwA : ∀ i, ¬ J ⊆ A i → w i ∉ A i := fun i h ↦ by
    simp only [w, dite_eq_right h]; exact (Set.not_subset.1 h).choose_spec.2
  let P : Finset T := insert j₀ (univ.image w)
  have hPne : P.Nonempty := ⟨j₀, mem_insert_self _ _⟩
  have hPJ : ∀ p ∈ P, p ∈ J := fun p hp ↦ by
    rcases mem_insert.1 hp with rfl | hp
    · exact hj₀
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hp
      exact hwJ i
  refine ⟨P.min' hPne, hPJ _ (P.min'_mem _), P.max' hPne, hPJ _ (P.max'_mem _),
    P.min'_le _ (P.max'_mem _), fun i ↦ ⟨fun h ↦ ⟨h (hPJ _ (P.min'_mem _)),
    h (hPJ _ (P.max'_mem _))⟩, fun ⟨hs, ht⟩ ↦ ?_⟩⟩
  by_contra h
  have hwP : w i ∈ P := mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  exact hwA i h ((hA i).out hs ht ⟨P.min'_le _ hwP, P.le_max' _ hwP⟩)

open scoped Classical in
/-- Count the members of a family containing `J` according to which element of a finite set `𝒥`
(containing every member) they are: `J` itself, or a strict superset of `J`. -/
theorem card_subset_eq_add_sum {α ι : Type*} [Fintype ι] (𝒥 : Finset (Set α)) (A : ι → Set α)
    (hA : ∀ i, A i ∈ 𝒥) {J : Set α} (hJ : J ∈ 𝒥) :
    #{i | J ⊆ A i} = #{i | A i = J} + ∑ I ∈ 𝒥.filter (J ⊂ ·), #{i | A i = I} := by
  have hins : 𝒥.filter (J ⊆ ·) = insert J (𝒥.filter (J ⊂ ·)) := by
    ext I
    simp only [mem_filter, mem_insert, Set.ssubset_iff_subset_ne]
    constructor
    · rintro ⟨hI, hJI⟩
      by_cases hJI' : J = I
      · exact .inl hJI'.symm
      · exact .inr ⟨hI, hJI, hJI'⟩
    · rintro (rfl | ⟨hI, hJI, -⟩)
      · exact ⟨hJ, subset_rfl⟩
      · exact ⟨hI, hJI⟩
  rw [card_eq_sum_card_fiberwise (f := A) (t := 𝒥.filter (J ⊆ ·))
      (fun i hi ↦ mem_filter.2 ⟨hA i, (mem_filter.1 hi).2⟩), hins,
      sum_insert (fun h ↦ ssubset_irrefl J (mem_filter.1 h).2)]
  congr 1
  · congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ subset_rfl, h⟩⟩
  · refine sum_congr rfl fun I hI ↦ ?_
    congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (mem_filter.1 hI).2.subset, h⟩⟩

/-- **Finite families of intervals are determined by their rank functions.** If two finite
families of nonempty intervals of a linear order have, for all `s ≤ t`, the same number of
members containing both `s` and `t`, then they agree as multisets. -/
theorem multiset_map_eq_of_card_eq {ι κ : Type*} [Fintype ι] [Fintype κ] {A : ι → Set T}
    {B : κ → Set T} (hA : ∀ i, (A i).Nonempty) (hA' : ∀ i, (A i).OrdConnected)
    (hB : ∀ j, (B j).Nonempty) (hB' : ∀ j, (B j).OrdConnected)
    (h : ∀ s t, s ≤ t → Nat.card {i // s ∈ A i ∧ t ∈ A i} = Nat.card {j // s ∈ B j ∧ t ∈ B j}) :
    (univ : Finset ι).val.map A = (univ : Finset κ).val.map B := by
  classical
  -- Step 1: the number of members containing a nonempty `J` agrees.
  have hup : ∀ J : Set T, J.Nonempty → #{i | J ⊆ A i} = #{j | J ⊆ B j} := fun J hJ ↦ by
    let C : ι ⊕ κ → Set T := Sum.elim A B
    have hC : ∀ c, (C c).OrdConnected := fun c ↦ c.rec hA' hB'
    obtain ⟨s, -, t, -, hst, hiff⟩ := exists_subset_iff_mem_mem hC hJ
    have hA'' : #{i | J ⊆ A i} = Nat.card {i // s ∈ A i ∧ t ∈ A i} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext i; simpa [C] using hiff (.inl i)
    have hB'' : #{j | J ⊆ B j} = Nat.card {j // s ∈ B j ∧ t ∈ B j} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext j; simpa [C] using hiff (.inr j)
    rw [hA'', hB'', h s t hst]
  -- Step 2: Möbius inversion over the finite set of bars.
  let 𝒥 : Finset (Set T) := univ.image A ∪ univ.image B
  have hA𝒥 : ∀ i, A i ∈ 𝒥 := fun i ↦ mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have hB𝒥 : ∀ j, B j ∈ 𝒥 := fun j ↦ mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have key : ∀ J ∈ 𝒥, #{i | A i = J} = #{j | B j = J} := by
    intro J
    obtain ⟨n, hn⟩ : ∃ n, #(𝒥.filter (J ⊂ ·)) = n := ⟨_, rfl⟩
    induction n using Nat.strong_induction_on generalizing J with | _ n ih =>
    intro hJ
    have hsum : ∀ I ∈ 𝒥.filter (J ⊂ ·), #{i | A i = I} = #{j | B j = I} := fun I hI ↦ by
      rw [mem_filter] at hI
      refine ih _ ?_ I rfl hI.1
      rw [← hn]
      refine card_lt_card ⟨fun K hK ↦ ?_, fun hsub ↦ ?_⟩
      · rw [mem_filter] at hK ⊢
        exact ⟨hK.1, hI.2.trans hK.2⟩
      · exact ssubset_irrefl I (mem_filter.1 (hsub (mem_filter.2 hI))).2
    have hJne : J.Nonempty := by
      rcases mem_union.1 hJ with hJ | hJ <;> obtain ⟨_, -, rfl⟩ := mem_image.1 hJ
      exacts [hA _, hB _]
    have := hup J hJne
    rw [card_subset_eq_add_sum 𝒥 A hA𝒥 hJ, card_subset_eq_add_sum 𝒥 B hB𝒥 hJ,
      sum_congr rfl hsum] at this
    omega
  refine Multiset.ext.2 fun J ↦ ?_
  rw [Multiset.count_map, Multiset.count_map]
  by_cases hJ : J ∈ 𝒥
  · have := key J hJ
    simp only [eq_comm (a := J)] at this ⊢
    exact this
  · have hA0 : ∀ i, A i ≠ J := fun i h ↦ hJ (h ▸ hA𝒥 i)
    have hB0 : ∀ j, B j ≠ J := fun j h ↦ hJ (h ▸ hB𝒥 j)
    simp [Multiset.filter_eq_nil.2, hA0, hB0, eq_comm (a := J)]

variable {V : T ⥤ ModuleCat.{v} k} {ι κ : Type*}

/-- **Uniqueness of barcodes.** Any two barcode decompositions of the same persistence module
over a linear order have the same barcode. -/
theorem barcode_eq [Fintype ι] [Fintype κ] (D : BarcodeDecomposition ι V)
    (E : BarcodeDecomposition κ V) : D.barcode = E.barcode :=
  multiset_map_eq_of_card_eq D.nonempty_bar D.ordConnected_bar E.nonempty_bar
    E.ordConnected_bar fun _ _ h ↦ (D.finrank_range_map h).symm.trans (E.finrank_range_map h)

/-- Isomorphic persistence modules have the same barcode. -/
theorem barcode_eq_of_iso [Fintype ι] [Fintype κ] {W : T ⥤ ModuleCat.{v} k} (e : V ≅ W)
    (D : BarcodeDecomposition ι V) (E : BarcodeDecomposition κ W) : D.barcode = E.barcode :=
  (D.barcode_ofIso e).symm.trans (barcode_eq _ E)

end Uniqueness

end BarcodeDecomposition
