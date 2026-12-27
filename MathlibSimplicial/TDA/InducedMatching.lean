/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.TDA.Barcode
public import MathlibSimplicial.Combinatorics.SortedMatching
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Logic.Relator

/-!
# Induced matchings of barcodes

A morphism `f : M ⟶ N` of persistence modules induces a matching between their barcodes
(Bauer–Lesnick, *Induced matchings and the algebraic stability of persistence barcodes*, 2015).
The **induced matching theorem** says that if the kernel and cokernel of `f` are small, then the
matching only moves bars a little and leaves only short bars unmatched. Applied to the two halves
of an `ε`-interleaving, it gives the algebraic stability theorem (`Stability.lean`).

We prove it over a **finite** linear order `T`, where every bar is a closed interval
`Set.Icc b d`. "Small" is measured by a shift `γ : T →o T` with `t ≤ γ t` (over `ℝ`, think of
`γ t = t + δ`): the kernel of `f` is `γ`-trivial if every `x` with `f x = 0` dies by time `γ t`,
and the cokernel is `γ`-trivial if every `y ∈ N t` is in the image of `f` by time `γ t`.

## Main declarations

* `CategoryTheory.NatTrans.rangeFunctor f`: the image `t ↦ range f_t` of a morphism of
  persistence modules, as a persistence module.
* `BarcodeDecomposition.repr_map`: structure maps in the coordinates of a barcode decomposition.
* `BarcodeDecomposition.deathSpace`, `BarcodeDecomposition.bornBefore`: subspaces whose
  dimensions count the bars dying at a given time, and born at a given time.
* `BarcodeDecomposition.exists_inducedMatching`: the **induced matching theorem**.

## Proof

Factor `f` as `M ↠ A ↪ N` through its image `A`, and decompose `A` (it is a persistence module
over a finite linear order). Then:

* **`A ↪ N`.** Group the bars by death time `d`. For each `t ≤ d`, the number of bars of `A`
  that contain `t` and die at `d` is the dimension of `deathSpace A t d`, the vectors at time `d`
  that come from time `t` and die right after `d`. The inclusion maps this space into the
  corresponding one for `N`, so `N` has at least as many such bars. If the cokernel is
  `γ`-trivial, conversely `deathSpace N t d` lies in `deathSpace A (γ t) d`.
* **`M ↠ A`.** Group the bars by birth time `b`. The number of bars born at `b` and alive at `t`
  is the dimension of the image of `M b → M t` minus that of the part born before `b`. Images
  under a linear map can only lose dimension, and if the kernel is `γ`-trivial the map
  `M t → M (γ t)` factors through `A t`.
* Within each group, the **sorted matching** (`Finset.exists_sortedMatching`) matches the `k`-th
  longest bar to the `k`-th longest bar, and these counting inequalities say exactly how far apart
  the matched bars can be. The matching of `M` with `N` is the composite through the bars of `A`.
-/

@[expose] public section

open CategoryTheory Module Finset

universe v w

variable {k : Type*} [Field k] {T : Type*}

/-! ### Linear algebra -/

section LinearAlgebra

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Rank–nullity for a subspace: `dim g(p) + dim (p ∩ ker g) = dim p`. -/
theorem Submodule.finrank_map_add_finrank_inf_ker [FiniteDimensional k V] (g : V →ₗ[k] W)
    (p : Submodule k V) :
    finrank k (p.map g) + finrank k ↥(p ⊓ LinearMap.ker g) = finrank k p := by
  have := LinearMap.finrank_range_add_finrank_ker (g.domRestrict p)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at this
  rwa [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

/-- A linear map can only shrink the dimension of a quotient `X / Y`:
`dim g(X) - dim g(Y) ≤ dim X - dim Y` for `Y ≤ X`. -/
theorem Submodule.finrank_map_add_finrank_le [FiniteDimensional k V] (g : V →ₗ[k] W)
    {X Y : Submodule k V} (hYX : Y ≤ X) :
    finrank k (X.map g) + finrank k Y ≤ finrank k X + finrank k (Y.map g) := by
  have h₁ := Submodule.finrank_map_add_finrank_inf_ker g X
  have h₂ := Submodule.finrank_map_add_finrank_inf_ker g Y
  have h₃ : finrank k ↥(Y ⊓ LinearMap.ker g) ≤ finrank k ↥(X ⊓ LinearMap.ker g) :=
    Submodule.finrank_mono (inf_le_inf_right _ hYX)
  omega

/-- The span of part of a basis has dimension the size of that part. -/
theorem Module.Basis.finrank_span_image {κ : Type*} [Finite κ] (b : Basis κ k V) (S : Set κ) :
    finrank k (Submodule.span k (b '' S)) = Nat.card S := by
  classical
  have := Fintype.ofFinite κ
  rw [Set.image_eq_range, finrank_span_eq_card (b := fun x : S ↦ b x)
    (b.linearIndependent.comp _ Subtype.val_injective), Nat.card_eq_fintype_card]

end LinearAlgebra

/-! ### The image of a morphism of persistence modules -/

namespace CategoryTheory.NatTrans

variable [Preorder T] {M N : T ⥤ ModuleCat.{v} k} (f : M ⟶ N)

theorem map_mem_range {s t : T} (g : s ⟶ t) {y : N.obj s} (hy : y ∈ LinearMap.range (f.app s).hom) :
    (N.map g).hom y ∈ LinearMap.range (f.app t).hom := by
  obtain ⟨x, rfl⟩ := hy
  refine ⟨(M.map g).hom x, ?_⟩
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, f.naturality, ModuleCat.hom_comp,
    LinearMap.comp_apply]

/-- The image of a morphism `f : M ⟶ N` of persistence modules: the persistence module
`t ↦ range f_t ⊆ N t`, with structure maps restricted from those of `N`. -/
noncomputable def rangeFunctor : T ⥤ ModuleCat.{v} k where
  obj t := ModuleCat.of k (LinearMap.range (f.app t).hom)
  map g := ModuleCat.ofHom ((N.map g).hom.restrict fun _ hy ↦ f.map_mem_range g hy)
  map_id t := by
    ext x
    simp
  map_comp g h := by
    ext x
    simp

end CategoryTheory.NatTrans

namespace BarcodeDecomposition

/-! ### Subspaces counting births and deaths -/

section Spaces

variable [Preorder T] (V : T ⥤ ModuleCat.{v} k)

/-- The vectors at time `d` that come from time `t` and die right after `d`: the intersection of
the image of `V t → V d` with the kernels of all `V d → V u`, `u > d`. Its dimension is the number
of bars containing `t` that end at `d` (`finrank_deathSpace`). -/
def deathSpace {t d : T} (h : t ≤ d) : Submodule k (V.obj d) :=
  LinearMap.range (V.map (homOfLE h)).hom ⊓
    ⨅ (u : T) (hu : d < u), LinearMap.ker (V.map (homOfLE hu.le)).hom

/-- The vectors at time `t` born strictly before `b`: the sum of the images of `V s → V t` for
`s < b`. -/
def bornBefore {b t : T} (h : b ≤ t) : Submodule k (V.obj t) :=
  ⨆ (s : T) (hs : s < b), LinearMap.range (V.map (homOfLE (hs.le.trans h))).hom

variable {V}

theorem bornBefore_le_range {b t : T} (h : b ≤ t) :
    bornBefore V h ≤ LinearMap.range (V.map (homOfLE h)).hom := by
  refine iSup₂_le fun s hs ↦ ?_
  rw [show homOfLE (hs.le.trans h) = homOfLE hs.le ≫ homOfLE h from rfl, V.map_comp,
    ModuleCat.hom_comp]
  exact LinearMap.range_comp_le_range _ _

/-- A natural family of maps sends death spaces into death spaces. -/
theorem map_deathSpace_le {W : T ⥤ ModuleCat.{v} k} (g : ∀ t, V.obj t →ₗ[k] W.obj t)
    (hg : ∀ ⦃s t : T⦄ (h : s ≤ t), (W.map (homOfLE h)).hom ∘ₗ g s = g t ∘ₗ (V.map (homOfLE h)).hom)
    {t d : T} (h : t ≤ d) : (deathSpace V h).map (g d) ≤ deathSpace W h := by
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, deathSpace, Submodule.mem_inf] at hx
  rw [deathSpace, Submodule.mem_inf]
  obtain ⟨⟨y, rfl⟩, hx⟩ := hx
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
  refine ⟨⟨g t y, ?_⟩, fun u hu ↦ ?_⟩
  · rw [← LinearMap.comp_apply, hg, LinearMap.comp_apply]
  · rw [← LinearMap.comp_apply, hg, LinearMap.comp_apply, hx u hu, map_zero]

/-- If `ι : A → N` is injective and natural, and every `y ∈ N t` is in the image of `ι` by time
`γ ≥ t`, then the death space of `N` from `t` lies in the image of that of `A` from `γ`. -/
theorem deathSpace_le_map {W : T ⥤ ModuleCat.{v} k} (g : ∀ t, V.obj t →ₗ[k] W.obj t)
    (hg : ∀ ⦃s t : T⦄ (h : s ≤ t), (W.map (homOfLE h)).hom ∘ₗ g s = g t ∘ₗ (V.map (homOfLE h)).hom)
    (hinj : ∀ t, Function.Injective (g t)) {t γ d : T} (htγ : t ≤ γ) (hγd : γ ≤ d)
    (hsurj : ∀ y : W.obj t, (W.map (homOfLE htγ)).hom y ∈ LinearMap.range (g γ)) :
    deathSpace W (htγ.trans hγd) ≤ (deathSpace V hγd).map (g d) := by
  intro y hy
  rw [deathSpace, Submodule.mem_inf] at hy
  obtain ⟨⟨z, rfl⟩, hy⟩ := hy
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hy
  obtain ⟨a, ha⟩ := hsurj z
  have key : g d ((V.map (homOfLE hγd)).hom a) = (W.map (homOfLE (htγ.trans hγd))).hom z := by
    rw [← LinearMap.comp_apply, ← hg, LinearMap.comp_apply, ha,
      CategoryTheory.Functor.map_homOfLE_apply_map_homOfLE]
  refine ⟨(V.map (homOfLE hγd)).hom a, ?_, key⟩
  rw [SetLike.mem_coe, deathSpace, Submodule.mem_inf]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨⟨a, rfl⟩, fun u hu ↦ ?_⟩
  have : g u ((V.map (homOfLE hu.le)).hom ((V.map (homOfLE hγd)).hom a)) = g u 0 := by
    rw [map_zero, ← LinearMap.comp_apply, ← hg, LinearMap.comp_apply, key, hy u hu]
  exact hinj u this

/-- If a linear map `L : V t → W t'` maps each image `V s → V t` (`s ≤ b`) onto the image
`W s → W t'`, then `W` has at most as many bars born at `b` and alive at `t'` as `V` has bars born
at `b` and alive at `t`, in the form of a dimension inequality. -/
theorem finrank_birth_le {W : T ⥤ ModuleCat.{v} k} [∀ t, FiniteDimensional k (V.obj t)]
    {b t t' : T} (hbt : b ≤ t) (hbt' : b ≤ t') (L : V.obj t →ₗ[k] W.obj t')
    (H : ∀ s (hs : s ≤ b), (LinearMap.range (V.map (homOfLE (hs.trans hbt))).hom).map L =
      LinearMap.range (W.map (homOfLE (hs.trans hbt'))).hom) :
    finrank k (LinearMap.range (W.map (homOfLE hbt')).hom) + finrank k (bornBefore V hbt) ≤
      finrank k (LinearMap.range (V.map (homOfLE hbt)).hom) + finrank k (bornBefore W hbt') := by
  have hX := H b le_rfl
  have hY : (bornBefore V hbt).map L = bornBefore W hbt' := by
    simp only [bornBefore, Submodule.map_iSup]
    exact iSup_congr fun s ↦ iSup_congr fun hs ↦ H s hs.le
  have := Submodule.finrank_map_add_finrank_le L (bornBefore_le_range hbt)
  rwa [hX, hY] at this

end Spaces

/-! ### Coordinates -/

section Coordinates

variable [Preorder T] {V : T ⥤ ModuleCat.{v} k} {ι : Type w} (D : BarcodeDecomposition ι V)

open scoped Classical in
/-- **Structure maps in coordinates.** The coordinate of `V s → V t` applied to `x` along the bar
`j` alive at `t` is the coordinate of `x` along `j` if `j` is alive at `s`, and `0` otherwise. -/
theorem repr_map {s t : T} (h : s ≤ t) (x : V.obj s) (j : {i // t ∈ D.bar i}) :
    (D.basis t).repr ((V.map (homOfLE h)).hom x) j =
      if hj : s ∈ D.bar j.val then (D.basis s).repr x ⟨j.val, hj⟩ else 0 := by
  classical
  let L₁ : V.obj s →ₗ[k] k :=
    FunLike.evalLinearMap k ({i // t ∈ D.bar i} →₀ k) j ∘ₗ
      (D.basis t).repr.toLinearMap ∘ₗ (V.map (homOfLE h)).hom
  let L₂ : V.obj s →ₗ[k] k := if hj : s ∈ D.bar j.val then
    FunLike.evalLinearMap k ({i // s ∈ D.bar i} →₀ k) ⟨j.val, hj⟩ ∘ₗ
      (D.basis s).repr.toLinearMap else 0
  have hL : L₁ = L₂ := (D.basis s).ext fun i ↦ by
    simp only [L₁, L₂, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      FunLike.evalLinearMap_apply,
      D.map_basis h i]
    by_cases hi : t ∈ D.bar i.val <;> by_cases hj : s ∈ D.bar j.val
    · simp only [hi, hj, dite_true, Basis.repr_self, FunLike.evalLinearMap_apply,
        LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, Finsupp.single_apply, Subtype.ext_iff]
    · simp only [hi, hj, dite_true, dite_false, Basis.repr_self, Finsupp.single_apply,
        Subtype.ext_iff, LinearMap.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun heq ↦ hj (heq ▸ i.property)
    · simp only [hi, hj, dite_true, dite_false, map_zero, _root_.zero_apply, Basis.repr_self,
        FunLike.evalLinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Finsupp.single_apply,
        Subtype.ext_iff, eq_comm (a := (0 : k)), ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun heq ↦ hi (heq ▸ j.property)
    · simp [hi, hj]
  have := LinearMap.congr_fun hL x
  by_cases hj : s ∈ D.bar j.val <;> simpa [L₁, L₂, hj] using this

/-- The image of `V s → V t` is spanned by the basis vectors of the bars alive at `s`. -/
theorem range_map_eq_span {s t : T} (h : s ≤ t) :
    LinearMap.range (V.map (homOfLE h)).hom =
      Submodule.span k (D.basis t '' {j | s ∈ D.bar j.val}) := by
  apply le_antisymm
  · rw [LinearMap.range_eq_map, ← (D.basis s).span_eq, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, D.map_basis h i]
    split_ifs with hi
    · exact Submodule.subset_span ⟨⟨i.val, hi⟩, i.property, rfl⟩
    · exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    refine ⟨D.basis s ⟨j.val, hj⟩, ?_⟩
    rw [D.map_basis h]
    simp [j.property]

theorem mem_range_map_iff {s t : T} (h : s ≤ t) (x : V.obj t) :
    x ∈ LinearMap.range (V.map (homOfLE h)).hom ↔
      (↑((D.basis t).repr x).support : Set {i // t ∈ D.bar i}) ⊆ {j | s ∈ D.bar j.val} := by
  rw [D.range_map_eq_span, Basis.mem_span_image]

theorem map_eq_zero_iff {s t : T} (h : s ≤ t) (x : V.obj s) :
    (V.map (homOfLE h)).hom x = 0 ↔
      (↑((D.basis s).repr x).support : Set {i // s ∈ D.bar i}) ⊆ {i | t ∉ D.bar i.val} := by
  constructor
  · intro hx i hi ht
    have := D.repr_map h x ⟨i.val, ht⟩
    simp only [hx, map_zero, _root_.zero_apply, i.property, dite_true] at this
    exact (Finsupp.mem_support_iff.1 hi) this.symm
  · intro hx
    apply (D.basis t).repr.injective
    ext j
    rw [D.repr_map h, map_zero, _root_.zero_apply]
    split_ifs with hj
    · by_contra hne
      exact hx (Finsupp.mem_support_iff.2 hne) j.property
    · rfl

theorem deathSpace_eq_span {t d : T} (h : t ≤ d) :
    deathSpace V h = Submodule.span k
      (D.basis d '' {j | t ∈ D.bar j.val ∧ ∀ u, d < u → u ∉ D.bar j.val}) := by
  ext x
  rw [Basis.mem_span_image, deathSpace, Submodule.mem_inf, D.mem_range_map_iff]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, D.map_eq_zero_iff]
  constructor
  · rintro ⟨h₁, h₂⟩ j hj
    exact ⟨h₁ hj, fun u hu ↦ h₂ u hu hj⟩
  · intro hx
    exact ⟨fun j hj ↦ (hx hj).1, fun u hu j hj ↦ (hx hj).2 u hu⟩

theorem bornBefore_eq_span {b t : T} (h : b ≤ t) :
    bornBefore V h = Submodule.span k (D.basis t '' {j | ∃ s, s < b ∧ s ∈ D.bar j.val}) := by
  simp only [bornBefore, D.range_map_eq_span, ← Submodule.span_iUnion₂]
  congr 1
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, j, hj, rfl⟩
    exact ⟨j, ⟨s, hs, hj⟩, rfl⟩
  · rintro ⟨j, ⟨s, hs, hj⟩, rfl⟩
    exact ⟨s, hs, j, hj, rfl⟩

variable [Finite ι]

/-- The dimension of `deathSpace V h` is the number of bars containing `t` and `d` and nothing
after `d`. -/
theorem finrank_deathSpace {t d : T} (h : t ≤ d) :
    finrank k (deathSpace V h) =
      Nat.card {i // t ∈ D.bar i ∧ d ∈ D.bar i ∧ ∀ u, d < u → u ∉ D.bar i} := by
  rw [D.deathSpace_eq_span, Basis.finrank_span_image]
  exact Nat.card_congr
    { toFun j := ⟨j.val.val, j.property.1, j.val.property, j.property.2⟩
      invFun i := ⟨⟨i.val, i.property.2.1⟩, i.property.1, i.property.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The dimension of the image of `V b → V t` is that of the part born before `b` plus the number
of bars born at `b` and alive at `t`. -/
theorem finrank_range_eq_bornBefore_add {b t : T} (h : b ≤ t) :
    finrank k (LinearMap.range (V.map (homOfLE h)).hom) = finrank k (bornBefore V h) +
      Nat.card {i // b ∈ D.bar i ∧ t ∈ D.bar i ∧ ∀ s, s < b → s ∉ D.bar i} := by
  rw [D.range_map_eq_span, D.bornBefore_eq_span, Basis.finrank_span_image,
    Basis.finrank_span_image]
  have hsub : {j : {i // t ∈ D.bar i} | ∃ s, s < b ∧ s ∈ D.bar j.val} ⊆ {j | b ∈ D.bar j.val} := by
    rintro j ⟨s, hs, hsj⟩
    exact (D.ordConnected_bar j.val).out hsj j.property ⟨hs.le, h⟩
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← Set.ncard_sdiff_add_ncard_of_subset hsub,
    add_comm, ← Nat.card_coe_set_eq]
  congr 1
  exact Nat.card_congr
    { toFun j := ⟨j.val.val, j.property.1, j.val.property, fun s hs hsj ↦ j.property.2 ⟨s, hs, hsj⟩⟩
      invFun i := ⟨⟨i.val, i.property.2.1⟩, i.property.1,
        fun ⟨s, hs, hsj⟩ ↦ i.property.2.2 s hs hsj⟩
      left_inv _ := rfl
      right_inv _ := rfl }

end Coordinates

/-! ### Births and deaths over a finite linear order -/

section Finite

variable [LinearOrder T] [Finite T] {V : T ⥤ ModuleCat.{v} k} {ι : Type w}
  (D : BarcodeDecomposition ι V)

/-- Over a finite linear order every bar is a closed interval. -/
theorem exists_bar_eq_Icc (i : ι) : ∃ b d, b ≤ d ∧ D.bar i = Set.Icc b d := by
  obtain ⟨b, hb, hbmin⟩ := Set.exists_min_image (D.bar i) id (Set.toFinite _) (D.nonempty_bar i)
  obtain ⟨d, hd, hdmax⟩ := Set.exists_max_image (D.bar i) id (Set.toFinite _) (D.nonempty_bar i)
  refine ⟨b, d, hbmin d hd, Set.Subset.antisymm (fun t ht ↦ ⟨hbmin t ht, hdmax t ht⟩) ?_⟩
  exact (D.ordConnected_bar i).out hb hd

/-- The birth time of a bar over a finite linear order: its least element. -/
noncomputable def birth (i : ι) : T := (D.exists_bar_eq_Icc i).choose

/-- The death time of a bar over a finite linear order: its greatest element. -/
noncomputable def death (i : ι) : T := (D.exists_bar_eq_Icc i).choose_spec.choose

theorem birth_le_death (i : ι) : D.birth i ≤ D.death i :=
  (D.exists_bar_eq_Icc i).choose_spec.choose_spec.1

theorem bar_eq_Icc (i : ι) : D.bar i = Set.Icc (D.birth i) (D.death i) :=
  (D.exists_bar_eq_Icc i).choose_spec.choose_spec.2

theorem mem_bar_iff {i : ι} {t : T} : t ∈ D.bar i ↔ D.birth i ≤ t ∧ t ≤ D.death i := by
  rw [D.bar_eq_Icc, Set.mem_Icc]

/-- Bars containing `t` and ending at `d`, counted by birth and death. -/
theorem card_death_eq {t d : T} (h : t ≤ d) :
    Nat.card {i // t ∈ D.bar i ∧ d ∈ D.bar i ∧ ∀ u, d < u → u ∉ D.bar i} =
      Nat.card {i // D.death i = d ∧ D.birth i ≤ t} := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
  simp only [D.mem_bar_iff]
  constructor
  · rintro ⟨⟨hbt, -⟩, ⟨-, hd⟩, hu⟩
    refine ⟨le_antisymm (not_lt.1 fun hlt ↦ hu _ hlt ⟨?_, le_rfl⟩) hd, hbt⟩
    exact (hbt.trans h).trans hlt.le
  · rintro ⟨rfl, hbt⟩
    exact ⟨⟨hbt, h⟩, ⟨hbt.trans h, le_rfl⟩, fun u hu ⟨_, hu'⟩ ↦ (not_le.2 hu) hu'⟩

/-- Bars containing `t` and starting at `b`, counted by birth and death. -/
theorem card_birth_eq {b t : T} (h : b ≤ t) :
    Nat.card {i // b ∈ D.bar i ∧ t ∈ D.bar i ∧ ∀ s, s < b → s ∉ D.bar i} =
      Nat.card {i // D.birth i = b ∧ t ≤ D.death i} := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
  simp only [D.mem_bar_iff]
  constructor
  · rintro ⟨⟨hb, -⟩, ⟨-, htd⟩, hs⟩
    refine ⟨le_antisymm hb (not_lt.1 fun hlt ↦ hs _ hlt ⟨le_rfl, ?_⟩), htd⟩
    exact hlt.le.trans (h.trans htd)
  · rintro ⟨rfl, htd⟩
    exact ⟨⟨le_rfl, h.trans htd⟩, ⟨h, htd⟩, fun s hs ⟨hs', _⟩ ↦ (not_le.2 hs) hs'⟩

end Finite

/-! ### The induced matching theorem -/

/-- Counting the members of a subtype with a property, as a `Finset` filter. -/
theorem card_filter_subtype {α : Type*} [Fintype α] (p q : α → Prop) [DecidablePred p]
    [DecidablePred q] : #{x : {a // p a} | q x.val} = Nat.card {a // p a ∧ q a} := by
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p q), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- Counting is monotone. -/
theorem card_subtype_mono {α : Type*} [Finite α] {p p' : α → Prop} (h : ∀ a, p a → p' a) :
    Nat.card {a // p a} ≤ Nat.card {a // p' a} :=
  Nat.card_le_card_of_injective (Subtype.map id h) fun x y hxy ↦ Subtype.ext (by
    simpa using congrArg Subtype.val hxy)

theorem card_and_le_eq_max [LinearOrder T] {α : Type*} (bi de : α → T)
    (hbd : ∀ i, bi i ≤ de i) {b t : T} :
    Nat.card {i // bi i = b ∧ t ≤ de i} = Nat.card {i // bi i = b ∧ max t b ≤ de i} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ ⟨fun ⟨hb, ht⟩ ↦
    ⟨hb, max_le ht (hb ▸ hbd i)⟩, fun ⟨hb, ht⟩ ↦ ⟨hb, (le_max_left _ _).trans ht⟩⟩)

variable [LinearOrder T] [Finite T] {M N : T ⥤ ModuleCat.{v} k}
  [∀ t, FiniteDimensional k (M.obj t)] [∀ t, FiniteDimensional k (N.obj t)]

/-- **The induced matching theorem** over a finite linear order (Bauer–Lesnick). Let
`f : M ⟶ N` be a morphism of pointwise finite-dimensional persistence modules whose kernel and
cokernel are `γ`-trivial, for a shift `γ` with `t ≤ γ t`:
* every `x ∈ M t` with `f x = 0` dies by time `γ t`, and
* every `y ∈ N t` is in the image of `f` by time `γ t`.

Then for any barcode decompositions of `M` and `N` there is a partial matching `R` of their bars
such that a bar `I` of `M` matched to a bar `J` of `N`
* starts no earlier than `J` and no later than `γ` of the start of `J`, and
* ends no earlier than `J` and no later than `γ` of the end of `J`
(stated without endpoints in the four conditions below), and every unmatched bar `I` is
`γ`-short: `γ t ∉ I` for all `t ∈ I`. -/
theorem exists_inducedMatching (γ : T →o T) (hγ : ∀ t, t ≤ γ t) (f : M ⟶ N)
    (hker : ∀ t (x : M.obj t), (f.app t).hom x = 0 → (M.map (homOfLE (hγ t))).hom x = 0)
    (hcoker : ∀ t (y : N.obj t),
      (N.map (homOfLE (hγ t))).hom y ∈ LinearMap.range (f.app (γ t)).hom)
    {ι κ : Type*} [Finite ι] [Finite κ] (D : BarcodeDecomposition ι M)
    (E : BarcodeDecomposition κ N) :
    ∃ R : ι → κ → Prop, Relator.BiUnique R ∧
      (∀ i j, R i j →
        (∀ t ∈ D.bar i, ∃ s ∈ E.bar j, s ≤ t) ∧
        (∀ s ∈ E.bar j, ∃ t ∈ D.bar i, t ≤ γ s) ∧
        (∀ s ∈ E.bar j, ∃ t ∈ D.bar i, s ≤ t) ∧
        (∀ t, (∀ s ∈ E.bar j, s < t) → ∀ u ∈ D.bar i, u < γ t)) ∧
      (∀ i, (∀ j, ¬ R i j) → ∀ t ∈ D.bar i, γ t ∉ D.bar i) ∧
      (∀ j, (∀ i, ¬ R i j) → ∀ t ∈ E.bar j, γ t ∉ E.bar j) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  -- The image `A` of `f`, and the factorization `M ↠ A ↪ N`.
  let A := f.rangeFunctor
  have : ∀ t, FiniteDimensional k (A.obj t) := fun t ↦
    inferInstanceAs (FiniteDimensional k (LinearMap.range (f.app t).hom))
  obtain ⟨m, ⟨C⟩⟩ := exists_of_finite A
  let q : ∀ t, M.obj t →ₗ[k] A.obj t := fun t ↦ (f.app t).hom.rangeRestrict
  let j : ∀ t, A.obj t →ₗ[k] N.obj t := fun t ↦ (LinearMap.range (f.app t).hom).subtype
  have hq : ∀ ⦃s t : T⦄ (h : s ≤ t),
      (A.map (homOfLE h)).hom ∘ₗ q s = q t ∘ₗ (M.map (homOfLE h)).hom := fun s t h ↦ by
    ext x
    apply Subtype.ext
    change (N.map (homOfLE h)).hom ((f.app s).hom x) = (f.app t).hom ((M.map (homOfLE h)).hom x)
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← f.naturality, ModuleCat.hom_comp,
      LinearMap.comp_apply]
  have hj : ∀ ⦃s t : T⦄ (h : s ≤ t),
      (N.map (homOfLE h)).hom ∘ₗ j s = j t ∘ₗ (A.map (homOfLE h)).hom := fun _ _ _ ↦ rfl
  have hqsurj : ∀ t, Function.Surjective (q t) := fun t ↦ LinearMap.surjective_rangeRestrict _
  have hjinj : ∀ t, Function.Injective (j t) := fun t ↦ Subtype.val_injective
  -- The four counting inequalities.
  -- (I1) `A ↪ N`: at least as many bars of `N` as of `A` contain `t` and end at `d`.
  have I1 : ∀ t d, t ≤ d → Nat.card {a // C.death a = d ∧ C.birth a ≤ t} ≤
      Nat.card {b // E.death b = d ∧ E.birth b ≤ t} := fun t d h ↦ by
    rw [← C.card_death_eq h, ← E.card_death_eq h, ← C.finrank_deathSpace h,
      ← E.finrank_deathSpace h, (Submodule.equivMapOfInjective _ (hjinj d) _).finrank_eq]
    exact Submodule.finrank_mono (map_deathSpace_le j hj h)
  -- (I2) The cokernel is `γ`-trivial: bars of `N` from `t` to `d` give bars of `A` from `γ t`.
  have I2 : ∀ t d, γ t ≤ d → Nat.card {b // E.death b = d ∧ E.birth b ≤ t} ≤
      Nat.card {a // C.death a = d ∧ C.birth a ≤ γ t} := fun t d h ↦ by
    have htd := (hγ t).trans h
    rw [← E.card_death_eq htd, ← C.card_death_eq h, ← E.finrank_deathSpace htd,
      ← C.finrank_deathSpace h, (Submodule.equivMapOfInjective _ (hjinj d) _).finrank_eq]
    refine Submodule.finrank_mono (deathSpace_le_map j hj hjinj (hγ t) h fun y ↦ ?_)
    exact ⟨⟨_, hcoker t y⟩, rfl⟩
  -- (Q1) `M ↠ A`: at least as many bars of `M` as of `A` start at `b` and contain `t`.
  have Q1 : ∀ b t, b ≤ t → Nat.card {a // C.birth a = b ∧ t ≤ C.death a} ≤
      Nat.card {i // D.birth i = b ∧ t ≤ D.death i} := fun b t h ↦ by
    have := finrank_birth_le (V := M) (W := A) h h (q t) fun s hs ↦ by
      rw [← LinearMap.range_comp, ← hq,
        LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (hqsurj s))]
    have h₁ := C.finrank_range_eq_bornBefore_add h
    have h₂ := D.finrank_range_eq_bornBefore_add h
    rw [C.card_birth_eq h] at h₁
    rw [D.card_birth_eq h] at h₂
    omega
  -- (Q2) The kernel is `γ`-trivial: `M t → M (γ t)` factors through `A t`.
  have Q2 : ∀ b t, b ≤ t → Nat.card {i // D.birth i = b ∧ γ t ≤ D.death i} ≤
      Nat.card {a // C.birth a = b ∧ t ≤ C.death a} := fun b t h ↦ by
    let g : A.obj t →ₗ[k] M.obj (γ t) :=
      (LinearMap.ker (f.app t).hom).liftQ (M.map (homOfLE (hγ t))).hom
        (fun x hx ↦ LinearMap.mem_ker.2 (hker t x (LinearMap.mem_ker.1 hx))) ∘ₗ
        ((f.app t).hom.quotKerEquivRange).symm.toLinearMap
    have hg : g ∘ₗ q t = (M.map (homOfLE (hγ t))).hom := by
      ext x
      change (LinearMap.ker (f.app t).hom).liftQ (M.map (homOfLE (hγ t))).hom
        (fun x hx ↦ LinearMap.mem_ker.2 (hker t x (LinearMap.mem_ker.1 hx)))
        ((f.app t).hom.quotKerEquivRange.symm ⟨(f.app t).hom x, x, rfl⟩) = _
      erw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.liftQ_apply]
    have hbt' := h.trans (hγ t)
    have := finrank_birth_le (V := A) (W := M) h hbt' g fun s hs ↦ by
      have e : (M.map (homOfLE (hs.trans hbt'))).hom =
          (M.map (homOfLE (hγ t))).hom ∘ₗ (M.map (homOfLE (hs.trans h))).hom := by
        rw [← ModuleCat.hom_comp, ← M.map_comp]
        rfl
      rw [e, ← hg, LinearMap.comp_assoc, ← hq, ← LinearMap.comp_assoc,
        LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (hqsurj s)),
        LinearMap.range_comp]
    have h₁ := C.finrank_range_eq_bornBefore_add h
    have h₂ := D.finrank_range_eq_bornBefore_add hbt'
    rw [C.card_birth_eq h] at h₁
    rw [D.card_birth_eq hbt'] at h₂
    omega
  -- Sorted matchings within each death group (for `A ↪ N`), keyed by birth.
  have dcount : ∀ d t, #{x : {a // C.death a = d} | C.birth x.val ≤ t} ≤
      #{y : {b // E.death b = d} | E.birth y.val ≤ t} := fun d t ↦ by
    rw [card_filter_subtype (fun a ↦ C.death a = d) (fun a ↦ C.birth a ≤ t),
      card_filter_subtype (fun b ↦ E.death b = d) (fun b ↦ E.birth b ≤ t)]
    have e₁ : Nat.card {a // C.death a = d ∧ C.birth a ≤ t} =
        Nat.card {a // C.death a = d ∧ C.birth a ≤ min t d} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ ⟨fun ⟨had, hat⟩ ↦
        ⟨had, le_min hat (had ▸ C.birth_le_death a)⟩, fun ⟨had, hat⟩ ↦ ⟨had, hat.trans
          (min_le_left _ _)⟩⟩)
    rw [e₁]
    exact (I1 _ d (min_le_right _ _)).trans
      (card_subtype_mono fun b ⟨hbd, hbt⟩ ↦ ⟨hbd, hbt.trans (min_le_left _ _)⟩)
  have hdeath := fun d ↦ Finset.exists_sortedMatching (fun x : {a // C.death a = d} ↦ C.birth x.val)
    (fun y : {b // E.death b = d} ↦ E.birth y.val) (dcount d)
  -- Sorted matchings within each birth group (for `M ↠ A`), keyed by death in reverse.
  have bcard : ∀ b (t : Tᵒᵈ), #{x : {a // C.birth a = b} | OrderDual.toDual (C.death x.val) ≤ t} =
      Nat.card {a // C.birth a = b ∧ OrderDual.ofDual t ≤ C.death a} := fun b t ↦
    card_filter_subtype (fun a ↦ C.birth a = b) (fun a ↦ OrderDual.toDual (C.death a) ≤ t)
  have bcard' : ∀ b (t : Tᵒᵈ), #{x : {i // D.birth i = b} | OrderDual.toDual (D.death x.val) ≤ t} =
      Nat.card {i // D.birth i = b ∧ OrderDual.ofDual t ≤ D.death i} := fun b t ↦
    card_filter_subtype (fun i ↦ D.birth i = b) (fun i ↦ OrderDual.toDual (D.death i) ≤ t)
  have bcount : ∀ b (t : Tᵒᵈ),
      #{x : {a // C.birth a = b} | OrderDual.toDual (C.death x.val) ≤ t} ≤
      #{y : {i // D.birth i = b} | OrderDual.toDual (D.death y.val) ≤ t} := fun b t ↦ by
    rw [bcard, bcard']
    rw [card_and_le_eq_max C.birth C.death C.birth_le_death,
      card_and_le_eq_max D.birth D.death D.birth_le_death]
    exact Q1 b _ (le_max_right _ _)
  have hbirth := fun b ↦ Finset.exists_sortedMatching
    (fun x : {a // C.birth a = b} ↦ OrderDual.toDual (C.death x.val))
    (fun y : {i // D.birth i = b} ↦ OrderDual.toDual (D.death y.val)) (bcount b)
  choose σ hσinj hσ₂ hσ₃ hσ₄ using hdeath
  choose τ hτinj hτ₂ hτ₃ hτ₄ using hbirth
  -- The global maps from bars of `A` to bars of `M` and of `N`.
  let P : Fin m → ι := fun a ↦ (τ (C.birth a) ⟨a, rfl⟩).val
  let Q : Fin m → κ := fun a ↦ (σ (C.death a) ⟨a, rfl⟩).val
  have hP : ∀ a b (h : C.birth a = b), P a = (τ b ⟨a, h⟩).val := by rintro a b rfl; rfl
  have hQ : ∀ a d (h : C.death a = d), Q a = (σ d ⟨a, h⟩).val := by rintro a d rfl; rfl
  have hPb : ∀ a, D.birth (P a) = C.birth a := fun a ↦ (τ _ _).property
  have hQd : ∀ a, E.death (Q a) = C.death a := fun a ↦ (σ _ _).property
  have Pinj : Function.Injective P := fun a a' h ↦ by
    have hb : C.birth a' = C.birth a := by rw [← hPb a', ← h, hPb]
    have h' := h
    rw [hP a' _ hb] at h'
    exact congrArg Subtype.val (hτinj _ (Subtype.ext h'))
  have Qinj : Function.Injective Q := fun a a' h ↦ by
    have hd : C.death a' = C.death a := by rw [← hQd a', ← h, hQd]
    have h' := h
    rw [hQ a' _ hd] at h'
    exact congrArg Subtype.val (hσinj _ (Subtype.ext h'))
  refine ⟨fun i j ↦ ∃ a, P a = i ∧ Q a = j,
    ⟨fun i i' j ⟨a, hai, haj⟩ ⟨a', hai', haj'⟩ ↦ ?_,
      fun i j j' ⟨a, hai, haj⟩ ⟨a', hai', haj'⟩ ↦ ?_⟩, ?_, ?_, ?_⟩
  · rw [← hai, ← hai', Qinj (haj.trans haj'.symm)]
  · rw [← haj, ← haj', Pinj (hai.trans hai'.symm)]
  · -- Matched bars.
    rintro _ _ ⟨a, rfl, rfl⟩
    have c₁ : E.birth (Q a) ≤ C.birth a :=
      hσ₃ (C.death a) _ _ (dcount _ (C.birth a)) ⟨a, rfl⟩ le_rfl
    have c₂ : C.birth a ≤ γ (E.birth (Q a)) := by
      by_cases hγd : γ (E.birth (Q a)) ≤ C.death a
      · refine hσ₂ (C.death a) (E.birth (Q a)) _ ?_ ⟨a, rfl⟩ le_rfl
        rw [card_filter_subtype (fun b ↦ E.death b = C.death a)
            (fun b ↦ E.birth b ≤ E.birth (Q a)),
          card_filter_subtype (fun a' ↦ C.death a' = C.death a)
            (fun a' ↦ C.birth a' ≤ γ (E.birth (Q a)))]
        exact I2 _ _ hγd
      · exact (C.birth_le_death a).trans (not_le.1 hγd).le
    have c₃ : C.death a ≤ D.death (P a) :=
      OrderDual.toDual_le_toDual.1 (hτ₃ (C.birth a) _ _ (bcount _ _) ⟨a, rfl⟩ le_rfl)
    have c₄ : ∀ t, C.death a < t → D.death (P a) < γ t := fun t ht ↦ by
      by_contra hcon
      have hbt : C.birth a ≤ t := (C.birth_le_death a).trans ht.le
      have := hτ₂ (C.birth a) (OrderDual.toDual (γ t)) (OrderDual.toDual t)
        (by rw [bcard, bcard']; exact Q2 _ _ hbt) ⟨a, rfl⟩
        (OrderDual.toDual_le_toDual.2 (not_lt.1 hcon))
      exact (not_le.2 ht) (OrderDual.toDual_le_toDual.1 this)
    simp only [D.mem_bar_iff, E.mem_bar_iff]
    refine ⟨fun t ht ↦ ⟨E.birth (Q a), ⟨le_rfl, E.birth_le_death _⟩, ?_⟩,
      fun s hs ↦ ⟨D.birth (P a), ⟨le_rfl, D.birth_le_death _⟩, ?_⟩,
      fun s hs ↦ ⟨D.death (P a), ⟨D.birth_le_death _, le_rfl⟩, ?_⟩, fun t ht u hu ↦ ?_⟩
    · exact c₁.trans ((hPb a).symm ▸ ht.1)
    · exact (hPb a).symm ▸ c₂.trans (γ.monotone hs.1)
    · exact hs.2.trans ((hQd a).symm ▸ c₃)
    · have := ht _ ⟨E.birth_le_death _, le_rfl⟩
      rw [hQd] at this
      exact hu.2.trans_lt (c₄ t this)
  · -- Unmatched bars of `M` are short.
    intro i hi t ht hγt
    rw [D.mem_bar_iff] at ht hγt
    have hy : (⟨i, rfl⟩ : {i' // D.birth i' = D.birth i}) ∉ Set.range (τ (D.birth i)) := by
      rintro ⟨x, hx⟩
      refine hi (Q x.val) ⟨x.val, ?_, rfl⟩
      rw [hP x.val _ x.property, hx]
    have hlong : γ (D.birth i) ≤ D.death i := (γ.monotone ht.1).trans hγt.2
    have := hτ₄ (D.birth i) _ hy (OrderDual.toDual (γ (D.birth i)))
      (OrderDual.toDual_le_toDual.2 hlong)
    rw [bcard', ← Nat.card_eq_fintype_card] at this
    have := this.trans_le ((Q2 _ _ le_rfl).trans (card_subtype_mono fun a h ↦ h.1))
    exact lt_irrefl _ this
  · -- Unmatched bars of `N` are short.
    intro j hj t ht hγt
    rw [E.mem_bar_iff] at ht hγt
    have hy : (⟨j, rfl⟩ : {j' // E.death j' = E.death j}) ∉ Set.range (σ (E.death j)) := by
      rintro ⟨x, hx⟩
      refine hj (P x.val) ⟨x.val, rfl, ?_⟩
      rw [hQ x.val _ x.property, hx]
    have hlong : γ (E.birth j) ≤ E.death j := (γ.monotone ht.1).trans hγt.2
    have := hσ₄ (E.death j) _ hy (E.birth j) le_rfl
    rw [card_filter_subtype (fun b ↦ E.death b = E.death j) (fun b ↦ E.birth b ≤ E.birth j),
      ← Nat.card_eq_fintype_card] at this
    have := this.trans_le ((I2 _ _ hlong).trans (card_subtype_mono fun a h ↦ h.1))
    exact lt_irrefl _ this

end BarcodeDecomposition
