/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.LabelledNerve
public import MathlibSimplicial.AlgebraicTopology.SingularHomology.Acyclic

/-!
# The nerve lemma for open covers

Let `U i` be an open cover of a topological space `X` in which every point lies in only finitely
many `U i`. The *nerve* of the cover (`PreAbstractSimplicialComplex.nerve U`) is the simplicial
complex whose faces are the finite nonempty sets `J` of indices for which `⋂_{i ∈ J} U i` is
nonempty.

* There is a comparison map `TopCat.nerveComparison : Hₙ(X) → Hₙ(N(U))` from singular homology to
  the simplicial homology of the nerve. It is natural for continuous maps that respect the covers
  (`TopCat.nerveComparison_naturality`), and in particular for inclusions of growing covers, which
  is what persistent homology needs.
* **The nerve lemma**: if all nonempty intersections `⋂_{i ∈ J} U i` are acyclic up to degree `n`,
  the comparison map is an isomorphism in degree `n` (`TopCat.nerveComparison_bijective`). It holds
  for good covers, where the intersections are contractible (`TopCat.nerveIso`).

The version with intersections that are acyclic only up to degree `n` is the homological form of
the nerve lemma for `n`-connected intersections (Björner). Björner's hypothesis is weaker for the
intersections of many sets: it asks an intersection of `t` sets only to be `(n - t + 1)`-connected.
We ask for the same degree for all of them.

## Proof

By the small simplices theorem (`Subdivision.lean`) the homology of `X` can be computed with those
singular simplices that lie in some `U i`. Label such a simplex with the set of all `i` for which
`U i` contains it. Faces of a simplex have larger labels, so this is a nerve labelling in the sense
of `LabelledNerve.lean`. The piece over a face `J` consists of the singular chains of
`⋂_{i ∈ J} U i`, and the nerve lemma for labelled chain complexes applies.

## Main declarations

* `PreAbstractSimplicialComplex.nerve`, `PreAbstractSimplicialComplex.nerve_mono`.
* `TopCat.nerveComparison`, `TopCat.nerveComparison_bijective`, `TopCat.nerveIso`,
  `TopCat.nerveComparison_naturality`.

## References

* A. Björner, *Topological methods*, in Handbook of Combinatorics (1995), Theorem 10.6.
* A. Hatcher, *Algebraic Topology* (2002), Section 4.G.
-/

@[expose] public section

open CategoryTheory Convexity Simplicial Module AlgebraicTopology

universe u v

namespace PreAbstractSimplicialComplex

/-- The nerve of a family of sets: a nonempty finite set `J` of indices is a face if the sets `U i`,
`i ∈ J`, have a common point. -/
def nerve {ι α : Type*} (U : ι → Set α) : PreAbstractSimplicialComplex ι where
  faces := {J | J.Nonempty ∧ ∃ x, ∀ i ∈ J, x ∈ U i}
  isRelLowerSet_faces := fun _ hJ ↦
    ⟨hJ.1, fun _ hts htne ↦ ⟨htne, hJ.2.imp fun _ hx i hi ↦ hx i (hts hi)⟩⟩

theorem mem_nerve {ι α : Type*} {U : ι → Set α} {J : Finset ι} :
    J ∈ nerve U ↔ J.Nonempty ∧ ∃ x, ∀ i ∈ J, x ∈ U i := Iff.rfl

/-- A map `f` with `f (U i) ⊆ V i` induces an inclusion of nerves. -/
theorem nerve_le_of_mapsTo {ι α β : Type*} {U : ι → Set α} {V : ι → Set β} {f : α → β}
    (h : ∀ i, Set.MapsTo f (U i) (V i)) : nerve U ≤ nerve V :=
  fun _ hJ ↦ ⟨hJ.1, hJ.2.elim fun x hx ↦ ⟨f x, fun i hi ↦ h i (hx i hi)⟩⟩

theorem nerve_mono {ι α : Type*} {U V : ι → Set α} (h : ∀ i, U i ⊆ V i) : nerve U ≤ nerve V :=
  nerve_le_of_mapsTo (f := id) h

end PreAbstractSimplicialComplex

namespace TopCat

open PreAbstractSimplicialComplex

variable (R : Type u) [Ring R] {X : TopCat.{u}} {ι : Type u} {U : ι → Set X}

/-! ### The labelling of small simplices -/

/-- The members of the cover that contain the image of a singular simplex. -/
theorem finite_label (hfin : ∀ x, {i | x ∈ U i}.Finite) {n : ℕ} (x : toSSet.obj X _⦋n⦌) :
    {i | Set.range (simplexMap x) ⊆ U i}.Finite :=
  (hfin (simplexMap x (StdSimplex.single 0))).subset fun _ hi ↦ hi ⟨_, rfl⟩

/-- The label of a small singular simplex: the finite set of all `i` such that `U i` contains its
image. -/
noncomputable def smallLabel (hfin : ∀ x, {i | x ∈ U i}.Finite) {n : ℕ} (x : toSSet.obj X _⦋n⦌) :
    Finset ι :=
  (finite_label hfin x).toFinset

theorem mem_smallLabel {hfin : ∀ x, {i | x ∈ U i}.Finite} {n : ℕ} {x : toSSet.obj X _⦋n⦌} {i : ι} :
    i ∈ smallLabel hfin x ↔ Set.range (simplexMap x) ⊆ U i :=
  Set.Finite.mem_toFinset _

theorem smallLabel_δ (hfin : ∀ x, {i | x ∈ U i}.Finite) {n : ℕ} (x : toSSet.obj X _⦋n + 1⦌)
    (i : Fin (n + 2)) : smallLabel hfin x ⊆ smallLabel hfin ((toSSet.obj X).δ i x) := by
  intro j hj
  refine mem_smallLabel.2 ?_
  rintro _ ⟨z, rfl⟩
  exact mem_smallLabel.1 hj ⟨_, rfl⟩

variable (U) in
/-- The chain complex of small singular simplices. -/
noncomputable abbrev smallSingularChains : ChainComplex (ModuleCat.{u} R) ℕ :=
  SSet.moduleChainComplex (smallSingular U : SSet.{u}) R

/-- The labelling of small singular simplices by the members of the cover that contain them. -/
noncomputable def nerveLabelling (hfin : ∀ x, {i | x ∈ U i}.Finite) :
    ChainComplex.NerveLabelling (C := smallSingularChains R U)
      (SSet.chainBasis (smallSingular U : SSet.{u}) R)
      (SSet.augmentation (smallSingular U : SSet.{u}) R) (nerve U) where
  label _ x := smallLabel hfin x.val
  label_mem _ x := by
    obtain ⟨i, hi⟩ := x.property
    exact ⟨⟨i, mem_smallLabel.2 hi⟩, simplexMap x.val (StdSimplex.single 0),
      fun j hj ↦ mem_smallLabel.1 hj ⟨_, rfl⟩⟩
  boundary_mem n x := by
    rw [SSet.boundary_chainBasis]
    refine sum_mem fun i _ ↦ zsmul_mem (Submodule.subset_span ?_) _
    exact ⟨(smallSingular U : SSet.{u}).δ i x, smallLabel_δ hfin x.val i, rfl⟩
  augmentation_basis x := SSet.augmentation_chainBasis R x
  augmentation_boundary x := SSet.augmentation_boundary R x

/-! ### The pieces are the intersections of the cover -/

/-- The intersection of the members of the cover indexed by `J`. -/
def interSet (U : ι → Set X) (J : Finset ι) : Set X := {x | ∀ i ∈ J, x ∈ U i}

/-- The intersection of the members of the cover indexed by `J`, as a space. -/
abbrev interSpace (U : ι → Set X) (J : Finset ι) : TopCat.{u} := TopCat.of (interSet U J)

/-- The inclusion of the intersection of the `U i`, `i ∈ J`. -/
def interSpaceInclusion (U : ι → Set X) (J : Finset ι) : interSpace U J ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

/-- The singular simplices of an intersection of members of the cover are small. -/
noncomputable def interSpaceToSmall {J : Finset ι} (hJ : J.Nonempty) :
    toSSet.obj (interSpace U J) ⟶ (smallSingular U : SSet.{u}) :=
  Subfunctor.lift (toSSet.map (interSpaceInclusion U J)) (by
    rintro n _ ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := hJ
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact ((interSpace U J).toSSetObjEquiv n x z).property i hi)

theorem interSpaceToSmall_injective {J : Finset ι} (hJ : J.Nonempty) (n : ℕ) :
    Function.Injective ((interSpaceToSmall (U := U) hJ).app (Opposite.op ⦋n⦌)) := by
  intro x y h
  refine ((interSpace U J).toSSetObjEquiv _).injective (ContinuousMap.ext fun z ↦ Subtype.ext ?_)
  exact congrArg (fun s : (smallSingular U).obj (Opposite.op ⦋n⦌) ↦ X.toSSetObjEquiv _ s.val z) h

variable (hfin : ∀ x, {i | x ∈ U i}.Finite)

theorem subset_smallLabel_interSpaceToSmall {J : Finset ι} (hJ : J.Nonempty) {n : ℕ}
    (x : toSSet.obj (interSpace U J) _⦋n⦌) :
    J ⊆ smallLabel hfin ((interSpaceToSmall hJ).app (Opposite.op ⦋n⦌) x).val := by
  intro i hi
  refine mem_smallLabel.2 ?_
  rintro _ ⟨z, rfl⟩
  exact ((interSpace U J).toSSetObjEquiv _ x z).property i hi

theorem exists_interSpaceToSmall_eq {J : Finset ι} (hJ : J.Nonempty) {n : ℕ}
    (y : (smallSingular U).obj (Opposite.op ⦋n⦌)) (hy : J ⊆ smallLabel hfin y.val) :
    ∃ x, (interSpaceToSmall hJ).app (Opposite.op ⦋n⦌) x = y := by
  have h : ∀ z, ∀ i ∈ J, simplexMap y.val z ∈ U i := fun z i hi ↦ mem_smallLabel.1 (hy hi) ⟨z, rfl⟩
  refine ⟨ofSimplexMap (X := interSpace U J) ⟨fun z ↦ ⟨simplexMap y.val z, h z⟩, by fun_prop⟩, ?_⟩
  refine Subtype.ext ((X.toSSetObjEquiv _).injective (ContinuousMap.ext fun z ↦ ?_))
  rfl

variable {R} in
/-- If the intersection of the `U i`, `i ∈ J`, is acyclic up to degree `n`, then so is the piece of
the small singular chains over `J`. -/
theorem isAcyclicAt_piece [LinearOrder ι] {J : Finset ι} (hJ : J.Nonempty) {n : ℕ}
    (h : (interSpace U J).IsAcyclicUpTo R n) {k : ℕ} (hk : k ≤ n) :
    ChainComplex.IsAcyclicAt (SSet.augmentation (smallSingular U : SSet.{u}) R)
      ((nerveLabelling R hfin).piece J) k := by
  intro z hz hz'
  let g := SSet.chainComplexMap (interSpaceToSmall (U := U) hJ) (ModuleCat.of R R)
  have hg : ∀ k, Function.Injective (g.f k) := fun k ↦
    SSet.chainComplexMap_injective R (interSpaceToSmall_injective hJ k)
  have comm : ∀ k c, (smallSingularChains R U).boundary k (g.f (k + 1) c) =
      g.f k (((interSpace U J).singularChains R).boundary k c) := fun k c ↦
    ConcreteCategory.congr_hom (g.comm (k + 1) k) c
  obtain ⟨y, rfl⟩ := SSet.exists_chainComplexMap_eq R (f := interSpaceToSmall (U := U) hJ)
    (fun y hy ↦ exists_interSpaceToSmall_eq hfin hJ y hy) hz
  have hy : ChainComplex.IsReducedCycleOf ((toSSet.obj (interSpace U J)).augmentation R) k y := by
    cases k with
    | zero => exact (SSet.augmentation_chainComplexMap R (interSpaceToSmall hJ) y).symm.trans hz'
    | succ k =>
      exact hg k ((comm k y).symm.trans (Eq.trans hz' (map_zero (g.f k).hom).symm))
  obtain ⟨w, hw⟩ := h k hk y hy
  refine ⟨g.f (k + 1) w, ?_, (comm k w).trans (congrArg _ hw)⟩
  exact SSet.chainComplexMap_mem_span R (f := interSpaceToSmall (U := U) hJ)
    (fun x _ ↦ subset_smallLabel_interSpaceToSmall hfin hJ x) (SSet.mem_span_chainBasis_univ R w)

/-! ### The nerve lemma -/

variable [LinearOrder ι] (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ)

/-- The small simplices theorem as a linear equivalence. -/
noncomputable def smallSingularEquiv (n : ℕ) :
    (smallSingularChains R U).homology n ≃ₗ[R] (X.singularChains R).homology n :=
  LinearEquiv.ofBijective (HomologicalComplex.homologyMap
    (SSet.chainComplexMap (smallSingular U).ι (ModuleCat.of R R)) n).hom
    (homologyMap_smallSingular_bijective R hU hcov n)

/-- **The comparison map** from the singular homology of `X` to the simplicial homology of the
nerve of an open cover. -/
noncomputable def nerveComparison (n : ℕ) : (X.singularChains R).homology n →ₗ[R]
    PreAbstractSimplicialComplex.homology (C := ModuleCat.{u} R) (ModuleCat.of R R) (nerve U) n :=
  (nerveLabelling R hfin).toNerve n ∘ₗ (smallSingularEquiv R hU hcov n).symm.toLinearMap

/-- **The nerve lemma for open covers.** If the nonempty finite intersections of a point-finite open
cover are acyclic up to degree `n`, the comparison map to the homology of the nerve is an
isomorphism in degree `n`. -/
theorem nerveComparison_bijective (n : ℕ)
    (h : ∀ J ∈ nerve U, (interSpace U J).IsAcyclicUpTo R n) :
    Function.Bijective (nerveComparison R hfin hU hcov n) := by
  refine ((nerveLabelling R hfin).toNerve_bijective n (fun J hJ ↦ ?_)
    fun J hJ k hk ↦ isAcyclicAt_piece hfin hJ.1 (h J hJ) hk).comp
    (smallSingularEquiv R hU hcov n).symm.bijective
  obtain ⟨x, hx⟩ := hJ.2
  let y : toSSet.obj (interSpace U J) _⦋0⦌ := ofSimplexMap (.const _ ⟨x, hx⟩)
  exact ⟨_, (nerveLabelling R hfin).basis_mem_piece
    (subset_smallLabel_interSpaceToSmall hfin hJ.1 y), SSet.augmentation_chainBasis R _⟩

/-- **The nerve lemma for good covers.** If the nonempty finite intersections of a point-finite open
cover are contractible, the singular homology of `X` is the homology of the nerve. -/
noncomputable def nerveIso (h : ∀ J ∈ nerve U, ContractibleSpace (interSpace U J)) (n : ℕ) :
    (X.singularChains R).homology n ≅
      PreAbstractSimplicialComplex.homology (C := ModuleCat.{u} R) (ModuleCat.of R R)
        (nerve U) n :=
  (LinearEquiv.ofBijective (nerveComparison R hfin hU hcov n)
    (nerveComparison_bijective R hfin hU hcov n fun J hJ ↦
      have := h J hJ
      isAcyclicUpTo_of_contractible n)).toModuleIso

/-! ### Naturality -/

section Naturality

variable {X' : TopCat.{u}} {U' : ι → Set X'} (hfin' : ∀ x, {i | x ∈ U' i}.Finite)
  (hU' : ∀ i, IsOpen (U' i)) (hcov' : ⋃ i, U' i = Set.univ) (f : X ⟶ X')
  (hf : ∀ i, Set.MapsTo f (U i) (U' i))

include hf in
omit [LinearOrder ι] in
theorem range_simplexMap_map_subset {n : ℕ} {x : toSSet.obj X _⦋n⦌} {i : ι}
    (hx : Set.range (simplexMap x) ⊆ U i) :
    Set.range (simplexMap ((toSSet.map f).app _ x)) ⊆ U' i := by
  rintro _ ⟨z, rfl⟩
  exact hf i (hx ⟨z, rfl⟩)

/-- A map that respects the covers sends small simplices to small simplices. -/
noncomputable def smallSingularMap : (smallSingular U : SSet.{u}) ⟶ (smallSingular U' : SSet.{u}) :=
  Subfunctor.lift ((smallSingular U).ι ≫ toSSet.map f) (by
    rintro n _ ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := x.property
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hf i (hi ⟨z, rfl⟩))

/-- **Naturality of the nerve comparison.** A continuous map with `f (U i) ⊆ U' i` for all `i`
commutes with the comparison maps. -/
theorem nerveComparison_naturality (n : ℕ) (a : (X.singularChains R).homology n) :
    nerveComparison R hfin' hU' hcov' n
        (HomologicalComplex.homologyMap (singularChainMap R f) n a) =
      PreAbstractSimplicialComplex.homologyMap (ModuleCat.of R R) (nerve_le_of_mapsTo hf) n
        (nerveComparison R hfin hU hcov n a) := by
  obtain ⟨b, rfl⟩ := (smallSingularEquiv R hU hcov n).surjective a
  let φ := SSet.chainComplexMap (smallSingularMap f hf) (ModuleCat.of R R)
  have h₁ : HomologicalComplex.homologyMap (singularChainMap R f) n
      (smallSingularEquiv R hU hcov n b) =
      smallSingularEquiv R hU' hcov' n (HomologicalComplex.homologyMap φ n b) := by
    have e : SSet.chainComplexMap (smallSingular U).ι (ModuleCat.of R R) ≫ singularChainMap R f =
        φ ≫ SSet.chainComplexMap (smallSingular U').ι (ModuleCat.of R R) := by
      rw [singularChainMap, SSet.chainComplexMap, SSet.chainComplexMap, ← Functor.map_comp,
        ← Functor.map_comp]
      rfl
    have e' := congrArg (HomologicalComplex.homologyMap · n) e
    simp only [HomologicalComplex.homologyMap_comp] at e'
    exact ConcreteCategory.congr_hom e' b
  have h₂ := (nerveLabelling R hfin).toNerve_naturality (nerveLabelling R hfin') φ
    (nerve_le_of_mapsTo hf) (fun k x ↦ ?_) (fun x ↦ SSet.augmentation_chainComplexMap R _ x) n b
  · rw [h₁, nerveComparison, nerveComparison, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]
    exact h₂
  · refine Submodule.subset_span ⟨_, ?_, (SSet.chainComplexMap_chainBasis R _ x).symm⟩
    intro i hi
    exact (mem_smallLabel (hfin := hfin')).2
      (range_simplexMap_map_subset f hf ((mem_smallLabel (hfin := hfin)).1 hi))

end Naturality

end TopCat
