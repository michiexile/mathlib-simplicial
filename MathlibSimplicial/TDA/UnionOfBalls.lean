/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import MathlibSimplicial.AlgebraicTopology.SingularHomology.Nerve
public import MathlibSimplicial.TDA.CechStability

/-!
# Unions of balls and Čech persistence

Topological data analysis studies the shape of a point cloud `p : ι → E` through the union of the
balls of radius `r` around its points, as `r` grows. Computations use the Čech complex, which is
finite. This file proves that the two have the same persistent homology.

* A growing family of sets `F t ⊆ X` has a *singular persistent homology*
  (`singularPersistentHomology`), the persistence module `t ↦ Hₙ(F t)`.
* **The persistent nerve lemma for open covers** (`persistentNerveIso`): if `F t` is the union of
  open sets `U t i` that grow with `t`, and all nonempty intersections `⋂_{i ∈ J} U t i` are acyclic
  up to degree `n`, then `Hₙ(F t)` and the homology of the nerves are isomorphic persistence
  modules. For convex sets in a normed space the hypothesis is automatic
  (`persistentNerveIsoOfConvex`).
* For open balls in a normed space this gives `unionOfBallsIso`: the persistent homology of the
  union of balls is that of the Čech filtration with open balls (`openCechFiltration`).
* The Čech filtration of this library uses closed balls. The two are `ε`-interleaved for every `ε >
  0`, so the distances between the persistence modules vanish, both for unions of open balls and for
  unions of closed balls (`interleavingDist_unionOfBalls_cech`,
  `interleavingDist_unionOfClosedBalls_cech`). Their barcodes agree up to the endpoints of bars.
* As a consequence, the persistent homology of unions of balls is stable: it changes by at most the
  Hausdorff distance of the point clouds (`interleavingDist_unionOfBalls_le_hausdorffDist`).

## Why the normed space matters

In a general metric space balls can have complicated intersections, and the Čech complex need not
know the union of balls. In a normed space balls are convex, so are their intersections, and a
nonempty convex set is contractible.

## Main declarations

* `singularPersistentHomology`, `persistentNerveIso`, `persistentNerveIsoOfConvex`.
* `PreAbstractSimplicialComplex.openCechFiltration`, `unionOfBalls`, `unionOfBallsIso`.
* `interleavingDist_unionOfBalls_cech`, `interleavingDist_unionOfClosedBalls_cech`,
  `interleavingDist_unionOfBalls_le_hausdorffDist`.
-/

@[expose] public section

open CategoryTheory PreAbstractSimplicialComplex NNReal

universe u

/-! ### Singular persistent homology -/

section Singular

variable (R : Type u) [Ring R] {X : Type u} [TopologicalSpace X] {T : Type*} [Preorder T]

/-- The subsets of a space `X`, ordered by inclusion, as a functor to topological spaces. -/
def Set.toTopCatFunctor (X : Type u) [TopologicalSpace X] : Set X ⥤ TopCat.{u} where
  obj S := TopCat.of S
  map h := TopCat.ofHom ⟨Set.inclusion (leOfHom h), continuous_inclusion (leOfHom h)⟩

/-- The persistence module `t ↦ Hₙ(F t)` given by the singular homology of a growing family of
subsets of `X`. -/
noncomputable def singularPersistentHomology (F : T →o Set X) (n : ℕ) : T ⥤ ModuleCat.{u} R :=
  F.monotone.functor ⋙ Set.toTopCatFunctor X ⋙
    (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)

/-- Interleaved families of sets have interleaved singular persistent homology. -/
noncomputable def singularInterleavingOfLE {F G : T →o Set X} {α β : T →o T}
    {hα : ∀ t, t ≤ α t} {hβ : ∀ t, t ≤ β t} (hFG : ∀ t, F t ⊆ G (α t))
    (hGF : ∀ t, G t ⊆ F (β t)) (n : ℕ) :
    Interleaving (singularPersistentHomology R F n) (singularPersistentHomology R G n) α β hα hβ :=
  let H := Set.toTopCatFunctor X ⋙
    (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)
  { φ := fun t ↦ H.map (homOfLE (hFG t))
    ψ := fun t ↦ H.map (homOfLE (hGF t))
    φ_naturality := fun s t h ↦
      (H.map_comp (homOfLE (F.monotone h)) (homOfLE (hFG t))).symm.trans
        (H.map_comp (homOfLE (hFG s)) (homOfLE (G.monotone (α.monotone h))))
    ψ_naturality := fun s t h ↦
      (H.map_comp (homOfLE (G.monotone h)) (homOfLE (hGF t))).symm.trans
        (H.map_comp (homOfLE (hGF s)) (homOfLE (F.monotone (β.monotone h))))
    φ_ψ := fun _ ↦ (H.map_comp _ _).symm
    ψ_φ := fun _ ↦ (H.map_comp _ _).symm }

end Singular

namespace TopCat

/-- Homeomorphic spaces are acyclic in the same degrees. -/
theorem IsAcyclicUpTo.of_iso {R : Type u} [Ring R] {X Y : TopCat.{u}} (e : X ≅ Y) {n : ℕ}
    (h : X.IsAcyclicUpTo R n) : Y.IsAcyclicUpTo R n := by
  intro k hk z hz
  let f := singularChainMap R e.hom
  let g := singularChainMap R e.inv
  have hgf : ∀ m c, f.f m (g.f m c) = c := fun m c ↦ by
    have : g ≫ f = 𝟙 _ := by
      simp only [f, g, singularChainMap, SSet.chainComplexMap]
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, e.inv_hom_id,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom this m) c
  have hz' : ChainComplex.IsReducedCycleOf ((toSSet.obj X).augmentation R) k (g.f k z) := by
    cases k with
    | zero => exact (SSet.augmentation_chainComplexMap R _ z).trans hz
    | succ k =>
      have h₁ : (X.singularChains R).boundary k (g.f (k + 1) z) =
          g.f k ((Y.singularChains R).boundary k z) :=
        ConcreteCategory.congr_hom (g.comm (k + 1) k) z
      have h₂ : (Y.singularChains R).boundary k z = 0 := hz
      rw [h₂, map_zero] at h₁
      exact h₁
  obtain ⟨w, hw⟩ := h k hk _ hz'
  exact ⟨f.f (k + 1) w, (ConcreteCategory.congr_hom (f.comm (k + 1) k) w).trans
    ((congrArg (f.f k) hw).trans (hgf k z))⟩

end TopCat

/-! ### The persistent nerve lemma -/

section PersistentNerve

open TopCat

variable (R : Type u) [Ring R] {X : Type u} [TopologicalSpace X] {T : Type*} [Preorder T]
  {ι : Type u}

/-- The union of a growing family of covers. -/
def coverUnion (U : T →o (ι → Set X)) : T →o Set X :=
  ⟨fun t ↦ ⋃ i, U t i, fun _ _ h ↦ Set.iUnion_mono fun i ↦ U.monotone h i⟩

/-- The nerves of a growing family of covers. -/
def openNerveFiltration (U : T →o (ι → Set X)) : T →o PreAbstractSimplicialComplex ι :=
  ⟨fun t ↦ nerve (U t), fun _ _ h ↦ nerve_mono fun i ↦ U.monotone h i⟩

/-- The cover `V i` of the union of the `V i`, as subsets of the union. -/
def restrictedCover (V : ι → Set X) (i : ι) : Set (TopCat.of (⋃ i, V i : Set X)) :=
  {x | x.val ∈ V i}

theorem iUnion_restrictedCover (V : ι → Set X) : ⋃ i, restrictedCover V i = Set.univ :=
  Set.eq_univ_of_forall fun x ↦
    let ⟨i, hi⟩ := Set.mem_iUnion.1 (show x.val ∈ ⋃ i, V i from Subtype.prop x)
    Set.mem_iUnion.2 ⟨i, hi⟩

theorem nerve_restrictedCover (V : ι → Set X) : nerve (restrictedCover V) = nerve V := by
  refine le_antisymm (nerve_le_of_mapsTo (f := Subtype.val) fun _ _ h ↦ h) fun J hJ ↦ ?_
  obtain ⟨⟨i, hi⟩, x, hx⟩ := hJ
  exact ⟨⟨i, hi⟩, ⟨x, Set.mem_iUnion.2 ⟨i, hx i hi⟩⟩, hx⟩

/-- An intersection of members of a cover does not depend on whether it is taken in the union. -/
def interSpaceIso (V : ι → Set X) {J : Finset ι} (hJ : J.Nonempty) :
    interSpace (X := TopCat.of X) V J ≅ interSpace (restrictedCover V) J :=
  TopCat.isoOfHomeo
    { toFun x := ⟨⟨x.val, Set.mem_iUnion.2 ⟨hJ.choose, x.property _ hJ.choose_spec⟩⟩, x.property⟩
      invFun y := ⟨y.val.val, y.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

variable [LinearOrder ι]

/-- The nerve comparison for a family of open sets and its union. -/
noncomputable def unionNerveIso {V : ι → Set X} (hfin : ∀ x, {i | x ∈ V i}.Finite)
    (hV : ∀ i, IsOpen (V i)) {n : ℕ}
    (h : ∀ J ∈ nerve V, (interSpace (X := TopCat.of X) V J).IsAcyclicUpTo R n) :
    ((TopCat.of (⋃ i, V i : Set X)).singularChains R).homology n ≅
      PreAbstractSimplicialComplex.homology (C := ModuleCat.{u} R) (ModuleCat.of R R)
        (nerve (restrictedCover V)) n :=
  (LinearEquiv.ofBijective (nerveComparison R (U := restrictedCover V) (fun x ↦ hfin x.val)
    (fun i ↦ (hV i).preimage continuous_subtypeVal) (iUnion_restrictedCover V) n)
    (nerveComparison_bijective R _ _ _ n fun J hJ ↦
      (h J (nerve_restrictedCover V ▸ hJ)).of_iso (interSpaceIso V hJ.1))).toModuleIso

/-- **The persistent nerve lemma for open covers.** Let `U t i` be open sets that grow with `t`,
such that every point lies in finitely many `U t i` for each `t`. If the nonempty intersections
`⋂_{i ∈ J} U t i` are acyclic up to degree `n`, then the singular homology of the unions and the
homology of the nerves are isomorphic persistence modules in degree `n`. -/
noncomputable def persistentNerveIso (U : T →o (ι → Set X)) (hfin : ∀ t x, {i | x ∈ U t i}.Finite)
    (hU : ∀ t i, IsOpen (U t i)) (n : ℕ)
    (h : ∀ t, ∀ J ∈ nerve (U t), (interSpace (X := TopCat.of X) (U t) J).IsAcyclicUpTo R n) :
    singularPersistentHomology R (coverUnion U) n ≅
      persistentHomology (ModuleCat.of R R) (openNerveFiltration U) n :=
  NatIso.ofComponents
    (fun t ↦ unionNerveIso R (hfin t) (hU t) (h t) ≪≫
      (homologyFunctor ι (ModuleCat.of R R) n).mapIso (eqToIso (nerve_restrictedCover (U t))))
    fun {s t} f ↦ by
      have hst : ∀ i, U s i ⊆ U t i := U.monotone (leOfHom f)
      have key := nerveComparison_naturality R (U := restrictedCover (U s))
        (U' := restrictedCover (U t)) (fun x ↦ hfin s x.val)
        (fun i ↦ (hU s i).preimage continuous_subtypeVal) (iUnion_restrictedCover (U s))
        (fun x ↦ hfin t x.val) (fun i ↦ (hU t i).preimage continuous_subtypeVal)
        (iUnion_restrictedCover (U t))
        ((Set.toTopCatFunctor X).map (homOfLE (Set.iUnion_mono hst))) (fun i x hx ↦ hst i hx) n
      have e : (singularPersistentHomology R (coverUnion U) n).map f ≫
          (unionNerveIso R (hfin t) (hU t) (h t)).hom =
          (unionNerveIso R (hfin s) (hU s) (h s)).hom ≫
            PreAbstractSimplicialComplex.homologyMap (ModuleCat.of R R)
              (nerve_le_of_mapsTo (f := (Set.toTopCatFunctor X).map
                (homOfLE (Set.iUnion_mono hst))) fun i x hx ↦ hst i hx) n :=
        ModuleCat.hom_ext (LinearMap.ext key)
      let G := homologyFunctor ι (ModuleCat.of R R) n
      have hle : nerve (restrictedCover (U s)) ≤ nerve (restrictedCover (U t)) := by
        rw [nerve_restrictedCover, nerve_restrictedCover]
        exact nerve_mono hst
      exact ((CommSq.mk e).vert_comp
        ⟨(G.map_comp (homOfLE hle) (eqToHom (nerve_restrictedCover (U t)))).symm.trans
          (G.map_comp (eqToHom (nerve_restrictedCover (U s))) (homOfLE (nerve_mono hst)))⟩).w

/-- **The persistent nerve lemma for convex sets.** The singular persistent homology of a growing
union of convex open sets in a normed space is the persistent homology of the nerves. -/
noncomputable def persistentNerveIsoOfConvex {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : T →o (ι → Set E)) (hfin : ∀ t x, {i | x ∈ U t i}.Finite) (hU : ∀ t i, IsOpen (U t i))
    (hconv : ∀ t i, Convex ℝ (U t i)) (n : ℕ) :
    singularPersistentHomology R (coverUnion U) n ≅
      persistentHomology (ModuleCat.of R R) (openNerveFiltration U) n :=
  persistentNerveIso R U hfin hU n fun t J hJ ↦ by
    have e : interSet (X := TopCat.of E) (U t) J = ⋂ i ∈ J, U t i := by
      ext x
      simp [interSet]
    have hc : Convex ℝ (interSet (X := TopCat.of E) (U t) J : Set E) := by
      rw [e]
      exact convex_iInter₂ fun i _ ↦ hconv t i
    have : ContractibleSpace (interSpace (X := TopCat.of E) (U t) J) :=
      hc.contractibleSpace hJ.2
    exact isAcyclicUpTo_of_contractible n

end PersistentNerve

/-! ### Unions of balls -/

section Balls

variable {ι E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ι → E)

/-- The open balls of radius `r` around the points of a cloud, as `r` grows. -/
def ballCover : ℝ →o (ι → Set E) :=
  ⟨fun r i ↦ Metric.ball (p i) r, fun _ _ h _ ↦ Metric.ball_subset_ball h⟩

/-- The union of the open balls of radius `r` around the points of a cloud. -/
def unionOfBalls : ℝ →o Set E := coverUnion (ballCover p)

/-- The union of the closed balls of radius `r` around the points of a cloud. -/
def unionOfClosedBalls : ℝ →o Set E :=
  ⟨fun r ↦ ⋃ i, Metric.closedBall (p i) r, fun _ _ h ↦ Set.iUnion_mono fun _ ↦
    Metric.closedBall_subset_closedBall h⟩

/-- The Čech filtration with open balls: a nonempty finite set of points is a face at scale `r` if
their open `r`-balls have a common point. -/
def PreAbstractSimplicialComplex.openCechFiltration : ℝ →o PreAbstractSimplicialComplex ι :=
  openNerveFiltration (ballCover p)

omit [NormedSpace ℝ E] in
theorem PreAbstractSimplicialComplex.mem_openCechFiltration {r : ℝ} {s : Finset ι} :
    s ∈ openCechFiltration p r ↔ s.Nonempty ∧ ∃ z, ∀ i ∈ s, dist (p i) z < r :=
  and_congr_right fun _ ↦ exists_congr fun _ ↦ forall₂_congr fun _ _ ↦ Metric.mem_ball'

omit [NormedSpace ℝ E] in
theorem PreAbstractSimplicialComplex.openCechFiltration_le (r : ℝ) :
    openCechFiltration p r ≤ cechFiltrationReal p r := fun _ hs ↦
  let ⟨h, z, hz⟩ := (mem_openCechFiltration p).1 hs
  ⟨h, z, fun i hi ↦ (hz i hi).le⟩

omit [NormedSpace ℝ E] in
theorem PreAbstractSimplicialComplex.cechFiltrationReal_le_openCechFiltration {r s : ℝ}
    (h : r < s) : cechFiltrationReal p r ≤ openCechFiltration p s := fun _ ⟨h', z, hz⟩ ↦
  (mem_openCechFiltration p).2 ⟨h', z, fun i hi ↦ (hz i hi).trans_lt h⟩

variable [LinearOrder ι]

/-- **The persistent homology of a union of balls is Čech persistence.** For a finite point cloud in
a normed space, the singular homology of the union of the open `r`-balls and the simplicial homology
of the Čech complex with open balls are isomorphic, compatibly for all scales `r`. -/
noncomputable def unionOfBallsIso [Finite ι] (R : Type u) [Ring R] (n : ℕ) :
    singularPersistentHomology R (unionOfBalls p) n ≅
      persistentHomology (ModuleCat.of R R) (openCechFiltration p) n :=
  persistentNerveIsoOfConvex R (ballCover p) (fun _ _ ↦ Set.toFinite _)
    (fun _ _ ↦ Metric.isOpen_ball) (fun _ _ ↦ convex_ball _ _) n

variable (R : Type u) [Ring R] (n : ℕ)

omit [NormedSpace ℝ E] in
theorem isInterleaved_openCech_cech {ε : ℝ≥0} (hε : 0 < ε) :
    IsInterleaved ε (persistentHomology (ModuleCat.of R R) (openCechFiltration p) n)
      (persistentHomology (ModuleCat.of R R) (cechFiltrationReal p) n) :=
  ⟨Interleaving.ofLE _ (fun r ↦ (openCechFiltration_le p r).trans
      ((cechFiltrationReal p).monotone (Real.le_shift ε r)))
    (fun r ↦ cechFiltrationReal_le_openCechFiltration p
      (lt_add_of_pos_right r (NNReal.coe_pos.2 hε))) n⟩

omit [NormedSpace ℝ E] in
/-- The Čech filtrations with open and with closed balls have interleaving distance `0`. -/
theorem interleavingDist_openCech_cech :
    interleavingDist (persistentHomology (ModuleCat.of R R) (openCechFiltration p) n)
      (persistentHomology (ModuleCat.of R R) (cechFiltrationReal p) n) = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]
  exact interleavingDist_le (isInterleaved_openCech_cech p R n hε)

omit [NormedSpace ℝ E] [LinearOrder ι] in
/-- Unions of open and of closed balls have interleaving distance `0`. -/
theorem interleavingDist_unionOfBalls_unionOfClosedBalls :
    interleavingDist (singularPersistentHomology R (unionOfBalls p) n)
      (singularPersistentHomology R (unionOfClosedBalls p) n) = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]
  exact interleavingDist_le ⟨singularInterleavingOfLE R
    (fun r ↦ Set.iUnion_mono fun i ↦ Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (Real.le_shift ε r)))
    (fun r ↦ Set.iUnion_mono fun i ↦ Metric.closedBall_subset_ball
      (lt_add_of_pos_right r (NNReal.coe_pos.2 hε))) n⟩

/-- **Unions of open balls and the Čech filtration.** The persistent homology of the union of the
open balls around a finite point cloud has distance `0` from Čech persistence. -/
theorem interleavingDist_unionOfBalls_cech [Finite ι] :
    interleavingDist (singularPersistentHomology R (unionOfBalls p) n)
      (persistentHomology (ModuleCat.of R R) (cechFiltrationReal p) n) = 0 := by
  rw [interleavingDist_congr (unionOfBallsIso p R n) (Iso.refl _)]
  exact interleavingDist_openCech_cech p R n

/-- **Unions of closed balls and the Čech filtration.** The persistent homology of the union of the
closed balls around a finite point cloud has distance `0` from Čech persistence. -/
theorem interleavingDist_unionOfClosedBalls_cech [Finite ι] :
    interleavingDist (singularPersistentHomology R (unionOfClosedBalls p) n)
      (persistentHomology (ModuleCat.of R R) (cechFiltrationReal p) n) = 0 := by
  refine le_antisymm ((interleavingDist_triangle _
    (singularPersistentHomology R (unionOfBalls p) n) _).trans_eq ?_) zero_le
  rw [interleavingDist_comm, interleavingDist_unionOfBalls_unionOfClosedBalls,
    interleavingDist_unionOfBalls_cech, add_zero]

/-- **Stability for unions of balls.** The persistent homology of the unions of balls around two
nonempty finite point clouds differs by at most the Hausdorff distance of the clouds. -/
theorem interleavingDist_unionOfBalls_le_hausdorffDist {κ : Type u} [LinearOrder κ] (q : κ → E)
    [Finite ι] [Finite κ] [Nonempty ι] [Nonempty κ] :
    interleavingDist (singularPersistentHomology R (unionOfBalls p) n)
      (singularPersistentHomology R (unionOfBalls q) n) ≤
        ENNReal.ofReal (Metric.hausdorffDist (Set.range p) (Set.range q)) := by
  have h₁ := interleavingDist_unionOfBalls_cech p R n
  have h₂ := interleavingDist_unionOfBalls_cech q R n
  rw [interleavingDist_comm] at h₂
  refine (interleavingDist_triangle _
    (persistentHomology (ModuleCat.of R R) (cechFiltrationReal p) n) _).trans ?_
  rw [h₁, zero_add]
  refine (interleavingDist_triangle _
    (persistentHomology (ModuleCat.of R R) (cechFiltrationReal q) n) _).trans ?_
  rw [h₂, add_zero]
  exact interleavingDist_cech_le_hausdorffDist p q R (Set.finite_range p).isCompact
    (Set.finite_range q).isCompact n

/-- **The barcode of a union of balls.** Over a field, the persistent homology of the union of the
open balls around a finite point cloud has a barcode with finitely many bars, and it is the barcode
of the Čech filtration with open balls. -/
theorem unionOfBalls_exists_barcodeDecomposition [Finite ι] (k : Type u) [Field k] :
    ∃ (κ : Type) (_ : Fintype κ)
      (D : BarcodeDecomposition κ (singularPersistentHomology k (unionOfBalls p) n)),
      D.barcode = persistenceBarcode k (openCechFiltration p) n := by
  obtain ⟨κ, hκ, ⟨D⟩⟩ := persistentHomology_exists_barcodeDecomposition k (openCechFiltration p) n
  have := Fintype.ofFinite κ
  exact ⟨κ, this, D.ofIso (unionOfBallsIso p k n).symm,
    (D.barcode_ofIso _).trans (barcode_eq_persistenceBarcode k D)⟩

end Balls
