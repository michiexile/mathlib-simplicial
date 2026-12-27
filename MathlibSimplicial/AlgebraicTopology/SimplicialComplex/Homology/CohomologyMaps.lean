/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.CupProduct
public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.Subdivision
public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.VertexOrder
public import MathlibSimplicial.AlgebraicTopology.SimplicialSet.CohomologyComparison

/-!
# Maps in simplicial cohomology

The theorems about homology in this library are proved by constructing chain maps and chain
homotopies between oriented chain complexes, mostly with acyclic carriers. A chain map
`C(K) → C(L)` also induces a map `Hⁿ(L; R) → Hⁿ(K; R)` in cohomology, in the other direction, and
chain homotopic maps induce the same one. So every one of those theorems has a counterpart in
cohomology, for any commutative coefficient ring, and no new geometric input is needed. This file
collects them:

* a simplicial map `f : K →ˢ L` between complexes on any two vertex types induces
  `f.cohomologyMap : Hⁿ(L; R) → Hⁿ(K; R)`. This is functorial, extends the restriction maps for
  inclusions, and contiguous maps induce the same map;
* cohomology does not depend on the order of the vertices;
* barycentric subdivision does not change cohomology.

The nerve lemma for cohomology is in `TDA/NerveLemmaCohomology.lean`.

`K.Cohomology R n` consists of functions on ordered simplices, possibly with repeated vertices. The
transport to oriented chains is `PreAbstractSimplicialComplex.cohomologyEquivOriented`. All maps are
defined by `PreAbstractSimplicialComplex.Cohomology.ofChainMap`, which turns a chain map between
oriented chain complexes into a map in cohomology.

## Main declarations

* `PreAbstractSimplicialComplex.cohomologyEquivOriented`.
* `PreAbstractSimplicialComplex.Cohomology.ofChainMap`,
  `PreAbstractSimplicialComplex.Cohomology.equivOfHomotopyEquiv`.
* `PreAbstractSimplicialComplex.SimplicialMap.cohomologyMap` with
  `PreAbstractSimplicialComplex.SimplicialMap.cohomologyMap_id`,
  `PreAbstractSimplicialComplex.SimplicialMap.cohomologyMap_comp`,
  `PreAbstractSimplicialComplex.SimplicialMap.Contiguous.cohomologyMap_eq`.
* `PreAbstractSimplicialComplex.cohomologyEquivOfLinearOrder`.
* `PreAbstractSimplicialComplex.cohomologyEquivBarycentricSubdivision`.
-/

@[expose] public section

open CategoryTheory Finset

universe u

namespace PreAbstractSimplicialComplex

variable {ι κ μ : Type u}

section Ordered

variable [LinearOrder ι] [LinearOrder κ] [LinearOrder μ]

/-- The simplicial chains of `K` are chain homotopy equivalent to its oriented chains. -/
noncomputable def homotopyEquivOriented (R : Type u) [Ring R]
    (K : PreAbstractSimplicialComplex ι) :
    HomotopyEquiv (K.toSSet.chainComplex (ModuleCat.of R R)) (K.orientedChainComplex R) :=
  (K.toSSet.homotopyEquivNormalizedChainComplex (ModuleCat.of R R)).trans
    (HomotopyEquiv.ofIso (K.orientedIso R))

theorem homotopyEquivOriented_hom_naturality (R : Type u) [Ring R]
    {K L : PreAbstractSimplicialComplex ι} (h : K ≤ L) :
    SSet.chainComplexMap (toSSetMap h) (ModuleCat.of R R) ≫ (homotopyEquivOriented R L).hom =
      (homotopyEquivOriented R K).hom ≫ orientedInclusion R h := by
  change _ ≫ L.toSSet.toNormalizedChainComplex _ ≫ (L.orientedIso R).hom =
    (K.toSSet.toNormalizedChainComplex _ ≫ (K.orientedIso R).hom) ≫ _
  rw [Category.assoc, ← normalizedChainComplexMap_comp_orientedIso_hom,
    ← SSet.toNormalizedChainComplex_normalizedChainComplexMap_assoc]

variable (R : Type u) [CommRing R]

/-- The cohomology of `K` computed with oriented chains. -/
noncomputable def cohomologyEquivOriented (K : PreAbstractSimplicialComplex ι) (n : ℕ) :
    K.Cohomology R n ≃ₗ[R]
      ChainComplex.HomCohomology R (K.orientedChainComplex R) (ModuleCat.of R R) n :=
  SSet.Cohomology.equivHomCohomology K.toSSet R n ≪≫ₗ
    (ChainComplex.HomCohomology.equivOfHomotopyEquiv R (homotopyEquivOriented R K) _ n).symm

namespace Cohomology

variable {R} {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
  {M : PreAbstractSimplicialComplex μ}

/-- The map in cohomology induced by a chain map between oriented chain complexes. -/
noncomputable def ofChainMap (f : K.orientedChainComplex R ⟶ L.orientedChainComplex R) (n : ℕ) :
    L.Cohomology R n →ₗ[R] K.Cohomology R n :=
  (cohomologyEquivOriented R K n).symm.toLinearMap ∘ₗ
    ChainComplex.HomCohomology.map R f (ModuleCat.of R R) n ∘ₗ
      (cohomologyEquivOriented R L n).toLinearMap

theorem cohomologyEquivOriented_ofChainMap
    (f : K.orientedChainComplex R ⟶ L.orientedChainComplex R) {n : ℕ} (a : L.Cohomology R n) :
    cohomologyEquivOriented R K n (ofChainMap f n a) =
      ChainComplex.HomCohomology.map R f _ n (cohomologyEquivOriented R L n a) :=
  LinearEquiv.apply_symm_apply _ _

@[simp]
theorem ofChainMap_id (n : ℕ) : ofChainMap (𝟙 (K.orientedChainComplex R)) n = LinearMap.id := by
  refine LinearMap.ext fun a ↦ (cohomologyEquivOriented R K n).injective ?_
  rw [cohomologyEquivOriented_ofChainMap, ChainComplex.HomCohomology.map_id]
  rfl

theorem ofChainMap_comp (f : K.orientedChainComplex R ⟶ L.orientedChainComplex R)
    (g : L.orientedChainComplex R ⟶ M.orientedChainComplex R) (n : ℕ) :
    ofChainMap (f ≫ g) n = ofChainMap f n ∘ₗ ofChainMap g n := by
  refine LinearMap.ext fun a ↦ (cohomologyEquivOriented R K n).injective ?_
  rw [LinearMap.comp_apply]
  simp only [cohomologyEquivOriented_ofChainMap, ChainComplex.HomCohomology.map_comp,
    LinearMap.comp_apply]

/-- Chain homotopic maps induce the same map in cohomology. -/
theorem ofChainMap_eq_of_homotopy {f g : K.orientedChainComplex R ⟶ L.orientedChainComplex R}
    (h : Homotopy f g) (n : ℕ) : ofChainMap f n = ofChainMap g n := by
  rw [ofChainMap, ofChainMap, ChainComplex.HomCohomology.map_eq_of_homotopy R h]

/-- A chain homotopy equivalence of oriented chain complexes induces an isomorphism in
cohomology. -/
noncomputable def equivOfHomotopyEquiv
    (e : HomotopyEquiv (K.orientedChainComplex R) (L.orientedChainComplex R)) (n : ℕ) :
    L.Cohomology R n ≃ₗ[R] K.Cohomology R n :=
  LinearEquiv.ofLinearMap (ofChainMap e.hom n) (ofChainMap e.inv n)
    (by rw [← ofChainMap_comp, ofChainMap_eq_of_homotopy e.homotopyHomInvId, ofChainMap_id])
    (by rw [← ofChainMap_comp, ofChainMap_eq_of_homotopy e.homotopyInvHomId, ofChainMap_id])

@[simp]
theorem equivOfHomotopyEquiv_apply
    (e : HomotopyEquiv (K.orientedChainComplex R) (L.orientedChainComplex R)) {n : ℕ}
    (a : L.Cohomology R n) : equivOfHomotopyEquiv e n a = ofChainMap e.hom n a := rfl

/-- The inclusion of oriented chains induces the restriction map. -/
theorem ofChainMap_orientedInclusion {K L : PreAbstractSimplicialComplex ι} (h : K ≤ L) (n : ℕ) :
    ofChainMap (orientedInclusion R h) n = restrict R h n := by
  refine LinearMap.ext fun a ↦ ?_
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  apply (ChainComplex.HomCohomology.equivOfHomotopyEquiv R
    (homotopyEquivOriented R K) _ n).injective
  change ChainComplex.HomCohomology.map R _ _ n (ChainComplex.HomCohomology.map R _ _ n
      ((ChainComplex.HomCohomology.equivOfHomotopyEquiv R (homotopyEquivOriented R L) _ n).symm
        (SSet.Cohomology.equivHomCohomology L.toSSet R n a))) =
    (ChainComplex.HomCohomology.equivOfHomotopyEquiv R (homotopyEquivOriented R K) _ n)
      ((ChainComplex.HomCohomology.equivOfHomotopyEquiv R (homotopyEquivOriented R K) _ n).symm
        (SSet.Cohomology.equivHomCohomology K.toSSet R n (restrict R h n a)))
  rw [LinearEquiv.apply_symm_apply, ← LinearMap.comp_apply, ← ChainComplex.HomCohomology.map_comp,
    ← homotopyEquivOriented_hom_naturality, ChainComplex.HomCohomology.map_comp,
    LinearMap.comp_apply, ← ChainComplex.HomCohomology.equivOfHomotopyEquiv_apply,
    LinearEquiv.apply_symm_apply]
  exact (SSet.Cohomology.equivHomCohomology_map R (toSSetMap h) a).symm

/-- Maps in cohomology given by acyclic carriers are compatible with restriction, as long as one
acyclic carrier contains both carriers. -/
theorem ofChainMap_restrict {K K' : PreAbstractSimplicialComplex ι}
    {L L' : PreAbstractSimplicialComplex κ} (Φ : AcyclicCarrier R K L) (Φ' : AcyclicCarrier R K' L')
    (hK : K ≤ K') (hL : L ≤ L') (Θ : AcyclicCarrier R K L') (hΦ : ∀ s ∈ K, Φ s ≤ Θ s)
    (hΦ' : ∀ s ∈ K, Φ' s ≤ Θ s) {n : ℕ} (a : L'.Cohomology R n) :
    ofChainMap Φ.chainMap n (restrict R hL n a) = restrict R hK n (ofChainMap Φ'.chainMap n a) := by
  rw [← ofChainMap_orientedInclusion, ← ofChainMap_orientedInclusion, ← LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← ofChainMap_comp, ← ofChainMap_comp,
    ofChainMap_eq_of_homotopy (AcyclicCarrier.homotopyNaturality R Φ Φ' hK hL Θ hΦ hΦ')]

end Cohomology

/-! ### Simplicial maps -/

namespace SimplicialMap

variable {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
  {M : PreAbstractSimplicialComplex μ}

/-- The map in cohomology induced by a simplicial map. It goes in the opposite direction. -/
noncomputable def cohomologyMap (f : K →ˢ L) (n : ℕ) : L.Cohomology R n →ₗ[R] K.Cohomology R n :=
  Cohomology.ofChainMap (f.imageCarrier R).chainMap n

/-- **Contiguous simplicial maps induce the same map in cohomology.** -/
theorem Contiguous.cohomologyMap_eq {f g : K →ˢ L} (h : Contiguous f g) (n : ℕ) :
    f.cohomologyMap R n = g.cohomologyMap R n :=
  Cohomology.ofChainMap_eq_of_homotopy (h.homotopy R) n

/-- For an inclusion of complexes on the same vertex type, the induced map is restriction. -/
theorem cohomologyMap_ofLE {K L : PreAbstractSimplicialComplex ι} (h : K ≤ L) (n : ℕ) :
    (ofLE h).cohomologyMap R n = Cohomology.restrict R h n :=
  (Cohomology.ofChainMap_eq_of_homotopy (homotopyOfLE R h) n).trans
    (Cohomology.ofChainMap_orientedInclusion h n)

@[simp]
theorem cohomologyMap_id (n : ℕ) : (SimplicialMap.id K).cohomologyMap R n = LinearMap.id :=
  (cohomologyMap_ofLE R (le_refl K) n).trans (Cohomology.restrict_refl n)

/-- Cohomology is contravariantly functorial for simplicial maps. -/
theorem cohomologyMap_comp (g : L →ˢ M) (f : K →ˢ L) (n : ℕ) :
    (g.comp f).cohomologyMap R n = f.cohomologyMap R n ∘ₗ g.cohomologyMap R n :=
  (Cohomology.ofChainMap_eq_of_homotopy (homotopyComp R g f) n).trans
    (Cohomology.ofChainMap_comp _ _ n)

/-- Mutually inverse simplicial maps induce an isomorphism in cohomology. -/
noncomputable def cohomologyEquiv (f : K →ˢ L) (g : L →ˢ K) (hgf : g.comp f = SimplicialMap.id K)
    (hfg : f.comp g = SimplicialMap.id L) (n : ℕ) : L.Cohomology R n ≃ₗ[R] K.Cohomology R n :=
  LinearEquiv.ofLinearMap (f.cohomologyMap R n) (g.cohomologyMap R n)
    (by rw [← cohomologyMap_comp, hgf, cohomologyMap_id])
    (by rw [← cohomologyMap_comp, hfg, cohomologyMap_id])

end SimplicialMap

/-! ### Subdivision -/

/-- **Barycentric subdivision does not change cohomology.** -/
noncomputable def cohomologyEquivBarycentricSubdivision (K : PreAbstractSimplicialComplex ι)
    (n : ℕ) : K.barycentricSubdivision.Cohomology R n ≃ₗ[R] K.Cohomology R n :=
  Cohomology.equivOfHomotopyEquiv (K.homotopyEquivBarycentricSubdivision R) n

/-- The isomorphism `Hⁿ(sd K) ≃ Hⁿ(K)` is compatible with restriction to subcomplexes. -/
theorem cohomologyEquivBarycentricSubdivision_restrict {K K' : PreAbstractSimplicialComplex ι}
    (h : K ≤ K') (n : ℕ) (a : K'.barycentricSubdivision.Cohomology R n) :
    cohomologyEquivBarycentricSubdivision R K n
        (Cohomology.restrict R (barycentricSubdivision_mono h) n a) =
      Cohomology.restrict R h n (cohomologyEquivBarycentricSubdivision R K' n a) :=
  Cohomology.ofChainMap_restrict (toSubdivisionCarrier K R) (toSubdivisionCarrier K' R) h
    (barycentricSubdivision_mono h) ((toSubdivisionCarrier K' R).restrict R h) (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ le_rfl) a

end Ordered

/-! ### Independence of the vertex order -/

/-- The cohomology of `K` computed with the linear order `o` on the vertices. -/
noncomputable abbrev cohomologyWith (R : Type u) [CommRing R] (o : LinearOrder ι)
    (K : PreAbstractSimplicialComplex ι) (n : ℕ) : Type u :=
  K.Cohomology R n

/-- **Cohomology does not depend on the vertex order.** -/
noncomputable def cohomologyEquivOfLinearOrder (R : Type u) [CommRing R] (o₁ o₂ : LinearOrder ι)
    (K : PreAbstractSimplicialComplex ι) (n : ℕ) :
    cohomologyWith R o₁ K n ≃ₗ[R] cohomologyWith R o₂ K n :=
  @SimplicialMap.cohomologyEquiv ι ι o₂ o₁ R _ K K (SimplicialMap.id K) (SimplicialMap.id K)
    rfl rfl n

end PreAbstractSimplicialComplex
