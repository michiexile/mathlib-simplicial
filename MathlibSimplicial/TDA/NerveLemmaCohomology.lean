/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.CohomologyMaps
public import MathlibSimplicial.TDA.NerveLemma

/-!
# The nerve lemma for cohomology

Let `U i` be a finite family of subcomplexes covering `K`, all of whose nonempty intersections are
acyclic. The proof of the nerve lemma in `NerveLemma.lean` constructs a chain homotopy equivalence
between the chains of `K` and those of the nerve, so the nerve lemma also holds for cohomology with
coefficients in any commutative ring
(`PreAbstractSimplicialComplex.nerveLemmaCohomology`).

The isomorphism is compatible with restriction to a smaller complex with a smaller cover
(`PreAbstractSimplicialComplex.nerveLemmaCohomology_restrict`), which is the persistent version for
cohomology.

## Main declarations

* `PreAbstractSimplicialComplex.nerveLemmaCohomology`: `Hⁿ(N(U); R) ≃ Hⁿ(K; R)`.
* `PreAbstractSimplicialComplex.nerveLemmaCohomology_restrict`.
-/

@[expose] public section

open CategoryTheory Finset

universe u

namespace PreAbstractSimplicialComplex

variable {ι I : Type u} [LinearOrder ι] [LinearOrder I] [Fintype I]
  {U : I → PreAbstractSimplicialComplex ι} {K : PreAbstractSimplicialComplex ι}

/-- **The nerve lemma for cohomology.** If the subcomplexes `U i` cover `K` and all their nonempty
intersections are acyclic, the nerve of the cover and `K` have isomorphic cohomology. -/
noncomputable def nerveLemmaCohomology (hle : ∀ i, U i ≤ K) (hcov : ∀ s ∈ K, ∃ i, s ∈ U i)
    (R : Type u) [CommRing R]
    (hacyc : ∀ J ∈ coverNerve U, IsAcyclicIn R (coverInter U J) (coverInter U J)) (n : ℕ) :
    (coverNerve U).Cohomology R n ≃ₗ[R] K.Cohomology R n :=
  (cohomologyEquivBarycentricSubdivision R (coverNerve U) n).symm ≪≫ₗ
    (Cohomology.equivOfHomotopyEquiv (nerveHomotopyEquivSubdivision hle hcov R hacyc) n) ≪≫ₗ
    cohomologyEquivBarycentricSubdivision R K n

/-- **The persistent nerve lemma for cohomology**: for `K ≤ K'` with covers `U i ≤ U' i`, the nerve
isomorphisms are compatible with the restriction maps. -/
theorem nerveLemmaCohomology_restrict {U' : I → PreAbstractSimplicialComplex ι}
    (hUU' : ∀ i, U i ≤ U' i) {K' : PreAbstractSimplicialComplex ι} (hKK' : K ≤ K')
    (hle : ∀ i, U i ≤ K) (hcov : ∀ s ∈ K, ∃ i, s ∈ U i)
    (hle' : ∀ i, U' i ≤ K') (hcov' : ∀ s ∈ K', ∃ i, s ∈ U' i) (R : Type u) [CommRing R]
    (hacyc : ∀ J ∈ coverNerve U, IsAcyclicIn R (coverInter U J) (coverInter U J))
    (hacyc' : ∀ J ∈ coverNerve U', IsAcyclicIn R (coverInter U' J) (coverInter U' J)) (n : ℕ)
    (a : (coverNerve U').Cohomology R n) :
    nerveLemmaCohomology hle hcov R hacyc n (Cohomology.restrict R (coverNerve_mono hUU') n a) =
      Cohomology.restrict R hKK' n (nerveLemmaCohomology hle' hcov' R hacyc' n a) := by
  have h₁ : (cohomologyEquivBarycentricSubdivision R (coverNerve U) n).symm
      (Cohomology.restrict R (coverNerve_mono hUU') n a) =
      Cohomology.restrict R (barycentricSubdivision_mono (coverNerve_mono hUU')) n
        ((cohomologyEquivBarycentricSubdivision R (coverNerve U') n).symm a) := by
    rw [LinearEquiv.symm_apply_eq, cohomologyEquivBarycentricSubdivision_restrict,
      LinearEquiv.apply_symm_apply]
  have h₂ := Cohomology.ofChainMap_restrict (toNerveCarrier hcov R) (toNerveCarrier hcov' R)
    (barycentricSubdivision_mono hKK') (barycentricSubdivision_mono (coverNerve_mono hUU'))
    (nerveComparisonCarrier hUU' hcov R)
    (toNerveCarrier_le_nerveComparisonCarrier hUU' hcov R)
    (toNerveCarrier_le_nerveComparisonCarrier' hUU' hKK' hcov hcov' R)
    ((cohomologyEquivBarycentricSubdivision R (coverNerve U') n).symm a)
  simp only [nerveLemmaCohomology, LinearEquiv.trans_apply]
  rw [h₁]
  exact (congrArg _ h₂).trans (cohomologyEquivBarycentricSubdivision_restrict R hKK' n _)

end PreAbstractSimplicialComplex
