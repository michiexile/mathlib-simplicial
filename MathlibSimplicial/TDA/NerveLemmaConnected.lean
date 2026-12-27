/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.LabelledNerve
public import MathlibSimplicial.TDA.NerveLemma

/-!
# The nerve lemma with highly connected intersections

The nerve lemma of `NerveLemma.lean` asks all intersections of the cover to be acyclic. If one only
wants homology in degree `n`, it is enough that the intersections have vanishing reduced homology in
degrees up to `n` (`nerveLemmaUpTo`). This is useful in practice, because Rips and Čech complexes
are usually built only up to some dimension, and because low-degree connectivity is easier to check.
For example, for `n = 0` it says that `K` and the nerve have the same number of components as soon
as the nonempty intersections are connected.

The comparison map is natural in the cover, without any hypothesis on the intersections
(`coverNerveMap_naturality`).

The file is an application of the nerve lemma for labelled chain complexes (`LabelledNerve.lean`):
the label of a face is the set of members of the cover that contain it. The version for open covers
of topological spaces is `TopCat.nerveComparison_bijective`.

## Main declarations

* `PreAbstractSimplicialComplex.IsAcyclicUpTo`: vanishing reduced homology in low degrees.
* `PreAbstractSimplicialComplex.coverNerveMap`,
  `PreAbstractSimplicialComplex.coverNerveMap_naturality`.
* `PreAbstractSimplicialComplex.nerveLemmaUpTo`.

## References

* A. Björner, *Topological methods*, in Handbook of Combinatorics (1995), Theorem 10.6. The
  statement there is stronger for intersections of many sets, see `SingularHomology/Nerve.lean`.
-/

@[expose] public section

open CategoryTheory Finset

universe u

namespace PreAbstractSimplicialComplex

variable {ι I : Type u} [LinearOrder ι] [LinearOrder I] [Fintype I] (R : Type u) [Ring R]

/-- Every reduced cycle of degree at most `n` is a boundary. -/
def IsAcyclicUpTo (M : PreAbstractSimplicialComplex ι) (n : ℕ) : Prop :=
  ∀ k ≤ n, ∀ c, M.IsReducedCycle R k c → ∃ b, M.orientedBoundary R k b = c

theorem IsAcyclicIn.isAcyclicUpTo {M : PreAbstractSimplicialComplex ι} (h : IsAcyclicIn R M M)
    (n : ℕ) : M.IsAcyclicUpTo R n := fun k _ c hc ↦
  (h.exists_boundary k c (mem_chainsIn_self R c) hc).imp fun _ hb ↦ hb.2

variable {U : I → PreAbstractSimplicialComplex ι} {K : PreAbstractSimplicialComplex ι}
  (hcov : ∀ s ∈ K, ∃ i, s ∈ U i)

/-- The labelling of the faces of `K` by the members of the cover that contain them. -/
noncomputable def coverLabelling :
    ChainComplex.NerveLabelling (K.orientedBasis R) (K.orientedAugmentation R) (coverNerve U) where
  label _ s := coverIndex U s.val
  label_mem _ s := coverIndex_mem_coverNerve hcov s.property.1
  boundary_mem _ s := orientedBasis_boundary_mem s fun t ht ↦
    coverIndex_anti (K.nonempty_of_mem t.property.1) ht
  augmentation_basis s := by
    rw [orientedBasis_apply]
    exact augmentation_single K R s 1
  augmentation_boundary c := augmentation_orientedBoundary K R c

/-- The comparison map from the homology of `K` to the homology of the nerve of a cover. -/
noncomputable def coverNerveMap (n : ℕ) :
    PreAbstractSimplicialComplex.homology (C := ModuleCat.{u} R) (ModuleCat.of R R) K n ⟶
      PreAbstractSimplicialComplex.homology (C := ModuleCat.{u} R) (ModuleCat.of R R)
        (coverNerve U) n :=
  (K.homologyIsoOriented R n).hom ≫ ModuleCat.ofHom ((coverLabelling R hcov).toNerve n)

omit [LinearOrder I] in
variable {R} in
/-- The piece over `J` consists of the chains of the intersection of the `U i`, `i ∈ J`. -/
theorem coverLabelling_piece (J : Finset I) (k : ℕ) :
    (coverLabelling R hcov).piece J k = K.orientedChainsIn R (coverInter U J) k := by
  have e : (K.orientedBasis R k : K.facesOfDim k → (K.orientedChainComplex R).X k) =
      fun s ↦ (Finsupp.single s 1 : K.facesOfDim k →₀ R) :=
    funext fun s ↦ K.orientedBasis_apply R s
  rw [ChainComplex.NerveLabelling.piece, e]
  refine Eq.trans (congrArg _ ?_) (Finsupp.supported_eq_span_single R {t : K.facesOfDim k |
    t.val ∈ coverInter U J}).symm
  congr 1
  ext s
  exact ⟨fun h ↦ ⟨K.nonempty_of_mem s.property.1, fun i hi ↦ mem_coverIndex.1 (h hi)⟩,
    fun h i hi ↦ mem_coverIndex.2 (h.2 i hi)⟩

/-- **The nerve lemma with highly connected intersections.** If `K` is covered by finitely many
subcomplexes `U i` whose nonempty intersections have vanishing reduced homology in degrees up to
`n`, then `K` and the nerve of the cover have isomorphic homology in degree `n`. -/
theorem isIso_coverNerveMap (hle : ∀ i, U i ≤ K) (n : ℕ)
    (h : ∀ J ∈ coverNerve U, (coverInter U J).IsAcyclicUpTo R n) :
    IsIso (coverNerveMap R hcov n) := by
  have : IsIso (ModuleCat.ofHom ((coverLabelling R hcov).toNerve n)) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ((coverLabelling R hcov).toNerve_bijective n
      (fun J hJ ↦ ?_) fun J hJ k hk ↦ ?_)
    · obtain ⟨⟨i, hi⟩, s, ⟨v, hv⟩, hs⟩ := hJ
      have hv' : ∀ i ∈ J, {v} ∈ U i := fun i hi ↦ singleton_mem_of_mem (hs i hi) hv
      let t : K.facesOfDim 0 := ⟨{v}, hle i (hv' i hi), card_singleton v⟩
      exact ⟨K.orientedBasis R 0 t, (coverLabelling R hcov).basis_mem_piece
        fun i hi ↦ mem_coverIndex.2 (hv' i hi), (coverLabelling R hcov).augmentation_basis t⟩
    · intro z hz hz'
      rw [coverLabelling_piece hcov J] at hz ⊢
      refine exists_boundary_of_le R (coverInter_le hle hJ.1) (h J hJ k hk) hz ?_
      cases k with
      | zero => exact hz'
      | succ k => exact hz'
  rw [coverNerveMap]
  infer_instance

/-- The nerve lemma with highly connected intersections, as an isomorphism. -/
noncomputable def nerveLemmaUpTo (hle : ∀ i, U i ≤ K) (n : ℕ)
    (h : ∀ J ∈ coverNerve U, (coverInter U J).IsAcyclicUpTo R n) :
    PreAbstractSimplicialComplex.homology (C := ModuleCat.{u} R) (ModuleCat.of R R) K n ≅
      PreAbstractSimplicialComplex.homology (C := ModuleCat.{u} R) (ModuleCat.of R R)
        (coverNerve U) n :=
  have := isIso_coverNerveMap R hcov hle n h
  asIso (coverNerveMap R hcov n)

/-- The comparison map with the nerve is natural for nested covers. No acyclicity is needed. -/
theorem coverNerveMap_naturality {U' : I → PreAbstractSimplicialComplex ι}
    {K' : PreAbstractSimplicialComplex ι} (hcov' : ∀ s ∈ K', ∃ i, s ∈ U' i) (hKK' : K ≤ K')
    (hUU' : ∀ i, U i ≤ U' i) (n : ℕ) :
    PreAbstractSimplicialComplex.homologyMap (ModuleCat.of R R) hKK' n ≫ coverNerveMap R hcov' n =
      coverNerveMap R hcov n ≫
        PreAbstractSimplicialComplex.homologyMap (ModuleCat.of R R) (coverNerve_mono hUU') n := by
  have key := (coverLabelling R hcov).toNerve_naturality (coverLabelling R hcov')
    (orientedInclusion R hKK') (coverNerve_mono hUU')
    (fun k s ↦ Submodule.subset_span ⟨Set.inclusion (facesOfDim_mono hKK' k) s,
      fun i hi ↦ mem_coverIndex.2 (hUU' i (mem_coverIndex.1 hi)), ?_⟩)
    (fun x ↦ LinearMap.congr_fun (augmentation_comp_inclChains R hKK') x) n
  · have e : HomologicalComplex.homologyMap (orientedInclusion R hKK') n ≫
        ModuleCat.ofHom ((coverLabelling R hcov').toNerve n) =
        ModuleCat.ofHom ((coverLabelling R hcov).toNerve n) ≫
          PreAbstractSimplicialComplex.homologyMap (ModuleCat.of R R) (coverNerve_mono hUU') n :=
      ModuleCat.hom_ext (LinearMap.ext key)
    exact ((CommSq.mk (homologyMap_comp_homologyIsoOriented_hom R hKK' n)).vert_comp ⟨e⟩).w
  · rw [orientedBasis_apply, orientedBasis_apply]
    exact (inclChains_single R hKK' s 1).symm

end PreAbstractSimplicialComplex
