/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.DiscreteMorseFunction
public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.Collapse
public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.MorseComplex
public import MathlibSimplicial.TDA.PersistenceBarcode

/-!
# Discrete Morse theory for filtrations

Discrete Morse theory reduces the size of a complex before computing its homology. This file shows
that it does the same for persistent homology (Mischaikow–Nanda). Let `V` be a gradient vector field
on a finite complex `K`, and let `F` be a filtration of `K` by subcomplexes. If both faces of every
pair of `V` enter the filtration at the same time, then `V` restricts to a gradient on every `F t`,
the Morse complexes of the restrictions form a filtered complex with the critical faces as basis,
and its persistent homology is the persistent homology of `F` (`persistentHomologyIsoMorse`). So
barcodes can be computed from critical faces alone.

The condition on `F` cannot be dropped: if `σ` enters before `τ`, the pair `(σ, τ)` may be
responsible for a bar between those two times.

Sublevel filtrations of discrete Morse functions satisfy the condition for the vector field of the
function itself (`IsDiscreteMorse.persistentHomologyIsoMorse`), and their persistent homology does
not change between critical values (`IsDiscreteMorse.isIso_persistentHomology_map`).

## Proof

Let `L ≤ L'` be two stages of the filtration, with restricted fields `V` and `V'`. Everything in the
construction of the Morse complex commutes with the inclusion of chains of `L` into chains of `L'`:
reading off coefficients at bottom faces, the chains on top faces, and hence the matching matrices
`A` and `A'` (`matchingMatrix_inclPairs`). So the inverses of these matrices commute with the
inclusion too, and so do the partial inverses of the boundary (`partialInverse_inclChains`). By
`MorseReduction.Compat`, the Morse complexes and the homotopy equivalences are then natural. The map
between Morse complexes is the obvious inclusion of critical faces.

## Main declarations

* `DiscreteVectorField.IsRestriction`: `V` is the restriction of `V'` to a compatible subcomplex.
* `DiscreteVectorField.compatMorseReduction`: naturality of the Morse reduction.
* `PreAbstractSimplicialComplex.filteredMorseComplex`,
  `PreAbstractSimplicialComplex.persistentHomologyIsoMorse`.
* `IsDiscreteMorse.persistentHomologyIsoMorse`, `IsDiscreteMorse.isIso_persistentHomology_map`.

## References

* K. Mischaikow, V. Nanda, *Morse theory for filtrations and efficient computation of persistent
  homology*, Discrete Comput. Geom. 50 (2013).
-/

@[expose] public section

open CategoryTheory Finset HomologicalComplex

universe u

namespace PreAbstractSimplicialComplex

variable {ι : Type u} {L L' : PreAbstractSimplicialComplex ι}

namespace DiscreteVectorField

/-- `V` is the restriction of `V'` to the subcomplex `L ≤ L'`, and `V'` is compatible with `L`: the
pairs of `V` are the pairs of `V'` whose bottom face is in `L`. -/
def IsRestriction (V : L.DiscreteVectorField) (V' : L'.DiscreteVectorField) : Prop :=
  ∀ p, p ∈ V.pairs ↔ p ∈ V'.pairs ∧ p.1 ∈ L

theorem IsCompatible.isRestriction {K : PreAbstractSimplicialComplex ι} {V : K.DiscreteVectorField}
    (hV : V.IsCompatible L) (hL : L ≤ L') :
    (V.restrict L).IsRestriction (V.restrict L') := fun p ↦ by
  rw [mem_pairs_restrict, mem_pairs_restrict]
  constructor
  · rintro ⟨hp, h₁, h₂⟩
    exact ⟨⟨hp, hL h₁, hL h₂⟩, h₁⟩
  · rintro ⟨⟨hp, -, -⟩, h₁⟩
    exact ⟨hp, h₁, hV p hp h₁⟩

namespace IsRestriction

variable {V : L.DiscreteVectorField} {V' : L'.DiscreteVectorField}

/-- The inclusion of the pairs of `V` into those of `V'`. -/
def pairMap (h : V.IsRestriction V') {n : ℕ} (p : V.pairsOfDim n) : V'.pairsOfDim n :=
  ⟨p.val, mem_filter.2 ⟨((h p.val).1 (mem_filter.1 p.property).1).1, (mem_filter.1 p.property).2⟩⟩

theorem isCritical_iff (h : V.IsRestriction V') (hL : L ≤ L') {s : Finset ι} (hs : s ∈ L) :
    V.IsCritical s ↔ V'.IsCritical s := by
  refine ⟨fun hc ↦ ⟨hL hs, ?_⟩, fun hc ↦ ⟨hs, ?_⟩⟩
  · rintro ⟨p, hp, hps⟩
    refine hc.2 ⟨p, (h p).2 ⟨hp, ?_⟩, hps⟩
    rcases hps with rfl | rfl
    · exact hs
    · exact L.mem_of_subset hs (V'.fst_subset_snd p hp) (L'.nonempty_of_mem (V'.fst_mem p hp))
  · rintro ⟨p, hp, hps⟩
    exact hc.2 ⟨p, ((h p).1 hp).1, hps⟩

/-- The inclusion of the critical faces of `V` into those of `V'`. -/
def critMap (h : V.IsRestriction V') (hL : L ≤ L') {n : ℕ} (s : V.CritFace n) : V'.CritFace n :=
  ⟨Set.inclusion (facesOfDim_mono hL n) s.val, (h.isCritical_iff hL s.property.1).1 s.property⟩

variable [LinearOrder ι] (R : Type u) [Ring R] (h : V.IsRestriction V') (hL : L ≤ L')

/-- The inclusion of chains on pairs. -/
noncomputable def inclPairs (n : ℕ) : (V.pairsOfDim n →₀ R) →ₗ[R] (V'.pairsOfDim n →₀ R) :=
  Finsupp.lmapDomain R R h.pairMap

/-- The inclusion of chains on critical faces. -/
noncomputable def inclCrit (n : ℕ) : (V.CritFace n →₀ R) →ₗ[R] (V'.CritFace n →₀ R) :=
  Finsupp.lmapDomain R R (h.critMap hL)

omit [LinearOrder ι] in
theorem inclPairs_single {n : ℕ} (p : V.pairsOfDim n) (r : R) :
    h.inclPairs R n (Finsupp.single p r) = Finsupp.single (h.pairMap p) r := by
  simp [inclPairs]

omit [LinearOrder ι] in
theorem inclCrit_single {n : ℕ} (s : V.CritFace n) (r : R) :
    h.inclCrit R hL n (Finsupp.single s r) = Finsupp.single (h.critMap hL s) r := by
  simp [inclCrit]

omit [LinearOrder ι] in
theorem topChain_inclPairs (n : ℕ) :
    V'.topChain R n ∘ₗ h.inclPairs R n = inclChains R hL (n + 1) ∘ₗ V.topChain R n := by
  refine Finsupp.lhom_ext fun p r ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, inclPairs_single, topChain_single,
    topChain_single, inclChains_single]
  rfl

omit [LinearOrder ι] in
theorem bottomCoeffs_inclChains (n : ℕ) :
    V'.bottomCoeffs R n ∘ₗ inclChains R hL n = h.inclPairs R n ∘ₗ V.bottomCoeffs R n := by
  refine Finsupp.lhom_ext fun s r ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, inclChains_single]
  by_cases hs : ∃ q, V.bottomFace q = s
  · obtain ⟨q, rfl⟩ := hs
    rw [bottomCoeffs_single_bottomFace, inclPairs_single]
    exact V'.bottomCoeffs_single_bottomFace R (h.pairMap q) r
  · rw [V.bottomCoeffs_single_of_forall_ne R (not_exists.1 hs), map_zero]
    refine V'.bottomCoeffs_single_of_forall_ne R (fun q hq ↦ hs ?_) r
    have hqs : q.val.1 = s.val := congrArg Subtype.val hq
    have hqV := (mem_filter.1 q.property)
    exact ⟨⟨q.val, mem_filter.2 ⟨(h q.val).2 ⟨hqV.1, hqs ▸ s.property.1⟩, hqV.2⟩⟩, Subtype.ext hqs⟩

include hL in
theorem matchingMatrix_inclPairs (n : ℕ) :
    V'.matchingMatrix R n ∘ₗ h.inclPairs R n = h.inclPairs R n ∘ₗ V.matchingMatrix R n := by
  refine LinearMap.ext fun x ↦ ?_
  have h₁ := LinearMap.congr_fun (h.topChain_inclPairs R hL n) x
  have h₂ := LinearMap.congr_fun (orientedBoundary_comp_inclChains R hL n) (V.topChain R n x)
  have h₃ := LinearMap.congr_fun (h.bottomCoeffs_inclChains R hL n)
    (L.orientedBoundary R n (V.topChain R n x))
  change V'.bottomCoeffs R n (L'.orientedBoundary R n
    ((V'.topChain R n ∘ₗ h.inclPairs R n) x)) = _
  rw [h₁]
  exact (congrArg (V'.bottomCoeffs R n) h₂).trans h₃

omit [LinearOrder ι] in
theorem critIncl_inclCrit (n : ℕ) :
    V'.critIncl R n ∘ₗ h.inclCrit R hL n = inclChains R hL n ∘ₗ V.critIncl R n := by
  refine Finsupp.lhom_ext fun s r ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, inclCrit_single, critIncl_single,
    critIncl_single, inclChains_single]
  rfl

omit [LinearOrder ι] in
theorem critProj_inclChains (n : ℕ) :
    V'.critProj R n ∘ₗ inclChains R hL n = h.inclCrit R hL n ∘ₗ V.critProj R n := by
  classical
  refine Finsupp.lhom_ext fun s r ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, inclChains_single]
  have key : ∀ {M : PreAbstractSimplicialComplex ι} (W : M.DiscreteVectorField)
      (t : M.facesOfDim n) (ht : W.IsCritical t.val),
      W.critProj R n (Finsupp.single t r) = Finsupp.single ⟨t, ht⟩ r := by
    intro M W t ht
    ext a
    simp only [critProj_apply, Finsupp.single_apply, Subtype.ext_iff]
  have key' : ∀ {M : PreAbstractSimplicialComplex ι} (W : M.DiscreteVectorField)
      (t : M.facesOfDim n) (_ : ¬ W.IsCritical t.val), W.critProj R n (Finsupp.single t r) = 0 := by
    intro M W t ht
    ext a
    rw [critProj_apply, Finsupp.single_eq_of_ne' (fun e : t = a.val ↦ ht (e ▸ a.property))]
    rfl
  by_cases hs : V.IsCritical s.val
  · rw [key V s hs, inclCrit_single]
    exact key V' _ ((h.isCritical_iff hL s.property.1).1 hs)
  · rw [key' V s hs, map_zero]
    exact key' V' _ (hs ∘ (h.isCritical_iff hL s.property.1).2)

variable [Finite ι] (hV : V.IsGradient) (hV' : V'.IsGradient)

include h in
/-- The partial inverses of the boundary are compatible with the inclusion. -/
theorem partialInverse_inclChains (n : ℕ) :
    V'.partialInverse R hV' n ∘ₗ inclChains R hL n =
      inclChains R hL (n + 1) ∘ₗ V.partialInverse R hV n := by
  refine LinearMap.ext fun x ↦ ?_
  have h₁ := LinearMap.congr_fun (h.bottomCoeffs_inclChains R hL n) x
  have h₂ : (matchingEquiv R hV' n).symm (h.inclPairs R n (V.bottomCoeffs R n x)) =
      h.inclPairs R n ((matchingEquiv R hV n).symm (V.bottomCoeffs R n x)) := by
    rw [LinearEquiv.symm_apply_eq]
    refine .trans ?_ (LinearMap.congr_fun (h.matchingMatrix_inclPairs R hL n)
      ((matchingEquiv R hV n).symm (V.bottomCoeffs R n x))).symm
    exact congrArg (h.inclPairs R n) ((matchingEquiv R hV n).apply_symm_apply _).symm
  have h₃ := LinearMap.congr_fun (h.topChain_inclPairs R hL n)
    ((matchingEquiv R hV n).symm (V.bottomCoeffs R n x))
  change V'.topChain R n ((matchingEquiv R hV' n).symm
    ((V'.bottomCoeffs R n ∘ₗ inclChains R hL n) x)) = _
  rw [h₁, LinearMap.comp_apply, h₂]
  exact h₃

/-- **The Morse reduction is natural**: the reductions for `V` and for `V'` are compatible with the
inclusion of the chains of `L` into those of `L'`. -/
noncomputable def compatMorseReduction :
    MorseReduction.Compat (morseReduction R hV) (morseReduction R hV')
      (orientedInclusion R hL) where
  crit n := ModuleCat.ofHom (h.inclCrit R hL n)
  incl_comm n := ModuleCat.hom_ext (h.critIncl_inclCrit R hL n).symm
  proj_comm n := ModuleCat.hom_ext (h.critProj_inclChains R hL n).symm
  hom_comm i j := by
    change morseHom R hV i j ≫ _ = _ ≫ morseHom R hV' i j
    by_cases hij : i + 1 = j
    · subst hij
      rw [morseHom_succ, morseHom_succ]
      exact ModuleCat.hom_ext (h.partialInverse_inclChains R hL hV hV' i).symm
    · rw [morseHom_eq_zero R hV hij, morseHom_eq_zero R hV' hij, Limits.zero_comp,
        Limits.comp_zero]

/-- The isomorphisms between the homology of a complex and that of its Morse complex are natural. -/
theorem homologyMap_homologyIsoMorse (n : ℕ) :
    PreAbstractSimplicialComplex.homologyMap (ModuleCat.of R R) hL n ≫
        (homologyIsoMorse R hV' n).hom =
      (homologyIsoMorse R hV n).hom ≫
        HomologicalComplex.homologyMap (h.compatMorseReduction R hL hV hV').morseMap n := by
  have h₁ := homologyMap_comp_homologyIsoOriented_hom R hL n
  have h₂ : HomologicalComplex.homologyMap (orientedInclusion R hL) n ≫
      HomologicalComplex.homologyMap (morseReduction R hV').toMorse n =
      HomologicalComplex.homologyMap (morseReduction R hV).toMorse n ≫
        HomologicalComplex.homologyMap (h.compatMorseReduction R hL hV hV').morseMap n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      MorseReduction.Compat.toMorse_morseMap]
  have e : ∀ {M : PreAbstractSimplicialComplex ι} {W : M.DiscreteVectorField}
      (hW : W.IsGradient), (homologyIsoMorse R hW n).hom = (M.homologyIsoOriented R n).hom ≫
        HomologicalComplex.homologyMap (morseReduction R hW).toMorse n := fun _ ↦ rfl
  rw [e, e]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm))

end IsRestriction

end DiscreteVectorField

/-! ### The filtered Morse complex -/

section Filtration

variable [LinearOrder ι] [Finite ι] (R : Type u) [Ring R] {T : Type*} [Preorder T]
  {K : PreAbstractSimplicialComplex ι} {V : K.DiscreteVectorField} (hV : V.IsGradient)
  (F : T →o PreAbstractSimplicialComplex ι) (hF : ∀ t, V.IsCompatible (F t))

/-- The **filtered Morse complex**: at time `t` the Morse complex of the restriction of `V` to
`F t`, which is free on the critical faces of `V` in `F t`. The structure maps are the inclusions of
critical faces. -/
noncomputable def filteredMorseComplex : T ⥤ ChainComplex (ModuleCat.{u} R) ℕ where
  obj t := DiscreteVectorField.morseComplex R (hV.restrict (F t))
  map {s t} g := (((hF s).isRestriction (F.monotone (leOfHom g))).compatMorseReduction R
    (F.monotone (leOfHom g)) (hV.restrict (F s)) (hV.restrict (F t))).morseMap
  map_id t := by
    ext n : 1
    refine ModuleCat.hom_ext (Finsupp.lhom_ext fun s r ↦ ?_)
    exact DiscreteVectorField.IsRestriction.inclCrit_single R _ _ s r
  map_comp {s t t'} g g' := by
    ext n : 1
    refine ModuleCat.hom_ext (Finsupp.lhom_ext fun a r ↦ ?_)
    have h := F.monotone (leOfHom g)
    have h' := F.monotone (leOfHom g')
    change ((hF s).isRestriction (h.trans h')).inclCrit R (h.trans h') n (Finsupp.single a r) =
      ((hF t).isRestriction h').inclCrit R h' n
        (((hF s).isRestriction h).inclCrit R h n (Finsupp.single a r))
    rw [DiscreteVectorField.IsRestriction.inclCrit_single,
      DiscreteVectorField.IsRestriction.inclCrit_single,
      DiscreteVectorField.IsRestriction.inclCrit_single]
    rfl

/-- **Persistent homology from critical faces** (Mischaikow–Nanda): if the faces of every pair of
the gradient `V` enter the filtration `F` at the same time, the persistent homology of `F` is the
homology of the filtered Morse complex. -/
noncomputable def persistentHomologyIsoMorse (n : ℕ) :
    persistentHomology (ModuleCat.of R R) F n ≅
      filteredMorseComplex R hV F hF ⋙ HomologicalComplex.homologyFunctor _ _ n :=
  NatIso.ofComponents
    (fun t ↦ DiscreteVectorField.homologyIsoMorse R (hV.restrict (F t)) n) fun {s t} g ↦ by
    exact ((hF s).isRestriction (F.monotone (leOfHom g))).homologyMap_homologyIsoMorse R _ _ _ n

/-- The barcode of a filtration can be read off the filtered Morse complex of a compatible
gradient. -/
theorem barcode_filteredMorseComplex {k : Type u} [Field k] {T : Type*} [LinearOrder T]
    {F : T →o PreAbstractSimplicialComplex ι} {hF : ∀ t, V.IsCompatible (F t)} {n : ℕ}
    {B : Type*} [Fintype B] (D : BarcodeDecomposition B
      (filteredMorseComplex k hV F hF ⋙ HomologicalComplex.homologyFunctor _ _ n)) :
    D.barcode = persistenceBarcode k F n :=
  barcode_eq_persistenceBarcode k (D.ofIso (persistentHomologyIsoMorse k hV F hF n).symm)

end Filtration

/-! ### Sublevel filtrations of discrete Morse functions -/

namespace IsDiscreteMorse

variable [LinearOrder ι] [Finite ι] (R : Type u) [Ring R] {α : Type*} [LinearOrder α]
  {K : PreAbstractSimplicialComplex ι} {f : Finset ι → α}

/-- The persistent homology of the sublevel filtration of a discrete Morse function is the homology
of the filtered Morse complex, whose generators are the critical faces, entering at their
values. -/
noncomputable def persistentHomologyIsoMorse (hf : K.IsDiscreteMorse f) (n : ℕ) :
    persistentHomology (ModuleCat.of R R) (K.morseFiltration f) n ≅
      filteredMorseComplex R hf.isGradient (K.morseFiltration f) hf.isCompatible_morseSublevel ⋙
        HomologicalComplex.homologyFunctor _ _ n :=
  PreAbstractSimplicialComplex.persistentHomologyIsoMorse R hf.isGradient _ _ n

/-- Persistent homology of the sublevel filtration of a discrete Morse function does not change
between critical values. -/
theorem isIso_persistentHomology_map (hf : K.IsDiscreteMorse f) {a b : α} (hab : a ≤ b)
    (h : ∀ s, hf.vectorField.IsCritical s → f s ∉ Set.Ioc a b) (n : ℕ) :
    IsIso ((persistentHomology (ModuleCat.of R R) (K.morseFiltration f) n).map (homOfLE hab)) :=
  (hf.collapsesTo_morseSublevel hab h).isIso_homologyMap R n

end IsDiscreteMorse

end PreAbstractSimplicialComplex
