/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.Algebra.Homology.CycleClass
public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.AcyclicSubcomplex

/-!
# Chains in an ambient module

The oriented chains of `K` are functions on the *subtype* of faces of `K`. When we compare many
complexes on the same vertices, as in a filtration, every inclusion then becomes a map between
different types. It is more convenient to see all chains as elements of one module, the formal
linear combinations `Finset ι →₀ R` of finite sets of vertices. This file describes the homology of
`K` in these terms:

* the boundary of a finite set is defined whether or not it is a face (`ambientBoundary`);
* the `n`-chains of `K` are the combinations supported on `n`-faces of `K`, and
  `K.ambientCycles R n` are those with boundary zero;
* every cycle has a class in `K.homology`, every homology class arises, a class is zero if and only
  if the cycle is the boundary of an `(n + 1)`-chain of `K`, and the map induced by `K ≤ L` sends
  the class of `z` to the class of the same `z`.

This is the description of simplicial homology in most textbooks on computational topology.

## Main declarations

* `Finset.ambientBoundary`
* `PreAbstractSimplicialComplex.ambientCycles`, `PreAbstractSimplicialComplex.ambientClass`
* `PreAbstractSimplicialComplex.ambientClass_surjective`,
  `PreAbstractSimplicialComplex.ambientClass_eq_zero_iff`,
  `PreAbstractSimplicialComplex.homologyMap_ambientClass`
-/

@[expose] public section

open CategoryTheory Finset

universe u

variable {ι : Type u} [LinearOrder ι] (R : Type u) [Ring R]

namespace Finset

/-- The boundary of formal combinations of finite sets: `∂ s = ∑ᵢ (-1)ⁱ (s ∖ {vᵢ})`, where `vᵢ` are
the elements of `s` in increasing order. The boundary of a single vertex is `0`, not the empty
set. -/
noncomputable def ambientBoundary : (Finset ι →₀ R) →ₗ[R] (Finset ι →₀ R) :=
  Finsupp.lsum ℕ fun s ↦ if 2 ≤ s.card then
    ∑ i : Fin s.card, (-1 : ℤ) ^ i.val • Finsupp.lsingle (s.erase (s.orderEmbOfFin rfl i)) else 0

theorem ambientBoundary_single {s : Finset ι} {m : ℕ} (h : s.card = m) (hm : 2 ≤ m) (r : R) :
    ambientBoundary R (Finsupp.single s r) =
      ∑ i : Fin m, (-1 : ℤ) ^ i.val • Finsupp.single (s.erase (s.orderEmbOfFin h i)) r := by
  subst h
  rw [ambientBoundary, Finsupp.lsum_single, ite_eq_left hm]
  simp [LinearMap.sum_apply]

theorem ambientBoundary_single_of_card_le {s : Finset ι} (h : s.card ≤ 1) (r : R) :
    ambientBoundary R (Finsupp.single s r) = 0 := by
  rw [ambientBoundary, Finsupp.lsum_single, ite_eq_right (by omega)]
  rfl

end Finset

namespace PreAbstractSimplicialComplex

variable (K L : PreAbstractSimplicialComplex ι) (n : ℕ)

omit [LinearOrder ι] in
/-- The chains of `K`, as combinations of finite sets supported on the `n`-faces of `K`. -/
noncomputable abbrev ambientChains : Submodule R (Finset ι →₀ R) :=
  Finsupp.supported R R (K.facesOfDim n)

omit [LinearOrder ι] in
/-- Chains of `K` in the ambient module are the same as oriented chains. -/
noncomputable abbrev ambientChainsEquiv : K.ambientChains R n ≃ₗ[R] (K.facesOfDim n →₀ R) :=
  Finsupp.supportedEquivFinsupp (K.facesOfDim n)

/-- The boundary in the ambient module agrees with the boundary of oriented chains. -/
theorem ambientBoundary_ambientChainsEquiv_symm (c : K.facesOfDim (n + 1) →₀ R) :
    ambientBoundary R ((K.ambientChainsEquiv R (n + 1)).symm c).val =
      ((K.ambientChainsEquiv R n).symm (K.orientedBoundary R n c)).val := by
  have : ambientBoundary R ∘ₗ (K.ambientChains R (n + 1)).subtype ∘ₗ
        (K.ambientChainsEquiv R (n + 1)).symm.toLinearMap =
      (K.ambientChains R n).subtype ∘ₗ (K.ambientChainsEquiv R n).symm.toLinearMap ∘ₗ
        K.orientedBoundary R n := by
    refine Finsupp.lhom_ext fun t r ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply]
    rw [Finsupp.supportedEquivFinsupp_symm_single, ambientBoundary_single R t.property.2 (by omega),
      orientedBoundary_single, map_sum, Submodule.coe_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, Submodule.coe_smul_of_tower, Finsupp.supportedEquivFinsupp_symm_single]
    rfl
  exact LinearMap.congr_fun this c

theorem ambientBoundary_eq_zero_of_mem {x : Finset ι →₀ R} (hx : x ∈ K.ambientChains R 0) :
    ambientBoundary R x = 0 := by
  rw [ambientBoundary, Finsupp.lsum_apply]
  refine sum_eq_zero fun s hs ↦ ?_
  have : s.card = 1 := (hx hs).2
  beta_reduce
  rw [ite_eq_right (by omega)]
  rfl

/-- The `n`-cycles of `K`: chains of `K` with boundary zero. -/
noncomputable def ambientCycles : Submodule R (Finset ι →₀ R) :=
  K.ambientChains R n ⊓ LinearMap.ker (ambientBoundary R)

variable {K n} in
theorem ambientChainsEquiv_mem_cycleSubmodule {x : K.ambientChains R n} :
    (show (K.orientedChainComplex R).X n from K.ambientChainsEquiv R n x) ∈
      (K.orientedChainComplex R).cycleSubmodule n ↔ ambientBoundary R x.val = 0 := by
  cases n with
  | zero =>
    exact iff_of_true (ChainComplex.mem_cycleSubmodule_zero _)
      (K.ambientBoundary_eq_zero_of_mem R x.property)
  | succ n =>
    refine ChainComplex.mem_cycleSubmodule_succ.trans ?_
    have h := K.ambientBoundary_ambientChainsEquiv_symm R n (K.ambientChainsEquiv R (n + 1) x)
    rw [LinearEquiv.symm_apply_apply] at h
    rw [h, Submodule.coe_eq_zero, LinearEquiv.map_eq_zero_iff]
    rfl

/-- The cycles of `K` in the ambient module, as cycles of the oriented chain complex. -/
noncomputable def ambientCyclesMap :
    K.ambientCycles R n →ₗ[R] (K.orientedChainComplex R).cycleSubmodule n :=
  LinearMap.codRestrict _
    ((K.ambientChainsEquiv R n).toLinearMap ∘ₗ Submodule.inclusion inf_le_left :
      K.ambientCycles R n →ₗ[R] (K.orientedChainComplex R).X n)
    fun z ↦ (ambientChainsEquiv_mem_cycleSubmodule R).2 z.property.2

theorem ambientCyclesMap_surjective : Function.Surjective (K.ambientCyclesMap R n) := fun z ↦ by
  have h := (K.ambientChainsEquiv R n).apply_symm_apply z.val
  exact ⟨⟨((K.ambientChainsEquiv R n).symm z.val).val,
     ((K.ambientChainsEquiv R n).symm z.val).property,
    (ambientChainsEquiv_mem_cycleSubmodule R).1 (by rw [h]; exact z.property)⟩, Subtype.ext h⟩

/-- The homology class of a cycle. -/
noncomputable def ambientClass : K.ambientCycles R n →ₗ[R]
    PreAbstractSimplicialComplex.homology (C := ModuleCat.{u} R) (ModuleCat.of R R) K n :=
  (K.homologyIsoOriented R n).inv.hom ∘ₗ (K.orientedChainComplex R).cycleClass n ∘ₗ
    K.ambientCyclesMap R n

theorem ambientClass_surjective : Function.Surjective (K.ambientClass R n) :=
  ((K.homologyIsoOriented R n).symm.toLinearEquiv.surjective.comp
    ((K.orientedChainComplex R).cycleClass_surjective n)).comp
      (K.ambientCyclesMap_surjective R n)

variable {K n} in
/-- A cycle has class zero if and only if it is the boundary of a chain of `K`. -/
theorem ambientClass_eq_zero_iff {z : K.ambientCycles R n} :
    K.ambientClass R n z = 0 ↔ ∃ c ∈ K.ambientChains R (n + 1), ambientBoundary R c = z.val := by
  have h₁ : K.ambientClass R n z = 0 ↔
      (K.orientedChainComplex R).cycleClass n (K.ambientCyclesMap R n z) = 0 :=
    (K.homologyIsoOriented R n).symm.toLinearEquiv.map_eq_zero_iff
  rw [h₁, ChainComplex.cycleClass_eq_zero_iff]
  have h₂ : ((K.ambientChainsEquiv R n).symm (K.ambientCyclesMap R n z).val).val = z.val :=
    congrArg Subtype.val ((K.ambientChainsEquiv R n).symm_apply_apply ⟨z.val, z.property.1⟩)
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨_, ((K.ambientChainsEquiv R (n + 1)).symm c).property, ?_⟩
    exact (K.ambientBoundary_ambientChainsEquiv_symm R n c).trans
      ((congrArg (fun y ↦ ((K.ambientChainsEquiv R n).symm y).val) hc).trans h₂)
  · rintro ⟨c, hc, hcz⟩
    refine ⟨K.ambientChainsEquiv R (n + 1) ⟨c, hc⟩, ?_⟩
    have h := K.ambientBoundary_ambientChainsEquiv_symm R n (K.ambientChainsEquiv R (n + 1) ⟨c, hc⟩)
    rw [LinearEquiv.symm_apply_apply, hcz, ← h₂] at h
    exact ((K.ambientChainsEquiv R n).symm.injective (Subtype.ext h)).symm

variable {K L}

omit [LinearOrder ι] in
theorem ambientChains_mono (h : K ≤ L) : K.ambientChains R n ≤ L.ambientChains R n :=
  Finsupp.supported_mono (facesOfDim_mono h n)

theorem ambientCycles_mono (h : K ≤ L) : K.ambientCycles R n ≤ L.ambientCycles R n :=
  inf_le_inf_right _ (ambientChains_mono R n h)

/-- The map induced by an inclusion sends the class of `z` to the class of `z`. -/
theorem homologyMap_ambientClass (h : K ≤ L) (z : K.ambientCycles R n) :
    PreAbstractSimplicialComplex.homologyMap (ModuleCat.of R R) h n (K.ambientClass R n z) =
      L.ambientClass R n ⟨z.val, ambientCycles_mono R n h z.property⟩ := by
  have h₁ : PreAbstractSimplicialComplex.homologyMap (ModuleCat.of R R) h n =
      (K.homologyIsoOriented R n).hom ≫
        HomologicalComplex.homologyMap (orientedInclusion R h) n ≫
          (L.homologyIsoOriented R n).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact homologyMap_comp_homologyIsoOriented_hom R h n
  have h₂ : ∀ y : K.ambientChains R n, inclChains R h n (K.ambientChainsEquiv R n y) =
      L.ambientChainsEquiv R n ⟨y.val, ambientChains_mono R n h y.property⟩ := by
    intro y
    obtain ⟨c, rfl⟩ := (K.ambientChainsEquiv R n).symm.surjective y
    rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    have : (L.ambientChains R n).subtype ∘ₗ (L.ambientChainsEquiv R n).symm.toLinearMap ∘ₗ
        inclChains R h n = (K.ambientChains R n).subtype ∘ₗ
          (K.ambientChainsEquiv R n).symm.toLinearMap := by
      refine Finsupp.lhom_ext fun t r ↦ ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply]
      rw [inclChains_single, Finsupp.supportedEquivFinsupp_symm_single,
        Finsupp.supportedEquivFinsupp_symm_single]
    exact LinearMap.congr_fun this c
  rw [h₁]
  change (L.homologyIsoOriented R n).inv (HomologicalComplex.homologyMap (orientedInclusion R h) n
    ((K.homologyIsoOriented R n).hom ((K.homologyIsoOriented R n).inv
      ((K.orientedChainComplex R).cycleClass n (K.ambientCyclesMap R n z))))) =
    (L.homologyIsoOriented R n).inv ((L.orientedChainComplex R).cycleClass n _)
  rw [Iso.inv_hom_id_apply, ChainComplex.homologyMap_cycleClass]
  exact congrArg (fun y ↦ (L.homologyIsoOriented R n).inv
    ((L.orientedChainComplex R).cycleClass n y)) (Subtype.ext (h₂ ⟨z.val, z.property.1⟩))

end PreAbstractSimplicialComplex
