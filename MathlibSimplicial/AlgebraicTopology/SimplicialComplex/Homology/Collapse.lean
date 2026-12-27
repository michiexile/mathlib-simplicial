/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Collapse
public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.CohomologyMaps

/-!
# Collapses preserve homology and cohomology

If a complex `K` collapses to a subcomplex `L`, the inclusion `L → K` induces isomorphisms in
homology and cohomology, over any ring. In particular collapsible complexes are acyclic.

## Proof

It is enough to remove one free face `σ`, contained in the maximal face `τ`. We use the acyclic
carrier `Φ` from `K` to `L` with `Φ s = Δ(s)` if `s` does not contain `σ`, and otherwise `Φ s` the
complex of all faces of `τ` that do not contain `σ`. The latter is a cone, with apex any vertex of
`τ` outside `σ`: adding that vertex to a face never creates a face that contains `σ`. So `Φ`
carries a chain map `r : C(K) → C(L)`. Both composites of `r` with the inclusion are carried by an
acyclic carrier that also carries the identity, so `r` is a homotopy inverse of the inclusion.

## Main declarations

* `PreAbstractSimplicialComplex.homotopyEquivOfRetraction`: a carrier version of a deformation
  retraction onto a subcomplex.
* `PreAbstractSimplicialComplex.IsFreeFace.homotopyEquiv`.
* `PreAbstractSimplicialComplex.CollapsesTo.isIso_homologyMap`,
  `PreAbstractSimplicialComplex.CollapsesTo.bijective_restrict`: collapses induce isomorphisms in
  homology and cohomology.
* `PreAbstractSimplicialComplex.IsCollapsible.isAcyclicIn`: collapsible complexes are acyclic.
-/

@[expose] public section

open CategoryTheory Finset

universe u

namespace PreAbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι] {K L : PreAbstractSimplicialComplex ι} {σ τ : Finset ι}

section Ring

section Inclusion

variable (R : Type u) [Ring R]

theorem orientedInclusion_refl (K : PreAbstractSimplicialComplex ι) :
    orientedInclusion R (le_refl K) = 𝟙 _ := by
  ext n : 1
  exact ModuleCat.hom_ext (Finsupp.lhom_ext fun s r ↦ inclChains_single R (le_refl K) s r)

theorem orientedInclusion_comp {M : PreAbstractSimplicialComplex ι} (h : K ≤ L) (h' : L ≤ M) :
    orientedInclusion R h ≫ orientedInclusion R h' = orientedInclusion R (h.trans h') := by
  ext n : 1
  refine ModuleCat.hom_ext (Finsupp.lhom_ext fun s r ↦ ?_)
  change inclChains R h' n (inclChains R h n _) = inclChains R (h.trans h') n _
  rw [inclChains_single, inclChains_single, inclChains_single]

end Inclusion

variable (R : Type u) [Ring R]

/-- **Deformation retractions by carriers.** Let `L ≤ K`, let `Φ` be an acyclic carrier from `K`
to `L` with `s ∈ Φ s` for the faces `s` of `L`, and let `Θ` be an acyclic carrier on `K` with
`s ∈ Θ s` and `Φ s ≤ Θ s`. Then the inclusion of oriented chains of `L` into those of `K` is a
chain homotopy equivalence. -/
noncomputable def homotopyEquivOfRetraction (h : L ≤ K) (Φ : AcyclicCarrier R K L)
    (Θ : AcyclicCarrier R K K) (hΦ : ∀ s ∈ L, s ∈ Φ s) (hΘ : ∀ s ∈ K, s ∈ Θ s)
    (hΦΘ : ∀ s ∈ K, Φ s ≤ Θ s) :
    HomotopyEquiv (L.orientedChainComplex R) (K.orientedChainComplex R) where
  hom := orientedInclusion R h
  inv := Φ.chainMap
  homotopyHomInvId := (Φ.restrict R h).homotopy
    (fun n s ↦ by
      change orientedComponent Φ.chainMap n (inclChains R h n (Finsupp.single s 1)) ∈ _
      rw [inclChains_single]
      exact Φ.carries_chainMap n _)
    (AcyclicCarrier.carries_id hΦ)
    (by
      change L.augmentation R ∘ₗ (orientedComponent Φ.chainMap 0 ∘ₗ inclChains R h 0) = _
      rw [← LinearMap.comp_assoc, Φ.augmentation_comp_chainMap, augmentation_comp_inclChains])
    (LinearMap.comp_id _)
  homotopyInvHomId := Θ.homotopy
    (fun n s ↦ chainsIn_mono R (hΦΘ s.val s.property.1) n
      (inclChains_mem_chainsIn_of_mem R h (Φ.carries_chainMap n s)))
    (AcyclicCarrier.carries_id hΘ)
    (by
      change K.augmentation R ∘ₗ (inclChains R h 0 ∘ₗ orientedComponent Φ.chainMap 0) = _
      rw [← LinearMap.comp_assoc, augmentation_comp_inclChains, Φ.augmentation_comp_chainMap])
    (LinearMap.comp_id _)

/-- If the inclusion of oriented chains is a homotopy equivalence, it induces isomorphisms in
homology. -/
theorem isIso_homologyMap_of_homotopyEquiv (h : L ≤ K)
    (e : HomotopyEquiv (L.orientedChainComplex R) (K.orientedChainComplex R))
    (he : e.hom = orientedInclusion R h) (n : ℕ) :
    IsIso (PreAbstractSimplicialComplex.homologyMap (ModuleCat.of R R) h n) := by
  have h₁ := homologyMap_comp_homologyIsoOriented_hom R h n
  have h₂ : IsIso (HomologicalComplex.homologyMap (orientedInclusion R h) n) := by
    rw [← he]
    exact (e.toHomologyIso n).isIso_hom
  rw [← Iso.eq_comp_inv] at h₁
  rw [h₁]
  infer_instance

namespace IsFreeFace

/-- The faces of `τ` that do not contain the free face `σ` form an acyclic complex: they are a
cone with apex any vertex of `τ` outside `σ`. -/
theorem isAcyclicIn_deletion (h : K.IsFreeFace σ τ) :
    IsAcyclicIn R (K.deletion σ) ((simplex τ).deletion σ) := by
  obtain ⟨v, hvτ, hvσ⟩ := exists_of_ssubset h.ssubset
  have hσ := K.nonempty_of_mem h.mem_left
  have hle : (simplex τ).deletion σ ≤ K.deletion σ := fun s hs ↦
    ⟨K.mem_of_subset h.mem_right hs.1.2 hs.1.1, hs.2⟩
  refine (isAcyclicIn_self_of_cone R (M := (simplex τ).deletion σ) (v := v) ⟨⟨singleton_nonempty v,
    singleton_subset_iff.2 hvτ⟩, fun hsub ↦ ?_⟩ fun s hs ↦ ⟨⟨insert_nonempty _ _,
      insert_subset hvτ hs.1.2⟩, fun hsub ↦ hs.2 fun x hx ↦ ?_⟩).of_le R hle
  · obtain ⟨x, hx⟩ := hσ
    exact hvσ (mem_singleton.1 (hsub hx) ▸ hx)
  · exact (mem_insert.1 (hsub hx)).resolve_left fun e ↦ hvσ (e ▸ hx)

open scoped Classical in
/-- The acyclic carrier from `K` to `K.deletion σ` that pushes the free face `σ` through `τ`. -/
def carrier (h : K.IsFreeFace σ τ) : AcyclicCarrier R K (K.deletion σ) where
  toFun s := if σ ⊆ s then (simplex τ).deletion σ else simplex s
  mono' s t hs ht hst := by
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact absurd (h₁.trans hst) h₂
    · exact fun x hx ↦ ⟨⟨hx.1, hx.2.trans (hst.trans (h.subset_of_subset ht h₂))⟩,
        fun hσ ↦ h₁ (hσ.trans hx.2)⟩
    · exact simplex_mono hst
  isAcyclicIn' s hs := by
    split_ifs with h₁
    · exact h.isAcyclicIn_deletion R
    · exact isAcyclicIn_simplex R ⟨hs, h₁⟩

theorem carrier_apply_of_subset (h : K.IsFreeFace σ τ) {s : Finset ι} (hs : σ ⊆ s) :
    h.carrier R s = (simplex τ).deletion σ :=
  ite_eq_left hs

theorem carrier_apply_of_not_subset (h : K.IsFreeFace σ τ) {s : Finset ι} (hs : ¬ σ ⊆ s) :
    h.carrier R s = simplex s :=
  ite_eq_right hs

open scoped Classical in
/-- The acyclic carrier on `K` that sends faces containing `σ` to `Δ(τ)`. -/
def bigCarrier (h : K.IsFreeFace σ τ) : AcyclicCarrier R K K where
  toFun s := if σ ⊆ s then simplex τ else simplex s
  mono' s t hs ht hst := by
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact absurd (h₁.trans hst) h₂
    · exact simplex_mono (hst.trans (h.subset_of_subset ht h₂))
    · exact simplex_mono hst
  isAcyclicIn' s hs := by
    split_ifs with h₁
    · exact isAcyclicIn_simplex R h.mem_right
    · exact isAcyclicIn_simplex R hs

theorem mem_bigCarrier (h : K.IsFreeFace σ τ) {s : Finset ι} (hs : s ∈ K) :
    s ∈ h.bigCarrier R s := by
  change s ∈ ite _ _ _
  split_ifs with h₁
  · exact ⟨K.nonempty_of_mem hs, h.subset_of_subset hs h₁⟩
  · exact self_mem_simplex (K.nonempty_of_mem hs)

theorem carrier_le_bigCarrier (h : K.IsFreeFace σ τ) (s : Finset ι) :
    h.carrier R s ≤ h.bigCarrier R s := by
  change ite _ _ _ ≤ ite _ _ _
  split_ifs
  · exact deletion_le _ _
  · exact le_rfl

/-- Removing a free face does not change the chain homotopy type. -/
noncomputable def homotopyEquiv (h : K.IsFreeFace σ τ) :
    HomotopyEquiv ((K.deletion σ).orientedChainComplex R) (K.orientedChainComplex R) :=
  homotopyEquivOfRetraction R (K.deletion_le σ) (h.carrier R) (h.bigCarrier R)
    (fun s hs ↦ by
      rw [h.carrier_apply_of_not_subset R hs.2]
      exact self_mem_simplex (K.nonempty_of_mem hs.1))
    (fun _ ↦ h.mem_bigCarrier R) (fun s _ ↦ h.carrier_le_bigCarrier R s)

end IsFreeFace

namespace CollapsesTo

/-- If `K` collapses to `L`, the inclusion of oriented chains is a homotopy equivalence. -/
theorem exists_homotopyEquiv (h : K.CollapsesTo L) :
    ∃ e : HomotopyEquiv (L.orientedChainComplex R) (K.orientedChainComplex R),
      e.hom = orientedInclusion R h.le := by
  induction h with
  | refl => exact ⟨.refl _, (orientedInclusion_refl R K).symm⟩
  | tail h h' ih =>
    obtain ⟨σ, τ, hf, -, rfl⟩ := h'
    obtain ⟨e, he⟩ := ih
    refine ⟨(hf.homotopyEquiv R).trans e, ?_⟩
    change orientedInclusion R _ ≫ e.hom = _
    rw [he]
    exact orientedInclusion_comp R _ _

/-- **Collapses preserve homology**: if `K` collapses to `L`, the inclusion induces isomorphisms
`Hₙ(L; R) ≅ Hₙ(K; R)`. -/
theorem isIso_homologyMap (h : K.CollapsesTo L) (n : ℕ) :
    IsIso (PreAbstractSimplicialComplex.homologyMap (ModuleCat.of R R) h.le n) := by
  obtain ⟨e, he⟩ := h.exists_homotopyEquiv R
  exact isIso_homologyMap_of_homotopyEquiv R h.le e he n

/-- If `K` collapses to an acyclic complex, it is acyclic. -/
theorem isAcyclicIn (h : K.CollapsesTo L) (hL : IsAcyclicIn R L L) : IsAcyclicIn R K K := by
  induction h with
  | refl => exact hL
  | @tail K' _ h h' ih =>
    obtain ⟨σ, τ, hf, -, rfl⟩ := h'
    let Φ : AcyclicCarrier R (K'.deletion σ) K' :=
      ⟨simplex, fun _ _ _ _ hst ↦ simplex_mono hst, fun _ hs ↦ isAcyclicIn_simplex R hs.1⟩
    refine ih (isAcyclicIn_self_of_carriers R Φ (hf.carrier R) (hf.bigCarrier R)
      (fun _ ↦ hf.mem_bigCarrier R) (fun t _ s _ hs ↦ ?_) hL)
    exact fun x hx ↦
      (hf.bigCarrier R t).mem_of_subset (hf.carrier_le_bigCarrier R t hs) hx.2 hx.1

end CollapsesTo

/-- **Collapsible complexes are acyclic**, over any ring. -/
theorem IsCollapsible.isAcyclicIn (h : K.IsCollapsible) : IsAcyclicIn R K K := by
  obtain ⟨v, h⟩ := h
  exact h.isAcyclicIn R (isAcyclicIn_simplex R (self_mem_simplex (singleton_nonempty v)))

end Ring

/-- **Collapses preserve cohomology**: if `K` collapses to `L`, restriction is an isomorphism
`Hⁿ(K; R) ≅ Hⁿ(L; R)`. -/
theorem CollapsesTo.bijective_restrict (R : Type u) [CommRing R] (h : K.CollapsesTo L) (n : ℕ) :
    Function.Bijective (Cohomology.restrict R h.le n) := by
  obtain ⟨e, he⟩ := h.exists_homotopyEquiv R
  rw [← Cohomology.ofChainMap_orientedInclusion, ← he]
  exact (Cohomology.equivOfHomotopyEquiv e n).bijective

end PreAbstractSimplicialComplex
