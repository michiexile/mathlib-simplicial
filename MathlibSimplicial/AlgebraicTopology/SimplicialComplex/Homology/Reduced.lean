/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.AcyclicSubcomplex
public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.Computations
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Reduced homology

The reduced homology of `K` is the homology of the oriented chain complex with one more term, the
augmentation `ε : C₀(K) → R` that sums the coefficients of a `0`-chain:

  `⋯ → C₂(K) → C₁(K) → C₀(K) → R → 0`.

Mathlib's `ChainComplex.augment` builds such a complex. It has to renumber the terms, because its
chain complexes start in degree `0`: `R` moves to degree `0` and `Cₙ(K)` to degree `n + 1`. So
`K.reducedHomology R n`, which is the usual `H̃ₙ(K)`, is by definition the homology of the augmented
complex in degree `n + 1`. The homology in degree `0` is the usual `H̃₋₁(K)`. It vanishes if `K` is
nonempty, and is `R` for the empty complex.

## Results

* In positive degrees nothing changes: `H̃ₙ₊₁(K) ≅ Hₙ₊₁(K)` (`reducedHomologySuccIso`).
* In degree `0` exactly one copy of `R` is removed: `H₀(K) ≅ H̃₀(K) ⊞ R` for nonempty `K`
  (`homology₀IsoReduced`).
* `H̃₀(K)` vanishes when the 1-skeleton is connected (`isZero_reducedHomology_zero`).

## Acyclic complexes

The acyclic carrier theorem and the nerve lemma assume `IsAcyclicIn R K K`, a statement about
individual chains. This file proves the two descriptions that one checks in practice:

* `isAcyclicIn_self_iff_reducedHomology`: `K` is nonempty and all `H̃ₙ(K)` vanish;
* `isAcyclicIn_self_iff_connected`: the 1-skeleton of `K` is connected and `Hₙ(K)` vanishes for all
  `n ≥ 1`. One direction needs `R` to be nontrivial, since all homology vanishes over the zero
  ring.

## Main declarations

* `PreAbstractSimplicialComplex.augmentedChainComplex`,
  `PreAbstractSimplicialComplex.reducedHomology`.
* `PreAbstractSimplicialComplex.reducedHomologySuccIso`,
  `PreAbstractSimplicialComplex.homology₀IsoReduced`.
* `PreAbstractSimplicialComplex.isZero_reducedHomology_iff`.
* `PreAbstractSimplicialComplex.isAcyclicIn_self_of_connected`,
  `PreAbstractSimplicialComplex.isAcyclicIn_self_iff_connected`,
  `PreAbstractSimplicialComplex.isAcyclicIn_self_iff_reducedHomology`.
-/

@[expose] public section

open CategoryTheory Limits Finset

universe u

namespace PreAbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι] (K : PreAbstractSimplicialComplex ι) (R : Type u) [Ring R]

/-- The oriented chain complex augmented by `ε : C₀(K) → R`. Degree `0` is `R`, and degree `n + 1`
is `Cₙ(K)`. -/
noncomputable def augmentedChainComplex : ChainComplex (ModuleCat.{u} R) ℕ :=
  (K.orientedChainComplex R).augment (X := ModuleCat.of R R) (ModuleCat.ofHom (K.augmentation R))
    (ModuleCat.hom_ext (LinearMap.ext (K.augmentation_orientedBoundary R)))

/-- The reduced homology `H̃ₙ(K; R)`. -/
protected noncomputable def reducedHomology (n : ℕ) : ModuleCat.{u} R :=
  (K.augmentedChainComplex R).homology (n + 1)

/-- In positive degrees, reduced homology is homology. -/
noncomputable def reducedHomologySuccIso (n : ℕ) :
    K.reducedHomology R (n + 1) ≅ K.homology (ModuleCat.of R R) (n + 1) :=
  ShortComplex.homologyMapIso
      ((K.augmentedChainComplex R).isoSc' (n + 3) (n + 2) (n + 1) (by simp) (by simp)) ≪≫
    (ShortComplex.homologyMapIso
      ((K.orientedChainComplex R).isoSc' (n + 2) (n + 1) n (by simp) (by simp))).symm ≪≫
    (K.homologyIsoOriented R (n + 1)).symm

variable {K}

/-- `H̃ₙ(K)` vanishes iff every reduced `n`-cycle is a boundary. -/
theorem isZero_reducedHomology_iff {n : ℕ} : IsZero (K.reducedHomology R n) ↔
    ∀ c, K.IsReducedCycle R n c → ∃ b, K.orientedBoundary R n b = c := by
  rw [PreAbstractSimplicialComplex.reducedHomology,
    ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  cases n <;> exact Iff.rfl

omit [LinearOrder ι] in
theorem nonempty_facesOfDim_zero_iff : Nonempty (K.facesOfDim 0) ↔ K.vertices.Nonempty := by
  constructor
  · rintro ⟨t⟩
    obtain ⟨v, hv⟩ := card_eq_one.1 t.property.2
    exact ⟨v, show {v} ∈ K from hv ▸ t.property.1⟩
  · rintro ⟨v, hv⟩
    exact ⟨⟨{v}, hv, card_singleton v⟩⟩

/-- **Acyclicity in terms of reduced homology**: `K` is acyclic iff it is nonempty and all its
reduced homology vanishes. -/
theorem isAcyclicIn_self_iff_reducedHomology : IsAcyclicIn R K K ↔
    K.vertices.Nonempty ∧ ∀ n, IsZero (K.reducedHomology R n) := by
  constructor
  · intro h
    exact ⟨nonempty_facesOfDim_zero_iff.1 ⟨h.exists_vertex.choose⟩, fun n ↦
      (isZero_reducedHomology_iff R).2 fun c hc ↦
        (h.exists_boundary n c (mem_chainsIn_self R c) hc).imp fun _ ↦ And.right⟩
  · rintro ⟨hne, h⟩
    obtain ⟨t⟩ := nonempty_facesOfDim_zero_iff.2 hne
    refine ⟨⟨t, t.property.1⟩, fun n c _ hc ↦ ?_⟩
    obtain ⟨b, hb⟩ := (isZero_reducedHomology_iff R).1 (h n) c hc
    exact ⟨b, mem_chainsIn_self R b, hb⟩

/-! ### Degree zero -/

section Connected

/-- The `0`-chain consisting of one vertex. -/
noncomputable def vertexChain (v : K.vertices) : K.facesOfDim 0 →₀ R :=
  Finsupp.single ⟨{v.val}, v.property, card_singleton _⟩ 1

omit [LinearOrder ι] in
theorem exists_eq_vertexChain (t : K.facesOfDim 0) :
    ∃ v, Finsupp.single t (1 : R) = vertexChain R v := by
  obtain ⟨v, hv⟩ := card_eq_one.1 t.property.2
  exact ⟨⟨v, show {v} ∈ K from hv ▸ t.property.1⟩, by
    rw [vertexChain]
    congr 1
    exact Subtype.ext hv⟩

theorem vertexChain_sub_mem_range {v w : K.vertices} (h : K.vertexGraph.Reachable v w) :
    vertexChain R w - vertexChain R v ∈ LinearMap.range (K.orientedBoundary R 0) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => simp
  | @cons a b c hadj _ ih =>
    have hab : {a.val, b.val} ∈ K := (K.graph_adj.1 hadj).2
    have hne : a.val ≠ b.val := (K.graph_adj.1 hadj).1
    have hedge : vertexChain R b - vertexChain R a ∈
        LinearMap.range (K.orientedBoundary R 0) := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact ⟨_, orientedBoundary_single_pair R hlt hab 1⟩
      · have : vertexChain R a - vertexChain R b ∈ LinearMap.range (K.orientedBoundary R 0) :=
          ⟨_, orientedBoundary_single_pair R hlt (pair_comm a.val b.val ▸ hab) 1⟩
        simpa using Submodule.neg_mem _ this
    simpa using Submodule.add_mem _ ih hedge

/-- If the 1-skeleton of `K` is connected, every `0`-chain with augmentation `0` is a boundary. -/
theorem exists_boundary_zero_of_connected (h : K.vertexGraph.Connected) {c : K.facesOfDim 0 →₀ R}
    (hc : K.augmentation R c = 0) : ∃ b, K.orientedBoundary R 0 b = c := by
  obtain ⟨v₀⟩ := h.nonempty
  have key : ∀ c : K.facesOfDim 0 →₀ R,
      c - K.augmentation R c • vertexChain R v₀ ∈ LinearMap.range (K.orientedBoundary R 0) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      have := Submodule.add_mem _ hf hg
      rwa [map_add, add_smul, add_sub_add_comm]
    | single t r =>
      obtain ⟨v, hv⟩ := exists_eq_vertexChain R t
      have := Submodule.smul_mem _ r (vertexChain_sub_mem_range R (h.preconnected v₀ v))
      rwa [augmentation_single, ← Finsupp.smul_single_one, hv, ← smul_sub]
  have := key c
  rwa [hc, zero_smul, sub_zero] at this

/-- If the 1-skeleton of `K` is connected, `H̃₀(K) = 0`. -/
theorem isZero_reducedHomology_zero (h : K.vertexGraph.Connected) :
    IsZero (K.reducedHomology R 0) :=
  (isZero_reducedHomology_iff R).2 fun _ ↦ exists_boundary_zero_of_connected R h

/-- **A practical criterion for acyclicity**: the 1-skeleton is connected, and there is no homology
in positive degrees. This is what has to be checked to apply the nerve lemma. -/
theorem isAcyclicIn_self_of_connected (h : K.vertexGraph.Connected)
    (h' : ∀ n, IsZero (K.homology (ModuleCat.of R R) (n + 1))) : IsAcyclicIn R K K :=
  (isAcyclicIn_self_iff_reducedHomology R).2
    ⟨h.nonempty.elim fun v ↦ ⟨v.val, v.property⟩, fun n ↦ by
    cases n with
    | zero => exact isZero_reducedHomology_zero R h
    | succ n => exact (h' n).of_iso (K.reducedHomologySuccIso R n)⟩

/-- An acyclic complex has a connected 1-skeleton (over a nontrivial ring). -/
theorem IsAcyclicIn.connected [Nontrivial R] (h : IsAcyclicIn R K K) : K.vertexGraph.Connected := by
  classical
  obtain ⟨hne, _⟩ := (isAcyclicIn_self_iff_reducedHomology R).1 h
  refine { preconnected := fun v w ↦ ?_, nonempty := hne.to_subtype }
  by_contra hvw
  -- the function counting the vertices in the component of `v` vanishes on boundaries
  let φ : (K.facesOfDim 0 →₀ R) →ₗ[R] R := Finsupp.linearCombination R fun t ↦
    if ∃ x : K.vertices, t.val = {x.val} ∧ K.vertexGraph.Reachable v x then 1 else 0
  have hφv (x : K.vertices) : φ (vertexChain R x) =
      if K.vertexGraph.Reachable v x then 1 else 0 := by
    simp only [φ, vertexChain, Finsupp.linearCombination_single, one_smul]
    refine if_congr ⟨?_, fun hx ↦ ⟨x, rfl, hx⟩⟩ rfl rfl
    rintro ⟨y, hy, hvy⟩
    rwa [Subtype.ext (singleton_injective hy)]
  have hφ : φ ∘ₗ K.orientedBoundary R 0 = 0 := Finsupp.lhom_ext' fun e ↦ LinearMap.ext_ring (by
    obtain ⟨s, hs, hcard⟩ := e
    obtain ⟨a, b, hab, rfl⟩ : ∃ a b, a < b ∧ s = {a, b} := by
      obtain ⟨a, b, hne, rfl⟩ := card_eq_two.1 hcard
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact ⟨a, b, hlt, rfl⟩
      · exact ⟨b, a, hlt, pair_comm _ _⟩
    let a' : K.vertices := ⟨a, singleton_mem_of_mem hs (by simp)⟩
    let b' : K.vertices := ⟨b, singleton_mem_of_mem hs (by simp)⟩
    have hadj : K.vertexGraph.Adj a' b' := K.graph_adj.2 ⟨hab.ne, hs⟩
    have hiff : K.vertexGraph.Reachable v a' ↔ K.vertexGraph.Reachable v b' :=
      ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
    have hb : K.orientedBoundary R 0 (Finsupp.single ⟨{a, b}, hs, hcard⟩ 1) =
        vertexChain R b' - vertexChain R a' := orientedBoundary_single_pair R hab hs 1
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
    rw [hb, map_sub, hφv, hφv, if_congr hiff rfl rfl, sub_self])
  obtain ⟨b, -, hb⟩ := h.exists_boundary 0 (vertexChain R v - vertexChain R w)
    (mem_chainsIn_self R _) (show K.augmentation R _ = 0 by simp [vertexChain])
  have := LinearMap.congr_fun hφ b
  rw [LinearMap.comp_apply, hb, map_sub, hφv, hφv, ite_eq_left (SimpleGraph.Reachable.refl v),
    ite_eq_right hvw, sub_zero] at this
  exact one_ne_zero this

/-- **Acyclicity in terms of ordinary homology**: `K` is acyclic iff its 1-skeleton is connected and
its homology vanishes in positive degrees. -/
theorem isAcyclicIn_self_iff_connected [Nontrivial R] : IsAcyclicIn R K K ↔
    K.vertexGraph.Connected ∧ ∀ n, IsZero (K.homology (ModuleCat.of R R) (n + 1)) :=
  ⟨fun h ↦ ⟨h.connected R, h.isZero_homology_succ⟩, fun h ↦ isAcyclicIn_self_of_connected R h.1 h.2⟩

end Connected

/-! ### Comparison with `H₀` -/

section HomologyZero

/-- The short complex `C₁(K) → C₀(K) → R`, whose homology is `H̃₀(K)`. -/
noncomputable abbrev augmentationShortComplex (K : PreAbstractSimplicialComplex ι) (R : Type u)
    [Ring R] : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (ModuleCat.ofHom (K.orientedBoundary R 0)) (ModuleCat.ofHom (K.augmentation R))
    (ModuleCat.hom_ext (LinearMap.ext (K.augmentation_orientedBoundary R)))

/-- The short exact sequence `0 → H̃₀(K) → C₀(K)/∂C₁(K) → R → 0` for nonempty `K`. -/
theorem shortExact_reduced (hK : K.vertices.Nonempty) :
    (ShortComplex.mk (K.augmentationShortComplex R).homologyι
      (K.augmentationShortComplex R).fromOpcycles (by simp)).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (K.augmentationShortComplex R).homologyIsKernel
  epi_g := by
    obtain ⟨t⟩ := nonempty_facesOfDim_zero_iff.2 hK
    have : Epi (K.augmentationShortComplex R).g :=
      (ModuleCat.epi_iff_surjective _).2 fun r ↦ ⟨Finsupp.single t r, K.augmentation_single R t r⟩
    exact epi_of_epi_fac (K.augmentationShortComplex R).p_fromOpcycles

/-- **Reduced and unreduced `H₀`**: `H₀(K) ≅ H̃₀(K) ⊞ R` for nonempty `K`. -/
noncomputable def homology₀IsoReduced (hK : K.vertices.Nonempty) :
    K.homology (ModuleCat.of R R) 0 ≅ K.reducedHomology R 0 ⊞ ModuleCat.of R R :=
  K.homologyIsoOriented R 0 ≪≫ (K.orientedChainComplex R).isoHomologyι₀ ≪≫
    ((K.orientedChainComplex R).opcyclesIsCokernel 1 0 (by simp)).coconePointUniqueUpToIso
      (K.augmentationShortComplex R).opcyclesIsCokernel ≪≫
    (shortExact_reduced R hK).splittingOfProjective.isoBinaryBiproduct ≪≫
    biprod.mapIso (ShortComplex.homologyMapIso
      ((K.augmentedChainComplex R).isoSc' 2 1 0 (by simp) (by simp))).symm (Iso.refl _)

end HomologyZero

end PreAbstractSimplicialComplex
