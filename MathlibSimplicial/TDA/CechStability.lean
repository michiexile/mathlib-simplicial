/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.TDA.Distances
public import MathlibSimplicial.TDA.PersistentContiguity
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Stability of Čech persistence

If two point clouds in the same metric space `M` are close, then the barcodes of their Čech
filtrations are close: moving every point by at most `ε` moves the barcodes by at most `ε`, and more
generally

  `d_B(Čech P, Čech Q) ≤ d_H(P, Q)`,

where `d_H` is the Hausdorff distance. This compares with the bounds `2ε` and `2 d_GH` for
Vietoris–Rips filtrations (`RipsStability.lean`, `GromovHausdorff.lean`), which measure scale by
diameter rather than by radius. Unlike there, `P` and `Q` have to lie in the same space, because
Čech complexes depend on the ambient space: the balls have centers in `P`, but meet in `M`.

## Proof

Let `p : ι → M` and `q : κ → M` be point clouds and let `C` be a relation between `ι` and `κ` such
that related points are within `ε`, and every point of either cloud is related to some point of the
other. Choose `f : ι → κ` and `g : κ → ι` inside `C`. If the closed `r`-balls around `p i`, `i ∈ s`,
have a common point `z`, then `z` is also in the closed `(r + ε)`-balls around `q (f i)`. So `f` is
simplicial from scale `r` to scale `r + ε`. For the same reason `s ∪ g(f(s))` is a face at scale
`r + 2ε`, so `g ∘ f` is contiguous to the identity. So `f` and `g` give an `ε`-interleaving. The
algebraic stability theorem does the rest. It has to be the version for bars of any kind, since
Čech filtrations need not have bars `[b, d)`.

## Main declarations

* `PreAbstractSimplicialComplex.cechFiltrationReal`: the Čech filtration indexed by `ℝ`.
* `PreAbstractSimplicialComplex.cechInterleavingOfBiTotal`: the interleaving.
* `PreAbstractSimplicialComplex.bottleneckDist_cech_le_of_dist_le`: stability when each point moves
  by at most `ε`.
* `PreAbstractSimplicialComplex.interleavingDist_cech_le_hausdorffDist`,
  `PreAbstractSimplicialComplex.bottleneckDist_cech_le_hausdorffDist`: stability in terms of the
  Hausdorff distance.
-/

@[expose] public section

open CategoryTheory NNReal ENNReal

universe u

namespace PreAbstractSimplicialComplex

variable {ι κ : Type u} {M : Type*} [PseudoMetricSpace M] (p : ι → M) (q : κ → M)

/-- The Čech filtration of a point cloud, indexed by `ℝ`. It is empty at negative scales. -/
def cechFiltrationReal : ℝ →o PreAbstractSimplicialComplex ι :=
  ⟨cech p, fun _ _ h ↦ cech_mono p h⟩

@[simp]
theorem cechFiltrationReal_apply (r : ℝ) : cechFiltrationReal p r = cech p r := rfl

theorem mem_cechFiltrationReal {r : ℝ} {s : Finset ι} :
    s ∈ cechFiltrationReal p r ↔ s.Nonempty ∧ ∃ z : M, ∀ i ∈ s, dist (p i) z ≤ r := Iff.rfl

section Correspondence

variable {p q}

/-- If `f` moves points by at most `ε`, it sends faces at scale `r` to faces at scale `r + ε`. -/
theorem image_mem_cech [DecidableEq κ] {f : ι → κ} {ε r : ℝ} (h : ∀ i, dist (p i) (q (f i)) ≤ ε)
    {s : Finset ι} (hs : s ∈ cech p r) : s.image f ∈ cech q (r + ε) := by
  obtain ⟨hne, z, hz⟩ := hs
  refine ⟨hne.image f, z, ?_⟩
  simp only [Finset.forall_mem_image]
  intro i hi
  have := dist_triangle_left (q (f i)) z (p i)
  linarith [h i, hz i hi]

/-- If `f` and `g` move points by at most `ε`, then `g ∘ f` is contiguous to the identity, from
scale `r` to scale `r + ε + ε`. -/
theorem union_image_mem_cech [DecidableEq ι] [DecidableEq κ] {f : ι → κ} {g : κ → ι} {ε r : ℝ}
    (hf : ∀ i, dist (p i) (q (f i)) ≤ ε) (hg : ∀ j, dist (p (g j)) (q j) ≤ ε) {s : Finset ι}
    (hs : s ∈ cech p r) : s ∪ (s.image f).image g ∈ cech p (r + ε + ε) := by
  obtain ⟨⟨i₀, hi₀⟩, z, hz⟩ := hs
  have hε : 0 ≤ ε := dist_nonneg.trans (hf i₀)
  refine ⟨⟨i₀, Finset.mem_union_left _ hi₀⟩, z, fun x hx ↦ ?_⟩
  simp only [Finset.mem_union, Finset.mem_image, exists_exists_and_eq_and] at hx
  obtain hx | ⟨i, hi, rfl⟩ := hx
  · linarith [hz x hx]
  · have h₁ := dist_triangle (p (g (f i))) (q (f i)) z
    have h₂ := dist_triangle_left (q (f i)) z (p i)
    linarith [hf i, hg (f i), hz i hi]

variable [LinearOrder ι] [LinearOrder κ] (R : Type u) [Ring R]

/-- Two point clouds in the same metric space whose points correspond to each other within
distance `ε` have `ε`-interleaved Čech persistent homology. The clouds can be infinite. -/
noncomputable def cechInterleavingOfBiTotal {C : ι → κ → Prop} (hC : Relator.BiTotal C) {ε : ℝ≥0}
    (h : ∀ i j, C i j → dist (p i) (q j) ≤ ε) (n : ℕ) :
    Interleaving (persistentHomology (ModuleCat.of R R) (cechFiltrationReal p) n)
      (persistentHomology (ModuleCat.of R R) (cechFiltrationReal q) n)
      (Real.shift ε) (Real.shift ε) (Real.le_shift ε) (Real.le_shift ε) :=
  have hf := fun i ↦ h _ _ (hC.1 i).choose_spec
  have hg := fun j ↦ h _ _ (hC.2 j).choose_spec
  .ofContiguous R (fun i ↦ (hC.1 i).choose) (fun j ↦ (hC.2 j).choose)
    (fun _ _ hs ↦ image_mem_cech hf hs)
    (fun _ _ hs ↦ image_mem_cech (fun j ↦ (dist_comm _ _).trans_le (hg j)) hs)
    (fun _ _ hs ↦ union_image_mem_cech hf hg hs)
    (fun _ _ hs ↦ union_image_mem_cech (fun j ↦ (dist_comm _ _).trans_le (hg j))
      (fun i ↦ (dist_comm _ _).trans_le (hf i)) hs) n

theorem interleavingDist_cech_le_of_biTotal {C : ι → κ → Prop} (hC : Relator.BiTotal C) {ε : ℝ≥0}
    (h : ∀ i j, C i j → dist (p i) (q j) ≤ ε) (n : ℕ) :
    interleavingDist (persistentHomology (ModuleCat.of R R) (cechFiltrationReal p) n)
      (persistentHomology (ModuleCat.of R R) (cechFiltrationReal q) n) ≤ ε :=
  interleavingDist_le ⟨cechInterleavingOfBiTotal R hC h n⟩

end Correspondence

variable [LinearOrder ι] [LinearOrder κ]

/-- **Čech stability**: if every point of a finite point cloud moves by at most `ε`, the barcode of
Čech persistent homology moves by at most `ε`. -/
theorem bottleneckDist_cech_le_of_dist_le [Finite ι] (k : Type u) [Field k] {q : ι → M} {ε : ℝ≥0}
    (h : ∀ i, dist (p i) (q i) ≤ ε) (n : ℕ) :
    (persistenceBarcode k (cechFiltrationReal p) n).bottleneckDist
      (persistenceBarcode k (cechFiltrationReal q) n) ≤ ε := by
  rw [← interleavingDist_persistentHomology_eq]
  exact interleavingDist_cech_le_of_biTotal k (C := (· = ·))
    ⟨fun i ↦ ⟨i, rfl⟩, fun i ↦ ⟨i, rfl⟩⟩ (by rintro i _ rfl; exact h i) n

omit [LinearOrder ι] [LinearOrder κ] in
/-- Between nonempty compact sets, every point of one is within the Hausdorff distance of a point of
the other. -/
theorem biTotal_dist_le_hausdorffDist (hp : IsCompact (Set.range p)) (hq : IsCompact (Set.range q))
    [Nonempty ι] [Nonempty κ] :
    Relator.BiTotal fun i j ↦
      dist (p i) (q j) ≤ Metric.hausdorffDist (Set.range p) (Set.range q) := by
  have hfin : Metric.hausdorffEDist (Set.range p) (Set.range q) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (Set.range_nonempty p)
      (Set.range_nonempty q) hp.isBounded hq.isBounded
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hq.exists_infDist_eq_dist (Set.range_nonempty q) (p i)
    exact ⟨j, hj.symm.trans_le
      (Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self i) hfin)⟩
  · obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hp.exists_infDist_eq_dist (Set.range_nonempty p) (q j)
    refine ⟨i, ?_⟩
    change dist (p i) (q j) ≤ _
    rw [dist_comm, ← hi, Metric.hausdorffDist_comm]
    rw [Metric.hausdorffEDist_comm] at hfin
    exact Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self j) hfin

/-- **Čech stability for the Hausdorff distance, interleaving form.** The Čech persistent homology
of two nonempty compact point clouds in `M` differ by at most their Hausdorff distance. -/
theorem interleavingDist_cech_le_hausdorffDist (R : Type u) [Ring R] [Nonempty ι] [Nonempty κ]
    (hp : IsCompact (Set.range p)) (hq : IsCompact (Set.range q)) (n : ℕ) :
    interleavingDist (persistentHomology (ModuleCat.of R R) (cechFiltrationReal p) n)
      (persistentHomology (ModuleCat.of R R) (cechFiltrationReal q) n) ≤
        ENNReal.ofReal (Metric.hausdorffDist (Set.range p) (Set.range q)) :=
  interleavingDist_cech_le_of_biTotal R (biTotal_dist_le_hausdorffDist p q hp hq)
    (fun _ _ h ↦ h.trans (Real.le_coe_toNNReal _)) n

/-- **Čech stability for the Hausdorff distance.** The Čech barcodes of two nonempty finite point
clouds in the same metric space differ by at most the Hausdorff distance of the clouds. -/
theorem bottleneckDist_cech_le_hausdorffDist [Finite ι] [Finite κ] [Nonempty ι] [Nonempty κ]
    (k : Type u) [Field k] (n : ℕ) :
    (persistenceBarcode k (cechFiltrationReal p) n).bottleneckDist
      (persistenceBarcode k (cechFiltrationReal q) n) ≤
        ENNReal.ofReal (Metric.hausdorffDist (Set.range p) (Set.range q)) := by
  rw [← interleavingDist_persistentHomology_eq]
  exact interleavingDist_cech_le_hausdorffDist p q k (Set.finite_range p).isCompact
    (Set.finite_range q).isCompact n

end PreAbstractSimplicialComplex
