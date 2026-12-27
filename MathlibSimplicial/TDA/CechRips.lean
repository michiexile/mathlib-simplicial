/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.Analysis.InnerProductSpace.Jung
public import MathlibSimplicial.TDA.CechStability
public import MathlibSimplicial.TDA.RipsStability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Čech versus Vietoris–Rips persistence

The Čech complex at scale `r` describes the union of the closed `r`-balls around the points of a
cloud (this is the nerve lemma). The Vietoris–Rips complex is much easier to compute. How much
does one learn about one from the other? In any metric space `Čech(r) ⊆ VR(2r)`. In the other
direction there is a constant `ϑ` with

  `Čech(r) ⊆ VR(2r) ⊆ Čech(ϑ r)`   for `r ≥ 0`,

and how good `ϑ` is depends on the ambient space:

* `ϑ = 2` in every metric space (`isRipsCechConstant_two`);
* `ϑ = √2` in every inner product space, of any dimension (`isRipsCechConstant_sqrt_two`);
* `ϑ = √(2d / (d + 1))` in `d`-dimensional Euclidean space, by **Jung's theorem**
  (`isRipsCechConstant_jungConstant`). This is the theorem of de Silva and Ghrist. On the line
  `ϑ = 1`, so there `Čech(r) = VR(2r)` (`cech_eq_vietorisRips_of_finrank_eq_one`).

## Consequences for persistence

The error `r ↦ ϑ r` is multiplicative, so it becomes an additive shift by `log ϑ` when scales are
measured logarithmically. Distributing it evenly over the two inclusions, the Čech filtration
`t ↦ Čech(eᵗ)` and the Rips filtration `t ↦ VR(2 c eᵗ)`, where `c = ϑ^(-1/2)`, are `ε`-interleaved
for `ε = (log ϑ) / 2`. Hence on a logarithmic scale the barcodes of both filtrations differ by at
most `(log ϑ) / 2` (`bottleneckDist_cech_vietorisRips_log_le`): for Euclidean point clouds, by at
most `(log 2) / 4 ≈ 0.17`. In plain words, every bar that is longer than a factor `ϑ` in one of the
two barcodes is present in the other, with endpoints correct up to a factor `√ϑ`.

One can also use a pair of Rips complexes as evidence for the Čech complex in between: a class of
`VR(2r)` that is still alive in `VR(2 ϑ r)` gives a class of `Čech(ϑ r)`
(`finrank_range_vietorisRips_le_betti_cech`). This is how de Silva and Ghrist certify coverage
in sensor networks.

## Main declarations

* `PreAbstractSimplicialComplex.IsRipsCechConstant` and the three constants above.
* `PreAbstractSimplicialComplex.cechLogFiltration`,
  `PreAbstractSimplicialComplex.vietorisRipsLogFiltration`.
* `PreAbstractSimplicialComplex.interleavingDist_cech_vietorisRips_log_le`,
  `PreAbstractSimplicialComplex.bottleneckDist_cech_vietorisRips_log_le`.
* `PreAbstractSimplicialComplex.finrank_range_vietorisRips_le_betti_cech`.

## References

* V. de Silva, R. Ghrist, *Coverage in sensor networks via persistent homology*, 2007.
-/

@[expose] public section

open CategoryTheory NNReal ENNReal Module

universe u

namespace PreAbstractSimplicialComplex

variable {ι : Type u} {M : Type*} [PseudoMetricSpace M]

/-- `ϑ` compares the Vietoris–Rips and Čech complexes of the point cloud `p`:
`VR(2r) ⊆ Čech(ϑ r)` for all `r ≥ 0`. -/
def IsRipsCechConstant (p : ι → M) (ϑ : ℝ) : Prop :=
  ∀ r, 0 ≤ r → vietorisRips p (2 * r) ≤ cech p (ϑ * r)

/-- In every metric space `VR(2r) ⊆ Čech(2r)`. -/
theorem isRipsCechConstant_two (p : ι → M) : IsRipsCechConstant p 2 :=
  fun _ hr ↦ vietorisRips_le_cech p (by positivity)

/-- The points of a face of `VR(r)` are pairwise within `r`, including each point and itself. -/
theorem dist_le_of_mem_vietorisRips {p : ι → M} {r : ℝ} (hr : 0 ≤ r) {s : Finset ι}
    (hs : s ∈ vietorisRips p r) : ∀ i ∈ s, ∀ j ∈ s, dist (p i) (p j) ≤ r := fun i hi j hj ↦ by
  rcases eq_or_ne i j with rfl | hne
  · rwa [dist_self]
  · exact ((mem_vietorisRips p).1 hs).2 i hi j hj hne

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : ι → E)

/-- **Jung's theorem for faces**: in an inner product space, a face of `VR(2r)` with at most `m + 1`
vertices is a face of `Čech(ϑ r)` for `ϑ = √(2m / (m + 1))`. -/
theorem mem_cech_of_mem_vietorisRips {r : ℝ} (hr : 0 ≤ r) {s : Finset ι} {m : ℕ}
    (hs : s ∈ vietorisRips p (2 * r)) (hm : s.card ≤ m + 1) : s ∈ cech p (jungConstant m * r) :=
  ⟨((mem_vietorisRips p).1 hs).1,
    exists_dist_le_of_card_le p hm hr (dist_le_of_mem_vietorisRips (by positivity) hs)⟩

/-- In inner product spaces of any dimension, `VR(2r) ⊆ Čech(√2 r)`. -/
theorem isRipsCechConstant_sqrt_two : IsRipsCechConstant p √2 := fun _ hr s hs ↦
  cech_mono p (mul_le_mul_of_nonneg_right (jungConstant_le_sqrt_two _) hr)
    (mem_cech_of_mem_vietorisRips p hr hs (Nat.le_succ s.card))

/-- **De Silva–Ghrist**: in `d`-dimensional Euclidean space, `VR(2r) ⊆ Čech(ϑ r)` for
`ϑ = √(2d / (d + 1))`. -/
theorem isRipsCechConstant_jungConstant [FiniteDimensional ℝ E] :
    IsRipsCechConstant p (jungConstant (finrank ℝ E)) := fun _ hr _ hs ↦
  ⟨((mem_vietorisRips p).1 hs).1,
    exists_dist_le_of_finrank p hr (dist_le_of_mem_vietorisRips (by positivity) hs)⟩

/-- On a line the Čech and Vietoris–Rips complexes agree: `Čech(r) = VR(2r)`. -/
theorem cech_eq_vietorisRips_of_finrank_eq_one (h : finrank ℝ E = 1) {r : ℝ} (hr : 0 ≤ r) :
    cech p r = vietorisRips p (2 * r) := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ h
  refine le_antisymm (cech_le_vietorisRips p r) ?_
  have := isRipsCechConstant_jungConstant p r hr
  rwa [h, show jungConstant 1 = 1 by norm_num [jungConstant], one_mul] at this

end InnerProductSpace

/-! ### Logarithmic scale -/

variable (p : ι → M)

/-- The Čech filtration on a logarithmic scale, `t ↦ Čech(eᵗ)`. -/
noncomputable def cechLogFiltration : ℝ →o PreAbstractSimplicialComplex ι :=
  ⟨fun t ↦ cech p (Real.exp t), fun _ _ h ↦ cech_mono p (Real.exp_le_exp.2 h)⟩

/-- The Vietoris–Rips filtration on a logarithmic scale, `t ↦ VR(2 e^(t - a))`. As for the Čech
filtration, the scale `t` stands for balls of radius `e^(t - a)`, so sets of diameter twice
that. -/
noncomputable def vietorisRipsLogFiltration (a : ℝ) : ℝ →o PreAbstractSimplicialComplex ι :=
  ⟨fun t ↦ vietorisRips p (2 * Real.exp (t - a)), fun _ _ h ↦ vietorisRips_mono p
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (sub_le_sub_right h a)) zero_le_two)⟩

variable {p} [LinearOrder ι]

/-- **Čech and Rips persistence are interleaved on a logarithmic scale**: if
`VR(2r) ⊆ Čech(e^(2ε) r)` for all `r ≥ 0`, then `t ↦ Čech(eᵗ)` and `t ↦ VR(2 e^(t - ε))` are
`ε`-interleaved. -/
noncomputable def cechVietorisRipsLogInterleaving {ε : ℝ≥0}
    (h : IsRipsCechConstant p (Real.exp (2 * ε))) (R : Type u) [Ring R] (n : ℕ) :
    Interleaving (persistentHomology (ModuleCat.of R R) (cechLogFiltration p) n)
      (persistentHomology (ModuleCat.of R R) (vietorisRipsLogFiltration p ε) n)
      (Real.shift ε) (Real.shift ε) (Real.le_shift ε) (Real.le_shift ε) :=
  .ofLE (ModuleCat.of R R)
    (fun t ↦ (cech_le_vietorisRips p _).trans (vietorisRips_mono p (by
      change _ ≤ 2 * Real.exp (t + ε - ε)
      rw [add_sub_cancel_right])))
    (fun t ↦ (h _ (Real.exp_pos _).le).trans (cech_mono p (by
      change _ ≤ Real.exp (t + ε)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)))) n

theorem interleavingDist_cech_vietorisRips_log_le {ϑ : ℝ} (hϑ : 1 ≤ ϑ)
    (h : IsRipsCechConstant p ϑ) (R : Type u) [Ring R] (n : ℕ) :
    interleavingDist (persistentHomology (ModuleCat.of R R) (cechLogFiltration p) n)
      (persistentHomology (ModuleCat.of R R) (vietorisRipsLogFiltration p (Real.log ϑ / 2)) n) ≤
        ENNReal.ofReal (Real.log ϑ / 2) := by
  have h₀ : 0 ≤ Real.log ϑ / 2 := div_nonneg (Real.log_nonneg hϑ) zero_le_two
  have h₁ : ((Real.log ϑ / 2).toNNReal : ℝ) = Real.log ϑ / 2 := Real.coe_toNNReal _ h₀
  have h₂ : IsRipsCechConstant p (Real.exp (2 * ((Real.log ϑ / 2).toNNReal : ℝ))) := by
    rwa [h₁, mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by linarith)]
  have := interleavingDist_le ⟨cechVietorisRipsLogInterleaving h₂ R n⟩
  rwa [h₁] at this

/-- **The Čech and Vietoris–Rips barcodes of a finite point cloud**, on a logarithmic scale, differ
by at most `(log ϑ) / 2`, where `ϑ` is `2` in general, `√2` in inner product spaces, and
`√(2d / (d + 1))` in `d`-dimensional Euclidean space. -/
theorem bottleneckDist_cech_vietorisRips_log_le [Finite ι] {ϑ : ℝ} (hϑ : 1 ≤ ϑ)
    (h : IsRipsCechConstant p ϑ) (k : Type u) [Field k] (n : ℕ) :
    (persistenceBarcode k (cechLogFiltration p) n).bottleneckDist
      (persistenceBarcode k (vietorisRipsLogFiltration p (Real.log ϑ / 2)) n) ≤
        ENNReal.ofReal (Real.log ϑ / 2) := by
  rw [← interleavingDist_persistentHomology_eq]
  exact interleavingDist_cech_vietorisRips_log_le hϑ h k n

/-! ### Certifying classes of the Čech complex -/

/-- If `K ≤ L ≤ K'`, the rank of `Hₙ(K) → Hₙ(K')` is at most the Betti number of `L`. -/
theorem finrank_range_homologyMap_le_betti [Finite ι] (k : Type u) [Field k]
    {K L K' : PreAbstractSimplicialComplex ι} (h₁ : K ≤ L) (h₂ : L ≤ K') (n : ℕ) :
    finrank k (LinearMap.range (PreAbstractSimplicialComplex.homologyMap (C := ModuleCat.{u} k)
      (ModuleCat.of k k) (h₁.trans h₂) n).hom) ≤ L.betti k n := by
  rw [homologyMap_comp _ h₁ h₂, ModuleCat.hom_comp, LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans (Submodule.finrank_le _)

/-- **Certifying Čech homology with two Rips complexes.** The number of independent classes of
`VR(2r)` that are still alive in `VR(2 ϑ r)` is at most the Betti number of `Čech(ϑ r)`, that is,
of the union of the `ϑ r`-balls. -/
theorem finrank_range_vietorisRips_le_betti_cech [Finite ι] {ϑ r : ℝ}
    (hr : 0 ≤ r) (h : IsRipsCechConstant p ϑ) (k : Type u) [Field k] (n : ℕ) :
    finrank k (LinearMap.range (PreAbstractSimplicialComplex.homologyMap (C := ModuleCat.{u} k)
      (ModuleCat.of k k) ((h r hr).trans (cech_le_vietorisRips p (ϑ * r))) n).hom) ≤
      (cech p (ϑ * r)).betti k n :=
  finrank_range_homologyMap_le_betti k (h r hr) (cech_le_vietorisRips p _) n

end PreAbstractSimplicialComplex
