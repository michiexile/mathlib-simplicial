/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Jung's theorem

**Jung's theorem**: a finite set of points in `d`-dimensional Euclidean space whose pairwise
distances are at most `D` lies in a closed ball of radius `D * √(d / (2 * (d + 1)))`. Equality holds
for the vertices of a regular simplex.

We first prove it for `m + 1` points in any inner product space, with `m` in place of `d`
(`exists_dist_le_of_card_le`). For `d`-dimensional spaces, Helly's theorem says that finitely many
balls have a common point if any `d + 1` of them do, so the case of `d + 1` points is enough
(`exists_dist_le_of_finrank`).

## Proof for finitely many points

One usually takes the smallest ball containing the points and shows that its center is a convex
combination of points on its boundary. We go the other way around and look for the convex
combination directly. For weights `w` (nonnegative, with sum `1`), let `z = ∑ w i • p i` and let

  `V(w) = ∑ w i * ‖p i - z‖²`

be the variance of the points with weights `w`. It is continuous in `w`, so it has a maximum on the
(compact) simplex of weights. At the maximum:

* Moving a little weight to the point `p j` does not increase `V`. To first order this says
  `‖p j - z‖² ≤ V(w)`. So all points are in the ball around `z` with radius `√V(w)`.
* `2 V(w) = ∑ i j, w i * w j * ‖p i - p j‖² ≤ D² (1 - ∑ w i²)`, and `∑ w i² ≥ 1 / (m + 1)` by the
  Cauchy–Schwarz inequality. So `V(w) ≤ D² m / (2 (m + 1))`.

## Main declarations

* `jungConstant d = √(2 d / (d + 1))`: `D/2 * jungConstant d` is the radius in Jung's theorem. It
  lies between `1` (for `d = 1`) and `√2`.
* `exists_dist_le_of_card_le`, `exists_dist_le_of_finrank`: Jung's theorem.
-/

@[expose] public section

open Finset Module

/-- The constant `√(2 d / (d + 1))` in Jung's theorem: points of `d`-dimensional Euclidean space
that are pairwise within `2 r` of each other lie in a ball of radius `jungConstant d * r`. -/
noncomputable def jungConstant (d : ℕ) : ℝ := √(2 * d / (d + 1))

theorem jungConstant_nonneg (d : ℕ) : 0 ≤ jungConstant d := Real.sqrt_nonneg _

theorem jungConstant_sq (d : ℕ) : jungConstant d ^ 2 = 2 * d / (d + 1) :=
  Real.sq_sqrt (by positivity)

theorem jungConstant_le_sqrt_two (d : ℕ) : jungConstant d ≤ √2 := by
  refine Real.sqrt_le_sqrt ?_
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem jungConstant_mono : Monotone jungConstant := fun a b h ↦ by
  refine Real.sqrt_le_sqrt ?_
  have h' : (a : ℝ) ≤ b := Nat.cast_le.2 h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem one_le_jungConstant {d : ℕ} (hd : 1 ≤ d) : 1 ≤ jungConstant d := by
  rw [jungConstant, Real.one_le_sqrt, le_div_iff₀ (by positivity)]
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

section Variance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
  (p : ι → E)

/-- The variance `∑ w i * ‖p i‖² - ‖∑ w i • p i‖²` of points `p i` with weights `w i`. -/
private noncomputable def variance (w : ι → ℝ) : ℝ :=
  ∑ i, w i * ‖p i‖ ^ 2 - ‖∑ i, w i • p i‖ ^ 2

/-- Twice the variance is the weighted sum of the squares of the pairwise distances. -/
private theorem two_mul_variance {w : ι → ℝ} (hw : ∑ i, w i = 1) :
    2 * variance p w = ∑ i, ∑ j, w i * w j * ‖p i - p j‖ ^ 2 := by
  have h₁ : ∑ i, ∑ j, w i * w j * ‖p i‖ ^ 2 = ∑ i, w i * ‖p i‖ ^ 2 :=
    sum_congr rfl fun i _ ↦ by rw [← sum_mul, ← mul_sum, hw, mul_one]
  have h₂ : ∑ i, ∑ j, w i * w j * ‖p j‖ ^ 2 = ∑ i, w i * ‖p i‖ ^ 2 := by
    rw [sum_comm, ← h₁]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have h₃ : ∑ i, ∑ j, w i * w j * inner ℝ (p i) (p j) = ‖∑ i, w i • p i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    exact sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  have h : ∀ i j, w i * w j * ‖p i - p j‖ ^ 2 = w i * w j * ‖p i‖ ^ 2 + w i * w j * ‖p j‖ ^ 2 -
      2 * (w i * w j * inner ℝ (p i) (p j)) := fun i j ↦ by
    rw [norm_sub_sq_real]
    ring
  simp only [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, h₁, h₂, h₃, variance]
  ring

/-- The variance after moving a fraction `t` of the weight to the point `p j`. -/
private theorem variance_update [DecidableEq ι] {w : ι → ℝ} (j : ι) (t : ℝ) :
    variance p (fun i ↦ (1 - t) * w i + t * (Pi.single j 1 : ι → ℝ) i) =
      (1 - t) * variance p w + t * (1 - t) * ‖p j - ∑ i, w i • p i‖ ^ 2 := by
  have h₁ : ∑ i, ((1 - t) * w i + t * (Pi.single j 1 : ι → ℝ) i) * ‖p i‖ ^ 2 =
      (1 - t) * ∑ i, w i * ‖p i‖ ^ 2 + t * ‖p j‖ ^ 2 := by
    simp [add_mul, sum_add_distrib, mul_sum, mul_assoc, Pi.single_apply]
  have h₂ : ∑ i, ((1 - t) * w i + t * (Pi.single j 1 : ι → ℝ) i) • p i =
      (1 - t) • (∑ i, w i • p i) + t • p j := by
    simp [add_smul, sum_add_distrib, smul_sum, mul_smul, Pi.single_apply]
  rw [variance, h₁, h₂, variance, norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, real_inner_comm]
  ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- The simplex of weights is compact. -/
private theorem isCompact_weights : IsCompact {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
  have h₁ : IsClosed {w : ι → ℝ | ∀ i, 0 ≤ w i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have h₂ : IsClosed {w : ι → ℝ | ∑ i, w i = 1} := isClosed_eq (by fun_prop) continuous_const
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (h₁.inter h₂) fun w hw i _ ↦
      ⟨hw.1 i, hw.2 ▸ single_le_sum (fun i _ ↦ hw.1 i) (mem_univ i)⟩

/-- Moving a fraction `t ∈ [0, 1]` of the weight to the point `j` gives weights again. -/
private theorem weights_update [DecidableEq ι] {w : ι → ℝ} (hw₀ : ∀ i, 0 ≤ w i)
    (hw₁ : ∑ i, w i = 1) (j : ι) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (∀ i, 0 ≤ (1 - t) * w i + t * (Pi.single j 1 : ι → ℝ) i) ∧
      ∑ i, ((1 - t) * w i + t * (Pi.single j 1 : ι → ℝ) i) = 1 := by
  refine ⟨fun i ↦ add_nonneg (mul_nonneg (by linarith) (hw₀ i)) (mul_nonneg ht₀ ?_), ?_⟩
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hw₁, sum_pi_single']
    simp

end Variance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} (p : ι → E)

/-- **Jung's theorem for `m + 1` points** of an inner product space of any dimension: if they are
pairwise within `2 r` of each other, they lie in a closed ball of radius `jungConstant m * r`. -/
theorem exists_dist_le_of_card_le {s : Finset ι} {m : ℕ} (hs : #s ≤ m + 1) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, ∀ j ∈ s, dist (p i) (p j) ≤ 2 * r) :
    ∃ z, ∀ i ∈ s, dist (p i) z ≤ jungConstant m * r := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  have : Nonempty s := hne.to_subtype
  let q : s → E := fun i ↦ p i
  -- Weights with maximal variance.
  obtain ⟨w, ⟨hw₀, hw₁⟩, hmax⟩ := (isCompact_weights (ι := s)).exists_isMaxOn
    ⟨Pi.single (Classical.arbitrary s) 1, fun i ↦ by
      rw [Pi.single_apply]; split_ifs <;> simp, by simp⟩
    (f := variance q) (by unfold variance; fun_prop)
  -- All points are within `√V(w)` of the weighted mean.
  have hz : ∀ j, ‖q j - ∑ i, w i • q i‖ ^ 2 ≤ variance q w := by
    intro j
    set b := ‖q j - ∑ i, w i • q i‖ ^ 2
    have key : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (1 - t) * b ≤ variance q w := by
      rintro t ⟨ht₀, ht₁⟩
      have h₁ : variance q _ ≤ variance q w := hmax (weights_update hw₀ hw₁ j ht₀.le ht₁)
      rw [variance_update] at h₁
      have h₂ : t * ((1 - t) * b) ≤ t * variance q w := by linarith
      exact le_of_mul_le_mul_left h₂ ht₀
    by_contra hlt
    rw [not_le] at hlt
    have hV : 0 ≤ variance q w := by simpa using key 1 ⟨one_pos, le_rfl⟩
    have hb : 0 < b := hV.trans_lt hlt
    -- Take `t` with `(1 - t) * b` halfway between `V(w)` and `b`.
    have := key ((b - variance q w) / (2 * b)) ⟨by
      apply div_pos <;> linarith, by rw [div_le_one (by linarith)]; linarith⟩
    have h₃ : (1 - (b - variance q w) / (2 * b)) * b = (b + variance q w) / 2 := by
      field_simp
      ring
    linarith
  -- The variance is at most `D² m / (2 (m + 1))` for `D = 2 r`.
  have hV : variance q w ≤ (jungConstant m * r) ^ 2 := by
    have h₁ : 2 * variance q w ≤ (2 * r) ^ 2 * (1 - ∑ i, w i ^ 2) := by
      rw [two_mul_variance q hw₁]
      have h₂ : ∀ i j, w i * w j * ‖q i - q j‖ ^ 2 ≤
          (2 * r) ^ 2 * (w i * w j - if i = j then w i ^ 2 else 0) := fun i j ↦ by
        split_ifs with hij
        · subst hij
          simp [sq]
        · rw [sub_zero, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hw₀ i) (hw₀ j))
          rw [← dist_eq_norm]
          exact pow_le_pow_left₀ dist_nonneg (h _ i.property _ j.property) 2
      refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ h₂ i j).trans_eq ?_
      simp only [← mul_sum, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, ← sum_mul, hw₁]
      simp
    have h₃ : 1 ≤ (m + 1 : ℝ) * ∑ i, w i ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := univ) (f := w)
      rw [hw₁, one_pow, card_univ, Fintype.card_coe] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun i _ ↦ sq_nonneg _))
      exact_mod_cast hs
    have h₄ : (1 - ∑ i, w i ^ 2) ≤ m / (m + 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    rw [mul_pow, jungConstant_sq]
    have := h₁.trans (mul_le_mul_of_nonneg_left h₄ (sq_nonneg (2 * r)))
    have h₅ : (2 * r) ^ 2 * (m / (m + 1)) = 2 * (2 * m / (m + 1) * r ^ 2) := by ring
    linarith
  refine ⟨∑ i, w i • q i, fun i hi ↦ ?_⟩
  rw [dist_eq_norm]
  exact le_of_sq_le_sq ((hz ⟨i, hi⟩).trans hV) (mul_nonneg (jungConstant_nonneg m) hr)

/-- **Jung's theorem**: finitely many points of a `d`-dimensional Euclidean space that are pairwise
within `2 r` of each other lie in a closed ball of radius `√(2 d / (d + 1)) * r`. -/
theorem exists_dist_le_of_finrank [FiniteDimensional ℝ E] {s : Finset ι} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, ∀ j ∈ s, dist (p i) (p j) ≤ 2 * r) :
    ∃ z, ∀ i ∈ s, dist (p i) z ≤ jungConstant (finrank ℝ E) * r := by
  obtain ⟨z, hz⟩ := Convex.helly_theorem' (𝕜 := ℝ) (s := s)
    (F := fun i ↦ Metric.closedBall (p i) (jungConstant (finrank ℝ E) * r))
    (fun i _ ↦ convex_closedBall _ _) fun I hI hcard ↦ by
      obtain ⟨z, hz⟩ := exists_dist_le_of_card_le p hcard hr fun i hi j hj ↦
        h i (hI hi) j (hI hj)
      exact ⟨z, Set.mem_iInter₂.2 fun i hi ↦ by
        rw [Metric.mem_closedBall, dist_comm]; exact hz i hi⟩
  refine ⟨z, fun i hi ↦ ?_⟩
  rw [dist_comm]
  exact Metric.mem_closedBall.1 (Set.mem_iInter₂.1 hz i hi)
