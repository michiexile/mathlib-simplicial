/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.DiscreteMorse
public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.EulerPoincare
public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.Oriented
import Mathlib.Tactic.Ring

/-!
# The discrete Morse inequalities

For a gradient vector field `V` on a finite complex `K` with `mₙ` critical `n`-faces, and any
field `k`, the Betti numbers `βₙ = dim Hₙ(K; k)` satisfy

* the **weak Morse inequalities** `βₙ ≤ mₙ` (`DiscreteVectorField.betti_le_criticalCount`), and
* the **strong Morse inequalities**
  `∑_{n ≤ N} (-1)^{N-n} βₙ ≤ ∑_{n ≤ N} (-1)^{N-n} mₙ` for every `N`
  (`DiscreteVectorField.strong_morse_inequality`, stated after multiplying by `(-1)^N`).

## Proof

Write `rₙ₊₁` for the rank of the boundary `∂ : Cₙ₊₁ → Cₙ` and `pₙ` for the number of pairs of
`V` whose bottom face is an `n`-face. By rank–nullity, `βₙ = fₙ - rₙ - rₙ₊₁`, and
`fₙ = mₙ + pₙ₋₁ + pₙ` by counting (`DiscreteVectorField.fVector_eq`). So both families of
inequalities reduce, after telescoping, to

  `pₙ ≤ rₙ₊₁` (`DiscreteVectorField.card_pairsOfDim_le_finrank_range`):

the boundaries `∂τ` of the top faces of the pairs `(σ, τ)` in dimension `n` are linearly
independent. This is where the gradient condition enters. The coefficient of `σ` in `∂τ` is
`±1` when `σ ⊆ τ` and `0` otherwise. In a relation `∑ cᵢ ∂τᵢ = 0`, pick a pair `(σ, τ)` with
`c ≠ 0` such that no other pair with nonzero coefficient steps to it (well-foundedness of the
`V`-path relation); then `σ` appears in exactly one `∂τᵢ` with nonzero coefficient, so the
coefficient of `σ` in the relation is `±c ≠ 0`, a contradiction. In matrix terms: ordered along
`V`-paths, the matrix of `∂` from the tops to the bottoms of the pairs is triangular with `±1`
on the diagonal.

## Main declarations

* `PreAbstractSimplicialComplex.orientedBoundary_single_apply_ne_zero`,
  `PreAbstractSimplicialComplex.orientedBoundary_single_apply_eq_zero`: the coefficient of an
  `n`-face in the boundary of an `(n+1)`-face.
* `DiscreteVectorField.card_pairsOfDim_le_finrank_range`: `pₙ ≤ rank ∂ₙ₊₁`.
* `DiscreteVectorField.betti_le_criticalCount`: weak Morse inequalities.
* `DiscreteVectorField.strong_morse_inequality`: strong Morse inequalities.
-/

@[expose] public section

open CategoryTheory Module Finset

universe u

namespace PreAbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι] {K : PreAbstractSimplicialComplex ι} (k : Type u) [Field k]

/-! ### Coefficients of the boundary -/

theorem faceErase_subset {n : ℕ} (t : K.facesOfDim (n + 1)) (i : Fin (n + 2)) :
    (faceErase t i).val ⊆ t.val :=
  erase_subset _ _

theorem faceErase_injective {n : ℕ} (t : K.facesOfDim (n + 1)) :
    Function.Injective (faceErase t) := fun i j h ↦ by
  have h' : t.val.erase (t.val.orderEmbOfFin t.property.2 i) =
      t.val.erase (t.val.orderEmbOfFin t.property.2 j) :=
    congrArg Subtype.val h
  by_contra hij
  have hne : t.val.orderEmbOfFin t.property.2 i ≠ t.val.orderEmbOfFin t.property.2 j :=
    fun e ↦ hij ((t.val.orderEmbOfFin t.property.2).injective e)
  have : t.val.orderEmbOfFin t.property.2 i ∈ t.val.erase (t.val.orderEmbOfFin t.property.2 j) :=
    mem_erase.2 ⟨hne, orderEmbOfFin_mem _ _ _⟩
  rw [← h'] at this
  exact (notMem_erase _ _) this

/-- Every `n`-face contained in an `(n+1)`-face `t` is obtained by erasing one of its vertices. -/
theorem exists_faceErase_eq {n : ℕ} (t : K.facesOfDim (n + 1)) (s : K.facesOfDim n)
    (h : s.val ⊆ t.val) : ∃ i, faceErase t i = s := by
  have hcard : s.val.card < t.val.card := by rw [s.property.2, t.property.2]; omega
  obtain ⟨v, hvt, hvs⟩ := exists_of_ssubset (ssubset_of_subset_of_ne h fun e ↦ by
    rw [e] at hcard; exact lt_irrefl _ hcard)
  have hv : v ∈ Set.range (t.val.orderEmbOfFin t.property.2) := by
    rw [range_orderEmbOfFin]; exact hvt
  obtain ⟨i, hi⟩ := hv
  refine ⟨i, Subtype.ext ?_⟩
  change t.val.erase (t.val.orderEmbOfFin t.property.2 i) = s.val
  rw [hi]
  refine (eq_of_subset_of_card_le (fun x hx ↦ mem_erase.2 ⟨by rintro rfl; exact hvs hx, h hx⟩)
    ?_).symm
  rw [card_erase_of_mem hvt, s.property.2, t.property.2]
  omega

/-- If the `n`-face `s` is not contained in the `(n+1)`-face `t`, it does not appear in `∂t`,
over any ring. -/
theorem orientedBoundary_single_apply_eq_zero (R : Type u) [Ring R] {n : ℕ}
    (t : K.facesOfDim (n + 1)) (s : K.facesOfDim n) (h : ¬ s.val ⊆ t.val) :
    K.orientedBoundary R n (Finsupp.single t 1) s = 0 := by
  rw [orientedBoundary_single, sum_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [smul_apply, Finsupp.single_apply,
    ite_eq_right fun e ↦ h (by rw [e]; exact faceErase_subset t i),
    smul_zero]

/-- If the `n`-face `s` is contained in the `(n+1)`-face `t`, it appears in `∂t` with
coefficient `±1`. -/
theorem orientedBoundary_single_apply_ne_zero {n : ℕ} (t : K.facesOfDim (n + 1))
    (s : K.facesOfDim n) (h : s.val ⊆ t.val) :
    K.orientedBoundary k n (Finsupp.single t 1) s ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := exists_faceErase_eq t s h
  rw [orientedBoundary_single, sum_apply, sum_eq_single i₀]
  · rw [smul_apply, Finsupp.single_apply, ite_eq_left hi₀.symm, zsmul_eq_mul, mul_one]
    push_cast
    exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  · intro i _ hi
    rw [smul_apply, Finsupp.single_apply,
      ite_eq_right fun e ↦ hi (faceErase_injective t (e.symm.trans hi₀.symm)), smul_zero]
  · intro h; exact absurd (mem_univ _) h

/-! ### Rank–nullity for oriented chains -/

variable [Fintype ι] [DecidablePred (· ∈ K)]

omit [Fintype ι] [DecidablePred (· ∈ K)] in
theorem finiteDimensional_orientedChainComplex_X [Finite ι] (m : ℕ) :
    FiniteDimensional k ((K.orientedChainComplex k).X m) := by
  classical
  have := Fintype.ofFinite ι
  exact (inferInstance : FiniteDimensional k (K.facesOfDim m →₀ k))

theorem finrank_orientedChainComplex_X (m : ℕ) :
    finrank k ((K.orientedChainComplex k).X m) = K.fVector m := by
  change finrank k (K.facesOfDim m →₀ k) = _
  rw [finrank_finsupp_self, card_facesOfDim]

/-- Rank–nullity on the oriented chain complex in degree `0`: `β₀ + rank ∂₁ = f₀`. -/
theorem betti_zero_add_finrank_range :
    K.betti k 0 + finrank k (LinearMap.range (K.orientedBoundary k 0)) = K.fVector 0 := by
  let C := K.orientedChainComplex k
  have := finiteDimensional_orientedChainComplex_X k (K := K)
  have h1 : finrank k (C.homology 0) + finrank k (LinearMap.range (C.d (0 + 1) 0).hom) =
      finrank k (LinearMap.ker (C.d 0 (0 - 1)).hom) := C.finrank_homology_add_finrank_range 0
  have h2 : finrank k (C.X 0) = finrank k (LinearMap.ker (C.d 0 (0 - 1)).hom) +
      finrank k (LinearMap.range (C.d 0 (0 - 1)).hom) := C.finrank_X_eq 0
  have h3 : finrank k (LinearMap.range (C.d 0 (0 - 1)).hom) = 0 := by
    rw [show C.d 0 (0 - 1) = 0 from C.shape _ _ (by simp)]
    exact ChainComplex.finrank_range_zero_hom
  rw [betti, (K.homologyIsoOriented k 0).toLinearEquiv.finrank_eq,
    ← finrank_orientedChainComplex_X k (K := K) 0]
  change finrank k (C.homology 0) + finrank k (LinearMap.range (C.d (0 + 1) 0).hom) =
    finrank k (C.X 0)
  omega

/-- Rank–nullity on the oriented chain complex in degree `m + 1`:
`βₘ₊₁ + rank ∂ₘ₊₂ + rank ∂ₘ₊₁ = fₘ₊₁`. -/
theorem betti_succ_add_finrank_range (m : ℕ) :
    K.betti k (m + 1) + finrank k (LinearMap.range (K.orientedBoundary k (m + 1))) +
      finrank k (LinearMap.range (K.orientedBoundary k m)) = K.fVector (m + 1) := by
  let C := K.orientedChainComplex k
  have := finiteDimensional_orientedChainComplex_X k (K := K)
  have h1 : finrank k (C.homology (m + 1)) +
      finrank k (LinearMap.range (C.d (m + 1 + 1) (m + 1)).hom) =
      finrank k (LinearMap.ker (C.d (m + 1) m).hom) := C.finrank_homology_add_finrank_range _
  have h2 : finrank k (C.X (m + 1)) = finrank k (LinearMap.ker (C.d (m + 1) m).hom) +
      finrank k (LinearMap.range (C.d (m + 1) m).hom) := C.finrank_X_eq _
  rw [betti, (K.homologyIsoOriented k (m + 1)).toLinearEquiv.finrank_eq,
    ← finrank_orientedChainComplex_X k (K := K) (m + 1)]
  change finrank k (C.homology (m + 1)) +
      finrank k (LinearMap.range (C.d (m + 1 + 1) (m + 1)).hom) +
      finrank k (LinearMap.range (C.d (m + 1) m).hom) = finrank k (C.X (m + 1))
  omega

namespace DiscreteVectorField

variable (V : K.DiscreteVectorField)

/-- The top face of a pair in dimension `n`, as an `(n+1)`-face. -/
def topFace {n : ℕ} (p : V.pairsOfDim n) : K.facesOfDim (n + 1) :=
  ⟨p.val.2, V.snd_mem _ (mem_filter.1 p.property).1,
   by rw [V.card_snd _ (mem_filter.1 p.property).1,
    (mem_filter.1 p.property).2]⟩

/-- The bottom face of a pair in dimension `n`, as an `n`-face. -/
def bottomFace {n : ℕ} (p : V.pairsOfDim n) : K.facesOfDim n :=
  ⟨p.val.1, V.fst_mem _ (mem_filter.1 p.property).1, (mem_filter.1 p.property).2⟩

omit [Fintype ι] [DecidablePred (· ∈ K)] in
/-- **The key estimate.** For a gradient vector field, the boundaries of the top faces of the
pairs in dimension `n` are linearly independent, so the rank of `∂ : Cₙ₊₁ → Cₙ` is at least the
number of such pairs. -/
theorem card_pairsOfDim_le_finrank_range [Finite ι] (hV : V.IsGradient) (n : ℕ) :
    (V.pairsOfDim n).card ≤ finrank k (LinearMap.range (K.orientedBoundary k n)) := by
  classical
  have : FiniteDimensional k (K.facesOfDim n →₀ k) :=
    finiteDimensional_orientedChainComplex_X k (K := K) n
  let v : V.pairsOfDim n → K.facesOfDim n →₀ k :=
    fun p ↦ K.orientedBoundary k n (Finsupp.single (V.topFace p) 1)
  -- Pairs in dimension `n` are pairs of `V`; pull the `V`-path relation back.
  let incl : V.pairsOfDim n → V.pairs := fun p ↦ ⟨p.val, (mem_filter.1 p.property).1⟩
  have hwf : WellFounded (fun p q ↦ V.PathRel (incl p) (incl q)) := InvImage.wf _ hV
  have hli : LinearIndependent k v := by
    rw [linearIndependent_iff']
    intro s g hsum
    by_contra hne
    push Not at hne
    obtain ⟨m, ⟨hms, hgm⟩, hmin⟩ := hwf.has_min {p | p ∈ s ∧ g p ≠ 0} hne
    have h := congrArg (fun c ↦ c (V.bottomFace m)) hsum
    simp only [sum_apply, smul_apply, smul_eq_mul,
      FunLike.coe_zero, Pi.zero_apply] at h
    rw [sum_eq_single m] at h
    · exact mul_ne_zero hgm (orientedBoundary_single_apply_ne_zero k _ _
        (V.fst_subset_snd _ (mem_filter.1 m.property).1)) h
    · intro p hps hpm
      by_cases hgp : g p = 0
      · rw [hgp, zero_mul]
      · have hns : ¬ (V.bottomFace m).val ⊆ (V.topFace p).val := fun hsub ↦ hmin p ⟨hps, hgp⟩
          ⟨fun e ↦ hpm (Subtype.ext (by simpa [incl] using congrArg Subtype.val e)), hsub,
            by
              change m.val.1.card = p.val.1.card
              rw [(mem_filter.1 m.property).2, (mem_filter.1 p.property).2]⟩
        rw [orientedBoundary_single_apply_eq_zero k _ _ hns, mul_zero]
    · intro h; exact absurd hms h
  let v' : V.pairsOfDim n → LinearMap.range (K.orientedBoundary k n) :=
    fun p ↦ ⟨v p, LinearMap.mem_range_self _ _⟩
  have hli' : LinearIndependent k v' :=
    LinearIndependent.of_comp (LinearMap.range (K.orientedBoundary k n)).subtype hli
  simpa using hli'.fintype_card_le_finrank

/-! ### The Morse inequalities -/

/-- **Weak Morse inequalities**: the `n`-th Betti number is at most the number of critical
`n`-faces of any gradient vector field. -/
theorem betti_le_criticalCount (hV : V.IsGradient) (n : ℕ) :
    K.betti k n ≤ V.criticalCount n := by
  have hf := V.fVector_eq n
  have hp := V.card_pairsOfDim_le_finrank_range k hV n
  cases n with
  | zero =>
    have hb := betti_zero_add_finrank_range k (K := K)
    rw [pairsOfTopDim_zero, card_empty] at hf
    omega
  | succ m =>
    have hb := betti_succ_add_finrank_range k (K := K) m
    rw [pairsOfTopDim_succ] at hf
    have hp' := V.card_pairsOfDim_le_finrank_range k hV m
    omega

/-- **Strong Morse inequalities**: for every `N`,
`∑_{n ≤ N} (-1)^{N-n} βₙ ≤ ∑_{n ≤ N} (-1)^{N-n} mₙ`, written here as
`(-1)^N ∑_{n ≤ N} (-1)^n βₙ ≤ (-1)^N ∑_{n ≤ N} (-1)^n mₙ`. -/
theorem strong_morse_inequality (hV : V.IsGradient) (N : ℕ) :
    (-1 : ℤ) ^ N * ∑ n ∈ range (N + 1), (-1 : ℤ) ^ n * K.betti k n ≤
      (-1 : ℤ) ^ N * ∑ n ∈ range (N + 1), (-1 : ℤ) ^ n * V.criticalCount n := by
  let r : ℕ → ℤ := fun n ↦ finrank k (LinearMap.range (K.orientedBoundary k n))
  let p : ℕ → ℤ := fun n ↦ (V.pairsOfDim n).card
  -- `(-1)^N ∑ (-1)^n βₙ = (-1)^N ∑ (-1)^n fₙ - r_{N+1}`, and the same with `m` and `p`.
  have hβ : ∀ N, ∑ n ∈ range (N + 1), (-1 : ℤ) ^ n * K.betti k n =
      ∑ n ∈ range (N + 1), (-1 : ℤ) ^ n * K.fVector n - (-1) ^ N * r N := by
    intro N
    induction N with
    | zero =>
      have := betti_zero_add_finrank_range k (K := K)
      simp only [zero_add, range_one, sum_singleton, pow_zero, one_mul, r]
      omega
    | succ N ih =>
      have := betti_succ_add_finrank_range k (K := K) N
      rw [sum_range_succ _ (N + 1), ih, sum_range_succ _ (N + 1), pow_succ]
      have h : (K.betti k (N + 1) : ℤ) = K.fVector (N + 1) - r (N + 1) - r N := by
        simp only [r]; omega
      rw [h]
      ring
  have hm : ∀ N, ∑ n ∈ range (N + 1), (-1 : ℤ) ^ n * V.criticalCount n =
      ∑ n ∈ range (N + 1), (-1 : ℤ) ^ n * K.fVector n - (-1) ^ N * p N := by
    intro N
    induction N with
    | zero =>
      have := V.fVector_eq 0
      rw [pairsOfTopDim_zero, card_empty] at this
      simp only [zero_add, range_one, sum_singleton, pow_zero, one_mul, p]
      omega
    | succ N ih =>
      have := V.fVector_eq (N + 1)
      rw [pairsOfTopDim_succ] at this
      rw [sum_range_succ _ (N + 1), ih, sum_range_succ _ (N + 1), pow_succ]
      have h : (V.criticalCount (N + 1) : ℤ) = K.fVector (N + 1) - p (N + 1) - p N := by
        simp only [p]; omega
      rw [h]
      ring
  have hsq : (-1 : ℤ) ^ N * (-1) ^ N = 1 := by rw [← mul_pow]; simp
  rw [hβ, hm, mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, hsq, one_mul, one_mul]
  have := V.card_pairsOfDim_le_finrank_range k hV N
  simp only [r, p]
  omega

end DiscreteVectorField

end PreAbstractSimplicialComplex
