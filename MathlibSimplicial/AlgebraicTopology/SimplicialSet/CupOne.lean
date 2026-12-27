/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialSet.CupProduct
public import Mathlib.Tactic.LinearCombination

/-!
# Steenrod's cup-1 product

The cup product of cochains is not graded-commutative: `f ⌣ g` and `g ⌣ f` evaluate `f` and
`g` on different faces of a simplex. Steenrod's **cup-1 product** measures the failure. For a
`p`-cochain `f` and a `q`-cochain `g` with `p + q = n + 1` it is the `n`-cochain

  `(f ⌣₁ g)(x) = ∑_{i < p} (-1)^((p - i)(q + 1)) f(x|{0, …, i, i + q, …, n}) g(x|{i, …, i + q})`,

where `x|S` is the face of `x` on the vertices in `S`. The inner face `{i, …, i + q}` has `q + 1`
vertices and the outer face `{0, …, i} ∪ {i + q, …, n}` has `p + 1`; they share the two vertices
`i` and `i + q`. The cup-1 product satisfies (`SSet.coboundary_cupOne`)

  `δ(f ⌣₁ g) = δf ⌣₁ g + (-1)ᵖ f ⌣₁ δg + (-1)^(p+q+1) (f ⌣ g - (-1)^(pq) g ⌣ f)`,

so for cocycles `f` and `g`, the commutator `f ⌣ g - (-1)^(pq) g ⌣ f` is the coboundary of
`±(f ⌣₁ g)` (`SSet.cup_sub_cup_eq_coboundary`). On cohomology this is graded commutativity,
`SSet.Cohomology.cup_comm` in `CohomologyRing.lean`.

## Main declarations

* `SimplexCategory.δNat`, `SimplexCategory.cupOneOuter`, `SimplexCategory.cupOneInner`: the face
  maps used in the formula, indexed by natural numbers.
* `SSet.cupOne`: the cup-1 product.
* `SSet.coboundary_cupOne`: the coboundary formula above.
* `SSet.cup_sub_cup_eq_coboundary`: for cocycles, `f ⌣ g - (-1)^(pq) g ⌣ f` is a coboundary.
* `SSet.cochainMap_cupOne`: the cup-1 product is natural.

## Implementation notes

* **Indexing by natural numbers.** Sums over faces are written as sums over `Finset.range` with
  natural number indices, and the face maps `δNat n k` take `k : ℕ`. The proof of the coboundary
  formula splits the range of `k` into pieces whose bounds depend on `i` (`k ≤ i`,
  `i < k ≤ i + q`, `k > i + q`), which is awkward with `Fin` indices. The maps are truncated
  (`min n …`), so that they are defined for every value of the parameters; the truncation never
  takes effect for the parameters that occur in the formulas.
* **The combinatorial core.** The coboundary formula is first proved for arbitrary functions
  `F` and `G` on the maps `⦋p⦌ ⟶ ⦋n + 1⦌` and `⦋q⦌ ⟶ ⦋n + 1⦌` (`SSet.cupOne_core`), and then
  applied to `F α = f (X.map α.op x)` and `G β = g (X.map β.op x)`. Every identity used is an
  equality of maps in the simplex category, checked pointwise by `omega`. The terms cancel as
  follows: for each `i`, the faces `k ≤ i` of the outer face, `k` between `i` and `i + q`, and
  `k > i + q` give the terms of `δf ⌣₁ g` and `f ⌣₁ δg`; the remaining terms of those two
  telescope, leaving `f ⌣ g` and `g ⌣ f`.
* **Signs.** The sign convention `(-1)^((p - i)(q + 1))` makes the sign of a term of
  `δf ⌣₁ g` agree with the matching term of `δ(f ⌣₁ g)` after shifting `i` by one. The signs
  were checked numerically before the proof was written.

## References

* N. E. Steenrod, *Products of cocycles and extensions of mappings*, Ann. of Math. 48 (1947).
-/

@[expose] public section

open CategoryTheory Simplicial Opposite Finset

universe u v

namespace SimplexCategory

/-- The face map `⦋n⦌ ⟶ ⦋n + 1⦌` that skips the vertex `k`, indexed by a natural number:
`j ↦ j` for `j < k` and `j ↦ j + 1` otherwise. For `k ≤ n + 1` this is `δ k`
(`SimplexCategory.δ_eq_δNat`). -/
def δNat (n k : ℕ) : ⦋n⦌ ⟶ ⦋n + 1⦌ :=
  mkHom ⟨fun j ↦ ⟨if (j : ℕ) < k then j else j + 1, by split_ifs <;> omega⟩,
    fun a b hab ↦ Fin.mk_le_mk.2 (by have := Fin.le_def.1 hab; split_ifs <;> omega)⟩

/-- The outer face of the cup-1 product, `⦋p⦌ ⟶ ⦋n⦌`, on the vertices `{0, …, i}` and
`{i + q, …, n}` (when `p + q = n + 1`): `j ↦ j` for `j ≤ i` and `j ↦ j + q - 1` otherwise,
truncated at `n`. -/
def cupOneOuter (p q n i : ℕ) : ⦋p⦌ ⟶ ⦋n⦌ :=
  mkHom ⟨fun j ↦ ⟨min n (if (j : ℕ) ≤ i then j else j + q - 1), by omega⟩,
    fun a b hab ↦ Fin.mk_le_mk.2 (by have := Fin.le_def.1 hab; split_ifs <;> omega)⟩

/-- The inner face of the cup-1 product, `⦋q⦌ ⟶ ⦋n⦌`, on the vertices `{i, …, i + q}`:
`j ↦ i + j`, truncated at `n`. -/
def cupOneInner (q n i : ℕ) : ⦋q⦌ ⟶ ⦋n⦌ :=
  mkHom ⟨fun j ↦ ⟨min n (i + j), by omega⟩,
    fun a b hab ↦ Fin.mk_le_mk.2 (by have := Fin.le_def.1 hab; omega)⟩

@[simp]
theorem δNat_toOrderHom_apply (n k : ℕ) (j : Fin (⦋n⦌.len + 1)) :
    (δNat n k).toOrderHom j = (⟨if (j : ℕ) < k then j else j + 1,
      by simp only [len_mk] at j ⊢; split_ifs <;> omega⟩ : Fin (⦋n + 1⦌.len + 1)) :=
  rfl

@[simp]
theorem cupOneOuter_toOrderHom_apply (p q n i : ℕ) (j : Fin (⦋p⦌.len + 1)) :
    (cupOneOuter p q n i).toOrderHom j = (⟨min n (if (j : ℕ) ≤ i then j else j + q - 1),
      by simp only [len_mk]; omega⟩ : Fin (⦋n⦌.len + 1)) :=
  rfl

@[simp]
theorem cupOneInner_toOrderHom_apply (q n i : ℕ) (j : Fin (⦋q⦌.len + 1)) :
    (cupOneInner q n i).toOrderHom j =
      (⟨min n (i + j), by simp only [len_mk]; omega⟩ : Fin (⦋n⦌.len + 1)) :=
  rfl

/-- Prove an equality of maps `⦋a⦌ ⟶ ⦋b⦌` built from `front`, `back`, `δNat`, `cupOneOuter` and
`cupOneInner` by computing their values, splitting the `if`s, and using `omega`. -/
local macro "simplex_ext" : tactic => `(tactic| (
  refine hom_ext_val fun j ↦ ?_
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, front_toOrderHom_apply,
    back_toOrderHom_apply, δNat_toOrderHom_apply, cupOneOuter_toOrderHom_apply,
    cupOneInner_toOrderHom_apply, δ_toOrderHom_apply, Fin.succAbove, Fin.lt_def,
    apply_ite Fin.val, Fin.val_castSucc, Fin.val_succ, Fin.val_mk] <;>
  (try split_ifs) <;> omega))

theorem δ_eq_δNat {n : ℕ} (k : Fin (n + 2)) : δ k = δNat n k := by
  simplex_ext

/-! The identities between face maps used in the proof of `SSet.coboundary_cupOne`. In all of
them `p + q = n + 1`. -/

section

variable {p q n i : ℕ}

theorem cupOneOuter_comp_δNat_of_le (h : p + q = n + 1) (hi : i < p) {k : ℕ} (hk : k ≤ i) :
    cupOneOuter p q n i ≫ δNat n k = δNat p k ≫ cupOneOuter (p + 1) q (n + 1) (i + 1) := by
  simplex_ext

theorem cupOneInner_comp_δNat_of_le (h : p + q = n + 1) (hi : i < p) {k : ℕ} (hk : k ≤ i) :
    cupOneInner q n i ≫ δNat n k = cupOneInner q (n + 1) (i + 1) := by
  simplex_ext

theorem cupOneOuter_comp_δNat_inner (h : p + q = n + 1) (hi : i < p) {j : ℕ} (hj : j < q) :
    cupOneOuter p q n i ≫ δNat n (i + 1 + j) = cupOneOuter p (q + 1) (n + 1) i := by
  simplex_ext

theorem cupOneInner_comp_δNat_inner (h : p + q = n + 1) (hi : i < p) {j : ℕ} (hj : j < q) :
    cupOneInner q n i ≫ δNat n (i + 1 + j) = δNat q (1 + j) ≫ cupOneInner (q + 1) (n + 1) i := by
  simplex_ext

theorem cupOneOuter_comp_δNat_of_gt (h : p + q = n + 1) (hi : i < p) (j : ℕ) :
    cupOneOuter p q n i ≫ δNat n (i + 1 + q + j) =
      δNat p (i + 1 + 1 + j) ≫ cupOneOuter (p + 1) q (n + 1) i := by
  simplex_ext

theorem cupOneInner_comp_δNat_of_gt (h : p + q = n + 1) (hi : i < p) (j : ℕ) :
    cupOneInner q n i ≫ δNat n (i + 1 + q + j) = cupOneInner q (n + 1) i := by
  simplex_ext

theorem δNat_succ_comp_cupOneOuter_succ (h : p + q = n + 1) :
    δNat p (i + 1) ≫ cupOneOuter (p + 1) q (n + 1) (i + 1) = cupOneOuter p (q + 1) (n + 1) i := by
  simplex_ext

theorem cupOneInner_succ_eq :
    cupOneInner q (n + 1) (i + 1) = δNat q 0 ≫ cupOneInner (q + 1) (n + 1) i := by
  simplex_ext

theorem δNat_succ_comp_cupOneOuter (h : p + q = n + 1) :
    δNat p (i + 1) ≫ cupOneOuter (p + 1) q (n + 1) i = cupOneOuter p (q + 1) (n + 1) i := by
  simplex_ext

theorem cupOneInner_eq_δNat_last :
    cupOneInner q (n + 1) i = δNat q (1 + q) ≫ cupOneInner (q + 1) (n + 1) i := by
  simplex_ext

theorem δNat_zero_comp_cupOneOuter_zero (h : p + q = n + 1) :
    δNat p 0 ≫ cupOneOuter (p + 1) q (n + 1) 0 = back (show p ≤ n + 1 by omega) := by
  simplex_ext

theorem cupOneInner_zero (h : p + q = n + 1) :
    cupOneInner q (n + 1) 0 = front (show q ≤ n + 1 by omega) := by
  simplex_ext

theorem δNat_last_comp_cupOneOuter_last (h : p + q = n + 1) :
    δNat p (p + 1) ≫ cupOneOuter (p + 1) q (n + 1) p = front (show p ≤ n + 1 by omega) := by
  simplex_ext

theorem cupOneInner_last (h : p + q = n + 1) :
    cupOneInner q (n + 1) p = back (show q ≤ n + 1 by omega) := by
  simplex_ext

end

end SimplexCategory

namespace SSet

open SimplexCategory

variable {X : SSet.{u}} {R : Type v} [CommRing R]

/-- The **cup-1 product** of a `p`-cochain `f` and a `q`-cochain `g`, an `n`-cochain for
`p + q = n + 1`:
`(f ⌣₁ g)(x) = ∑_{i < p} (-1)^((p - i)(q + 1)) f(x|{0, …, i, i + q, …, n}) g(x|{i, …, i + q})`.
The proof `_h` only records the degrees, as for `SSet.cup`. -/
def cupOne {p q n : ℕ} (_h : p + q = n + 1) (f : X _⦋p⦌ → R) (g : X _⦋q⦌ → R) : X _⦋n⦌ → R :=
  fun x ↦ ∑ i ∈ range p, (-1 : R) ^ ((p - i) * (q + 1)) *
    (f (X.map (cupOneOuter p q n i).op x) * g (X.map (cupOneInner q n i).op x))

theorem cupOne_apply {p q n : ℕ} (h : p + q = n + 1) (f : X _⦋p⦌ → R) (g : X _⦋q⦌ → R)
    (x : X _⦋n⦌) :
    cupOne h f g x = ∑ i ∈ range p, (-1 : R) ^ ((p - i) * (q + 1)) *
      (f (X.map (cupOneOuter p q n i).op x) * g (X.map (cupOneInner q n i).op x)) :=
  rfl

/-- The coboundary as a sum over `Finset.range`, with the face maps `δNat`. -/
theorem coboundary_apply_range {n : ℕ} (f : X _⦋n⦌ → R) (x : X _⦋n + 1⦌) :
    X.coboundary R n f x = ∑ k ∈ range (n + 2), (-1 : R) ^ k * f (X.map (δNat n k).op x) := by
  rw [coboundary_apply, Finset.sum_range (fun k ↦ (-1 : R) ^ k * f (X.map (δNat n k).op x))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [SimplicialObject.δ, δ_eq_δNat]

/-- The combinatorial heart of `SSet.coboundary_cupOne`, for arbitrary functions `F` and `G` on
maps out of `⦋p⦌` and `⦋q⦌`. The four lines of the right side are `δf ⌣₁ g`, `f ⌣₁ δg`, and the
two cup products. -/
theorem cupOne_core {p q n : ℕ} (h : p + q = n + 1) (F : (⦋p⦌ ⟶ ⦋n + 1⦌) → R)
    (G : (⦋q⦌ ⟶ ⦋n + 1⦌) → R) :
    ∑ k ∈ range (n + 2), (-1 : R) ^ k * ∑ i ∈ range p, (-1 : R) ^ ((p - i) * (q + 1)) *
      (F (cupOneOuter p q n i ≫ δNat n k) * G (cupOneInner q n i ≫ δNat n k)) =
    ∑ i ∈ range (p + 1), (-1 : R) ^ ((p + 1 - i) * (q + 1)) *
      ((∑ l ∈ range (p + 2), (-1 : R) ^ l * F (δNat p l ≫ cupOneOuter (p + 1) q (n + 1) i)) *
        G (cupOneInner q (n + 1) i)) +
    (-1 : R) ^ p * ∑ i ∈ range p, (-1 : R) ^ ((p - i) * (q + 1 + 1)) *
      (F (cupOneOuter p (q + 1) (n + 1) i) *
        ∑ l ∈ range (q + 2), (-1 : R) ^ l * G (δNat q l ≫ cupOneInner (q + 1) (n + 1) i)) +
    (-1 : R) ^ (p + q + 1) * (F (front (show p ≤ n + 1 by omega)) *
      G (back (show q ≤ n + 1 by omega)) - (-1 : R) ^ (p * q) *
        (G (front (show q ≤ n + 1 by omega)) * F (back (show p ≤ n + 1 by omega)))) := by
  -- The sign identity behind the middle terms.
  have sgn : ∀ i ≤ p, (-1 : R) ^ p * (-1) ^ ((p - i) * (q + 1 + 1)) =
      (-1) ^ i * (-1) ^ ((p - i) * (q + 1)) := by
    intro i hi
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_sub_cancel_left]
    have e : (-1 : R) ^ r * (-1) ^ r = 1 := by rw [← mul_pow]; simp
    linear_combination ((-1 : R) ^ i * (-1) ^ (r * (q + 1))) * e
  -- Step 1: split the faces `k` of each term of `δ(f ⌣₁ g)` into `k ≤ i`, `i < k ≤ i + q` and
  -- `k > i + q`.
  have hL : ∑ k ∈ range (n + 2), (-1 : R) ^ k * ∑ i ∈ range p, (-1 : R) ^ ((p - i) * (q + 1)) *
      (F (cupOneOuter p q n i ≫ δNat n k) * G (cupOneInner q n i ≫ δNat n k)) =
      ∑ i ∈ range p, ∑ k ∈ range (i + 1), (-1 : R) ^ k * ((-1 : R) ^ ((p - i) * (q + 1)) *
        (F (δNat p k ≫ cupOneOuter (p + 1) q (n + 1) (i + 1)) *
          G (cupOneInner q (n + 1) (i + 1)))) +
      ∑ i ∈ range p, ∑ j ∈ range q, (-1 : R) ^ (i + 1 + j) * ((-1 : R) ^ ((p - i) * (q + 1)) *
        (F (cupOneOuter p (q + 1) (n + 1) i) *
          G (δNat q (1 + j) ≫ cupOneInner (q + 1) (n + 1) i))) +
      ∑ i ∈ range p, ∑ j ∈ range (p - i), (-1 : R) ^ (i + 1 + q + j) *
        ((-1 : R) ^ ((p - i) * (q + 1)) *
          (F (δNat p (i + 1 + 1 + j) ≫ cupOneOuter (p + 1) q (n + 1) i) *
            G (cupOneInner q (n + 1) i))) := by
    simp_rw [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [show n + 2 = i + 1 + q + (p - i) by omega, Finset.sum_range_add, Finset.sum_range_add]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
      refine Finset.sum_congr rfl fun k hk ↦ ?_ <;> rw [Finset.mem_range] at hk
    · rw [cupOneOuter_comp_δNat_of_le h hi (by omega), cupOneInner_comp_δNat_of_le h hi (by omega)]
    · rw [cupOneOuter_comp_δNat_inner h hi hk, cupOneInner_comp_δNat_inner h hi hk]
    · rw [cupOneOuter_comp_δNat_of_gt h hi, cupOneInner_comp_δNat_of_gt h hi]
  -- Step 2: split the faces `l` of each term of `δf ⌣₁ g` into `l < i`, `l = i`, `l = i + 1`
  -- and `l > i + 1`, and match them with the terms of step 1.
  have hR₁ : ∑ i ∈ range (p + 1), (-1 : R) ^ ((p + 1 - i) * (q + 1)) *
      ((∑ l ∈ range (p + 2), (-1 : R) ^ l * F (δNat p l ≫ cupOneOuter (p + 1) q (n + 1) i)) *
        G (cupOneInner q (n + 1) i)) =
      ∑ i ∈ range p, ∑ k ∈ range (i + 1), (-1 : R) ^ k * ((-1 : R) ^ ((p - i) * (q + 1)) *
        (F (δNat p k ≫ cupOneOuter (p + 1) q (n + 1) (i + 1)) *
          G (cupOneInner q (n + 1) (i + 1)))) +
      ∑ i ∈ range p, ∑ j ∈ range (p - i), (-1 : R) ^ (i + 1 + q + j) *
        ((-1 : R) ^ ((p - i) * (q + 1)) *
          (F (δNat p (i + 1 + 1 + j) ≫ cupOneOuter (p + 1) q (n + 1) i) *
            G (cupOneInner q (n + 1) i))) +
      ∑ i ∈ range p, (-1 : R) ^ ((p - i) * (q + 1)) * (-1) ^ (i + 1) *
        (F (cupOneOuter p (q + 1) (n + 1) i) * G (δNat q 0 ≫ cupOneInner (q + 1) (n + 1) i)) +
      ∑ i ∈ range p, (-1 : R) ^ ((p - i) * (q + 1)) * (-1) ^ (q + 1) * (-1) ^ (i + 1) *
        (F (cupOneOuter p (q + 1) (n + 1) i) *
          G (δNat q (1 + q) ≫ cupOneInner (q + 1) (n + 1) i)) +
      (-1 : R) ^ ((p + 1) * (q + 1)) *
        (F (back (show p ≤ n + 1 by omega)) * G (front (show q ≤ n + 1 by omega))) +
      (-1 : R) ^ (q + 1) * (-1) ^ (p + 1) *
        (F (front (show p ≤ n + 1 by omega)) * G (back (show q ≤ n + 1 by omega))) := by
    have split : ∀ i ∈ range (p + 1), (-1 : R) ^ ((p + 1 - i) * (q + 1)) *
        ((∑ l ∈ range (p + 2), (-1 : R) ^ l * F (δNat p l ≫ cupOneOuter (p + 1) q (n + 1) i)) *
          G (cupOneInner q (n + 1) i)) =
        ∑ l ∈ range i, (-1 : R) ^ ((p + 1 - i) * (q + 1)) *
          ((-1 : R) ^ l * F (δNat p l ≫ cupOneOuter (p + 1) q (n + 1) i) *
            G (cupOneInner q (n + 1) i)) +
        (-1 : R) ^ ((p + 1 - i) * (q + 1)) *
          ((-1 : R) ^ i * F (δNat p i ≫ cupOneOuter (p + 1) q (n + 1) i) *
            G (cupOneInner q (n + 1) i)) +
        (-1 : R) ^ ((p + 1 - i) * (q + 1)) *
          ((-1 : R) ^ (i + 1) * F (δNat p (i + 1) ≫ cupOneOuter (p + 1) q (n + 1) i) *
            G (cupOneInner q (n + 1) i)) +
        ∑ j ∈ range (p - i), (-1 : R) ^ ((p + 1 - i) * (q + 1)) *
          ((-1 : R) ^ (i + 1 + 1 + j) *
            F (δNat p (i + 1 + 1 + j) ≫ cupOneOuter (p + 1) q (n + 1) i) *
            G (cupOneInner q (n + 1) i)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.sum_mul, Finset.mul_sum, show p + 2 = i + 1 + 1 + (p - i) by omega,
        Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [Finset.sum_congr rfl split, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self,
      Finset.sum_range_zero, add_zero, add_zero]
    have e₁ : ∀ i ∈ range p, ∑ l ∈ range (i + 1), (-1 : R) ^ ((p + 1 - (i + 1)) * (q + 1)) *
        ((-1 : R) ^ l * F (δNat p l ≫ cupOneOuter (p + 1) q (n + 1) (i + 1)) *
          G (cupOneInner q (n + 1) (i + 1))) =
        ∑ k ∈ range (i + 1), (-1 : R) ^ k * ((-1 : R) ^ ((p - i) * (q + 1)) *
          (F (δNat p k ≫ cupOneOuter (p + 1) q (n + 1) (i + 1)) *
            G (cupOneInner q (n + 1) (i + 1)))) := fun i _ ↦
      Finset.sum_congr rfl fun l _ ↦ by rw [Nat.add_sub_add_right]; ring
    have e₂ : ∀ i ∈ range p, (-1 : R) ^ ((p + 1 - (i + 1)) * (q + 1)) *
        ((-1 : R) ^ (i + 1) * F (δNat p (i + 1) ≫ cupOneOuter (p + 1) q (n + 1) (i + 1)) *
          G (cupOneInner q (n + 1) (i + 1))) =
        (-1 : R) ^ ((p - i) * (q + 1)) * (-1) ^ (i + 1) *
          (F (cupOneOuter p (q + 1) (n + 1) i) * G (δNat q 0 ≫ cupOneInner (q + 1) (n + 1) i)) :=
      fun i _ ↦ by
        rw [Nat.add_sub_add_right, δNat_succ_comp_cupOneOuter_succ h, cupOneInner_succ_eq]; ring
    have e₃ : ∀ i ∈ range p, (-1 : R) ^ ((p + 1 - i) * (q + 1)) *
        ((-1 : R) ^ (i + 1) * F (δNat p (i + 1) ≫ cupOneOuter (p + 1) q (n + 1) i) *
          G (cupOneInner q (n + 1) i)) =
        (-1 : R) ^ ((p - i) * (q + 1)) * (-1) ^ (q + 1) * (-1) ^ (i + 1) *
          (F (cupOneOuter p (q + 1) (n + 1) i) *
            G (δNat q (1 + q) ≫ cupOneInner (q + 1) (n + 1) i)) := fun i hi ↦ by
      rw [Finset.mem_range] at hi
      rw [show p + 1 - i = p - i + 1 by omega, δNat_succ_comp_cupOneOuter h,
        ← cupOneInner_eq_δNat_last]
      ring
    have e₄ : ∀ i ∈ range p, ∑ j ∈ range (p - i), (-1 : R) ^ ((p + 1 - i) * (q + 1)) *
        ((-1 : R) ^ (i + 1 + 1 + j) *
          F (δNat p (i + 1 + 1 + j) ≫ cupOneOuter (p + 1) q (n + 1) i) *
          G (cupOneInner q (n + 1) i)) =
        ∑ j ∈ range (p - i), (-1 : R) ^ (i + 1 + q + j) *
          ((-1 : R) ^ ((p - i) * (q + 1)) *
            (F (δNat p (i + 1 + 1 + j) ≫ cupOneOuter (p + 1) q (n + 1) i) *
              G (cupOneInner q (n + 1) i))) := fun i hi ↦ by
      rw [Finset.mem_range] at hi
      rw [show p + 1 - i = p - i + 1 by omega]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_congr rfl e₁, Finset.sum_congr rfl e₂, Finset.sum_congr rfl e₃,
      Finset.sum_congr rfl e₄, Nat.sub_zero, Nat.add_sub_cancel_left,
      δNat_zero_comp_cupOneOuter_zero h, cupOneInner_zero h, δNat_last_comp_cupOneOuter_last h,
      cupOneInner_last h]
    ring
  -- Step 3: split the faces `l` of each term of `f ⌣₁ δg` into `l = 0`, `0 < l ≤ q` and
  -- `l = q + 1`. The middle ones match the middle terms of step 1, the others cancel against
  -- the leftover terms of step 2.
  have hR₂ : (-1 : R) ^ p * ∑ i ∈ range p, (-1 : R) ^ ((p - i) * (q + 1 + 1)) *
      (F (cupOneOuter p (q + 1) (n + 1) i) *
        ∑ l ∈ range (q + 2), (-1 : R) ^ l * G (δNat q l ≫ cupOneInner (q + 1) (n + 1) i)) =
      ∑ i ∈ range p, ∑ j ∈ range q, (-1 : R) ^ (i + 1 + j) * ((-1 : R) ^ ((p - i) * (q + 1)) *
        (F (cupOneOuter p (q + 1) (n + 1) i) *
          G (δNat q (1 + j) ≫ cupOneInner (q + 1) (n + 1) i))) -
      ∑ i ∈ range p, (-1 : R) ^ ((p - i) * (q + 1)) * (-1) ^ (i + 1) *
        (F (cupOneOuter p (q + 1) (n + 1) i) * G (δNat q 0 ≫ cupOneInner (q + 1) (n + 1) i)) -
      ∑ i ∈ range p, (-1 : R) ^ ((p - i) * (q + 1)) * (-1) ^ (q + 1) * (-1) ^ (i + 1) *
        (F (cupOneOuter p (q + 1) (n + 1) i) *
          G (δNat q (1 + q) ≫ cupOneInner (q + 1) (n + 1) i)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hinner : ∑ j ∈ range q, (-1 : R) ^ (i + 1 + j) * ((-1 : R) ^ ((p - i) * (q + 1)) *
        (F (cupOneOuter p (q + 1) (n + 1) i) *
          G (δNat q (1 + j) ≫ cupOneInner (q + 1) (n + 1) i))) =
        (-1 : R) ^ p * ((-1 : R) ^ ((p - i) * (q + 1 + 1)) * (F (cupOneOuter p (q + 1) (n + 1) i) *
          ∑ j ∈ range q, (-1 : R) ^ (1 + j) *
            G (δNat q (1 + j) ≫ cupOneInner (q + 1) (n + 1) i))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      linear_combination (-(-1 : R) ^ (1 + j) * F (cupOneOuter p (q + 1) (n + 1) i) *
        G (δNat q (1 + j) ≫ cupOneInner (q + 1) (n + 1) i)) * sgn i hi.le
    rw [show q + 2 = 1 + q + 1 by omega, Finset.sum_range_succ, Finset.sum_range_add,
      Finset.sum_range_one]
    linear_combination -hinner + (F (cupOneOuter p (q + 1) (n + 1) i) *
      G (δNat q 0 ≫ cupOneInner (q + 1) (n + 1) i) + (-1 : R) ^ (1 + q) *
        F (cupOneOuter p (q + 1) (n + 1) i) *
          G (δNat q (1 + q) ≫ cupOneInner (q + 1) (n + 1) i)) * sgn i hi.le
  rw [hL, hR₁, hR₂]
  ring

/-- **The coboundary of the cup-1 product**:
`δ(f ⌣₁ g) = δf ⌣₁ g + (-1)ᵖ f ⌣₁ δg + (-1)^(p+q+1) (f ⌣ g - (-1)^(pq) g ⌣ f)`. -/
theorem coboundary_cupOne {p q n : ℕ} (h : p + q = n + 1) (f : X _⦋p⦌ → R) (g : X _⦋q⦌ → R) :
    X.coboundary R n (cupOne h f g) =
      cupOne (show p + 1 + q = n + 1 + 1 by omega) (X.coboundary R p f) g +
      (-1 : R) ^ p • cupOne (show p + (q + 1) = n + 1 + 1 by omega) f (X.coboundary R q g) +
      (-1 : R) ^ (p + q + 1) • (cup h f g -
        (-1 : R) ^ (p * q) • cup (show q + p = n + 1 by omega) g f) := by
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, coboundary_apply_range,
    cupOne_apply, cup_apply, ← Functor.map_comp_apply, ← op_comp]
  exact cupOne_core h (fun α ↦ f (X.map α.op x)) (fun β ↦ g (X.map β.op x))

@[simp]
theorem cupOne_zero {p q n : ℕ} (h : p + q = n + 1) (f : X _⦋p⦌ → R) :
    cupOne h f (0 : X _⦋q⦌ → R) = 0 := by
  ext x
  simp [cupOne_apply]

@[simp]
theorem zero_cupOne {p q n : ℕ} (h : p + q = n + 1) (g : X _⦋q⦌ → R) :
    cupOne h (0 : X _⦋p⦌ → R) g = 0 := by
  ext x
  simp [cupOne_apply]

/-- For cocycles `f` and `g`, the graded commutator `f ⌣ g - (-1)^(pq) g ⌣ f` is the coboundary
of `(-1)^(p+q+1) f ⌣₁ g`. This is graded commutativity of the cup product on cohomology. -/
theorem cup_sub_cup_eq_coboundary {p q n : ℕ} (h : p + q = n + 1) (h' : q + p = n + 1)
    {f : X _⦋p⦌ → R} {g : X _⦋q⦌ → R} (hf : X.coboundary R p f = 0)
    (hg : X.coboundary R q g = 0) :
    cup h f g - (-1 : R) ^ (p * q) • cup h' g f =
      X.coboundary R n ((-1 : R) ^ (p + q + 1) • cupOne h f g) := by
  rw [map_smul, coboundary_cupOne h, hf, hg, zero_cupOne, cupOne_zero, smul_zero, zero_add,
    zero_add, smul_smul, ← pow_add, ← two_mul, pow_mul (-1 : R) 2, neg_one_sq, one_pow, one_smul]

/-! ### Naturality -/

variable {Y : SSet.{u}}

/-- Pulling back along a map of simplicial sets commutes with the cup-1 product. -/
theorem cochainMap_cupOne (φ : X ⟶ Y) {p q n : ℕ} (h : p + q = n + 1) (f : Y _⦋p⦌ → R)
    (g : Y _⦋q⦌ → R) :
    cochainMap R φ n (cupOne h f g) = cupOne h (cochainMap R φ p f) (cochainMap R φ q g) := by
  ext x
  simp only [cochainMap_apply, cupOne_apply, NatTrans.naturality_apply]

end SSet
