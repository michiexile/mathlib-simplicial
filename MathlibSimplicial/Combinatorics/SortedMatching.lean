/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Sorted matchings

Given two finite families `a : α → T` and `n : β → T` in a linear order, the **sorted matching**
sends the `k`-th smallest member of `a` to the `k`-th smallest member of `n`. It is the matching
used by Bauer and Lesnick to build *induced matchings* of barcodes, where `a` and `n` are the
birth (or death) times of two groups of bars.

The sorted matching `σ` preserves ranks, and this is all that is used about it: if at most as
many members of `n` as of `a` lie below some thresholds, `#{j | n j ≤ t} ≤ #{i | a i ≤ u}`, then
`n (σ i) ≤ t` forces `a i ≤ u`, and symmetrically. Members of `n` that are not matched have rank
at least `card α`.

## Main declarations

* `Fin.le_iff_lt_card_of_monotone`: for a monotone `g : Fin p → T`, `g k ≤ u` iff the rank `k` is
  less than the number of `k'` with `g k' ≤ u`.
* `Finset.exists_sortedMatching`: existence of a rank-preserving injection `α → β`.
-/

@[expose] public section

open Finset

variable {T : Type*} [LinearOrder T]

/-- For a monotone `g : Fin p → T`, the indices with `g k ≤ u` form an initial segment: `g k ≤ u`
iff `k` is less than the number of such indices. -/
theorem Fin.le_iff_lt_card_of_monotone {p : ℕ} {g : Fin p → T} (hg : Monotone g) (k : Fin p)
    (u : T) : g k ≤ u ↔ (k : ℕ) < #{k' | g k' ≤ u} := by
  constructor
  · intro hk
    have : Iic k ⊆ univ.filter (fun k' ↦ g k' ≤ u) := fun k' hk' ↦ by
      rw [mem_filter]
      exact ⟨mem_univ _, (hg (mem_Iic.1 hk')).trans hk⟩
    have := card_le_card this
    rw [Fin.card_Iic] at this
    omega
  · intro hk
    by_contra hku
    have : ({k' | g k' ≤ u} : Finset (Fin p)) ⊆ Iio k := fun k' hk' ↦ by
      rw [mem_filter] at hk'
      rw [mem_Iio]
      by_contra h
      exact hku ((hg (not_lt.1 h)).trans hk'.2)
    have := card_le_card this
    rw [Fin.card_Iio] at this
    omega

/-- A finite family can be listed in increasing order: there is an equivalence `Fin (card α) ≃ α`
along which `a` is monotone. -/
theorem Finset.exists_equiv_monotone {α : Type*} [Fintype α] (a : α → T) :
    ∃ e : Fin (Fintype.card α) ≃ α, Monotone (a ∘ e) := by
  let e₀ : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  exact ⟨(Tuple.sort (a ∘ e₀)).trans e₀, Tuple.monotone_sort (a ∘ e₀)⟩

/-- **Sorted matchings.** If for every `t` at most as many members of `a` as of `n` lie below
`t`, there is an injection `σ : α → β` (sending the `k`-th smallest `a` to the `k`-th smallest
`n`) that preserves ranks:
* if `#{j | n j ≤ t} ≤ #{i | a i ≤ u}`, then `n (σ i) ≤ t` implies `a i ≤ u`;
* if `#{i | a i ≤ u} ≤ #{j | n j ≤ t}`, then `a i ≤ u` implies `n (σ i) ≤ t`
  (in particular `n (σ i) ≤ a i`);
* an unmatched `j` with `n j ≤ t` has more than `card α` members of `n` below `t`. -/
theorem Finset.exists_sortedMatching {α β : Type*} [Fintype α] [Fintype β] (a : α → T)
    (n : β → T) (h : ∀ t, #{i | a i ≤ t} ≤ #{j | n j ≤ t}) :
    ∃ σ : α → β, Function.Injective σ ∧
      (∀ t u, #{j | n j ≤ t} ≤ #{i | a i ≤ u} → ∀ i, n (σ i) ≤ t → a i ≤ u) ∧
      (∀ t u, #{i | a i ≤ u} ≤ #{j | n j ≤ t} → ∀ i, a i ≤ u → n (σ i) ≤ t) ∧
      (∀ j, j ∉ Set.range σ → ∀ t, n j ≤ t → Fintype.card α < #{j | n j ≤ t}) := by
  classical
  obtain ⟨eα, hα⟩ := exists_equiv_monotone a
  obtain ⟨eβ, hβ⟩ := exists_equiv_monotone n
  -- `card α ≤ card β`, by evaluating `h` above every member of `a`.
  have hpq : Fintype.card α ≤ Fintype.card β := by
    rcases isEmpty_or_nonempty α with hα' | ⟨⟨i₀⟩⟩
    · simp
    obtain ⟨t, ht⟩ : ∃ t, ∀ i, a i ≤ t :=
      ⟨univ.sup' ⟨i₀, mem_univ _⟩ a, fun i ↦ le_sup' a (mem_univ i)⟩
    have h₁ := h t
    rw [filter_true_of_mem fun i _ ↦ ht i, card_univ] at h₁
    exact h₁.trans (card_le_univ _)
  -- Counting through the sorting equivalences.
  have cα : ∀ u, #{i | a i ≤ u} = #{k | (a ∘ eα) k ≤ u} := fun u ↦
    card_equiv eα.symm fun i ↦ by simp
  have cβ : ∀ t, #{j | n j ≤ t} = #{k | (n ∘ eβ) k ≤ t} := fun t ↦
    card_equiv eβ.symm fun j ↦ by simp
  have rα : ∀ i u, a i ≤ u ↔ ((eα.symm i : Fin _) : ℕ) < #{i | a i ≤ u} := fun i u ↦ by
    rw [cα, ← Fin.le_iff_lt_card_of_monotone hα]
    simp
  have rβ : ∀ j t, n j ≤ t ↔ ((eβ.symm j : Fin _) : ℕ) < #{j | n j ≤ t} := fun j t ↦ by
    rw [cβ, ← Fin.le_iff_lt_card_of_monotone hβ]
    simp
  let σ : α → β := fun i ↦ eβ (Fin.castLE hpq (eα.symm i))
  have rank : ∀ i, ((eβ.symm (σ i) : Fin _) : ℕ) = ((eα.symm i : Fin _) : ℕ) := fun i ↦ by
    simp [σ]
  refine ⟨σ, fun i i' hii' ↦ ?_, fun t u htu i hi ↦ ?_, fun t u htu i hi ↦ ?_, fun j hj t ht ↦ ?_⟩
  · have := rank i
    rw [hii', rank i'] at this
    exact eα.symm.injective (Fin.ext this.symm)
  · rw [rα]
    rw [rβ, rank] at hi
    omega
  · rw [rβ, rank]
    rw [rα] at hi
    omega
  · rw [rβ] at ht
    by_contra hlt
    refine hj ⟨eα ⟨eβ.symm j, by omega⟩, ?_⟩
    apply eβ.symm.injective
    ext
    simp [σ]

end
