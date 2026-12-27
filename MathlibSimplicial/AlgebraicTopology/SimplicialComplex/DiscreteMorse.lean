/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Faces
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring

/-!
# Discrete vector fields

Forman's discrete Morse theory replaces a smooth function by a *matching* of faces. A
**discrete vector field** on a complex `K` is a set of pairs `(σ, τ)` of faces with `σ ⊆ τ` and
`dim τ = dim σ + 1`, such that every face lies in at most one pair. Faces in no pair are
**critical**. Think of the pair `(σ, τ)` as an arrow from `σ` into `τ`: the pair can be
collapsed away without changing the homotopy type, provided the arrows have no cycles.

A **`V`-path** of dimension `n` is a sequence `σ₀, τ₀, σ₁, τ₁, …` with `(σᵢ, τᵢ)` in the field
and `σᵢ₊₁ ≠ σᵢ` an `n`-face of `τᵢ`. The field is a **gradient** when there are no closed
`V`-paths. On finite complexes these are exactly the fields that come from discrete Morse
functions (`DiscreteMorseFunction.lean`). We encode this as well-foundedness of the step
relation between pairs (`DiscreteVectorField.IsGradient`), and show it is equivalent to the
absence of closed paths (`DiscreteVectorField.isGradient_iff`).

## Main declarations

* `PreAbstractSimplicialComplex.DiscreteVectorField`: discrete vector fields (partial matchings).
* `DiscreteVectorField.IsCritical`, `DiscreteVectorField.criticalCount`: critical faces and their
  number `mₙ` in each dimension.
* `DiscreteVectorField.PathRel`, `DiscreteVectorField.IsGradient`: `V`-path steps and gradients.
* `DiscreteVectorField.restrict`: the restriction of a vector field to a subcomplex.
* `DiscreteVectorField.fVector_eq`: `fₙ = mₙ + (pairs with bottom in dim n) + (pairs with top
  in dim n)`.
* `DiscreteVectorField.eulerChar_eq`: `χ(K) = ∑ₙ (-1)ⁿ mₙ`, the discrete Morse form of the Euler
  characteristic.

The homological consequences (the weak and strong Morse inequalities) are in
`Homology/MorseInequalities.lean`.

## Implementation notes

The pairs are a `Finset (Finset ι × Finset ι)`, so a vector field on a finite complex is finite
data and examples can be checked with `decide`. Gradients do not need `K` to be finite in the
definition, but all counting results assume `[Fintype ι]`.
-/

@[expose] public section

open Finset

namespace PreAbstractSimplicialComplex

variable {ι : Type*} (K : PreAbstractSimplicialComplex ι)

/-- A discrete vector field on `K`: a finite set of pairs `(σ, τ)` of faces of `K` with `σ ⊆ τ`
and `τ` one vertex larger than `σ`, such that two pairs sharing a face are equal. -/
@[ext]
structure DiscreteVectorField where
  /-- The pairs `(σ, τ)`: `σ` is matched upwards with `τ`. -/
  pairs : Finset (Finset ι × Finset ι)
  fst_mem : ∀ p ∈ pairs, p.1 ∈ K
  snd_mem : ∀ p ∈ pairs, p.2 ∈ K
  fst_subset_snd : ∀ p ∈ pairs, p.1 ⊆ p.2
  card_snd : ∀ p ∈ pairs, p.2.card = p.1.card + 1
  eq_of_share : ∀ p ∈ pairs, ∀ q ∈ pairs,
    p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2 → p = q

namespace DiscreteVectorField

variable {K} (V : K.DiscreteVectorField)

theorem fst_ne_snd {p : Finset ι × Finset ι} (hp : p ∈ V.pairs) : p.1 ≠ p.2 := fun h ↦ by
  have := V.card_snd p hp
  rw [h] at this
  omega

/-- No face is the bottom of one pair and the top of another. -/
theorem fst_ne_snd_of_mem {p q : Finset ι × Finset ι} (hp : p ∈ V.pairs) (hq : q ∈ V.pairs) :
    p.1 ≠ q.2 := fun h ↦ by
  have := V.eq_of_share p hp q hq (.inr (.inl h))
  subst this
  exact V.fst_ne_snd hp h

/-- A face is matched if it belongs to some pair of `V`. -/
def IsMatched (s : Finset ι) : Prop := ∃ p ∈ V.pairs, p.1 = s ∨ p.2 = s

/-- A face of `K` is critical if it belongs to no pair of `V`. -/
def IsCritical (s : Finset ι) : Prop := s ∈ K ∧ ¬ V.IsMatched s

/-- One step of a `V`-path, from the pair `p = (σ, τ)` to the pair `q = (σ', τ')`: the bottom
face `σ'` of `q` is a face of `τ` of the same dimension as `σ`, and `q ≠ p`. -/
def PathRel (p q : V.pairs) : Prop :=
  p ≠ q ∧ q.val.1 ⊆ p.val.2 ∧ q.val.1.card = p.val.1.card

/-- `V` is a gradient vector field when `V`-paths cannot be followed backwards forever: every
nonempty set of pairs has a pair that no other pair in the set steps to. For a finite complex
this says there are no closed `V`-paths (`isGradient_iff`). -/
def IsGradient : Prop := WellFounded V.PathRel

/-- On a finite complex, `V` is a gradient iff there is no closed `V`-path, i.e. no pair can
be reached from itself by a nonempty sequence of steps. -/
theorem isGradient_iff [Finite ι] :
    V.IsGradient ↔ ∀ p, ¬ Relation.TransGen V.PathRel p p := by
  have : Finite V.pairs := inferInstance
  constructor
  · intro h p hp
    exact h.transGen.irrefl.irrefl p hp
  · intro h
    have : IsTrans V.pairs (Relation.TransGen V.PathRel) := ⟨fun _ _ _ ↦ .trans⟩
    have : Std.Irrefl (Relation.TransGen V.PathRel) := ⟨h⟩
    exact Subrelation.wf (fun h ↦ .single h)
      (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen V.PathRel))

/-! ### Restriction to a subcomplex -/

section Restrict

variable {L : PreAbstractSimplicialComplex ι}

open scoped Classical in
/-- The restriction of a vector field to a subcomplex `L`: the pairs with both faces in `L`. -/
noncomputable def restrict (L : PreAbstractSimplicialComplex ι) : L.DiscreteVectorField where
  pairs := V.pairs.filter fun p ↦ p.1 ∈ L ∧ p.2 ∈ L
  fst_mem _ hp := (mem_filter.1 hp).2.1
  snd_mem _ hp := (mem_filter.1 hp).2.2
  fst_subset_snd p hp := V.fst_subset_snd p (mem_filter.1 hp).1
  card_snd p hp := V.card_snd p (mem_filter.1 hp).1
  eq_of_share p hp q hq := V.eq_of_share p (mem_filter.1 hp).1 q (mem_filter.1 hq).1

theorem mem_pairs_restrict {p : Finset ι × Finset ι} :
    p ∈ (V.restrict L).pairs ↔ p ∈ V.pairs ∧ p.1 ∈ L ∧ p.2 ∈ L := by
  simp [restrict]

variable {V} in
/-- The restriction of a gradient is a gradient. -/
theorem IsGradient.restrict (hV : V.IsGradient) (L : PreAbstractSimplicialComplex ι) :
    (V.restrict L).IsGradient :=
  Subrelation.wf (r := InvImage V.PathRel
    fun p : (V.restrict L).pairs ↦ ⟨p.val, (V.mem_pairs_restrict.1 p.property).1⟩)
    (fun h ↦ ⟨fun e ↦ h.1 (Subtype.ext (congrArg (fun q : V.pairs ↦ q.val) e)), h.2⟩)
    (InvImage.wf _ hV)

/-- `V` is compatible with the subcomplex `L` if no pair of `V` has exactly one face in `L`. Since
`L` is a complex, it is enough that the top of a pair is in `L` when the bottom is. -/
def IsCompatible (L : PreAbstractSimplicialComplex ι) : Prop :=
  ∀ p ∈ V.pairs, p.1 ∈ L → p.2 ∈ L

variable {V} in
theorem IsCompatible.fst_mem_iff (h : V.IsCompatible L) {p : Finset ι × Finset ι}
    (hp : p ∈ V.pairs) : p.1 ∈ L ↔ p.2 ∈ L :=
  ⟨h p hp, fun h' ↦ L.mem_of_subset h' (V.fst_subset_snd p hp) (K.nonempty_of_mem (V.fst_mem p hp))⟩

variable {V} in
/-- If `V` is compatible with `L`, the critical faces of its restriction to `L` are the critical
faces of `V` in `L`. -/
theorem IsCompatible.isCritical_restrict_iff (h : V.IsCompatible L) (hL : L ≤ K) {s : Finset ι} :
    (V.restrict L).IsCritical s ↔ V.IsCritical s ∧ s ∈ L := by
  refine ⟨fun hs ↦ ⟨⟨hL hs.1, ?_⟩, hs.1⟩, fun hs ↦ ⟨hs.2, ?_⟩⟩
  · rintro ⟨p, hp, hps⟩
    refine hs.2 ⟨p, V.mem_pairs_restrict.2 ⟨hp, ?_⟩, hps⟩
    rcases hps with rfl | rfl
    · exact ⟨hs.1, h p hp hs.1⟩
    · exact ⟨(h.fst_mem_iff hp).2 hs.1, hs.1⟩
  · rintro ⟨p, hp, hps⟩
    exact hs.1.2 ⟨p, (V.mem_pairs_restrict.1 hp).1, hps⟩

end Restrict

/-! ### Counting critical faces -/

section Count

/-- The pairs whose bottom face has dimension `n`. -/
def pairsOfDim (n : ℕ) : Finset (Finset ι × Finset ι) := V.pairs.filter (·.1.card = n + 1)

/-- The pairs whose top face has dimension `n`. -/
def pairsOfTopDim (n : ℕ) : Finset (Finset ι × Finset ι) := V.pairs.filter (·.2.card = n + 1)

theorem pairsOfTopDim_zero : V.pairsOfTopDim 0 = ∅ := by
  refine filter_false_of_mem fun p hp h ↦ ?_
  have h1 := V.card_snd p hp
  have h2 := (K.nonempty_of_mem (V.fst_mem p hp)).card_pos
  omega

theorem pairsOfTopDim_succ (n : ℕ) : V.pairsOfTopDim (n + 1) = V.pairsOfDim n :=
  filter_congr fun p hp ↦ by rw [V.card_snd p hp]; omega

theorem pairsOfDim_eq_empty [Fintype ι] {n : ℕ} (hn : Fintype.card ι ≤ n + 1) :
    V.pairsOfDim n = ∅ := by
  refine filter_false_of_mem fun p hp h ↦ ?_
  have h1 := V.card_snd p hp
  have h2 := card_le_univ p.2
  omega

variable [DecidableEq ι]

/-- The faces that belong to some pair. -/
def matched : Finset (Finset ι) := V.pairs.image Prod.fst ∪ V.pairs.image Prod.snd

theorem mem_matched {s : Finset ι} : s ∈ V.matched ↔ V.IsMatched s := by
  simp only [matched, mem_union, mem_image, IsMatched]
  constructor
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    exacts [⟨p, hp, .inl h⟩, ⟨p, hp, .inr h⟩]
  · rintro ⟨p, hp, h | h⟩
    exacts [.inl ⟨p, hp, h⟩, .inr ⟨p, hp, h⟩]

variable [Fintype ι] [DecidablePred (· ∈ K)]

/-- The critical faces of dimension `n`. -/
def criticalFaces (n : ℕ) : Finset (Finset ι) := K.finsetFacesOfDim n \ V.matched

theorem mem_criticalFaces {n : ℕ} {s : Finset ι} :
    s ∈ V.criticalFaces n ↔ V.IsCritical s ∧ s.card = n + 1 := by
  simp only [criticalFaces, mem_sdiff, mem_finsetFacesOfDim, mem_matched, IsCritical]
  tauto

/-- The number `mₙ` of critical faces of dimension `n`. -/
def criticalCount (n : ℕ) : ℕ := (V.criticalFaces n).card

/-- Every `n`-face is critical, the bottom of a pair, or the top of a pair, and pairs are
determined by either face: `fₙ = mₙ + #(pairs with bottom of dim n) + #(pairs with top of dim n)`.
-/
theorem fVector_eq (n : ℕ) :
    K.fVector n = V.criticalCount n + (V.pairsOfDim n).card + (V.pairsOfTopDim n).card := by
  set F := K.finsetFacesOfDim n
  have hinter : F ∩ V.matched = (V.pairsOfDim n).image Prod.fst ∪
      (V.pairsOfTopDim n).image Prod.snd := by
    ext s
    simp only [F, mem_inter, mem_finsetFacesOfDim, matched, mem_union, mem_image, pairsOfDim,
      pairsOfTopDim, mem_filter]
    constructor
    · rintro ⟨⟨-, hs⟩, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩⟩
      exacts [.inl ⟨p, ⟨hp, hs⟩, rfl⟩, .inr ⟨p, ⟨hp, hs⟩, rfl⟩]
    · rintro (⟨p, ⟨hp, hs⟩, rfl⟩ | ⟨p, ⟨hp, hs⟩, rfl⟩)
      exacts [⟨⟨V.fst_mem p hp, hs⟩, .inl ⟨p, hp, rfl⟩⟩,
        ⟨⟨V.snd_mem p hp, hs⟩, .inr ⟨p, hp, rfl⟩⟩]
  have hdisj : Disjoint ((V.pairsOfDim n).image Prod.fst) ((V.pairsOfTopDim n).image Prod.snd) :=
    by
    rw [disjoint_left]
    intro s hs hs'
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hs
    obtain ⟨q, hq, hpq⟩ := mem_image.1 hs'
    replace hpq := hpq.symm
    exact V.fst_ne_snd_of_mem (mem_filter.1 hp).1 (mem_filter.1 hq).1 hpq
  have hfst : ((V.pairsOfDim n).image Prod.fst).card = (V.pairsOfDim n).card :=
    card_image_of_injOn fun p hp q hq h ↦
      V.eq_of_share p (mem_filter.1 hp).1 q (mem_filter.1 hq).1 (.inl h)
  have hsnd : ((V.pairsOfTopDim n).image Prod.snd).card = (V.pairsOfTopDim n).card :=
    card_image_of_injOn fun p hp q hq h ↦
      V.eq_of_share p (mem_filter.1 hp).1 q (mem_filter.1 hq).1 (.inr (.inr (.inr h)))
  rw [fVector, ← card_sdiff_add_card_inter F V.matched, hinter, card_union_of_disjoint hdisj,
    hfst, hsnd, criticalCount, criticalFaces, add_assoc]

/-- **Euler characteristic via critical faces**: `χ(K) = ∑ₙ (-1)ⁿ mₙ`. The paired faces cancel,
since the two faces of a pair have dimensions of opposite parity. -/
theorem eulerChar_eq :
    K.eulerChar = ∑ n ∈ range (Fintype.card ι), (-1 : ℤ) ^ n * V.criticalCount n := by
  -- The paired faces contribute a telescoping sum.
  have htel : ∀ N, ∑ n ∈ range (N + 1),
      (-1 : ℤ) ^ n * ((V.pairsOfDim n).card + (V.pairsOfTopDim n).card) =
        (-1) ^ N * (V.pairsOfDim N).card := by
    intro N
    induction N with
    | zero => simp [pairsOfTopDim_zero]
    | succ N ih =>
      rw [sum_range_succ, ih, pairsOfTopDim_succ, pow_succ]
      ring
  have hsplit : ∀ N, ∑ n ∈ range N, (-1 : ℤ) ^ n * K.fVector n =
      ∑ n ∈ range N, (-1 : ℤ) ^ n * V.criticalCount n + ∑ n ∈ range N,
        (-1 : ℤ) ^ n * ((V.pairsOfDim n).card + (V.pairsOfTopDim n).card) := by
    intro N
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [V.fVector_eq n]
    push_cast
    ring
  rw [eulerChar, hsplit]
  rcases Nat.eq_zero_or_eq_succ_pred (Fintype.card ι) with h | h
  · simp [h]
  · rw [h, htel, V.pairsOfDim_eq_empty (by omega)]
    simp

end Count

end DiscreteVectorField

end PreAbstractSimplicialComplex
