/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Collapse
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Finite.Basic

/-!
# Discrete Morse functions

A **discrete Morse function** (Forman) on a complex `K` is a function `f` on faces that increases
with dimension, with at most one exception at each face: for every face `σ`,

* at most one face `τ ⊃ σ` of one dimension higher has `f τ ≤ f σ`, and
* at most one face `ρ ⊂ σ` of one dimension lower has `f σ ≤ f ρ`.

A face is *critical* if there is no exception at it. The two kinds of exceptions never occur at the
same face (`IsDiscreteMorse.false_of_le_of_le`), so exceptions come in pairs `σ ⊂ τ` with
`f τ ≤ f σ`. They form a discrete vector field, `IsDiscreteMorse.vectorField`, and it is a gradient
because `f` decreases along `V`-paths. Conversely, every gradient vector field on a finite complex
comes from a discrete Morse function (`DiscreteVectorField.IsGradient.exists_isDiscreteMorse`).

## Sublevel complexes

The sublevel complex `K(c)` consists of the faces `σ` with `f σ ≤ c` and all their faces. The first
fundamental theorem of discrete Morse theory says that nothing happens between critical values: if
no critical face has a value in `(a, b]`, then `K(b)` collapses to `K(a)`
(`IsDiscreteMorse.collapsesTo_morseSublevel`). By `Homology/Collapse.lean` the inclusion then
induces isomorphisms in homology and cohomology.

The main step is that `K(c)` never contains just one face of an exceptional pair. This rests on
`IsDiscreteMorse.exists_le_of_ssubset`: if some larger face `τ ⊃ σ` of any dimension has a value
`f τ ≤ f σ`, then so does a face of dimension just one higher than `σ`, inside `τ`.

## Implementation notes

`f` is a function on all finsets, with values in any linear order. Only its values on faces of `K`
matter. Forman's functions have real values. A finite complex has only finitely many faces, so
allowing other orders is no real generalization, but it lets us use functions with values in `ℕ`.

## Main declarations

* `PreAbstractSimplicialComplex.IsDiscreteMorse`: discrete Morse functions.
* `IsDiscreteMorse.vectorField`, `IsDiscreteMorse.isGradient`.
* `DiscreteVectorField.IsGradient.exists_isDiscreteMorse`.
* `PreAbstractSimplicialComplex.morseSublevel`, `IsDiscreteMorse.collapsesTo_morseSublevel`.
-/

@[expose] public section

open Finset

namespace PreAbstractSimplicialComplex

variable {ι : Type*} {α : Type*} [LinearOrder α] {K : PreAbstractSimplicialComplex ι}
  {f : Finset ι → α}

/-- `f` is a **discrete Morse function** on `K`: every face `σ` has at most one coface `τ` of one
dimension higher with `f τ ≤ f σ`, and every face `τ` has at most one face `σ` of one dimension
lower with `f τ ≤ f σ`. -/
structure IsDiscreteMorse (K : PreAbstractSimplicialComplex ι) (f : Finset ι → α) : Prop where
  coface_unique ⦃σ τ τ' : Finset ι⦄ : σ ∈ K → τ ∈ K → τ' ∈ K → σ ⊆ τ → σ ⊆ τ' →
    τ.card = σ.card + 1 → τ'.card = σ.card + 1 → f τ ≤ f σ → f τ' ≤ f σ → τ = τ'
  face_unique ⦃σ σ' τ : Finset ι⦄ : σ ∈ K → σ' ∈ K → τ ∈ K → σ ⊆ τ → σ' ⊆ τ →
    τ.card = σ.card + 1 → τ.card = σ'.card + 1 → f τ ≤ f σ → f τ ≤ f σ' → σ = σ'

namespace IsDiscreteMorse

/-- The two kinds of exceptions do not occur at the same face `τ`: it is impossible that
`f τ ≤ f σ` for a face `σ` of `τ` and `f μ ≤ f τ` for a coface `μ` of `τ`. For the other face `τ'`
between `σ` and `μ` would satisfy `f σ < f τ'` and `f τ' < f μ`. -/
theorem false_of_le_of_le (hf : K.IsDiscreteMorse f) {σ τ μ : Finset ι} (hσ : σ ∈ K) (hμ : μ ∈ K)
    (hστ : σ ⊆ τ) (hτμ : τ ⊆ μ) (h₁ : τ.card = σ.card + 1) (h₂ : μ.card = τ.card + 1)
    (hfσ : f τ ≤ f σ) (hfτ : f μ ≤ f τ) : False := by
  classical
  have hne := K.nonempty_of_mem hσ
  obtain ⟨v, hv, hvσ⟩ := exists_mem_notMem_of_card_lt_card (show σ.card < τ.card by omega)
  have hσ' : σ ⊆ μ.erase v := fun x hx ↦ mem_erase.2 ⟨fun e ↦ hvσ (e ▸ hx), hτμ (hστ hx)⟩
  have hc : (μ.erase v).card = τ.card := by
    rw [card_erase_of_mem (hτμ hv), h₂, Nat.add_sub_cancel]
  have hτK : τ ∈ K := K.mem_of_subset hμ hτμ (hne.mono hστ)
  have hτ'K : μ.erase v ∈ K := K.mem_of_subset hμ (erase_subset _ _) (hne.mono hσ')
  have hneτ : τ ≠ μ.erase v := fun e ↦ notMem_erase v μ (e ▸ hv)
  have h₃ : f σ < f (μ.erase v) := by
    by_contra h
    exact hneτ (hf.coface_unique hσ hτK hτ'K hστ hσ' h₁ (hc.trans h₁) hfσ (not_lt.1 h))
  have h₄ : f (μ.erase v) < f μ := by
    by_contra h
    exact hneτ (hf.face_unique hτK hτ'K hμ hτμ (erase_subset _ _) h₂ (by omega) hfτ (not_lt.1 h))
  exact absurd (h₃.trans (h₄.trans_le (hfτ.trans hfσ))) (lt_irrefl _)

section VectorField

variable [Finite ι]

theorem finite_facePairs (P : Finset ι × Finset ι → Prop) : {p | P p}.Finite := by
  have := Fintype.ofFinite ι
  have : Finite (Finset ι × Finset ι) := Finite.of_fintype _
  exact Set.finite_univ.subset (Set.subset_univ _)

/-- The **vector field of a discrete Morse function**: the pairs `(σ, τ)` with `σ ⊆ τ`,
`dim τ = dim σ + 1` and `f τ ≤ f σ`. -/
noncomputable def vectorField (hf : K.IsDiscreteMorse f) : K.DiscreteVectorField where
  pairs := (finite_facePairs fun p ↦
    p.2 ∈ K ∧ p.1 ∈ K ∧ p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1 ∧ f p.2 ≤ f p.1).toFinset
  fst_mem p hp := ((Set.Finite.mem_toFinset _).1 hp).2.1
  snd_mem p hp := ((Set.Finite.mem_toFinset _).1 hp).1
  fst_subset_snd p hp := ((Set.Finite.mem_toFinset _).1 hp).2.2.1
  card_snd p hp := ((Set.Finite.mem_toFinset _).1 hp).2.2.2.1
  eq_of_share := by
    rintro ⟨σ, τ⟩ hp ⟨σ', τ'⟩ hq h
    obtain ⟨hτ, hσ, hστ, hc, hfp⟩ := (Set.Finite.mem_toFinset _).1 hp
    obtain ⟨hτ', hσ', hστ', hc', hfq⟩ := (Set.Finite.mem_toFinset _).1 hq
    simp only at *
    rcases h with rfl | rfl | rfl | rfl
    · rw [hf.coface_unique hσ hτ hτ' hστ hστ' hc hc' hfp hfq]
    · exact (hf.false_of_le_of_le hσ' hτ hστ' hστ hc' hc hfq hfp).elim
    · exact (hf.false_of_le_of_le hσ hτ' hστ hστ' hc hc' hfp hfq).elim
    · rw [hf.face_unique hσ hσ' hτ hστ hστ' hc hc' hfp hfq]

theorem mem_pairs_vectorField (hf : K.IsDiscreteMorse f) {p : Finset ι × Finset ι} :
    p ∈ hf.vectorField.pairs ↔
      p.2 ∈ K ∧ p.1 ∈ K ∧ p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1 ∧ f p.2 ≤ f p.1 :=
  Set.Finite.mem_toFinset _

/-- A face is critical iff there is no exception at it: all its cofaces of one dimension higher have
larger values, and all its faces of one dimension lower have smaller values. -/
theorem isCritical_iff (hf : K.IsDiscreteMorse f) {s : Finset ι} :
    hf.vectorField.IsCritical s ↔ s ∈ K ∧
      (∀ τ ∈ K, s ⊆ τ → τ.card = s.card + 1 → f s < f τ) ∧
      ∀ σ ∈ K, σ ⊆ s → s.card = σ.card + 1 → f σ < f s := by
  refine and_congr_right fun hs ↦ ⟨fun h ↦ ⟨fun τ hτ hsτ hc ↦ ?_, fun σ hσ hσs hc ↦ ?_⟩, ?_⟩
  · by_contra hle
    exact h ⟨(s, τ), hf.mem_pairs_vectorField.2 ⟨hτ, hs, hsτ, hc, not_lt.1 hle⟩, .inl rfl⟩
  · by_contra hle
    exact h ⟨(σ, s), hf.mem_pairs_vectorField.2 ⟨hs, hσ, hσs, hc, not_lt.1 hle⟩, .inr rfl⟩
  · rintro ⟨h₁, h₂⟩ ⟨p, hp, rfl | rfl⟩ <;> rw [hf.mem_pairs_vectorField] at hp
    · exact absurd (h₁ _ hp.1 hp.2.2.1 hp.2.2.2.1) (not_lt.2 hp.2.2.2.2)
    · exact absurd (h₂ _ hp.2.1 hp.2.2.1 hp.2.2.2.1) (not_lt.2 hp.2.2.2.2)

/-- A discrete Morse function decreases along `V`-paths. -/
theorem lt_of_pathRel (hf : K.IsDiscreteMorse f) {p q : hf.vectorField.pairs}
    (h : hf.vectorField.PathRel p q) : f q.val.1 < f p.val.1 := by
  obtain ⟨hne, hsub, hc⟩ := h
  have hp := hf.mem_pairs_vectorField.1 p.property
  have hq := hf.mem_pairs_vectorField.1 q.property
  have hlt : f q.val.1 < f p.val.2 := by
    by_contra hle
    have := hf.face_unique hp.2.1 hq.2.1 hp.1 hp.2.2.1 hsub hp.2.2.2.1 (by omega) hp.2.2.2.2
      (not_lt.1 hle)
    exact hne (Subtype.ext (hf.vectorField.eq_of_share _ p.property _ q.property (.inl this)))
  exact hlt.trans_le hp.2.2.2.2

/-- The vector field of a discrete Morse function is a gradient. -/
theorem isGradient (hf : K.IsDiscreteMorse f) : hf.vectorField.IsGradient := by
  rw [DiscreteVectorField.isGradient_iff]
  intro p hp
  have key : ∀ q, Relation.TransGen hf.vectorField.PathRel p q → f q.val.1 < f p.val.1 := by
    intro q hq
    induction hq with
    | single h => exact hf.lt_of_pathRel h
    | tail _ h ih => exact (hf.lt_of_pathRel h).trans ih
  exact lt_irrefl _ (key p hp)

end VectorField

/-! ### Sublevel complexes -/

/-- If a face `τ` properly containing `σ` has a value at most `f σ`, then so does a face of
dimension one higher than `σ`, inside `τ`: its value is even at most `f τ`. -/
theorem exists_le_of_ssubset (hf : K.IsDiscreteMorse f) {σ τ : Finset ι} (hσ : σ ∈ K) (hτ : τ ∈ K)
    (h : σ ⊂ τ) : ∃ ρ ∈ K, σ ⊆ ρ ∧ ρ ⊆ τ ∧ ρ.card = σ.card + 1 ∧ f ρ ≤ f τ := by
  classical
  induction hn : τ.card - σ.card generalizing τ with
  | zero => exact absurd (card_lt_card h) (by omega)
  | succ n ih =>
    have hlt := card_lt_card h
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨τ, hτ, h.subset, subset_rfl, by omega, le_rfl⟩
    -- Two different faces of `τ` that contain `σ`. One of them has a smaller value than `τ`.
    have hcard : 1 < #(τ \ σ) := by rw [card_sdiff_of_subset h.subset]; omega
    obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.1 hcard
    rw [mem_sdiff] at hv hw
    have hsub : ∀ x ∈ τ, x ∉ σ → σ ⊆ τ.erase x := fun x _ hx y hy ↦
      mem_erase.2 ⟨fun e ↦ hx (e ▸ hy), h.subset hy⟩
    have hmem : ∀ x ∈ τ, x ∉ σ → τ.erase x ∈ K := fun x hxτ hx ↦
      K.mem_of_subset hτ (erase_subset _ _) ((K.nonempty_of_mem hσ).mono (hsub x hxτ hx))
    have hc : ∀ x ∈ τ, τ.card = (τ.erase x).card + 1 := fun x hx ↦
      (card_erase_add_one hx).symm
    obtain ⟨x, hxτ, hxσ, hfx⟩ : ∃ x ∈ τ, x ∉ σ ∧ f (τ.erase x) < f τ := by
      by_contra hall
      push Not at hall
      have := hf.face_unique (hmem v hv.1 hv.2) (hmem w hw.1 hw.2) hτ (erase_subset _ _)
        (erase_subset _ _) (hc v hv.1) (hc w hw.1) (hall v hv.1 hv.2) (hall w hw.1 hw.2)
      exact notMem_erase v τ (this ▸ mem_erase.2 ⟨hvw, hv.1⟩)
    have hcx := hc x hxτ
    obtain ⟨ρ, hρ, hσρ, hρτ, hρc, hfρ⟩ := ih (hmem x hxτ hxσ)
      ((hsub x hxτ hxσ).ssubset_of_ne fun e ↦ by rw [← e] at hcx; omega) (by omega)
    exact ⟨ρ, hρ, hσρ, hρτ.trans (erase_subset _ _), hρc, hfρ.trans hfx.le⟩

end IsDiscreteMorse

/-- The sublevel complex of a function `f` on faces: the faces with value at most `c`, together
with all their faces. -/
def morseSublevel (K : PreAbstractSimplicialComplex ι) (f : Finset ι → α) (c : α) :
    PreAbstractSimplicialComplex ι where
  faces := {s | s ∈ K ∧ ∃ t ∈ K, s ⊆ t ∧ f t ≤ c}
  isRelLowerSet_faces := fun _ hs ↦ ⟨K.nonempty_of_mem hs.1, fun _ hts htne ↦
    ⟨K.mem_of_subset hs.1 hts htne, hs.2.imp fun _ h ↦ ⟨h.1, hts.trans h.2.1, h.2.2⟩⟩⟩

theorem mem_morseSublevel {c : α} {s : Finset ι} :
    s ∈ K.morseSublevel f c ↔ s ∈ K ∧ ∃ t ∈ K, s ⊆ t ∧ f t ≤ c := Iff.rfl

theorem morseSublevel_le (K : PreAbstractSimplicialComplex ι) (f : Finset ι → α) (c : α) :
    K.morseSublevel f c ≤ K := fun _ hs ↦ hs.1

/-- The filtration of `K` by the sublevel complexes of a function on faces. -/
def morseFiltration (K : PreAbstractSimplicialComplex ι) (f : Finset ι → α) :
    α →o PreAbstractSimplicialComplex ι :=
  ⟨K.morseSublevel f, fun _ _ h _ hs ↦
    ⟨hs.1, hs.2.imp fun _ ht ↦ ⟨ht.1, ht.2.1, ht.2.2.trans h⟩⟩⟩

namespace IsDiscreteMorse

variable [Finite ι]

/-- Sublevel complexes are compatible with the vector field: they contain both faces of a pair or
neither. -/
theorem isCompatible_morseSublevel (hf : K.IsDiscreteMorse f) (c : α) :
    hf.vectorField.IsCompatible (K.morseSublevel f c) := by
  rintro ⟨σ, τ⟩ hp ⟨hσ, t, ht, hσt, hfc⟩
  obtain ⟨hτ, -, hστ, hc, hfp⟩ := hf.mem_pairs_vectorField.1 hp
  simp only at *
  rcases le_or_gt (f σ) c with h | h
  · exact ⟨hτ, τ, hτ, subset_rfl, hfp.trans h⟩
  · -- A coface of `σ` with a small value must be `τ`.
    have hne : σ ≠ t := by
      rintro rfl
      exact absurd hfc (not_le.2 h)
    obtain ⟨ρ, hρ, hσρ, -, hρc, hfρ⟩ := hf.exists_le_of_ssubset hσ ht (hσt.ssubset_of_ne hne)
    have hρτ := hf.coface_unique hσ hρ hτ hσρ hστ hρc hc ((hfρ.trans hfc).trans h.le) hfp
    subst hρτ
    exact ⟨hτ, ρ, hτ, subset_rfl, hfρ.trans hfc⟩

/-- A critical face lies in a sublevel complex iff its own value is at most the level. -/
theorem mem_morseSublevel_iff_of_isCritical (hf : K.IsDiscreteMorse f) {c : α} {s : Finset ι}
    (hs : hf.vectorField.IsCritical s) : s ∈ K.morseSublevel f c ↔ f s ≤ c := by
  refine ⟨fun ⟨_, t, ht, hst, hfc⟩ ↦ ?_, fun h ↦ ⟨hs.1, s, hs.1, subset_rfl, h⟩⟩
  rcases eq_or_ne s t with rfl | hne
  · exact hfc
  · obtain ⟨ρ, hρ, hsρ, -, hρc, hfρ⟩ := hf.exists_le_of_ssubset hs.1 ht (hst.ssubset_of_ne hne)
    exact ((hf.isCritical_iff.1 hs).2.1 ρ hρ hsρ hρc).le.trans (hfρ.trans hfc)

/-- **Nothing happens between critical values** (Forman): if no critical face of the discrete Morse
function `f` has a value in `(a, b]`, then the sublevel complex at `b` collapses to the one at
`a`. -/
theorem collapsesTo_morseSublevel (hf : K.IsDiscreteMorse f) {a b : α} (hab : a ≤ b)
    (h : ∀ s, hf.vectorField.IsCritical s → f s ∉ Set.Ioc a b) :
    (K.morseSublevel f b).CollapsesTo (K.morseSublevel f a) := by
  have hb := hf.isCompatible_morseSublevel b
  refine (hf.isGradient.restrict (K.morseSublevel f b)).collapsesTo
    ((K.morseFiltration f).monotone hab)
    (fun p hp ↦ hf.isCompatible_morseSublevel a p
      (hf.vectorField.mem_pairs_restrict.1 hp).1) fun s hs ↦ ?_
  obtain ⟨hs, hsb⟩ := (hb.isCritical_restrict_iff (K.morseSublevel_le f b)).1 hs
  rw [hf.mem_morseSublevel_iff_of_isCritical hs] at hsb ⊢
  by_contra hlt
  exact h s hs ⟨not_le.1 hlt, hsb⟩

end IsDiscreteMorse

/-! ### Every gradient comes from a discrete Morse function -/

namespace DiscreteVectorField

variable {V : K.DiscreteVectorField}

/-- **Every gradient vector field on a finite complex comes from a discrete Morse function** `f`
(with values in `ℕ`): its pairs are exactly the pairs `(σ, τ)` with `σ ⊆ τ`,
`dim τ = dim σ + 1` and `f τ ≤ f σ`.

The value of a critical face is `N * card`, for a number `N` larger than the number of pairs. Both
faces of a pair `p` get the value `N * card σ + h p`, where `h p` with `0 < h p < N` counts the
pairs that can be reached from `p` by a `V`-path. -/
theorem IsGradient.exists_isDiscreteMorse [Finite ι] (hV : V.IsGradient) :
    ∃ (f : Finset ι → ℕ) (hf : K.IsDiscreteMorse f), hf.vectorField = V := by
  classical
  have : Fintype V.pairs := inferInstance
  -- `h p`: one more than the number of pairs that can be reached from `p`.
  let h : V.pairs → ℕ := fun p ↦ #(univ.filter (Relation.TransGen V.PathRel p)) + 1
  let N := Fintype.card V.pairs + 1
  have hN : ∀ p, h p < N := fun p ↦ by
    refine Nat.succ_lt_succ (card_lt_card ⟨filter_subset _ _, fun hsub ↦ ?_⟩)
    exact V.isGradient_iff.1 hV p (mem_filter.1 (hsub (mem_univ p))).2
  have hlt : ∀ p q, V.PathRel p q → h q < h p := fun p q hpq ↦ by
    refine Nat.succ_lt_succ (card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩)
    · exact mem_filter.2 ⟨mem_univ _, .head hpq (mem_filter.1 hx).2⟩
    · exact V.isGradient_iff.1 hV q
        (mem_filter.1 (hsub (mem_filter.2 ⟨mem_univ q, .single hpq⟩))).2
  let f : Finset ι → ℕ := fun s ↦ if hs : ∃ p : V.pairs, p.val.1 = s ∨ p.val.2 = s then
    N * #hs.choose.val.1 + h hs.choose else N * #s
  have hf : ∀ (p : V.pairs) (s : Finset ι), p.val.1 = s ∨ p.val.2 = s →
      f s = N * #p.val.1 + h p := by
    intro p s hs
    have hex : ∃ p : V.pairs, p.val.1 = s ∨ p.val.2 = s := ⟨p, hs⟩
    have he : hex.choose = p := Subtype.ext (V.eq_of_share _ hex.choose.property _ p.property (by
      rcases hex.choose_spec with e | e <;> rcases hs with e' | e' <;> simp [e, e']))
    simp only [f, dite_eq_left hex, he]
  have hcr : ∀ s, (¬ ∃ p : V.pairs, p.val.1 = s ∨ p.val.2 = s) → f s = N * #s := fun s hs ↦
    dite_eq_right hs
  have hmul : ∀ a, N * (a + 1) = N * a + N := fun a ↦ Nat.mul_succ N a
  -- `f` increases from `σ` to a coface `τ`, unless `(σ, τ)` is a pair of `V`.
  have key : ∀ σ τ : Finset ι, σ ⊆ τ → #τ = #σ + 1 → (f τ ≤ f σ ↔ (σ, τ) ∈ V.pairs) := by
    intro σ τ hsub hc
    constructor
    · intro hle
      by_contra hpair
      refine absurd hle (not_le.2 ?_)
      by_cases hσ : ∃ p : V.pairs, p.val.1 = σ ∨ p.val.2 = σ
      · obtain ⟨p, hp⟩ := hσ
        have h₁ := hN p
        have h₂ := V.card_snd p.val p.property
        by_cases hτ : ∃ q : V.pairs, q.val.1 = τ ∨ q.val.2 = τ
        · obtain ⟨q, hq⟩ := hτ
          have h₃ : 0 < h q := Nat.succ_pos _
          have h₄ := V.card_snd q.val q.property
          rw [hf p σ hp, hf q τ hq]
          rcases hp with hp | hp <;> rcases hq with hq | hq
          · have : #q.val.1 = #p.val.1 + 1 := by rw [hp, hq, hc]
            rw [this, hmul]
            omega
          · -- The only interesting case: there is a step from `q` to `p`.
            have hcard : #q.val.1 = #p.val.1 := by rw [hq, hc, hp.symm] at h₄; omega
            have hqp : V.PathRel q p := by
              refine ⟨?_, by rw [hp, hq]; exact hsub, hcard.symm⟩
              rintro rfl
              exact hpair (by rw [← hp, ← hq]; exact q.property)
            rw [hcard]
            exact Nat.add_lt_add_left (hlt q p hqp) _
          · have : #q.val.1 = #p.val.1 + 1 + 1 := by rw [hq, hc, ← h₂, hp]
            rw [this, hmul, hmul]
            omega
          · have : #q.val.1 = #p.val.1 + 1 := by rw [hq, hc] at h₄; rw [← h₂, hp]; omega
            rw [this, hmul]
            omega
        · rw [hf p σ hp, hcr τ hτ, hc]
          rcases hp with hp | hp
          · rw [← hp, hmul]
            omega
          · rw [← hp, h₂, hmul, hmul]
            omega
      · rw [hcr σ hσ]
        by_cases hτ : ∃ q : V.pairs, q.val.1 = τ ∨ q.val.2 = τ
        · obtain ⟨q, hq⟩ := hτ
          have h₃ : 0 < h q := Nat.succ_pos _
          have h₄ := V.card_snd q.val q.property
          rw [hf q τ hq]
          rcases hq with hq | hq
          · rw [hq, hc, hmul]
            omega
          · have : #q.val.1 = #σ := by rw [hq, hc] at h₄; omega
            rw [this]
            omega
        · rw [hcr τ hτ, hc, hmul]
          exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    · intro hp
      rw [hf ⟨_, hp⟩ σ (.inl rfl), hf ⟨_, hp⟩ τ (.inr rfl)]
  have hmorse : K.IsDiscreteMorse f :=
    { coface_unique := fun σ τ τ' _ _ _ hτ hτ' hc hc' h₁ h₂ ↦ congrArg Prod.snd
        (V.eq_of_share _ ((key σ τ hτ hc).1 h₁) _ ((key σ τ' hτ' hc').1 h₂) (.inl rfl))
      face_unique := fun σ σ' τ _ _ _ hσ hσ' hc hc' h₁ h₂ ↦ congrArg Prod.fst
        (V.eq_of_share _ ((key σ τ hσ hc).1 h₁) _ ((key σ' τ hσ' hc').1 h₂)
          (.inr (.inr (.inr rfl)))) }
  refine ⟨f, hmorse, DiscreteVectorField.ext (Finset.ext fun p ↦ ?_)⟩
  rw [hmorse.mem_pairs_vectorField]
  constructor
  · rintro ⟨-, -, hsub, hc, hle⟩
    exact (key p.1 p.2 hsub hc).1 hle
  · intro hp
    have hsub := V.fst_subset_snd p hp
    have hc := V.card_snd p hp
    exact ⟨V.snd_mem p hp, V.fst_mem p hp, hsub, hc, (key p.1 p.2 hsub hc).2 hp⟩

end DiscreteVectorField

end PreAbstractSimplicialComplex
