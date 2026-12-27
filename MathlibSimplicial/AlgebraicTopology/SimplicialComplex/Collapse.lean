/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.DiscreteMorse
public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Simplex
public import Mathlib.Data.Finset.Max

/-!
# Simplicial collapses

A face `σ` of a complex `K` is **free** if it is properly contained in a face `τ` that contains all
faces around `σ`. Then the faces containing `σ` can be removed by pushing `σ` into `τ`, which does
not change the homotopy type. An **elementary collapse** is the case where `τ` has just one vertex
more than `σ`: it removes the two faces `σ` and `τ`. A complex **collapses** to a subcomplex if it
can be reduced to it by elementary collapses, and it is **collapsible** if it collapses to a vertex.

Collapses are the same thing as gradient vector fields without critical faces: a finite complex `K`
collapses to `L` iff there is a gradient vector field on `K` whose critical faces are exactly the
faces of `L` (`collapsesTo_iff_exists_isGradient`). In one direction the pairs of the field are the
pairs of faces removed by the collapses. In the other direction, take a pair `(σ, τ)` of maximal
dimension outside `L` to which no other such pair has a `V`-path. Then `σ` is free, so the pair can
be collapsed.

The effect of collapses on homology and cohomology (none) is in `Homology/Collapse.lean`.

## Main declarations

* `PreAbstractSimplicialComplex.IsFreeFace`, `PreAbstractSimplicialComplex.deletion`.
* `PreAbstractSimplicialComplex.CollapsesTo`, `PreAbstractSimplicialComplex.IsCollapsible`.
* `DiscreteVectorField.IsGradient.collapsesTo`: if all critical faces lie in a subcomplex compatible
  with the field, then `K` collapses to it.
* `PreAbstractSimplicialComplex.collapsesTo_iff_exists_isGradient`.
-/

@[expose] public section

open Finset

namespace PreAbstractSimplicialComplex

variable {ι : Type*} {K L M : PreAbstractSimplicialComplex ι} {σ τ : Finset ι}

/-- The deletion of `σ` from `K`: the faces of `K` that do not contain `σ`. -/
def deletion (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) : PreAbstractSimplicialComplex ι
    where
  faces := {s | s ∈ K ∧ ¬ σ ⊆ s}
  isRelLowerSet_faces := fun _ hs ↦ ⟨K.nonempty_of_mem hs.1, fun _ hts htne ↦
    ⟨K.mem_of_subset hs.1 hts htne, fun h ↦ hs.2 (h.trans hts)⟩⟩

theorem mem_deletion {s : Finset ι} : s ∈ K.deletion σ ↔ s ∈ K ∧ ¬ σ ⊆ s := Iff.rfl

theorem deletion_le (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) : K.deletion σ ≤ K :=
  fun _ hs ↦ hs.1

/-- `σ` is a free face of `K`, contained in the larger face `τ`: every face of `K` that contains `σ`
is contained in `τ`. -/
structure IsFreeFace (K : PreAbstractSimplicialComplex ι) (σ τ : Finset ι) : Prop where
  mem_left : σ ∈ K
  mem_right : τ ∈ K
  ssubset : σ ⊂ τ
  subset_of_subset ⦃s : Finset ι⦄ : s ∈ K → σ ⊆ s → s ⊆ τ

/-- `K` collapses to `L` in one step if `L` arises from `K` by removing a free face `σ` and the
face `τ` containing it, where `τ` has one vertex more than `σ`. -/
def ElementaryCollapse (K L : PreAbstractSimplicialComplex ι) : Prop :=
  ∃ σ τ, K.IsFreeFace σ τ ∧ τ.card = σ.card + 1 ∧ L = K.deletion σ

/-- `K` **collapses to** `L` if a sequence of elementary collapses leads from `K` to `L`. -/
def CollapsesTo (K L : PreAbstractSimplicialComplex ι) : Prop :=
  Relation.ReflTransGen ElementaryCollapse K L

/-- `K` is **collapsible** if it collapses to a single vertex. -/
def IsCollapsible (K : PreAbstractSimplicialComplex ι) : Prop := ∃ v, K.CollapsesTo (simplex {v})

theorem CollapsesTo.refl (K : PreAbstractSimplicialComplex ι) : K.CollapsesTo K :=
  Relation.ReflTransGen.refl

theorem CollapsesTo.trans (h : K.CollapsesTo L) (h' : L.CollapsesTo M) : K.CollapsesTo M :=
  Relation.ReflTransGen.trans h h'

theorem ElementaryCollapse.le (h : ElementaryCollapse K L) : L ≤ K := by
  obtain ⟨σ, -, -, -, rfl⟩ := h
  exact K.deletion_le σ

theorem CollapsesTo.le (h : K.CollapsesTo L) : L ≤ K := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact h.le.trans ih

/-- If `τ` has one vertex more than the free face `σ`, only `σ` and `τ` contain `σ`. -/
theorem IsFreeFace.mem_deletion_iff (h : K.IsFreeFace σ τ) (hc : τ.card = σ.card + 1)
    {s : Finset ι} : s ∈ K.deletion σ ↔ s ∈ K ∧ s ≠ σ ∧ s ≠ τ := by
  rw [mem_deletion]
  refine and_congr_right fun hs ↦ ⟨fun hσ ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ hσ ↦ ?_⟩
  · rintro rfl
    exact hσ subset_rfl
  · rintro rfl
    exact hσ h.ssubset.subset
  · have h₃ := card_lt_card (hσ.ssubset_of_ne (Ne.symm h₁))
    exact h₂ (eq_of_subset_of_card_le (h.subset_of_subset hs hσ) (by omega))

namespace DiscreteVectorField

variable {V : K.DiscreteVectorField}

/-- If `(σ, τ)` is a pair of maximal dimension outside `L`, and no other pair outside `L` has a
`V`-path step to it, then `σ` is a free face. Here all critical faces are assumed to be in `L`. -/
theorem isFreeFace_of_forall (hL : V.IsCompatible L)
    (hcrit : ∀ s, V.IsCritical s → s ∈ L) {q : Finset ι × Finset ι} (hq : q ∈ V.pairs)
    (hqL : q.1 ∉ L) (hmax : ∀ p ∈ V.pairs, p.1 ∉ L → p.1.card ≤ q.1.card)
    (hmin : ∀ p ∈ V.pairs, p.1 ∉ L → p ≠ q → p.1.card = q.1.card → ¬ q.1 ⊆ p.2) :
    K.IsFreeFace q.1 q.2 := by
  classical
  refine ⟨V.fst_mem q hq, V.snd_mem q hq, (V.fst_subset_snd q hq).ssubset_of_ne
    (V.fst_ne_snd hq), fun s hs hqs v hv ↦ ?_⟩
  by_contra hvq
  -- Then `ρ = q.1 ∪ {v}` is another face of `K` outside `L`.
  have hvq' : v ∉ q.1 := fun h ↦ hvq (V.fst_subset_snd q hq h)
  set ρ := insert v q.1
  have hρK : ρ ∈ K := K.mem_of_subset hs (insert_subset hv hqs) (insert_nonempty _ _)
  have hρL : ρ ∉ L := fun h ↦ hqL (L.mem_of_subset h (subset_insert _ _)
    (K.nonempty_of_mem (V.fst_mem q hq)))
  have hρc : ρ.card = q.1.card + 1 := card_insert_of_notMem hvq'
  have hm : V.IsMatched ρ := by
    by_contra h
    exact hρL (hcrit _ ⟨hρK, h⟩)
  obtain ⟨p, hp, h | h⟩ := hm
  · -- `ρ` is the bottom of a pair of larger dimension.
    have := hmax p hp (h ▸ hρL)
    rw [h] at this
    omega
  · -- `ρ` is the top of a pair with a step to `q`.
    have hpc := V.card_snd p hp
    refine hmin p hp (fun h' ↦ hρL (h ▸ hL p hp h')) ?_ (by rw [h] at hpc; omega)
      (h ▸ subset_insert _ _)
    rintro rfl
    exact hvq (h ▸ mem_insert_self _ _)

/-- **Collapses from gradients.** Let `V` be a gradient vector field on a finite complex `K` and let
`L` be a subcomplex that contains all critical faces, such that no pair of `V` has exactly one face
in `L`. Then `K` collapses to `L`. -/
theorem IsGradient.collapsesTo [Finite ι] (hV : V.IsGradient) (hLK : L ≤ K)
    (hL : V.IsCompatible L) (hcrit : ∀ s, V.IsCritical s → s ∈ L) : K.CollapsesTo L := by
  classical
  -- Induction on the number of pairs outside `L`.
  induction hN : #(V.pairs.filter (·.1 ∉ L)) generalizing K with
  | zero =>
    have hKL : K = L := by
      refine le_antisymm (fun s hs ↦ ?_) hLK
      by_contra hsL
      have hm : V.IsMatched s := by
        by_contra h
        exact hsL (hcrit s ⟨hs, h⟩)
      obtain ⟨p, hp, hps⟩ := hm
      have hpL : p.1 ∉ L := by
        rcases hps with rfl | rfl
        · exact hsL
        · exact fun h ↦ hsL (hL p hp h)
      exact Finset.notMem_empty p (card_eq_zero.1 hN ▸ mem_filter.2 ⟨hp, hpL⟩)
    subst hKL
    exact .refl _
  | succ N ih =>
    -- A pair of maximal dimension, minimal along `V`-paths.
    set P := V.pairs.filter (·.1 ∉ L)
    have hP : P.Nonempty := card_pos.1 (by omega)
    obtain ⟨m, hm, hmax⟩ := P.exists_max_image (·.1.card) hP
    obtain ⟨⟨q, hqV⟩, ⟨hqP, hqm⟩, hmin⟩ := hV.has_min
      {p : V.pairs | p.val ∈ P ∧ p.val.1.card = m.1.card} ⟨⟨m, (mem_filter.1 hm).1⟩, hm, rfl⟩
    have hqL := (mem_filter.1 hqP).2
    have hfree : K.IsFreeFace q.1 q.2 := isFreeFace_of_forall hL hcrit hqV hqL
      (fun p hp hpL ↦ (hmax p (mem_filter.2 ⟨hp, hpL⟩)).trans_eq hqm.symm)
      (fun p hp hpL hpq hc hsub ↦ hmin ⟨p, hp⟩ ⟨mem_filter.2 ⟨hp, hpL⟩, hc.trans hqm⟩
        ⟨fun e ↦ hpq (congrArg Subtype.val e), hsub, hc.symm⟩)
    have hc := V.card_snd q hqV
    refine (Relation.ReflTransGen.single ⟨q.1, q.2, hfree, hc, rfl⟩).trans ?_
    -- The other pairs lie in the smaller complex.
    have hmem : ∀ p ∈ V.pairs, p ≠ q → p.1 ∈ K.deletion q.1 ∧ p.2 ∈ K.deletion q.1 := by
      intro p hp hpq
      rw [hfree.mem_deletion_iff hc, hfree.mem_deletion_iff hc]
      refine ⟨⟨V.fst_mem p hp, fun h ↦ hpq ?_, fun h ↦ hpq ?_⟩,
        ⟨V.snd_mem p hp, fun h ↦ hpq ?_, fun h ↦ hpq ?_⟩⟩ <;>
      · refine V.eq_of_share p hp q hqV ?_
        simp [h]
    have hnot : ∀ p ∈ (V.restrict (K.deletion q.1)).pairs, p ≠ q := by
      rintro p hp rfl
      exact (V.mem_pairs_restrict.1 hp).2.1.2 subset_rfl
    refine ih (hV.restrict (K.deletion q.1)) (fun s hs ↦ ⟨hLK hs, fun hqs ↦ hqL
      (L.mem_of_subset hs hqs (K.nonempty_of_mem (V.fst_mem q hqV)))⟩)
      (fun p hp ↦ hL p (V.mem_pairs_restrict.1 hp).1) (fun s hs ↦ hcrit s ⟨hs.1.1, ?_⟩) ?_
    · rintro ⟨p, hp, hps⟩
      have hs' := (hfree.mem_deletion_iff hc).1 hs.1
      refine hs.2 ⟨p, V.mem_pairs_restrict.2 ⟨hp, hmem p hp ?_⟩, hps⟩
      rintro rfl
      rcases hps with h | h
      exacts [hs'.2.1 h.symm, hs'.2.2 h.symm]
    · have : (V.restrict (K.deletion q.1)).pairs.filter (·.1 ∉ L) = P.erase q := by
        ext p
        simp only [mem_filter, mem_erase, P]
        constructor
        · rintro ⟨hp, hpL⟩
          exact ⟨hnot p hp, (V.mem_pairs_restrict.1 hp).1, hpL⟩
        · rintro ⟨hpq, hp, hpL⟩
          exact ⟨V.mem_pairs_restrict.2 ⟨hp, hmem p hp hpq⟩, hpL⟩
      rw [this, card_erase_of_mem hqP, hN, Nat.add_sub_cancel]

/-- The vector field without pairs. All faces are critical. -/
def empty (K : PreAbstractSimplicialComplex ι) : K.DiscreteVectorField where
  pairs := ∅
  fst_mem := by simp
  snd_mem := by simp
  fst_subset_snd := by simp
  card_snd := by simp
  eq_of_share := by simp

theorem isGradient_empty (K : PreAbstractSimplicialComplex ι) : (empty K).IsGradient :=
  ⟨fun p ↦ absurd p.property (notMem_empty _)⟩

theorem isCritical_empty_iff {s : Finset ι} : (empty K).IsCritical s ↔ s ∈ K :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun ⟨_, hp, _⟩ ↦ notMem_empty _ hp⟩⟩

/-- An elementary collapse adds a pair to a gradient vector field, without new critical faces. -/
theorem exists_isGradient_of_isFreeFace (h : K.IsFreeFace σ τ) (hc : τ.card = σ.card + 1)
    (W : (K.deletion σ).DiscreteVectorField) (hW : W.IsGradient) :
    ∃ V : K.DiscreteVectorField, V.IsGradient ∧ ∀ s, V.IsCritical s ↔ W.IsCritical s := by
  classical
  have hdel := fun s ↦ h.mem_deletion_iff hc (s := s)
  have hW₁ : ∀ p ∈ W.pairs, (p.1 ≠ σ ∧ p.1 ≠ τ) ∧ p.2 ≠ σ ∧ p.2 ≠ τ := fun p hp ↦
    ⟨((hdel _).1 (W.fst_mem p hp)).2, ((hdel _).1 (W.snd_mem p hp)).2⟩
  let V : K.DiscreteVectorField :=
    { pairs := insert (σ, τ) W.pairs
      fst_mem := by
        simp only [mem_insert, forall_eq_or_imp]
        exact ⟨h.mem_left, fun p hp ↦ (W.fst_mem p hp).1⟩
      snd_mem := by
        simp only [mem_insert, forall_eq_or_imp]
        exact ⟨h.mem_right, fun p hp ↦ (W.snd_mem p hp).1⟩
      fst_subset_snd := by
        simp only [mem_insert, forall_eq_or_imp]
        exact ⟨h.ssubset.subset, W.fst_subset_snd⟩
      card_snd := by
        simp only [mem_insert, forall_eq_or_imp]
        exact ⟨hc, W.card_snd⟩
      eq_of_share := by
        intro p hp q hq hpq
        rcases mem_insert.1 hp with rfl | hp <;> rcases mem_insert.1 hq with rfl | hq
        · rfl
        · have := hW₁ q hq
          rcases hpq with e | e | e | e <;> simp_all
        · have := hW₁ p hp
          rcases hpq with e | e | e | e <;> simp_all
        · exact W.eq_of_share p hp q hq hpq }
  refine ⟨V, ⟨?_⟩, fun s ↦ ?_⟩
  · -- No step leads to the new pair, so old pairs are accessible, and then the new one too.
    have hnew : ∀ (p q : V.pairs), V.PathRel p q → q.val ≠ (σ, τ) := by
      rintro ⟨p, hp⟩ ⟨q, hq⟩ ⟨hne, hsub, -⟩ rfl
      rcases mem_insert.1 hp with rfl | hp
      · exact hne rfl
      · exact (W.snd_mem p hp).2 hsub
    have hold : ∀ p : W.pairs, Acc V.PathRel ⟨p.val, mem_insert_of_mem p.property⟩ := fun p ↦
      hW.induction (C := fun p ↦ Acc V.PathRel ⟨p.val, mem_insert_of_mem p.property⟩) p
        fun p ih ↦ ⟨_, by
        rintro ⟨q, hq⟩ hqp
        rcases mem_insert.1 hq with rfl | hq'
        · exact ⟨_, fun r hr ↦ absurd rfl (hnew r _ hr)⟩
        · exact ih ⟨q, hq'⟩ ⟨fun e ↦ hqp.1
          (Subtype.ext (congrArg (fun q : W.pairs ↦ q.val) e)), hqp.2⟩⟩
    rintro ⟨p, hp⟩
    rcases mem_insert.1 hp with rfl | hp'
    · exact ⟨_, fun r hr ↦ absurd rfl (hnew r _ hr)⟩
    · exact hold ⟨p, hp'⟩
  · simp only [IsCritical, hdel, IsMatched, V, mem_insert, exists_eq_or_imp, not_or, not_exists,
      not_and]
    grind

end DiscreteVectorField

/-- **Collapses and gradients** (Forman, Chari): a finite complex `K` collapses to `L` iff there is
a gradient vector field on `K` whose critical faces are the faces of `L`. -/
theorem collapsesTo_iff_exists_isGradient [Finite ι] :
    K.CollapsesTo L ↔
      ∃ V : K.DiscreteVectorField, V.IsGradient ∧ ∀ s, V.IsCritical s ↔ s ∈ L := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨.empty L, DiscreteVectorField.isGradient_empty L, fun _ ↦
        DiscreteVectorField.isCritical_empty_iff⟩
    | head h _ ih =>
      obtain ⟨σ, τ, h, hc, rfl⟩ := h
      obtain ⟨W, hW, hWL⟩ := ih
      obtain ⟨V, hV, hVW⟩ := DiscreteVectorField.exists_isGradient_of_isFreeFace h hc W hW
      exact ⟨V, hV, fun s ↦ (hVW s).trans (hWL s)⟩
  · rintro ⟨V, hV, hVL⟩
    refine hV.collapsesTo (fun s hs ↦ ((hVL s).2 hs).1) (fun p hp h ↦ ?_) fun s ↦ (hVL s).1
    exact absurd ⟨p, hp, .inl rfl⟩ ((hVL p.1).2 h).2

/-- A finite complex is collapsible iff it has a gradient vector field with a single critical face,
a vertex. -/
theorem isCollapsible_iff_exists_isGradient [Finite ι] :
    K.IsCollapsible ↔
      ∃ v, ∃ V : K.DiscreteVectorField, V.IsGradient ∧ ∀ s, V.IsCritical s ↔ s = {v} := by
  refine exists_congr fun v ↦ collapsesTo_iff_exists_isGradient.trans ?_
  refine exists_congr fun V ↦ and_congr_right fun _ ↦ forall_congr' fun s ↦ ?_
  rw [mem_simplex]
  refine iff_congr Iff.rfl ⟨fun h ↦ h.1.subset_singleton_iff.1 h.2, ?_⟩
  rintro rfl
  exact ⟨singleton_nonempty v, subset_rfl⟩

end PreAbstractSimplicialComplex
