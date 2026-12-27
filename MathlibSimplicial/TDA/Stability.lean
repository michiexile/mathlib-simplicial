/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.TDA.InducedMatching
public import MathlibSimplicial.TDA.Persistence
public import Mathlib.Basic.ENNReal.Basic

/-!
# The algebraic stability theorem

For persistence modules indexed by `ℝ`, we define

* the **interleaving distance** `interleavingDist M N`: the infimum of the `ε ≥ 0` such that `M`
  and `N` are `ε`-interleaved (there are natural maps `M t → N (t + ε)` and `N t → M (t + ε)`
  whose composites are the structure maps of `M` and of `N`);
* the **bottleneck distance** `bottleneckDist A B` between two families of bars: the infimum of the
  `ε ≥ 0` for which there is an `ε`-matching, a partial bijection between the bars that moves
  matched bars by at most `ε` and leaves only bars of length at most `2ε` unmatched.

and prove the **algebraic stability theorem** (Chazal–Cohen-Steiner–Glisse–Guibas–Oudot;
Bauer–Lesnick): `bottleneckDist D.bar E.bar ≤ interleavingDist M N` for any barcode decompositions
`D` of `M` and `E` of `N` with finitely many bars. The bars can be intervals of any kind: open or
closed at either end, and bounded or not. All kinds occur in practice. Persistent homology of
sublevel sets of functions on finite complexes (lower-star and Vietoris–Rips filtrations) has bars
`[b, d)` (`isIco_bar_of_bijective`), its relative homology has bars that reach back to `-∞`,
reversing the parameter in cohomology turns `[b, d)` into `(-d, -b]`, and Čech filtrations in
spaces with missing points have closed bars such as `[0, 1]`: take the points `±1` in `ℝ ∖ {0}`.

## Bars without endpoints: erosions

To say that two bars are `ε`-close without talking about endpoints (and whether they are open or
closed), we use the **erosion** `I.erosion ε = {t | t - ε ∈ I ∧ t + ε ∈ I}` of a bar: the bar
shrunk by `ε` at both ends. For bars `I = [b, d)` and `J = [b', d')`,
* `I.erosion ε = [b + ε, d - ε)` is empty iff `I` has length at most `2ε`, and
* `I.erosion ε ⊆ J` and `J.erosion ε ⊆ I` hold iff `|b - b'| ≤ ε` and `|d - d'| ≤ ε`, as long as
  one of the bars is longer than `2ε`.

Erosions also keep track of whether bars contain their endpoints: `[0, 1]` and `[0, 1)` are
`ε`-close for every `ε > 0`, but not for `ε = 0`. So `ε`-matchings defined with erosions are the
usual ones.

## Proof

The endpoints of the bars of `M`, and those of `N` shifted by `-ε`, cut `ℝ` into finitely many
*cells*: maximal intervals on which no bar starts or ends. Structure maps between points of a cell
are isomorphisms. We restrict everything to a finite set `S ⊆ ℝ` and apply the induced matching
theorem (`InducedMatching.lean`) to the restriction of the first half `M t → N (t + ε)` of the
interleaving. The shift `γ` is "`t + 2ε` rounded down to `S`". Two things are needed of `S`:

* Rounding `s + 2ε` down to `S` must not leave the cell of `s + 2ε`. Then the kernel and cokernel
  of the restricted map are `γ`-trivial, because the composites of the interleaving maps are the
  `2ε`-structure maps. When cells are open on the left, `S` cannot just consist of endpoints; it is
  built from left to right, cell by cell (`exists_finset_round`).
* `S` must detect failures: whenever a pair of bars violates one of the conditions for an
  `ε`-matching at some point `t`, it does so at a point with `t`, `t - ε` and `t - 2ε` in `S`. We
  choose such points in advance, for every pair of bars and each condition, and put them in `S`.

The conditions on matched bars over `S` then give the erosion conditions over `ℝ`.

## Main declarations

* `Set.erosion`, `Set.IsIco`.
* `BarcodeMatching`, `bottleneckDist`.
* `Real.shift`, `interleavingDist`.
* `BarcodeDecomposition.bijective_map_of_iff`: a structure map is an isomorphism when no bar
  starts or ends in between.
* `BarcodeDecomposition.isIco_bar_of_bijective`: bars of modules that only change at finitely
  many points, right-continuously, and vanish below them, are of the form `[b, d)`.
* `exists_monotone_nat`, `exists_finset_round`: cells, and finite sets of sample points.
* `BarcodeDecomposition.exists_barcodeMatching_of_interleaving`: an `ε`-interleaving gives an
  `ε`-matching of barcodes.
* `BarcodeDecomposition.bottleneckDist_le_interleavingDist`: the **stability theorem**.
-/

@[expose] public section

open CategoryTheory NNReal ENNReal Finset

universe v

variable {k : Type*} [Field k]

/-! ### Bars, matchings and the bottleneck distance -/

namespace Set

/-- The `ε`-erosion of a set of reals: the points whose `ε`-neighbours on both sides lie in the
set. For an interval this shrinks it by `ε` at both ends. -/
def erosion (I : Set ℝ) (ε : ℝ) : Set ℝ := {t | t - ε ∈ I ∧ t + ε ∈ I}

/-- A bar of the form `[b, d)` with `b < d ≤ ∞`, the death time `d` being in `WithTop ℝ`. -/
def IsIco (I : Set ℝ) : Prop :=
  ∃ (b : ℝ) (d : WithTop ℝ), (b : WithTop ℝ) < d ∧ I = {t | b ≤ t ∧ (t : WithTop ℝ) < d}

end Set

/-- An `ε`-matching between two families of bars `A : ι → Set ℝ` and `B : κ → Set ℝ`: a partial
bijection `rel` (each bar is related to at most one bar on the other side) such that matched bars
are `ε`-close (each one's `ε`-erosion lies in the other) and unmatched bars have empty
`ε`-erosion (they have length at most `2ε`). -/
structure BarcodeMatching (ε : ℝ) {ι κ : Type*} (A : ι → Set ℝ) (B : κ → Set ℝ) where
  /-- The matching relation. -/
  rel : ι → κ → Prop
  biUnique : Relator.BiUnique rel
  erosion_left_subset ⦃i : ι⦄ ⦃j : κ⦄ : rel i j → (A i).erosion ε ⊆ B j
  erosion_right_subset ⦃i : ι⦄ ⦃j : κ⦄ : rel i j → (B j).erosion ε ⊆ A i
  erosion_left_eq_empty (i : ι) : (∀ j, ¬ rel i j) → (A i).erosion ε = ∅
  erosion_right_eq_empty (j : κ) : (∀ i, ¬ rel i j) → (B j).erosion ε = ∅

/-- The bottleneck distance between two families of bars: the infimum of the `ε ≥ 0` for which
an `ε`-matching exists (`∞` if there is none). -/
noncomputable def bottleneckDist {ι κ : Type*} (A : ι → Set ℝ) (B : κ → Set ℝ) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0) (_ : Nonempty (BarcodeMatching ε A B)), (ε : ℝ≥0∞)

theorem bottleneckDist_le {ι κ : Type*} {A : ι → Set ℝ} {B : κ → Set ℝ} {ε : ℝ≥0}
    (h : Nonempty (BarcodeMatching ε A B)) : bottleneckDist A B ≤ ε :=
  iInf₂_le ε h

/-! ### The interleaving distance -/

/-- Translation by `ε ≥ 0`, as a monotone map of `ℝ`. -/
def Real.shift (ε : ℝ≥0) : ℝ →o ℝ := ⟨fun t ↦ t + ε, fun _ _ h ↦ by simpa using h⟩

theorem Real.le_shift (ε : ℝ≥0) (t : ℝ) : t ≤ Real.shift ε t :=
  le_add_of_nonneg_right ε.val_nonneg

/-- The interleaving distance between persistence modules over `ℝ`: the infimum of the `ε ≥ 0`
such that `M` and `N` are `ε`-interleaved (`∞` if they never are). -/
noncomputable def interleavingDist {C : Type*} [Category C] (M N : ℝ ⥤ C) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0) (_ : Nonempty (PreAbstractSimplicialComplex.Interleaving M N (Real.shift ε)
    (Real.shift ε) (Real.le_shift ε) (Real.le_shift ε))), (ε : ℝ≥0∞)

/-! ### Discretization -/

namespace BarcodeDecomposition

/-- If the same bars are alive at `s` and at `t`, the structure map `V s → V t` is bijective. -/
theorem bijective_map_of_iff {T : Type*} [Preorder T] {V : T ⥤ ModuleCat.{v} k} {ι : Type*}
    (D : BarcodeDecomposition ι V) {s t : T} (h : s ≤ t) (hst : ∀ i, s ∈ D.bar i ↔ t ∈ D.bar i) :
    Function.Bijective (V.map (homOfLE h)).hom := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, ?_⟩
  · rw [D.map_eq_zero_iff] at hx
    apply (D.basis s).repr.injective
    ext i
    rw [map_zero, _root_.zero_apply]
    by_contra hne
    exact hx (Finsupp.mem_support_iff.2 hne) ((hst i.val).1 i.property)
  · rw [← LinearMap.range_eq_top, D.range_map_eq_span]
    have : {j : {i // t ∈ D.bar i} | s ∈ D.bar j.val} = Set.univ :=
      Set.eq_univ_of_forall fun j ↦ (hst j.val).2 j.property
    rw [this, Set.image_univ, (D.basis t).span_eq]

/-- **Bars of right-continuous modules are of the form `[b, d)`.** Suppose that the structure maps
of `V` are isomorphisms across every interval `(s, t]` containing no point of a finite set `C`,
and that `V t = 0` below `C`. Then every bar of a barcode decomposition of `V` has the form
`[b, d)` with `b ∈ C` and `d ∈ C ∪ {∞}`. This applies to persistent homology of sublevel set
filtrations of finite complexes, with `C` the set of critical values. -/
theorem isIco_bar_of_bijective {V : ℝ ⥤ ModuleCat.{v} k} {ι : Type*}
    (D : BarcodeDecomposition ι V) (C : Finset ℝ)
    (hbij : ∀ s t (h : s ≤ t), (∀ c ∈ C, c ≤ t → c ≤ s) →
      Function.Bijective (V.map (homOfLE h)).hom)
    (hzero : ∀ t, (∀ c ∈ C, t < c) → Subsingleton (V.obj t)) (i : ι) : (D.bar i).IsIco := by
  classical
  -- Membership in the bar only changes at points of `C`.
  have hconst : ∀ s t, s ≤ t → (∀ c ∈ C, c ≤ t → c ≤ s) → (s ∈ D.bar i ↔ t ∈ D.bar i) := by
    intro s t h hC
    have hb := hbij s t h hC
    constructor
    · intro hs
      by_contra ht
      have h₁ := D.map_basis h ⟨i, hs⟩
      rw [dite_eq_right ht] at h₁
      exact (D.basis s).ne_zero _ (hb.1 (h₁.trans (map_zero _).symm))
    · intro ht
      obtain ⟨x, hx⟩ := hb.2 (D.basis t ⟨i, ht⟩)
      have h₁ := D.repr_map h x ⟨i, ht⟩
      rw [hx, Module.Basis.repr_self, Finsupp.single_eq_same] at h₁
      by_contra hs
      simp [hs] at h₁
  -- Bars only live above `min C`.
  have habove : ∀ t ∈ D.bar i, ∃ c ∈ C, c ≤ t := by
    intro t ht
    by_contra h
    push Not at h
    have := hzero t h
    exact (D.basis t).ne_zero ⟨i, ht⟩ (Subsingleton.elim _ _)
  -- Rounding down to `C`.
  have hfloor : ∀ t, (∃ c ∈ C, c ≤ t) → ∃ c ∈ C, c ≤ t ∧ ∀ c' ∈ C, c' ≤ t → c' ≤ c := by
    rintro t ⟨c, hc, hct⟩
    have hne : (C.filter (· ≤ t)).Nonempty := ⟨c, mem_filter.2 ⟨hc, hct⟩⟩
    exact ⟨_, (mem_filter.1 (max'_mem _ hne)).1, (mem_filter.1 (max'_mem _ hne)).2,
      fun c' hc' hc't ↦ le_max' _ _ (mem_filter.2 ⟨hc', hc't⟩)⟩
  have hmemfloor : ∀ t ∈ D.bar i, ∃ c ∈ C, c ≤ t ∧ c ∈ D.bar i := by
    intro t ht
    obtain ⟨c, hc, hct, hmax⟩ := hfloor t (habove t ht)
    exact ⟨c, hc, hct, (hconst c t hct hmax).2 ht⟩
  obtain ⟨t₀, ht₀⟩ := D.nonempty_bar i
  obtain ⟨c₀, hc₀, -, hc₀I⟩ := hmemfloor t₀ ht₀
  -- The birth `b`: the first point of `C` in the bar.
  have hCb : (C.filter (· ∈ D.bar i)).Nonempty := ⟨c₀, mem_filter.2 ⟨hc₀, hc₀I⟩⟩
  set b := (C.filter (· ∈ D.bar i)).min' hCb with hb_def
  have hbC : b ∈ C := (mem_filter.1 (min'_mem _ hCb)).1
  have hbI : b ∈ D.bar i := (mem_filter.1 (min'_mem _ hCb)).2
  -- The death `d`: the first point of `C` after `b` that is not in the bar, or `∞`.
  set Cd := C.filter (fun c ↦ b < c ∧ c ∉ D.bar i) with hCd_def
  let d : WithTop ℝ := if h : Cd.Nonempty then ((Cd.min' h : ℝ) : WithTop ℝ) else ⊤
  refine ⟨b, d, ?_, ?_⟩
  · simp only [d]
    split_ifs with h
    · exact WithTop.coe_lt_coe.2 (mem_filter.1 (min'_mem _ h)).2.1
    · exact WithTop.coe_lt_top _
  ext t
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro ht
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      obtain ⟨c, hc, hct, hcI⟩ := hmemfloor t ht
      exact absurd (min'_le _ _ (mem_filter.2 ⟨hc, hcI⟩)) (not_le.2 (hct.trans_lt hlt))
    · simp only [d]
      split_ifs with h
      · rw [WithTop.coe_lt_coe]
        by_contra hle
        push Not at hle
        have hm := mem_filter.1 (min'_mem _ h)
        exact hm.2.2 ((D.ordConnected_bar i).out hbI ht ⟨hm.2.1.le, hle⟩)
      · exact WithTop.coe_lt_top _
  · rintro ⟨hbt, htd⟩
    obtain ⟨c, hc, hct, hmax⟩ := hfloor t ⟨b, hbC, hbt⟩
    have hbc : b ≤ c := hmax b hbC hbt
    have hcI : c ∈ D.bar i := by
      rcases hbc.eq_or_lt with heq | hlt
      · exact heq ▸ hbI
      · by_contra hcI
        have hcd : c ∈ Cd := mem_filter.2 ⟨hc, hlt, hcI⟩
        have hne : Cd.Nonempty := ⟨c, hcd⟩
        simp only [d, hne, ↓reduceDIte] at htd
        exact absurd (WithTop.coe_lt_coe.1 htd) (not_lt.2 ((min'_le Cd c hcd).trans hct))
    exact (hconst c t hct hmax).1 hcI

end BarcodeDecomposition

/-! ### Finite sets of sample points -/

/-- **Sample points.** Let `ν : ℝ → ℕ` be monotone and bounded; think of the sets where `ν` is
constant as the cells of a finite subdivision of `ℝ` into intervals, open or closed at either end.
Let `g` be a function with `t ≤ g t`. Then every finite set `P` is contained in a finite set `S`
such that for `s ∈ S`, the point `g s` can be rounded down to a point of `S` without leaving its
cell. -/
theorem exists_finset_round {ν : ℝ → ℕ} (hν : Monotone ν) {n : ℕ} (hn : ∀ t, ν t ≤ n)
    {g : ℝ → ℝ} (hg : ∀ t, t ≤ g t) (P : Finset ℝ) :
    ∃ S : Finset ℝ, P ⊆ S ∧ ∀ s ∈ S, ∃ c ∈ S, c ≤ g s ∧ ν c = ν (g s) := by
  classical
  -- We choose the points of `S` in the cells `ν = 0, 1, …, m`, from left to right.
  suffices H : ∀ m, ∃ S : Finset ℝ, (∀ p ∈ P, ν p ≤ m → p ∈ S) ∧
      ∀ s ∈ S, ν s ≤ m ∧ (ν (g s) ≤ m → ∃ c ∈ S, c ≤ g s ∧ ν c = ν (g s)) by
    obtain ⟨S, hPS, hS⟩ := H n
    exact ⟨S, fun p hp ↦ hPS p hp (hn p), fun s hs ↦ (hS s hs).2 (hn _)⟩
  -- One step: given the points `S` of the earlier cells, add the points of `P` in the next cell,
  -- the points `g s`, and nothing else; then `g s` needs no rounding, or stays in the cell.
  have step : ∀ (m : ℕ) (S : Finset ℝ), (∀ s ∈ S, ν s < m ∧
      (ν (g s) < m → ∃ c ∈ S, c ≤ g s ∧ ν c = ν (g s))) → ∃ S' : Finset ℝ, S ⊆ S' ∧
      (∀ p ∈ P, ν p = m → p ∈ S') ∧
      ∀ s ∈ S', ν s ≤ m ∧ (ν (g s) ≤ m → ∃ c ∈ S', c ≤ g s ∧ ν c = ν (g s)) := by
    intro m S hS
    refine ⟨S ∪ (P ∪ S.image g).filter (ν · = m), subset_union_left, fun p hp hpm ↦
      mem_union_right _ (mem_filter.2 ⟨mem_union_left _ hp, hpm⟩), fun s hs ↦ ?_⟩
    rcases mem_union.1 hs with hsS | hsm
    · refine ⟨(hS s hsS).1.le, fun h ↦ ?_⟩
      rcases h.lt_or_eq with h | h
      · obtain ⟨c, hc, hcs⟩ := (hS s hsS).2 h
        exact ⟨c, mem_union_left _ hc, hcs⟩
      · exact ⟨g s, mem_union_right _ (mem_filter.2
          ⟨mem_union_right _ (mem_image_of_mem g hsS), h⟩), le_rfl, rfl⟩
    · have hs' := (mem_filter.1 hsm).2
      exact ⟨hs'.le, fun h ↦ ⟨s, hs, hg s, le_antisymm (hν (hg s)) (hs'.symm ▸ h)⟩⟩
  intro m
  induction m with
  | zero =>
    obtain ⟨S, -, hP, hS⟩ := step 0 ∅ (by simp)
    exact ⟨S, fun p hp h ↦ hP p hp (Nat.le_zero.1 h), hS⟩
  | succ m ih =>
    obtain ⟨S, hPS, hS⟩ := ih
    obtain ⟨S', hSS', hP, hS'⟩ := step (m + 1) S fun s hs ↦
      ⟨Nat.lt_succ_of_le (hS s hs).1, fun h ↦ (hS s hs).2 (Nat.le_of_lt_succ h)⟩
    refine ⟨S', fun p hp h ↦ ?_, hS'⟩
    rcases h.lt_or_eq with h | h
    · exact hSS' (hPS p hp (Nat.le_of_lt_succ h))
    · exact hP p hp h

/-- For finitely many intervals `A i` of `ℝ`, of any kind, there is a bounded monotone function
`ν : ℝ → ℕ` such that points with the same value lie in the same intervals: `ν t` counts the
intervals that have started by time `t` and the intervals that have ended by time `t`. -/
theorem exists_monotone_nat {ι : Type*} [Finite ι] (A : ι → Set ℝ)
    (hA : ∀ i, (A i).OrdConnected) :
    ∃ (ν : ℝ → ℕ) (n : ℕ), Monotone ν ∧ (∀ t, ν t ≤ n) ∧
      ∀ s t, ν s = ν t → ∀ i, s ∈ A i ↔ t ∈ A i := by
  classical
  have := Fintype.ofFinite ι
  let B : ℝ → Finset ι := fun t ↦ univ.filter fun i ↦ ∃ s ∈ A i, s ≤ t
  let D : ℝ → Finset ι := fun t ↦ univ.filter fun i ↦ ∀ s ∈ A i, s < t
  have hB : Monotone B := fun s t h i hi ↦ by
    obtain ⟨u, hu, hus⟩ := (mem_filter.1 hi).2
    exact mem_filter.2 ⟨mem_univ _, u, hu, hus.trans h⟩
  have hD : Monotone D := fun s t h i hi ↦
    mem_filter.2 ⟨mem_univ _, fun u hu ↦ ((mem_filter.1 hi).2 u hu).trans_le h⟩
  have key : ∀ s t, s ≤ t → #(B s) + #(D s) = #(B t) + #(D t) →
      ∀ i, s ∈ A i ↔ t ∈ A i := by
    intro s t hst h i
    have h₁ := card_le_card (hB hst)
    have h₂ := card_le_card (hD hst)
    have hBe : B s = B t := eq_of_subset_of_card_le (hB hst) (by omega)
    have hDe : D s = D t := eq_of_subset_of_card_le (hD hst) (by omega)
    have mem : ∀ u, u ∈ A i ↔ i ∈ B u ∧ i ∉ D u := fun u ↦ by
      simp only [B, D, mem_filter, mem_univ, true_and]
      push Not
      exact ⟨fun hu ↦ ⟨⟨u, hu, le_rfl⟩, u, hu, le_rfl⟩,
        fun ⟨⟨a, ha, hau⟩, b, hb, hub⟩ ↦ (hA i).out ha hb ⟨hau, hub⟩⟩
    rw [mem, mem, hBe, hDe]
  refine ⟨fun t ↦ #(B t) + #(D t), Fintype.card ι + Fintype.card ι,
    fun s t h ↦ add_le_add (card_le_card (hB h)) (card_le_card (hD h)),
    fun t ↦ add_le_add (card_le_univ _) (card_le_univ _), fun s t h i ↦ ?_⟩
  rcases le_total s t with hst | hst
  · exact key s t hst h i
  · exact (key t s hst h.symm i).symm

namespace BarcodeDecomposition

variable {M N : ℝ ⥤ ModuleCat.{v} k} {ι κ : Type*} [Finite ι] [Finite κ]

/-- **An `ε`-interleaving gives an `ε`-matching of barcodes**, for barcode decompositions with
finitely many bars. The bars can be intervals of any kind. -/
theorem exists_barcodeMatching_of_interleaving (D : BarcodeDecomposition ι M)
    (E : BarcodeDecomposition κ N)
    (ε : ℝ≥0) (I : PreAbstractSimplicialComplex.Interleaving M N (Real.shift ε) (Real.shift ε)
      (Real.le_shift ε) (Real.le_shift ε)) :
    Nonempty (BarcodeMatching ε D.bar E.bar) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have hε : (0 : ℝ) ≤ ε := ε.val_nonneg
  -- Points with the same `ν` lie in the same bars of `M` and in the same shifted bars of `N`.
  obtain ⟨ν, n, hν, hνn, hνA⟩ := exists_monotone_nat
    (Sum.elim D.bar fun j ↦ {t | t + (ε : ℝ) ∈ E.bar j}) (by
      rintro (i | j)
      · exact D.ordConnected_bar i
      · exact ⟨fun x hx y hy z hz ↦ (E.ordConnected_bar j).out hx hy
          ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩)
  have hM : ∀ u v, ν u = ν v → ∀ i, u ∈ D.bar i ↔ v ∈ D.bar i := fun u v h i ↦
    hνA u v h (.inl i)
  have hN : ∀ u v, ν u = ν v → ∀ j, u + ε ∈ E.bar j ↔ v + ε ∈ E.bar j := fun u v h j ↦
    hνA u v h (.inr j)
  -- For each condition in the definition of a matching, a point where it fails, if there is one.
  let w : Set ℝ → ℝ := fun X ↦ if h : X.Nonempty then h.some else 0
  have hw : ∀ X : Set ℝ, X.Nonempty → w X ∈ X := fun X h ↦ by
    simp only [w, dite_eq_left h]
    exact h.some_mem
  -- The sample points: these witnesses, shifted, and enough others to round down to.
  let W : Finset ℝ := univ.image (fun p : ι × κ ↦ w ((D.bar p.1).erosion ε \ E.bar p.2)) ∪
    univ.image (fun p : ι × κ ↦ w ((E.bar p.2).erosion ε \ D.bar p.1)) ∪
    univ.image (fun i ↦ w ((D.bar i).erosion ε)) ∪ univ.image (fun j ↦ w ((E.bar j).erosion ε))
  obtain ⟨S, hPS, hS⟩ := exists_finset_round hν hνn (g := fun t ↦ t + ε + ε)
    (fun t ↦ by linarith) (W ∪ W.image (· - (ε : ℝ)) ∪ W.image (· - (ε : ℝ) - ε))
  have hW : ∀ x ∈ W, x ∈ S ∧ x - ε ∈ S ∧ x - ε - ε ∈ S := fun x hx ↦
    ⟨hPS (by simp [hx]), hPS (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hx))),
      hPS (mem_union_right _ (mem_image_of_mem _ hx))⟩
  have hW₁ : ∀ i j, w ((D.bar i).erosion ε \ E.bar j) ∈ W := fun i j ↦
    mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_image_of_mem (fun p : ι × κ ↦ w ((D.bar p.1).erosion ε \ E.bar p.2))
        (mem_univ (i, j)))))
  have hW₂ : ∀ i j, w ((E.bar j).erosion ε \ D.bar i) ∈ W := fun i j ↦
    mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_image_of_mem (fun p : ι × κ ↦ w ((E.bar p.2).erosion ε \ D.bar p.1))
        (mem_univ (i, j)))))
  have hW₃ : ∀ i, w ((D.bar i).erosion ε) ∈ W := fun i ↦
    mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  have hW₄ : ∀ j, w ((E.bar j).erosion ε) ∈ W := fun j ↦
    mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  -- The restrictions to `S`.
  let π : S →o ℝ := ⟨Subtype.val, fun _ _ h ↦ h⟩
  let π' : S →o ℝ := ⟨fun s ↦ s.val + ε, fun _ _ h ↦ by simpa using h⟩
  let f' : π.monotone.functor ⋙ M ⟶ π'.monotone.functor ⋙ N :=
    { app s := I.φ s.val
      naturality s t g := I.φ_naturality (leOfHom g) }
  -- The shift `γ s = max {c ∈ S | c ≤ s + 2ε}`.
  have hne : ∀ s : S, (S.filter (· ≤ s.val + ε + ε)).Nonempty := fun s ↦
    ⟨s.val, mem_filter.2 ⟨s.property, by linarith⟩⟩
  let γf : S → S := fun s ↦ ⟨(S.filter (· ≤ s.val + ε + ε)).max' (hne s),
    (mem_filter.1 (max'_mem _ _)).1⟩
  have hγle : ∀ s, (γf s : ℝ) ≤ s.val + ε + ε := fun s ↦ (mem_filter.1 (max'_mem _ (hne s))).2
  have hγmax : ∀ s, ∀ c ∈ S, c ≤ s.val + ε + ε → c ≤ γf s := fun s c hc hcs ↦
    le_max' _ _ (mem_filter.2 ⟨hc, hcs⟩)
  have hγge : ∀ s, s ≤ γf s := fun s ↦ hγmax s s.val s.property (by linarith)
  let γ : S →o S := ⟨γf, fun s t h ↦ hγmax t _ (γf s).property ((hγle s).trans (by
    have : (s : ℝ) ≤ t := h
    linarith))⟩
  -- Rounding down does not leave the cell.
  have hγν : ∀ s, ν (γf s) = ν (s.val + ε + ε) := fun s ↦ by
    obtain ⟨c, hc, hcs, hνc⟩ := hS s.val s.property
    exact le_antisymm (hν (hγle s)) (hνc ▸ hν (hγmax s c hc hcs))
  have hMbij : ∀ s : S, Function.Bijective (M.map (homOfLE (hγle s))).hom := fun s ↦
    D.bijective_map_of_iff _ (hM _ _ (hγν s))
  have hNbij : ∀ s : S, Function.Bijective
      (N.map (homOfLE (by linarith [hγle s] : (γf s : ℝ) + ε ≤ s.val + ε + ε + ε))).hom :=
    fun s ↦ E.bijective_map_of_iff _ (hN _ _ (hγν s))
  -- The kernel of the restricted map is `γ`-trivial.
  have hker : ∀ s (x : (π.monotone.functor ⋙ M).obj s), (f'.app s).hom x = 0 →
      ((π.monotone.functor ⋙ M).map (homOfLE (hγge s))).hom x = 0 := fun s x hx ↦ by
    have h₁ := congrArg (fun g ↦ g.hom x) (I.φ_ψ s.val)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₁
    change (I.φ s.val).hom x = 0 at hx
    rw [hx, map_zero] at h₁
    apply (hMbij s).1
    rw [map_zero]
    change (M.map (homOfLE (hγle s))).hom ((M.map (homOfLE (hγge s : (s : ℝ) ≤ γf s))).hom x) = 0
    rw [CategoryTheory.Functor.map_homOfLE_apply_map_homOfLE]
    exact h₁.symm
  -- The cokernel of the restricted map is `γ`-trivial.
  have hcoker : ∀ s (y : (π'.monotone.functor ⋙ N).obj s),
      ((π'.monotone.functor ⋙ N).map (homOfLE (hγge s))).hom y ∈
        LinearMap.range (f'.app (γ s)).hom := fun s y ↦ by
    change (N.map (homOfLE (by simpa using hγge s : (s : ℝ) + ε ≤ γf s + ε))).hom y ∈
      LinearMap.range (I.φ (γf s)).hom
    have h₁ := congrArg (fun g ↦ g.hom y) (I.ψ_φ (s.val + ε))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₁
    obtain ⟨x', hx'⟩ := (hMbij s).2 ((I.ψ (s.val + ε)).hom y)
    have h₂ := congrArg (fun g ↦ g.hom x') (I.φ_naturality (hγle s))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₂
    refine ⟨x', (hNbij s).1 ?_⟩
    change (N.map _).hom ((I.φ (γf s)).hom x') = _
    refine h₂.symm.trans ?_
    rw [hx', CategoryTheory.Functor.map_homOfLE_apply_map_homOfLE]
    exact h₁
  -- Apply the induced matching theorem over `S`.
  have : ∀ s : S, FiniteDimensional k ((π.monotone.functor ⋙ M).obj s) := fun s ↦
    Module.Finite.of_basis (D.basis s.val)
  have : ∀ s : S, FiniteDimensional k ((π'.monotone.functor ⋙ N).obj s) := fun s ↦
    Module.Finite.of_basis (E.basis (s.val + ε))
  obtain ⟨R, hRbi, hRm, hRl, hRr⟩ := exists_inducedMatching γ hγge f' hker hcoker (D.comp π)
    (E.comp π')
  refine ⟨{
    rel := fun i j ↦ ∃ (hi : (π ⁻¹' D.bar i).Nonempty) (hj : (π' ⁻¹' E.bar j).Nonempty),
      R ⟨i, hi⟩ ⟨j, hj⟩
    biUnique := ⟨fun i i' j ⟨_, _, h⟩ ⟨_, _, h'⟩ ↦ congrArg Subtype.val (hRbi.1 h h'),
      fun i j j' ⟨_, _, h⟩ ⟨_, _, h'⟩ ↦ congrArg Subtype.val (hRbi.2 h h')⟩
    erosion_left_subset := fun i j ⟨hi, hj, hij⟩ ↦ ?_
    erosion_right_subset := fun i j ⟨hi, hj, hij⟩ ↦ ?_
    erosion_left_eq_empty := fun i hi ↦ ?_
    erosion_right_eq_empty := fun j hj ↦ ?_ }⟩
  · -- Matched bars of `M` are `ε`-eroded into their partners.
    obtain ⟨c₁, -, -, c₄⟩ := hRm _ _ hij
    by_contra hnot
    obtain ⟨⟨ht₁, ht₂⟩, htJ⟩ := hw _ (Set.sdiff_nonempty.2 hnot)
    obtain ⟨-, hs, -⟩ := hW _ (hW₁ i j)
    set t := w ((D.bar i).erosion ε \ E.bar j)
    -- The partner starts before `t`, so it ends before `t`.
    obtain ⟨s, hsJ, hst⟩ := c₁ ⟨t - ε, hs⟩ ht₁
    have hsJ' : (s : ℝ) + ε ∈ E.bar j := hsJ
    have hst' : (s : ℝ) ≤ t - ε := hst
    refine lt_irrefl _ (c₄ ⟨t - ε, hs⟩ (fun s' hs' ↦ ?_) (γ ⟨t - ε, hs⟩)
      ((hM _ _ (hγν ⟨t - ε, hs⟩) i).2 (by simpa using ht₂)))
    by_contra hlt
    have hlt' : t - ε ≤ (s' : ℝ) := not_lt.1 hlt
    exact htJ ((E.ordConnected_bar j).out hsJ' (show (s' : ℝ) + ε ∈ E.bar j from hs')
      ⟨by linarith, by linarith⟩)
  · -- Matched bars of `N` are `ε`-eroded into their partners.
    obtain ⟨-, c₂, c₃, -⟩ := hRm _ _ hij
    by_contra hnot
    obtain ⟨⟨ht₁, ht₂⟩, htI⟩ := hw _ (Set.sdiff_nonempty.2 hnot)
    obtain ⟨hs, -, hs'⟩ := hW _ (hW₂ i j)
    set t := w ((E.bar j).erosion ε \ D.bar i)
    -- The partner has points before `t` and after `t`.
    obtain ⟨u, huI, hu⟩ := c₂ ⟨t - ε - ε, hs'⟩
      (show t - ε - ε + ε ∈ E.bar j by rwa [sub_add_cancel])
    obtain ⟨u', huI', hu'⟩ := c₃ ⟨t, hs⟩ ht₂
    have h₁ : (u : ℝ) ≤ γf ⟨t - ε - ε, hs'⟩ := hu
    have h₂ := hγle ⟨t - ε - ε, hs'⟩
    simp only [sub_add_cancel] at h₂
    exact htI ((D.ordConnected_bar i).out huI huI' ⟨h₁.trans h₂, hu'⟩)
  · -- Unmatched bars of `M` are short.
    by_contra hnot
    obtain ⟨ht₁, ht₂⟩ := hw _ (Set.ne_empty_iff_nonempty.1 hnot)
    obtain ⟨-, hs, -⟩ := hW _ (hW₃ i)
    exact hRl ⟨i, ⟨_, hs⟩, ht₁⟩ (fun j hij ↦ hi j.val ⟨_, j.property, hij⟩) ⟨_, hs⟩ ht₁
      ((hM _ _ (hγν ⟨_, hs⟩) i).2 (by simpa using ht₂))
  · -- Unmatched bars of `N` are short.
    by_contra hnot
    obtain ⟨ht₁, ht₂⟩ := hw _ (Set.ne_empty_iff_nonempty.1 hnot)
    obtain ⟨-, -, hs⟩ := hW _ (hW₄ j)
    set t := w ((E.bar j).erosion ε)
    have hs' : t - ε - ε + ε ∈ E.bar j := by rwa [sub_add_cancel]
    exact hRr ⟨j, ⟨_, hs⟩, hs'⟩ (fun i hij ↦ hj i.val ⟨i.property, _, hij⟩) ⟨_, hs⟩ hs'
      ((hN _ _ (hγν ⟨_, hs⟩) j).2 (by simpa using ht₂))

/-- **The algebraic stability theorem.** For persistence modules over `ℝ` with barcode
decompositions `D` and `E` having finitely many bars, the bottleneck distance between the
barcodes is at most the interleaving distance between the modules. -/
theorem bottleneckDist_le_interleavingDist (D : BarcodeDecomposition ι M)
    (E : BarcodeDecomposition κ N) :
    bottleneckDist D.bar E.bar ≤ interleavingDist M N :=
  le_iInf₂ fun ε ⟨I⟩ ↦ bottleneckDist_le (exists_barcodeMatching_of_interleaving D E ε I)

end BarcodeDecomposition
