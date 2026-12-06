/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson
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
`D` of `M` and `E` of `N` with finitely many bars, all of the form `[b, d)` or `[b, ∞)`. These are
the bars of persistent homology of finite filtrations by closed sublevel sets, such as lower-star,
Vietoris–Rips and Čech filtrations.

## Bars without endpoints: erosions

To say that two bars are `ε`-close without talking about endpoints (and whether they are open or
closed), we use the **erosion** `I.erosion ε = {t | t - ε ∈ I ∧ t + ε ∈ I}` of a bar: the bar
shrunk by `ε` at both ends. For bars `I = [b, d)` and `J = [b', d')`,
* `I.erosion ε = [b + ε, d - ε)` is empty iff `I` has length at most `2ε`, and
* `I.erosion ε ⊆ J` and `J.erosion ε ⊆ I` hold iff `|b - b'| ≤ ε` and `|d - d'| ≤ ε`, as long as
  one of the bars is longer than `2ε`.

So `ε`-matchings defined with erosions are the usual ones.

## Proof

We restrict everything to a finite set `S ⊆ ℝ` containing the endpoints of all bars of `M` and of
`N` shifted by `-ε`, and apply the induced matching theorem (`InducedMatching.lean`) to the
restriction of the first half `M t → N (t + ε)` of the interleaving. The shift `γ` is "`t + 2ε`
rounded down to `S`". The kernel and cokernel of the restricted map are `γ`-trivial because the
composites of the interleaving maps are the `2ε`-structure maps, and because nothing happens
between `γ s` and `s + 2ε` (no endpoint lies in `(γ s, s + 2ε]`, so the structure maps there are
isomorphisms). The conditions on matched bars over `S` then translate back to the erosion
conditions over `ℝ`.

## Main declarations

* `Set.erosion`, `Set.IsIco`.
* `BarcodeMatching`, `bottleneckDist`.
* `Real.shift`, `interleavingDist`.
* `BarcodeDecomposition.bijective_map_of_iff`: a structure map is an isomorphism when no bar
  starts or ends in between.
* `BarcodeDecomposition.isIco_bar_of_bijective`: bars of modules that only change at finitely
  many points, right-continuously, and vanish below them, are of the form `[b, d)`.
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
  le_add_of_nonneg_right ε.2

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
    rw [map_zero, Finsupp.zero_apply]
    by_contra hne
    exact hx (Finsupp.mem_support_iff.2 hne) ((hst i.1).1 i.2)
  · rw [← LinearMap.range_eq_top, D.range_map_eq_span]
    have : {j : {i // t ∈ D.bar i} | s ∈ D.bar j.1} = Set.univ :=
      Set.eq_univ_of_forall fun j ↦ (hst j.1).2 j.2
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

/-- Membership in a bar `[b, d)` (shifted by `c`) does not change between `u ≤ v` when no point
of a finite set `S` containing the shifted endpoints lies in `(u, v]`. -/
theorem mem_Ico_iff_of_forall_le {S : Finset ℝ} {b c : ℝ} {d : WithTop ℝ} (hb : b - c ∈ S)
    (hd : ∀ x : ℝ, d = x → x - c ∈ S) {u v : ℝ} (huv : u ≤ v) (hS : ∀ s ∈ S, s ≤ v → s ≤ u) :
    (b ≤ u + c ∧ ((u + c : ℝ) : WithTop ℝ) < d) ↔ (b ≤ v + c ∧ ((v + c : ℝ) : WithTop ℝ) < d) := by
  constructor
  · rintro ⟨hbu, hud⟩
    refine ⟨hbu.trans (by linarith), ?_⟩
    induction d using WithTop.recTopCoe with
    | top => exact WithTop.coe_lt_top _
    | coe d =>
      rw [WithTop.coe_lt_coe] at hud ⊢
      by_contra hvd
      have := hS _ (hd d rfl) (by linarith)
      linarith
  · rintro ⟨hbv, hvd⟩
    refine ⟨by linarith [hS _ hb (by linarith)], lt_of_le_of_lt ?_ hvd⟩
    exact WithTop.coe_le_coe.2 (by linarith)

namespace BarcodeDecomposition

variable {M N : ℝ ⥤ ModuleCat.{v} k} {ι κ : Type*} [Finite ι] [Finite κ]

/-- **An `ε`-interleaving gives an `ε`-matching of barcodes**, for barcode decompositions with
finitely many bars of the form `[b, d)`. -/
theorem exists_barcodeMatching_of_interleaving (D : BarcodeDecomposition ι M)
    (E : BarcodeDecomposition κ N) (hD : ∀ i, (D.bar i).IsIco) (hE : ∀ j, (E.bar j).IsIco)
    (ε : ℝ≥0) (I : PreAbstractSimplicialComplex.Interleaving M N (Real.shift ε) (Real.shift ε)
      (Real.le_shift ε) (Real.le_shift ε)) :
    Nonempty (BarcodeMatching ε D.bar E.bar) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  choose bD dD hbdD hD using hD
  choose bE dE hbdE hE using hE
  have hε : (0 : ℝ) ≤ ε := ε.2
  -- The finite set of (shifted) endpoints.
  let S : Finset ℝ := univ.image bD ∪ univ.image (fun i ↦ (dD i).untopD 0) ∪
    univ.image (fun j ↦ bE j - ε) ∪ univ.image (fun j ↦ (dE j).untopD 0 - ε)
  have hbS : ∀ i, bD i ∈ S := fun i ↦ by simp [S]
  have hdS : ∀ i (x : ℝ), dD i = x → x ∈ S := fun i x h ↦ by
    simp only [S, mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inl (.inr ⟨i, by rw [h, WithTop.untopD_coe]⟩))
  have hbS' : ∀ j, bE j - ε ∈ S := fun j ↦ by simp [S]
  have hdS' : ∀ j (x : ℝ), dE j = x → x - ε ∈ S := fun j x h ↦ by
    simp only [S, mem_union, mem_image, mem_univ, true_and]
    exact .inr ⟨j, by rw [h, WithTop.untopD_coe]⟩
  -- Nothing happens between consecutive points of `S`.
  have hM : ∀ u v, u ≤ v → (∀ s ∈ S, s ≤ v → s ≤ u) → ∀ i, u ∈ D.bar i ↔ v ∈ D.bar i :=
    fun u v huv hS i ↦ by
      have := mem_Ico_iff_of_forall_le (c := 0) (by simpa using hbS i)
        (fun x hx ↦ by simpa using hdS i x hx) huv hS
      simpa [hD i] using this
  have hN : ∀ u v, u ≤ v → (∀ s ∈ S, s ≤ v → s ≤ u) →
      ∀ j, u + ε ∈ E.bar j ↔ v + ε ∈ E.bar j := fun u v huv hS j ↦ by
    have := mem_Ico_iff_of_forall_le (hbS' j) (hdS' j) huv hS
    simpa [hE j] using this
  -- The restrictions to `S`.
  let π : S →o ℝ := ⟨Subtype.val, fun _ _ h ↦ h⟩
  let π' : S →o ℝ := ⟨fun s ↦ s.1 + ε, fun _ _ h ↦ by simpa using h⟩
  let f' : π.monotone.functor ⋙ M ⟶ π'.monotone.functor ⋙ N :=
    { app s := I.φ s.1
      naturality s t g := I.φ_naturality (leOfHom g) }
  -- The shift `γ s = max {c ∈ S | c ≤ s + 2ε}`.
  have hne : ∀ s : S, (S.filter (· ≤ s.1 + ε + ε)).Nonempty := fun s ↦
    ⟨s.1, mem_filter.2 ⟨s.2, by linarith⟩⟩
  let γf : S → S := fun s ↦ ⟨(S.filter (· ≤ s.1 + ε + ε)).max' (hne s),
    (mem_filter.1 (max'_mem _ _)).1⟩
  have hγle : ∀ s, (γf s : ℝ) ≤ s.1 + ε + ε := fun s ↦ (mem_filter.1 (max'_mem _ (hne s))).2
  have hγmax : ∀ s, ∀ c ∈ S, c ≤ s.1 + ε + ε → c ≤ γf s := fun s c hc hcs ↦
    le_max' _ _ (mem_filter.2 ⟨hc, hcs⟩)
  have hγge : ∀ s, s ≤ γf s := fun s ↦ hγmax s s.1 s.2 (by linarith)
  let γ : S →o S := ⟨γf, fun s t h ↦ hγmax t _ (γf s).2 ((hγle s).trans (by
    have : (s : ℝ) ≤ t := h
    linarith))⟩
  have hMbij : ∀ s : S, Function.Bijective (M.map (homOfLE (hγle s))).hom := fun s ↦
    D.bijective_map_of_iff _ (hM _ _ (hγle s) (hγmax s))
  have hNbij : ∀ s : S, Function.Bijective
      (N.map (homOfLE (by linarith [hγle s] : (γf s : ℝ) + ε ≤ s.1 + ε + ε + ε))).hom :=
    fun s ↦ E.bijective_map_of_iff _ (hN _ _ (hγle s) (hγmax s))
  -- The kernel of the restricted map is `γ`-trivial.
  have hker : ∀ s (x : (π.monotone.functor ⋙ M).obj s), (f'.app s).hom x = 0 →
      ((π.monotone.functor ⋙ M).map (homOfLE (hγge s))).hom x = 0 := fun s x hx ↦ by
    have h₁ := congrArg (fun g ↦ g.hom x) (I.φ_ψ s.1)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₁
    change (I.φ s.1).hom x = 0 at hx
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
    have h₁ := congrArg (fun g ↦ g.hom y) (I.ψ_φ (s.1 + ε))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₁
    obtain ⟨x', hx'⟩ := (hMbij s).2 ((I.ψ (s.1 + ε)).hom y)
    have h₂ := congrArg (fun g ↦ g.hom x') (I.φ_naturality (hγle s))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₂
    refine ⟨x', (hNbij s).1 ?_⟩
    change (N.map _).hom ((I.φ (γf s)).hom x') = _
    refine h₂.symm.trans ?_
    rw [hx', CategoryTheory.Functor.map_homOfLE_apply_map_homOfLE]
    exact h₁
  -- Apply the induced matching theorem over `S`.
  have : ∀ s : S, FiniteDimensional k ((π.monotone.functor ⋙ M).obj s) := fun s ↦
    Module.Finite.of_basis (D.basis s.1)
  have : ∀ s : S, FiniteDimensional k ((π'.monotone.functor ⋙ N).obj s) := fun s ↦
    Module.Finite.of_basis (E.basis (s.1 + ε))
  obtain ⟨R, hRbi, hRm, hRl, hRr⟩ := exists_inducedMatching γ hγge f' hker hcoker (D.comp π)
    (E.comp π')
  have hDne : ∀ i, (π ⁻¹' D.bar i).Nonempty := fun i ↦
    ⟨⟨bD i, hbS i⟩, show bD i ∈ D.bar i by rw [hD i]; exact ⟨le_rfl, hbdD i⟩⟩
  have hEne : ∀ j, (π' ⁻¹' E.bar j).Nonempty := fun j ↦
    ⟨⟨bE j - ε, hbS' j⟩, show bE j - ε + ε ∈ E.bar j by
      rw [sub_add_cancel, hE j]; exact ⟨le_rfl, hbdE j⟩⟩
  -- Membership in the restricted bars.
  have memI : ∀ i (s : S), s ∈ (D.comp π).bar ⟨i, hDne i⟩ ↔
      bD i ≤ s ∧ ((s : ℝ) : WithTop ℝ) < dD i := fun i s ↦ by
    change (s : ℝ) ∈ D.bar i ↔ _
    rw [hD i]; rfl
  have memJ : ∀ j (s : S), s ∈ (E.comp π').bar ⟨j, hEne j⟩ ↔
      bE j ≤ s + ε ∧ (((s : ℝ) + ε : ℝ) : WithTop ℝ) < dE j := fun j s ↦ by
    change (s : ℝ) + ε ∈ E.bar j ↔ _
    rw [hE j]; rfl
  refine ⟨{
    rel := fun i j ↦ R ⟨i, hDne i⟩ ⟨j, hEne j⟩
    biUnique := ⟨fun i i' j h h' ↦ congrArg Subtype.val (hRbi.1 h h'),
      fun i j j' h h' ↦ congrArg Subtype.val (hRbi.2 h h')⟩
    erosion_left_subset := fun i j hij ↦ ?_
    erosion_right_subset := fun i j hij ↦ ?_
    erosion_left_eq_empty := fun i hi ↦ ?_
    erosion_right_eq_empty := fun j hj ↦ ?_ }⟩
  · -- Matched bars of `M` are `ε`-eroded into their partners.
    obtain ⟨c₁, -, -, c₄⟩ := hRm _ _ hij
    have hb : bE j ≤ bD i + ε := by
      obtain ⟨s, hs, hsb⟩ := c₁ ⟨bD i, hbS i⟩ ((memI i _).2 ⟨le_rfl, hbdD i⟩)
      have h₁ := ((memJ j s).1 hs).1
      have h₂ : (s : ℝ) ≤ bD i := hsb
      linarith
    rintro t ⟨ht₁, ht₂⟩
    rw [hD i] at ht₁ ht₂
    rw [hE j]
    refine ⟨by linarith [ht₁.1], ?_⟩
    rcases eq_or_ne (dE j) ⊤ with hd | hd
    · rw [hd]
      exact WithTop.coe_lt_top _
    obtain ⟨d', hd'⟩ := WithTop.ne_top_iff_exists.1 hd
    rw [← hd', WithTop.coe_lt_coe]
    by_contra hle
    rw [not_lt] at hle
    let s₀ : S := ⟨d' - ε, hdS' j d' hd'.symm⟩
    have key := c₄ s₀ fun s hs ↦ by
      have := ((memJ j s).1 hs).2
      rw [← hd', WithTop.coe_lt_coe] at this
      change (s : ℝ) < d' - ε
      linarith
    have hγs₀ : (γf s₀ : ℝ) ≤ d' + ε := by
      have := hγle s₀
      change _ ≤ d' - ε + ε + ε at this
      linarith
    rcases le_total (bD i) (γf s₀ : ℝ) with h | h
    · have := key (γ s₀) ((memI i _).2 ⟨h, lt_of_le_of_lt
        (WithTop.coe_le_coe.2 (by linarith : (γf s₀ : ℝ) ≤ t + ε)) ht₂.2⟩)
      exact lt_irrefl _ this
    · have := key ⟨bD i, hbS i⟩ ((memI i _).2 ⟨le_rfl, hbdD i⟩)
      exact absurd (show (bD i : ℝ) < γf s₀ from this) (not_lt.2 h)
  · -- Matched bars of `N` are `ε`-eroded into their partners.
    obtain ⟨c₁, c₂, c₃, -⟩ := hRm _ _ hij
    have hb : bE j ≤ bD i + ε := by
      obtain ⟨s, hs, hsb⟩ := c₁ ⟨bD i, hbS i⟩ ((memI i _).2 ⟨le_rfl, hbdD i⟩)
      have h₁ := ((memJ j s).1 hs).1
      have h₂ : (s : ℝ) ≤ bD i := hsb
      linarith
    have hb' : bD i ≤ bE j + ε := by
      obtain ⟨u, hu, huγ⟩ := c₂ ⟨bE j - ε, hbS' j⟩ ((memJ j _).2
        ⟨by simp, by simpa using hbdE j⟩)
      have h₁ := ((memI i u).1 hu).1
      have h₂ : (u : ℝ) ≤ γf ⟨bE j - ε, hbS' j⟩ := huγ
      have h₃ := hγle ⟨bE j - ε, hbS' j⟩
      change _ ≤ bE j - ε + ε + ε at h₃
      linarith
    rintro t ⟨ht₁, ht₂⟩
    rw [hE j] at ht₁ ht₂
    rw [hD i]
    refine ⟨by linarith [ht₁.1], ?_⟩
    rcases eq_or_ne (dD i) ⊤ with hd | hd
    · rw [hd]
      exact WithTop.coe_lt_top _
    obtain ⟨d, hd'⟩ := WithTop.ne_top_iff_exists.1 hd
    rw [← hd', WithTop.coe_lt_coe]
    by_contra hle
    rw [not_lt] at hle
    have hbd : bD i < d := by
      have := hbdD i
      rwa [← hd', WithTop.coe_lt_coe] at this
    obtain ⟨u, hu, hdu⟩ := c₃ ⟨d, hdS i d hd'.symm⟩ ((memJ j _).2 ⟨by
      change bE j ≤ d + ε
      linarith, lt_of_le_of_lt (WithTop.coe_le_coe.2 (by linarith : d + ε ≤ t + ε)) ht₂.2⟩)
    have := ((memI i u).1 hu).2
    rw [← hd', WithTop.coe_lt_coe] at this
    exact absurd this (not_lt.2 hdu)
  · -- Unmatched bars of `M` are short.
    have hshort := hRl ⟨i, hDne i⟩ (fun j' ↦ hi j'.1) ⟨bD i, hbS i⟩
      ((memI i _).2 ⟨le_rfl, hbdD i⟩)
    rw [memI, not_and, not_lt] at hshort
    have hdγ := hshort (Subtype.coe_le_coe.2 (hγge ⟨bD i, hbS i⟩))
    have h₃ := hγle ⟨bD i, hbS i⟩
    change _ ≤ bD i + ε + ε at h₃
    refine Set.eq_empty_iff_forall_notMem.2 fun t ⟨ht₁, ht₂⟩ ↦ ?_
    rw [hD i] at ht₁ ht₂
    have := WithTop.coe_lt_coe.1 (lt_of_lt_of_le ht₂.2 hdγ)
    change t + ε < (γf ⟨bD i, hbS i⟩ : ℝ) at this
    have h₄ : bD i ≤ t - ε := ht₁.1
    linarith
  · -- Unmatched bars of `N` are short.
    have hs₀ : (⟨bE j - ε, hbS' j⟩ : S) ∈ (E.comp π').bar ⟨j, hEne j⟩ :=
      (memJ j _).2 ⟨by simp, by simpa using hbdE j⟩
    have hshort := hRr ⟨j, hEne j⟩ (fun i' ↦ hj i'.1) _ hs₀
    rw [memJ, not_and, not_lt] at hshort
    have h₀ : (bE j - ε : ℝ) ≤ γf ⟨bE j - ε, hbS' j⟩ :=
      Subtype.coe_le_coe.2 (hγge ⟨bE j - ε, hbS' j⟩)
    have hdγ := hshort (by change bE j ≤ (γf ⟨bE j - ε, hbS' j⟩ : ℝ) + ε; linarith)
    have h₃ := hγle ⟨bE j - ε, hbS' j⟩
    change _ ≤ bE j - ε + ε + ε at h₃
    refine Set.eq_empty_iff_forall_notMem.2 fun t ⟨ht₁, ht₂⟩ ↦ ?_
    rw [hE j] at ht₁ ht₂
    have := WithTop.coe_lt_coe.1 (lt_of_lt_of_le ht₂.2 hdγ)
    change t + ε < (γf ⟨bE j - ε, hbS' j⟩ : ℝ) + ε at this
    have h₄ : bE j ≤ t - ε := ht₁.1
    linarith

/-- **The algebraic stability theorem.** For persistence modules over `ℝ` with barcode
decompositions `D` and `E` having finitely many bars, all of the form `[b, d)`, the bottleneck
distance between the barcodes is at most the interleaving distance between the modules. -/
theorem bottleneckDist_le_interleavingDist (D : BarcodeDecomposition ι M)
    (E : BarcodeDecomposition κ N) (hD : ∀ i, (D.bar i).IsIco) (hE : ∀ j, (E.bar j).IsIco) :
    bottleneckDist D.bar E.bar ≤ interleavingDist M N :=
  le_iInf₂ fun ε ⟨I⟩ ↦ bottleneckDist_le (exists_barcodeMatching_of_interleaving D E hD hE ε I)

end BarcodeDecomposition
