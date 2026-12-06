/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson
-/
module

public import MathlibSimplicial.TDA.Stability

/-!
# The isometry theorem

The converse of the algebraic stability theorem: an `ε`-matching of barcodes gives an
`ε`-interleaving of the persistence modules, so `interleavingDist M N ≤ bottleneckDist D.bar E.bar`.
Together with `bottleneckDist_le_interleavingDist` this is the **isometry theorem**
(Lesnick; Bauer–Lesnick): for modules whose bars are of the form `[b, d)`, the interleaving
distance equals the bottleneck distance of the barcodes.

## Construction

In the bases of barcode decompositions the interleaving is written down directly: the map
`M t → N (t + ε)` sends the basis vector of a bar `I` to the basis vector of its partner `J` if `J`
is alive at `t + ε`, and to `0` otherwise (in particular for unmatched bars). This is
`BarcodeDecomposition.matchingMap`, and `BarcodeDecomposition.interleavingOfRel` builds an
interleaving from any bi-unique relation between bars satisfying four conditions, over any
preorder and any shifts `α`, `β`:

* naturality (`N1`, `N2`): if `I` is alive at `s` and its partner at `α t`, then `I` is alive at
  `t` iff the partner is alive at `α s` (so the square for `s ≤ t` commutes);
* the composites are the structure maps (`C1`, `C2`): if `I` is alive at `t` and at `β (α t)`,
  then it has a partner alive at `α t`.

For bars `I = [b, d)` and `J = [b', d')` over `ℝ`, naturality holds when the endpoints are within
`ε` of each other, which follows from the erosion conditions as soon as one of the bars is
longer than `2ε` (`endpoints_close_of_erosion`). Pairs of short bars are dropped from the relation:
their maps are zero, which is harmless since short bars never need a partner.

## Main declarations

* `BarcodeDecomposition.matchingMap`, `BarcodeDecomposition.interleavingOfRel`.
* `BarcodeDecomposition.interleavingOfBarcodeMatching`.
* `BarcodeDecomposition.interleavingDist_le_bottleneckDist`,
  `BarcodeDecomposition.interleavingDist_eq_bottleneckDist`: the **isometry theorem**.
-/

@[expose] public section

open CategoryTheory NNReal ENNReal Module

universe v

variable {k : Type*} [Field k]

namespace BarcodeDecomposition

section General

variable {T : Type*} [Preorder T] {V W : T ⥤ ModuleCat.{v} k} {ι κ : Type*}
  (D : BarcodeDecomposition ι V) (E : BarcodeDecomposition κ W) (R : ι → κ → Prop) (α : T →o T)

open scoped Classical in
/-- The map `V t → W (α t)` determined by a relation `R` between bars: the basis vector of a bar
`i` goes to the basis vector of a partner `j` (`R i j`) alive at `α t`, if there is one, and to
`0` otherwise. -/
noncomputable def matchingMap (t : T) : V.obj t →ₗ[k] W.obj (α t) :=
  (D.basis t).constr k fun i ↦
    if h : ∃ j, R i.1 j ∧ α t ∈ E.bar j then E.basis (α t) ⟨h.choose, h.choose_spec.2⟩ else 0

variable {D E R α}

theorem matchingMap_basis_of (hR : Relator.RightUnique R) {t : T} {i : ι} {j : κ}
    (hij : R i j) (hi : t ∈ D.bar i) (hj : α t ∈ E.bar j) :
    D.matchingMap E R α t (D.basis t ⟨i, hi⟩) = E.basis (α t) ⟨j, hj⟩ := by
  classical
  have h : ∃ j, R i j ∧ α t ∈ E.bar j := ⟨j, hij, hj⟩
  rw [matchingMap, Basis.constr_basis]
  simp only [h, ↓reduceDIte]
  congr 1
  exact Subtype.ext (hR h.choose_spec.1 hij)

theorem matchingMap_basis_of_forall (t : T) (i : {i // t ∈ D.bar i})
    (h : ∀ j, R i.1 j → α t ∉ E.bar j) : D.matchingMap E R α t (D.basis t i) = 0 := by
  classical
  have h' : ¬ ∃ j, R i.1 j ∧ α t ∈ E.bar j := fun ⟨j, hij, hj⟩ ↦ h j hij hj
  rw [matchingMap, Basis.constr_basis]
  simp only [h', ↓reduceDIte]

/-- `matchingMap` is natural when `R` satisfies the naturality condition. -/
theorem matchingMap_naturality (hR : Relator.RightUnique R)
    (N1 : ∀ i j, R i j → ∀ s t, s ≤ t → s ∈ D.bar i → α t ∈ E.bar j →
      (t ∈ D.bar i ↔ α s ∈ E.bar j)) {s t : T} (h : s ≤ t) :
    (W.map (homOfLE (α.monotone h))).hom ∘ₗ D.matchingMap E R α s =
      D.matchingMap E R α t ∘ₗ (V.map (homOfLE h)).hom := by
  refine (D.basis s).ext fun i ↦ ?_
  simp only [LinearMap.comp_apply]
  rw [D.map_basis h i]
  by_cases hp : ∃ j, R i.1 j
  · obtain ⟨j, hij⟩ := hp
    by_cases hαs : α s ∈ E.bar j
    · rw [matchingMap_basis_of hR hij i.2 hαs, E.map_basis]
      by_cases hαt : α t ∈ E.bar j
      · have ht := (N1 _ _ hij s t h i.2 hαt).2 hαs
        rw [dite_eq_left hαt, dite_eq_left ht, matchingMap_basis_of hR hij ht hαt]
      · rw [dite_eq_right hαt]
        split_ifs with ht
        · exact (matchingMap_basis_of_forall t _ fun j' hij' ↦ hR hij hij' ▸ hαt).symm
        · exact (map_zero _).symm
    · rw [matchingMap_basis_of_forall s i fun j' hij' ↦ hR hij hij' ▸ hαs, map_zero]
      split_ifs with ht
      · refine (matchingMap_basis_of_forall t _ fun j' hij' hαt ↦ ?_).symm
        rw [← hR hij hij'] at hαt
        exact hαs ((N1 _ _ hij s t h i.2 hαt).1 ht)
      · exact (map_zero _).symm
  · push Not at hp
    rw [matchingMap_basis_of_forall s i fun j hij ↦ absurd hij (hp j), map_zero]
    split_ifs with ht
    · exact (matchingMap_basis_of_forall t _ fun j hij ↦ absurd hij (hp j)).symm
    · exact (map_zero _).symm

/-- The composite of `matchingMap` for `R` and for its transpose is the structure map, when every
bar alive at `t` and at `β (α t)` has a partner alive at `α t`. -/
theorem matchingMap_comp (hR : Relator.BiUnique R) (β : T →o T) (hα : ∀ t, t ≤ α t)
    (hβ : ∀ t, t ≤ β t)
    (C1 : ∀ i t, t ∈ D.bar i → β (α t) ∈ D.bar i → ∃ j, R i j ∧ α t ∈ E.bar j) (t : T) :
    E.matchingMap D (flip R) β (α t) ∘ₗ D.matchingMap E R α t =
      (V.map (homOfLE ((hα t).trans (hβ (α t))))).hom := by
  refine (D.basis t).ext fun i ↦ ?_
  simp only [LinearMap.comp_apply]
  rw [D.map_basis]
  by_cases hβα : β (α t) ∈ D.bar i.1
  · obtain ⟨j, hij, hαt⟩ := C1 i.1 t i.2 hβα
    rw [dite_eq_left hβα, matchingMap_basis_of hR.2 hij i.2 hαt,
      matchingMap_basis_of (R := flip R) (fun _ _ _ h h' ↦ hR.1 h h') hij hαt hβα]
  · rw [dite_eq_right hβα]
    by_cases hp : ∃ j, R i.1 j ∧ α t ∈ E.bar j
    · obtain ⟨j, hij, hαt⟩ := hp
      rw [matchingMap_basis_of hR.2 hij i.2 hαt]
      exact matchingMap_basis_of_forall (R := flip R) _ _ fun i' hi' ↦ hR.1 hi' hij ▸ hβα
    · push Not at hp
      rw [matchingMap_basis_of_forall t i hp, map_zero]

/-- **An interleaving from a relation between bars.** A bi-unique relation `R` between the bars
of `V` and of `W` satisfying the naturality conditions `N1`, `N2` and the composite conditions
`C1`, `C2` gives an interleaving of `V` and `W` along `α` and `β`, by `matchingMap`. -/
noncomputable def interleavingOfRel (β : T →o T) (hα : ∀ t, t ≤ α t) (hβ : ∀ t, t ≤ β t)
    (hR : Relator.BiUnique R)
    (N1 : ∀ i j, R i j → ∀ s t, s ≤ t → s ∈ D.bar i → α t ∈ E.bar j →
      (t ∈ D.bar i ↔ α s ∈ E.bar j))
    (N2 : ∀ i j, R i j → ∀ s t, s ≤ t → s ∈ E.bar j → β t ∈ D.bar i →
      (t ∈ E.bar j ↔ β s ∈ D.bar i))
    (C1 : ∀ i t, t ∈ D.bar i → β (α t) ∈ D.bar i → ∃ j, R i j ∧ α t ∈ E.bar j)
    (C2 : ∀ j t, t ∈ E.bar j → α (β t) ∈ E.bar j → ∃ i, R i j ∧ β t ∈ D.bar i) :
    PreAbstractSimplicialComplex.Interleaving V W α β hα hβ where
  φ t := ModuleCat.ofHom (D.matchingMap E R α t)
  ψ t := ModuleCat.ofHom (E.matchingMap D (flip R) β t)
  φ_naturality _ _ h := ModuleCat.hom_ext (matchingMap_naturality hR.2 N1 h).symm
  ψ_naturality _ _ h := ModuleCat.hom_ext
    (matchingMap_naturality (D := E) (E := D) (R := flip R) (fun _ _ _ h h' ↦ hR.1 h h')
      (fun j i h ↦ N2 i j h) h).symm
  φ_ψ t := ModuleCat.hom_ext (matchingMap_comp hR β hα hβ C1 t)
  ψ_φ t := ModuleCat.hom_ext (matchingMap_comp (D := E) (E := D) (R := flip R)
    ⟨fun _ _ _ h h' ↦ hR.2 h h', fun _ _ _ h h' ↦ hR.1 h h'⟩ α hβ hα C2 t)

end General

end BarcodeDecomposition

/-! ### Bars of the form `[b, d)` -/

/-- If two bars `[b, d)` and `[b', d')` are `ε`-close in the sense of erosions and the first is
longer than `2ε`, their endpoints are within `ε` of each other. -/
theorem endpoints_close_of_erosion {b b' : ℝ} {d d' : WithTop ℝ} {ε : ℝ}
    (hlong : ∃ t, b ≤ t - ε ∧ ((t + ε : ℝ) : WithTop ℝ) < d)
    (hIJ : ∀ t, b ≤ t - ε → ((t + ε : ℝ) : WithTop ℝ) < d → b' ≤ t ∧ (t : WithTop ℝ) < d')
    (hJI : ∀ t, b' ≤ t - ε → ((t + ε : ℝ) : WithTop ℝ) < d' → b ≤ t ∧ (t : WithTop ℝ) < d) :
    b' ≤ b + ε ∧ b ≤ b' + ε ∧ d' ≤ d + (ε : WithTop ℝ) ∧ d ≤ d' + (ε : WithTop ℝ) := by
  obtain ⟨t₀, ht₀b, ht₀d⟩ := hlong
  have hb2 : ((b + ε + ε : ℝ) : WithTop ℝ) < d :=
    lt_of_le_of_lt (WithTop.coe_le_coe.2 (by linarith)) ht₀d
  have h1 : b' ≤ b + ε := (hIJ (b + ε) (by linarith) hb2).1
  -- `d ≤ d' + ε`.
  have h4 : d ≤ d' + (ε : WithTop ℝ) := by
    induction d' using WithTop.recTopCoe with
    | top => simp
    | coe x =>
      rw [← WithTop.coe_add]
      by_contra hlt
      rw [not_le] at hlt
      have := (hIJ (max x (b + ε)) (by linarith [le_max_right x (b + ε)]) ?_).2
      · exact absurd (WithTop.coe_lt_coe.1 this) (not_lt.2 (le_max_left _ _))
      · rcases le_total x (b + ε) with h | h
        · rw [max_eq_right h]; exact hb2
        · rw [max_eq_left h]; exact hlt
  -- Is the second bar longer than `2ε` too?
  by_cases hJ : ((b' + ε + ε : ℝ) : WithTop ℝ) < d'
  · have h2 : b ≤ b' + ε := (hJI (b' + ε) (by linarith) hJ).1
    refine ⟨h1, h2, ?_, h4⟩
    induction d using WithTop.recTopCoe with
    | top => simp
    | coe y =>
      rw [← WithTop.coe_add]
      by_contra hlt
      rw [not_le] at hlt
      have := (hJI (max y (b' + ε)) (by linarith [le_max_right y (b' + ε)]) ?_).2
      · exact absurd (WithTop.coe_lt_coe.1 this) (not_lt.2 (le_max_left _ _))
      · rcases le_total y (b' + ε) with h | h
        · rw [max_eq_right h]; exact hJ
        · rw [max_eq_left h]; exact hlt
  · rw [not_lt] at hJ
    induction d' using WithTop.recTopCoe with
    | top => exact absurd hJ (by simp)
    | coe x =>
      rw [WithTop.coe_le_coe] at hJ
      induction d using WithTop.recTopCoe with
      | top => simp at h4
      | coe y =>
        have h4' := h4
        rw [← WithTop.coe_add, WithTop.coe_le_coe] at h4'
        rw [WithTop.coe_lt_coe] at ht₀d
        refine ⟨h1, by linarith, ?_, h4⟩
        rw [← WithTop.coe_add, WithTop.coe_le_coe]
        linarith

namespace BarcodeDecomposition

variable {M N : ℝ ⥤ ModuleCat.{v} k} {ι κ : Type*}

/-- **An `ε`-matching of barcodes gives an `ε`-interleaving**, for bars of the form `[b, d)`. -/
noncomputable def interleavingOfBarcodeMatching (D : BarcodeDecomposition ι M)
    (E : BarcodeDecomposition κ N) (hD : ∀ i, (D.bar i).IsIco) (hE : ∀ j, (E.bar j).IsIco)
    {ε : ℝ≥0} (m : BarcodeMatching ε D.bar E.bar) :
    PreAbstractSimplicialComplex.Interleaving M N (Real.shift ε) (Real.shift ε)
      (Real.le_shift ε) (Real.le_shift ε) := by
  classical
  choose bD dD hbdD hD using hD
  choose bE dE hbdE hE using hE
  have hε : (0 : ℝ) ≤ ε := ε.2
  have memD : ∀ i t, t ∈ D.bar i ↔ bD i ≤ t ∧ (t : WithTop ℝ) < dD i := fun i t ↦ by
    rw [hD i]; rfl
  have memE : ∀ j t, t ∈ E.bar j ↔ bE j ≤ t ∧ (t : WithTop ℝ) < dE j := fun j t ↦ by
    rw [hE j]; rfl
  -- Matched pairs with at least one long bar.
  let R : ι → κ → Prop := fun i j ↦ m.rel i j ∧
    (((D.bar i).erosion ε).Nonempty ∨ ((E.bar j).erosion ε).Nonempty)
  have hclose : ∀ i j, R i j → bE j ≤ bD i + ε ∧ bD i ≤ bE j + ε ∧
      dE j ≤ dD i + ((ε : ℝ) : WithTop ℝ) ∧ dD i ≤ dE j + ((ε : ℝ) : WithTop ℝ) := by
    rintro i j ⟨hij, hlong⟩
    have hIJ : ∀ t, bD i ≤ t - ε → ((t + ε : ℝ) : WithTop ℝ) < dD i →
        bE j ≤ t ∧ (t : WithTop ℝ) < dE j := fun t h₁ h₂ ↦ (memE j t).1
      (m.erosion_left_subset hij ⟨(memD i _).2 ⟨h₁, lt_of_le_of_lt (WithTop.coe_le_coe.2
        (by linarith)) h₂⟩, (memD i _).2 ⟨by linarith, h₂⟩⟩)
    have hJI : ∀ t, bE j ≤ t - ε → ((t + ε : ℝ) : WithTop ℝ) < dE j →
        bD i ≤ t ∧ (t : WithTop ℝ) < dD i := fun t h₁ h₂ ↦ (memD i t).1
      (m.erosion_right_subset hij ⟨(memE j _).2 ⟨h₁, lt_of_le_of_lt (WithTop.coe_le_coe.2
        (by linarith)) h₂⟩, (memE j _).2 ⟨by linarith, h₂⟩⟩)
    rcases hlong with ⟨t, ht₁, ht₂⟩ | ⟨t, ht₁, ht₂⟩
    · rw [memD] at ht₁ ht₂
      exact endpoints_close_of_erosion ⟨t, by linarith [ht₁.1], ht₂.2⟩ hIJ hJI
    · rw [memE] at ht₁ ht₂
      obtain ⟨a, b, c, d⟩ := endpoints_close_of_erosion ⟨t, by linarith [ht₁.1], ht₂.2⟩ hJI hIJ
      exact ⟨b, a, d, c⟩
  refine interleavingOfRel (D := D) (E := E) (R := R) (Real.shift ε) _ _
    ⟨fun i i' j h h' ↦ m.biUnique.1 h.1 h'.1, fun i j j' h h' ↦ m.biUnique.2 h.1 h'.1⟩
    (fun i j hij s t hst hs ht ↦ ?_) (fun i j hij s t hst hs ht ↦ ?_)
    (fun i t ht ht' ↦ ?_) (fun j t ht ht' ↦ ?_)
  · obtain ⟨c₁, -, c₃, -⟩ := hclose i j hij
    change t + ε ∈ E.bar j at ht
    change t ∈ D.bar i ↔ s + ε ∈ E.bar j
    rw [memD] at hs ⊢
    rw [memE] at ht ⊢
    constructor
    · rintro ⟨-, htd⟩
      exact ⟨by linarith [hs.1], lt_of_le_of_lt (WithTop.coe_le_coe.2 (by linarith)) ht.2⟩
    · rintro ⟨-, -⟩
      refine ⟨by linarith [hs.1], ?_⟩
      have := lt_of_lt_of_le ht.2 c₃
      induction hd : dD i using WithTop.recTopCoe with
      | top => exact WithTop.coe_lt_top _
      | coe y =>
        rw [hd, ← WithTop.coe_add, WithTop.coe_lt_coe] at this
        rw [WithTop.coe_lt_coe]
        linarith
  · obtain ⟨-, c₂, -, c₄⟩ := hclose i j hij
    change t + ε ∈ D.bar i at ht
    change t ∈ E.bar j ↔ s + ε ∈ D.bar i
    rw [memE] at hs ⊢
    rw [memD] at ht ⊢
    constructor
    · rintro ⟨-, htd⟩
      exact ⟨by linarith [hs.1], lt_of_le_of_lt (WithTop.coe_le_coe.2 (by linarith)) ht.2⟩
    · rintro ⟨-, -⟩
      refine ⟨by linarith [hs.1], ?_⟩
      have := lt_of_lt_of_le ht.2 c₄
      induction hd : dE j using WithTop.recTopCoe with
      | top => exact WithTop.coe_lt_top _
      | coe y =>
        rw [hd, ← WithTop.coe_add, WithTop.coe_lt_coe] at this
        rw [WithTop.coe_lt_coe]
        linarith
  · -- A bar alive at `t` and `t + 2ε` is long, so it has a partner containing `t + ε`.
    change t + ε + ε ∈ D.bar i at ht'
    have hero : t + ε ∈ (D.bar i).erosion ε := ⟨by simpa using ht, ht'⟩
    by_cases hp : ∃ j, m.rel i j
    · obtain ⟨j, hij⟩ := hp
      exact ⟨j, ⟨hij, .inl ⟨_, hero⟩⟩, m.erosion_left_subset hij hero⟩
    · push Not at hp
      rw [m.erosion_left_eq_empty i hp] at hero
      exact hero.elim
  · change t + ε + ε ∈ E.bar j at ht'
    have hero : t + ε ∈ (E.bar j).erosion ε := ⟨by simpa using ht, ht'⟩
    by_cases hp : ∃ i, m.rel i j
    · obtain ⟨i, hij⟩ := hp
      exact ⟨i, ⟨hij, .inr ⟨_, hero⟩⟩, m.erosion_right_subset hij hero⟩
    · push Not at hp
      rw [m.erosion_right_eq_empty j hp] at hero
      exact hero.elim

/-- The interleaving distance is at most the bottleneck distance of any barcodes with bars of the
form `[b, d)`. -/
theorem interleavingDist_le_bottleneckDist (D : BarcodeDecomposition ι M)
    (E : BarcodeDecomposition κ N) (hD : ∀ i, (D.bar i).IsIco) (hE : ∀ j, (E.bar j).IsIco) :
    interleavingDist M N ≤ bottleneckDist D.bar E.bar :=
  le_iInf₂ fun ε ⟨m⟩ ↦ iInf₂_le ε ⟨interleavingOfBarcodeMatching D E hD hE m⟩

/-- **The isometry theorem.** For persistence modules over `ℝ` with finite barcode decompositions
whose bars are of the form `[b, d)`, the interleaving distance equals the bottleneck distance. -/
theorem interleavingDist_eq_bottleneckDist [Finite ι] [Finite κ] (D : BarcodeDecomposition ι M)
    (E : BarcodeDecomposition κ N) (hD : ∀ i, (D.bar i).IsIco) (hE : ∀ j, (E.bar j).IsIco) :
    interleavingDist M N = bottleneckDist D.bar E.bar :=
  le_antisymm (interleavingDist_le_bottleneckDist D E hD hE)
    (bottleneckDist_le_interleavingDist D E hD hE)

end BarcodeDecomposition
