/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.TDA.Stability

/-!
# The isometry theorem

The converse of the algebraic stability theorem: an `ε`-matching of barcodes gives an
`ε`-interleaving of the persistence modules, so `interleavingDist M N ≤ bottleneckDist D.bar E.bar`.
Together with `bottleneckDist_le_interleavingDist` this is the **isometry theorem**
(Lesnick; Bauer–Lesnick): the interleaving distance equals the bottleneck distance of the
barcodes. The bars can be intervals of any kind.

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

Over `ℝ`, naturality follows from the erosion conditions as soon as one of the bars is longer than
`2ε` (`Set.OrdConnected.mem_iff_of_erosion`). Pairs of short bars are dropped from the relation:
their maps are zero, which is harmless since short bars never need a partner.

## Main declarations

* `BarcodeDecomposition.matchingMap`, `BarcodeDecomposition.interleavingOfRel`.
* `Set.OrdConnected.mem_iff_of_erosion`, `BarcodeDecomposition.interleavingOfBarcodeMatching`.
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
    if h : ∃ j, R i.val j ∧ α t ∈ E.bar j then E.basis (α t) ⟨h.choose, h.choose_spec.2⟩ else 0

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
    (h : ∀ j, R i.val j → α t ∉ E.bar j) : D.matchingMap E R α t (D.basis t i) = 0 := by
  classical
  have h' : ¬ ∃ j, R i.val j ∧ α t ∈ E.bar j := fun ⟨j, hij, hj⟩ ↦ h j hij hj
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
  by_cases hp : ∃ j, R i.val j
  · obtain ⟨j, hij⟩ := hp
    by_cases hαs : α s ∈ E.bar j
    · rw [matchingMap_basis_of hR hij i.property hαs, E.map_basis]
      by_cases hαt : α t ∈ E.bar j
      · have ht := (N1 _ _ hij s t h i.property hαt).2 hαs
        rw [dite_eq_left hαt, dite_eq_left ht, matchingMap_basis_of hR hij ht hαt]
      · rw [dite_eq_right hαt]
        split_ifs with ht
        · exact (matchingMap_basis_of_forall t _ fun j' hij' ↦ hR hij hij' ▸ hαt).symm
        · exact (map_zero _).symm
    · rw [matchingMap_basis_of_forall s i fun j' hij' ↦ hR hij hij' ▸ hαs, map_zero]
      split_ifs with ht
      · refine (matchingMap_basis_of_forall t _ fun j' hij' hαt ↦ ?_).symm
        rw [← hR hij hij'] at hαt
        exact hαs ((N1 _ _ hij s t h i.property hαt).1 ht)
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
  by_cases hβα : β (α t) ∈ D.bar i.val
  · obtain ⟨j, hij, hαt⟩ := C1 i.val t i.property hβα
    rw [dite_eq_left hβα, matchingMap_basis_of hR.2 hij i.property hαt,
      matchingMap_basis_of (R := flip R) (fun _ _ _ h h' ↦ hR.1 h h') hij hαt hβα]
  · rw [dite_eq_right hβα]
    by_cases hp : ∃ j, R i.val j ∧ α t ∈ E.bar j
    · obtain ⟨j, hij, hαt⟩ := hp
      rw [matchingMap_basis_of hR.2 hij i.property hαt]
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

/-! ### Erosions and naturality -/

/-- **Naturality from erosions.** Let `I` and `J` be intervals that are `ε`-close, one of them
longer than `2ε`. If `s ≤ t`, `s ∈ I` and `t + ε ∈ J`, then `t ∈ I` iff `s + ε ∈ J`. So the map
from the interval module of `I` to that of `J`, shifted by `ε`, is natural. -/
theorem Set.OrdConnected.mem_iff_of_erosion {I J : Set ℝ} {ε : ℝ} (hI : I.OrdConnected)
    (hJ : J.OrdConnected) (hε : 0 ≤ ε) (hIJ : I.erosion ε ⊆ J) (hJI : J.erosion ε ⊆ I)
    (hlong : (I.erosion ε).Nonempty ∨ (J.erosion ε).Nonempty) {s t : ℝ} (hst : s ≤ t)
    (hs : s ∈ I) (ht : t + ε ∈ J) : t ∈ I ↔ s + ε ∈ J := by
  constructor
  · intro _
    -- It is enough that `s + 2ε ∈ I`, or that some point of `J` lies before `s + ε`.
    have h₁ : s + ε + ε ∈ I → s + ε ∈ J := fun h ↦ hIJ ⟨by simpa using hs, h⟩
    have h₂ : ∀ u ∈ J, u ≤ s + ε → s + ε ∈ J := fun u hu h ↦ hJ.out hu ht ⟨h, by linarith⟩
    rcases hlong with ⟨u, hu⟩ | ⟨u, hu⟩
    · rcases le_total u (s + ε) with h | h
      · exact h₂ u (hIJ hu) h
      · exact h₁ (hI.out hs hu.2 ⟨by linarith, by linarith⟩)
    · rcases le_total (u - ε) (s + ε) with h | h
      · exact h₂ _ hu.1 h
      · exact h₁ (hI.out hs (hJI hu) ⟨by linarith, by linarith⟩)
  · intro _
    -- It is enough that `t - ε ∈ J`, or that some point of `I` lies after `t`.
    have h₁ : t - ε ∈ J → t ∈ I := fun h ↦ hJI ⟨h, ht⟩
    have h₂ : ∀ u ∈ I, t ≤ u → t ∈ I := fun u hu h ↦ hI.out hs hu ⟨hst, h⟩
    rcases hlong with ⟨u, hu⟩ | ⟨u, hu⟩
    · rcases le_total t (u + ε) with h | h
      · exact h₂ _ hu.2 h
      · exact h₁ (hJ.out (hIJ hu) ht ⟨by linarith, by linarith⟩)
    · rcases le_total t u with h | h
      · exact h₂ u (hJI hu) h
      · exact h₁ (hJ.out hu.1 ht ⟨by linarith, by linarith⟩)

namespace BarcodeDecomposition

variable {M N : ℝ ⥤ ModuleCat.{v} k} {ι κ : Type*}

/-- **An `ε`-matching of barcodes gives an `ε`-interleaving**, for bars of any kind. -/
noncomputable def interleavingOfBarcodeMatching (D : BarcodeDecomposition ι M)
    (E : BarcodeDecomposition κ N)
    {ε : ℝ≥0} (m : BarcodeMatching ε D.bar E.bar) :
    PreAbstractSimplicialComplex.Interleaving M N (Real.shift ε) (Real.shift ε)
      (Real.le_shift ε) (Real.le_shift ε) := by
  classical
  -- Matched pairs with at least one long bar.
  let R : ι → κ → Prop := fun i j ↦ m.rel i j ∧
    (((D.bar i).erosion ε).Nonempty ∨ ((E.bar j).erosion ε).Nonempty)
  refine interleavingOfRel (D := D) (E := E) (R := R) (Real.shift ε) _ _
    ⟨fun i i' j h h' ↦ m.biUnique.1 h.1 h'.1, fun i j j' h h' ↦ m.biUnique.2 h.1 h'.1⟩
    (fun i j hij s t hst hs ht ↦ (D.ordConnected_bar i).mem_iff_of_erosion (E.ordConnected_bar j)
      ε.val_nonneg (m.erosion_left_subset hij.1) (m.erosion_right_subset hij.1) hij.2 hst hs ht)
    (fun i j hij s t hst hs ht ↦ (E.ordConnected_bar j).mem_iff_of_erosion (D.ordConnected_bar i)
      ε.val_nonneg (m.erosion_right_subset hij.1) (m.erosion_left_subset hij.1)
        hij.2.symm hst hs ht)
    (fun i t ht ht' ↦ ?_) (fun j t ht ht' ↦ ?_)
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

/-- The interleaving distance is at most the bottleneck distance of any barcodes. -/
theorem interleavingDist_le_bottleneckDist (D : BarcodeDecomposition ι M)
    (E : BarcodeDecomposition κ N) :
    interleavingDist M N ≤ bottleneckDist D.bar E.bar :=
  le_iInf₂ fun ε ⟨m⟩ ↦ iInf₂_le ε ⟨interleavingOfBarcodeMatching D E m⟩

/-- **The isometry theorem.** For persistence modules over `ℝ` with finite barcode
decompositions, the interleaving distance equals the bottleneck distance. -/
theorem interleavingDist_eq_bottleneckDist [Finite ι] [Finite κ] (D : BarcodeDecomposition ι M)
    (E : BarcodeDecomposition κ N) :
    interleavingDist M N = bottleneckDist D.bar E.bar :=
  le_antisymm (interleavingDist_le_bottleneckDist D E)
    (bottleneckDist_le_interleavingDist D E)

end BarcodeDecomposition
