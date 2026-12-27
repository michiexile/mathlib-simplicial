/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.TDA.CechStability
public import MathlibSimplicial.TDA.RipsStability

/-!
# Barcodes over `ℝ≥0` and over `ℝ`

The scale of a Vietoris–Rips or Čech complex is a nonnegative number, so it is natural to index
these filtrations by `ℝ≥0`, as `ripsFiltration` and `cechFiltration` do. Barcodes computed from a
list of faces usually have this form. Stability theorems shift the scale by `ε` in both directions
and need filtrations indexed by all of `ℝ`: `vietorisRipsFiltration` and `cechFiltrationReal`, which
are empty at negative scales. This file shows that the choice does not matter: the two barcodes
consist of the same intervals. So stability applies to computed barcodes. The Vietoris–Rips barcode
of a square in `MathlibSimplicial/Examples/Computation.lean` is an example.

## The general statement

Let `F` be a filtration indexed by `T`, and `π : T' → T` a monotone map such that `F t` is empty for
all `t` that are not of the form `π t'`. Then every bar of `F` lies in the range of `π`, because
there is no homology elsewhere. So the bars of `F` are the images of the bars of the filtration
`t' ↦ F (π t')` (`persistenceBarcode_eq_map_image`). In our case `π` is the inclusion of `ℝ≥0`
into `ℝ`.

In Lean an element of `ℝ≥0` is a pair of a real number and a proof that it is nonnegative, so a set
of type `Set ℝ≥0` is not a set of real numbers. The image `(↑) '' I` turns the first into the
second. Here `(↑)` is the inclusion written as a function, and `f '' I` is Lean's notation for the
image of `I` under `f`.

## Main declarations

* `PreAbstractSimplicialComplex.persistenceBarcode_eq_map_image`.
* `PreAbstractSimplicialComplex.persistenceBarcode_vietorisRipsFiltration`,
  `PreAbstractSimplicialComplex.persistenceBarcode_cechFiltrationReal`: the barcodes over `ℝ` from
  those over `ℝ≥0`.
* `PreAbstractSimplicialComplex.bottleneckDist_persistenceBarcode_vietorisRips_le`,
  `PreAbstractSimplicialComplex.bottleneckDist_persistenceBarcode_vietorisRips_le_of_dist_le`: Rips
  stability, stated for `persistenceBarcode`.
-/

@[expose] public section

open CategoryTheory NNReal

universe u

namespace PreAbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι] [Finite ι] (k : Type u) [Field k]

/-- If the filtration `F` is empty outside the range of the monotone map `π`, the bars of `F` are
the images under `π` of the bars of `F ∘ π`. -/
theorem persistenceBarcode_eq_map_image {T T' : Type*} [LinearOrder T] [LinearOrder T']
    (F : T →o PreAbstractSimplicialComplex ι) (π : T' →o T) (hF : ∀ t ∉ Set.range π, F t = ⊥)
    (n : ℕ) :
    persistenceBarcode k F n = (persistenceBarcode k (F.comp π) n).map (π '' ·) := by
  classical
  obtain ⟨κ, hκ, ⟨D⟩⟩ := persistentHomology_exists_barcodeDecomposition k F n
  have := Fintype.ofFinite κ
  have hrange (i : κ) : D.bar i ⊆ Set.range π := fun t ht ↦ by
    by_contra h
    have : Subsingleton ((persistentHomology (ModuleCat.of k k) F n).obj t) :=
      ModuleCat.subsingleton_of_isZero (isZero_homology_of_card_le _ _ (d := 0)
        (fun σ hσ ↦ by change σ ∈ F t at hσ; rw [hF t h] at hσ; exact hσ.elim) (Nat.zero_le n))
    exact (D.basis t).ne_zero ⟨i, ht⟩ (Subsingleton.elim _ _)
  have hne (i : κ) : (π ⁻¹' D.bar i).Nonempty := by
    obtain ⟨t, ht⟩ := D.nonempty_bar i
    obtain ⟨t', rfl⟩ := hrange i ht
    exact ⟨t', ht⟩
  let E : BarcodeDecomposition {i // (π ⁻¹' D.bar i).Nonempty}
      (persistentHomology (ModuleCat.of k k) (F.comp π) n) := D.comp π
  rw [← barcode_eq_persistenceBarcode k D, ← barcode_eq_persistenceBarcode k E,
    BarcodeDecomposition.barcode, BarcodeDecomposition.barcode, Multiset.map_map]
  rw [← Multiset.map_univ_val_equiv (Equiv.subtypeUnivEquiv hne), Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ (Set.image_preimage_eq_of_subset (hrange i.val)).symm

/-- The special case of `ℝ≥0` in `ℝ`: a filtration over `ℝ` that is empty at negative times has the
same bars as its restriction to `ℝ≥0`. -/
theorem persistenceBarcode_eq_map_coe {F : ℝ →o PreAbstractSimplicialComplex ι}
    {G : ℝ≥0 →o PreAbstractSimplicialComplex ι} (hneg : ∀ r < 0, F r = ⊥) (h : ∀ r : ℝ≥0, F r = G r)
    (n : ℕ) :
    persistenceBarcode k F n = (persistenceBarcode k G n).map ((↑) '' · : Set ℝ≥0 → Set ℝ) := by
  let π : ℝ≥0 →o ℝ := ⟨(↑), NNReal.coe_mono⟩
  obtain rfl : F.comp π = G := OrderHom.ext _ _ (funext h)
  exact persistenceBarcode_eq_map_image k F π
    (fun t ht ↦ hneg t (not_le.1 fun h₀ ↦ ht ⟨⟨t, h₀⟩, rfl⟩)) n

variable {X : Type*} [PseudoMetricSpace X] (p : ι → X)

/-- The Vietoris–Rips barcode over `ℝ` consists of the same bars as the one over `ℝ≥0`. -/
theorem persistenceBarcode_vietorisRipsFiltration (n : ℕ) :
    persistenceBarcode k (vietorisRipsFiltration p) n =
      (persistenceBarcode k (ripsFiltration p) n).map ((↑) '' · : Set ℝ≥0 → Set ℝ) := by
  refine persistenceBarcode_eq_map_coe k (fun r hr ↦ SetLike.ext fun s ↦ ?_)
    (fun r ↦ vietorisRipsFiltration_of_nonneg p r.coe_nonneg) n
  refine ⟨fun hs ↦ ?_, fun hs ↦ hs.elim⟩
  obtain ⟨⟨i, hi⟩, h⟩ := (mem_vietorisRipsFiltration p).1 hs
  exact absurd (dist_nonneg.trans (h i hi i hi)) (not_le.2 hr)

/-- The Čech barcode over `ℝ` consists of the same bars as the one over `ℝ≥0`. -/
theorem persistenceBarcode_cechFiltrationReal (n : ℕ) :
    persistenceBarcode k (cechFiltrationReal p) n =
      (persistenceBarcode k (cechFiltration p) n).map ((↑) '' · : Set ℝ≥0 → Set ℝ) := by
  refine persistenceBarcode_eq_map_coe k (fun r hr ↦ SetLike.ext fun s ↦ ?_) (fun _ ↦ rfl) n
  refine ⟨fun hs ↦ ?_, fun hs ↦ hs.elim⟩
  obtain ⟨⟨i, hi⟩, z, h⟩ := (mem_cechFiltrationReal p).1 hs
  exact absurd (dist_nonneg.trans (h i hi)) (not_le.2 hr)

/-! ### Rips stability for `persistenceBarcode` -/

/-- **Rips stability**, for the barcodes themselves: if the pairwise distances of two finite point
clouds differ by at most `δ`, their Vietoris–Rips barcodes are within bottleneck distance `δ`. -/
theorem bottleneckDist_persistenceBarcode_vietorisRips_le {Y : Type*} [PseudoMetricSpace Y]
    (q : ι → Y) {δ : ℝ≥0} (h : ∀ i j, |dist (p i) (p j) - dist (q i) (q j)| ≤ δ) (n : ℕ) :
    (persistenceBarcode k (vietorisRipsFiltration p) n).bottleneckDist
      (persistenceBarcode k (vietorisRipsFiltration q) n) ≤ δ := by
  obtain ⟨κ, hκ, ⟨D⟩⟩ :=
    persistentHomology_exists_barcodeDecomposition k (vietorisRipsFiltration p) n
  obtain ⟨κ', hκ', ⟨E⟩⟩ :=
    persistentHomology_exists_barcodeDecomposition k (vietorisRipsFiltration q) n
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ'
  rw [← barcode_eq_persistenceBarcode k D, ← barcode_eq_persistenceBarcode k E,
    BarcodeDecomposition.barcode, BarcodeDecomposition.barcode, Multiset.bottleneckDist_map_univ]
  exact bottleneckDist_vietorisRips_le p k q h n D E

/-- **Rips stability for perturbations**: moving every point by at most `ε` moves the Vietoris–Rips
barcode by at most `2ε`. -/
theorem bottleneckDist_persistenceBarcode_vietorisRips_le_of_dist_le (q : ι → X) {ε : ℝ≥0}
    (h : ∀ i, dist (p i) (q i) ≤ ε) (n : ℕ) :
    (persistenceBarcode k (vietorisRipsFiltration p) n).bottleneckDist
      (persistenceBarcode k (vietorisRipsFiltration q) n) ≤ (2 * ε : ℝ≥0) := by
  refine bottleneckDist_persistenceBarcode_vietorisRips_le k p q (fun i j ↦ ?_) n
  have := dist_dist_dist_le (p i) (p j) (q i) (q j)
  rw [Real.dist_eq] at this
  push_cast
  linarith [h i, h j]

end PreAbstractSimplicialComplex
