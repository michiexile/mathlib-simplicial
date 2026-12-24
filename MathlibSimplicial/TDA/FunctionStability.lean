/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson
-/
module

public import MathlibSimplicial.TDA.Stability
public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.Computations

/-!
# Stability of lower-star persistence

The **function stability theorem** (Cohen-Steiner–Edelsbrunner–Harer): if two vertex functions
`f g : ι → ℝ` on a finite simplicial complex `K` differ by at most `ε` at every vertex, then the
barcodes of the persistent homology of their lower-star (sublevel set) filtrations are within
bottleneck distance `ε`.

It follows from the algebraic stability theorem (`Stability.lean`) in two steps:

* `|f - g| ≤ ε` gives inclusions `K.sublevel f t ⊆ K.sublevel g (t + ε)` and back, hence an
  `ε`-interleaving of persistent homology (`lowerStarInterleaving`), for any coefficients.
* The bars are of the form `[b, d)` (`isIco_bar_lowerStar`): sublevel sets only change at the
  values of `f`, they change right-continuously (`K.sublevel f t` contains the faces whose maximum
  is `≤ t`, a closed condition), and below the smallest value the complex is empty and has no
  homology.

## Main declarations

* `PreAbstractSimplicialComplex.lowerStarInterleaving`,
  `PreAbstractSimplicialComplex.interleavingDist_lowerStar_le`.
* `PreAbstractSimplicialComplex.isIco_bar_lowerStar`.
* `PreAbstractSimplicialComplex.bottleneckDist_lowerStar_le`: the function stability theorem.
-/

@[expose] public section

open CategoryTheory Limits NNReal

universe v u w

namespace PreAbstractSimplicialComplex

variable {ι : Type u} (K : PreAbstractSimplicialComplex ι)

/-- If `g ≤ f + ε` pointwise, the sublevel set of `f` at `t` is contained in that of `g` at
`t + ε`. -/
theorem lowerStarFiltration_le_shift {f g : ι → ℝ} {ε : ℝ≥0} (h : ∀ v, g v ≤ f v + ε) (t : ℝ) :
    K.lowerStarFiltration f t ≤ K.lowerStarFiltration g (Real.shift ε t) := fun s hs ↦ by
  change s ∈ K.sublevel f t at hs
  change s ∈ K.sublevel g (t + ε)
  rw [mem_sublevel] at hs ⊢
  refine ⟨hs.1, fun v hv ↦ (h v).trans ?_⟩
  change f v + ε ≤ t + ε
  linarith [hs.2 v hv]

variable [LinearOrder ι]
variable {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C]
  [CategoryWithHomology C] (R : C)

/-- Vertex functions within `ε` of each other have `ε`-interleaved lower-star persistent
homology, in every degree and with any coefficients. -/
noncomputable def lowerStarInterleaving {f g : ι → ℝ} {ε : ℝ≥0} (h : ∀ v, |f v - g v| ≤ ε)
    (n : ℕ) : Interleaving (persistentHomology R (K.lowerStarFiltration f) n)
      (persistentHomology R (K.lowerStarFiltration g) n) (Real.shift ε) (Real.shift ε)
      (Real.le_shift ε) (Real.le_shift ε) :=
  Interleaving.ofLE R
    (K.lowerStarFiltration_le_shift fun v ↦ by linarith [(abs_le.1 (h v)).1])
    (K.lowerStarFiltration_le_shift fun v ↦ by linarith [(abs_le.1 (h v)).2]) n

theorem interleavingDist_lowerStar_le {f g : ι → ℝ} {ε : ℝ≥0} (h : ∀ v, |f v - g v| ≤ ε)
    (n : ℕ) : interleavingDist (persistentHomology R (K.lowerStarFiltration f) n)
      (persistentHomology R (K.lowerStarFiltration g) n) ≤ ε :=
  iInf₂_le ε ⟨K.lowerStarInterleaving R h n⟩

variable (k : Type u) [Field k]

/-- The bars of lower-star persistent homology of a finite complex are of the form `[b, d)`. -/
theorem isIco_bar_lowerStar [Finite ι] (f : ι → ℝ) (n : ℕ) {κ : Type*}
    (D : BarcodeDecomposition κ (persistentHomology (ModuleCat.of k k) (K.lowerStarFiltration f) n))
    (i : κ) : (D.bar i).IsIco := by
  classical
  have := Fintype.ofFinite ι
  refine D.isIco_bar_of_bijective (Finset.univ.image f) (fun s t h hC ↦ ?_) (fun t ht ↦ ?_) i
  · -- No value of `f` in `(s, t]`: the sublevel sets agree, so the map is an isomorphism.
    have hts : K.lowerStarFiltration f t ≤ K.lowerStarFiltration f s := fun σ hσ ↦ by
      change σ ∈ K.sublevel f t at hσ
      change σ ∈ K.sublevel f s
      rw [mem_sublevel] at hσ ⊢
      exact ⟨hσ.1, fun v hv ↦ hC (f v) (Finset.mem_image_of_mem f (Finset.mem_univ v))
        (hσ.2 v hv)⟩
    have : IsIso ((K.lowerStarFiltration f).monotone.functor.map (homOfLE h)) :=
      ⟨⟨homOfLE hts, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
    have : IsIso ((persistentHomology (ModuleCat.of k k) (K.lowerStarFiltration f) n).map
        (homOfLE h)) :=
      inferInstanceAs (IsIso ((homologyFunctor ι (ModuleCat.of k k) n).map
        ((K.lowerStarFiltration f).monotone.functor.map (homOfLE h))))
    exact ConcreteCategory.bijective_of_isIso _
  · -- Below every value of `f` the sublevel set has no faces, hence no homology.
    refine ModuleCat.subsingleton_of_isZero (isZero_homology_of_card_le _ _ (d := 0)
      (fun σ hσ ↦ ?_) (Nat.zero_le n))
    change σ ∈ K.sublevel f t at hσ
    rw [mem_sublevel] at hσ
    obtain ⟨v, hv⟩ := K.nonempty_of_mem hσ.1
    exact absurd (hσ.2 v hv) (not_le.2 (ht _ (Finset.mem_image_of_mem f (Finset.mem_univ v))))

/-- **Stability of lower-star persistence** (Cohen-Steiner–Edelsbrunner–Harer). If two vertex
functions on a finite simplicial complex differ by at most `ε` at every vertex, then any barcodes
of their degree-`n` lower-star persistent homology are within bottleneck distance `ε`. -/
theorem bottleneckDist_lowerStar_le [Finite ι] {f g : ι → ℝ} {ε : ℝ≥0}
    (h : ∀ v, |f v - g v| ≤ ε) (n : ℕ) {κ κ' : Type*} [Finite κ] [Finite κ']
    (D : BarcodeDecomposition κ (persistentHomology (ModuleCat.of k k) (K.lowerStarFiltration f) n))
    (E : BarcodeDecomposition κ'
      (persistentHomology (ModuleCat.of k k) (K.lowerStarFiltration g) n)) :
    bottleneckDist D.bar E.bar ≤ ε :=
  (D.bottleneckDist_le_interleavingDist E (K.isIco_bar_lowerStar k f n D)
    (K.isIco_bar_lowerStar k g n E)).trans (K.interleavingDist_lowerStar_le _ h n)

end PreAbstractSimplicialComplex
