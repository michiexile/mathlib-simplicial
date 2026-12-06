/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson
-/
module

public import MathlibSimplicial.TDA.FunctionStability
public import MathlibSimplicial.TDA.VietorisRips
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Stability of Vietoris–Rips persistence

The **Rips stability theorem** (Chazal–de Silva–Oudot): if two finite point clouds `p : ι → X`
and `q : ι → Y`, indexed by the same set, have pairwise distances that differ by at most `δ`
(the *distortion* of the correspondence `p i ↔ q i` is at most `δ`), then the barcodes of their
Vietoris–Rips persistent homology are within bottleneck distance `δ`. The points may live in
different metric spaces. Taking `q` to be a perturbation of `p` in the same space,
`dist (p i) (q i) ≤ ε` for all `i` gives the bound `2ε`.

## Face filtrations

Both lower-star and Rips filtrations are sublevel filtrations of a *monotone function on faces*
`F : Finset ι → ℝ` (`s ⊆ t → F s ≤ F t`): the complex at time `t` consists of the faces `s` of
`K` with `F s ≤ t` (`PreAbstractSimplicialComplex.faceFiltration`). For Rips, `F s` is the
diameter of `p '' s`. The stability argument works at this level of generality:

* `F` and `G` within `ε` of each other on faces give an `ε`-interleaving
  (`faceInterleaving`), for any coefficients;
* the bars are `[b, d)` when `ι` is finite (`isIco_bar_faceFiltration`): the filtration only
  changes at the finitely many values of `F`, right-continuously, and is empty below them.

Using `Metric.diam` rather than the `ℝ≥0`-indexed `ripsFiltration` of `Persistence.lean` gives a
filtration indexed by all of `ℝ`, as the stability theorem over `ℝ` needs: below `0` it is empty
(a singleton has diameter `0`), and for `r ≥ 0` it agrees with `vietorisRips p r`
(`vietorisRipsFiltration_of_nonneg`).

## Main declarations

* `PreAbstractSimplicialComplex.faceFiltration`, `PreAbstractSimplicialComplex.faceInterleaving`,
  `PreAbstractSimplicialComplex.isIco_bar_faceFiltration`,
  `PreAbstractSimplicialComplex.bottleneckDist_faceFiltration_le`.
* `PreAbstractSimplicialComplex.vietorisRipsFiltration`.
* `PreAbstractSimplicialComplex.bottleneckDist_vietorisRips_le`: Rips stability for a
  correspondence of distortion at most `δ`.
* `PreAbstractSimplicialComplex.bottleneckDist_vietorisRips_le_of_dist_le`: Rips stability for
  perturbations of points.
-/

@[expose] public section

open CategoryTheory Limits NNReal

universe v u w

namespace PreAbstractSimplicialComplex

variable {ι : Type u} (K : PreAbstractSimplicialComplex ι)

/-! ### Filtrations by monotone functions on faces -/

/-- The faces of `K` on which the monotone face function `F` is at most `t`. Monotonicity of
`F` (with respect to `⊆`, which is `≤` on `Finset ι`) makes this a subcomplex. -/
def faceSublevel (F : Finset ι → ℝ) (hF : Monotone F) (t : ℝ) :
    PreAbstractSimplicialComplex ι where
  faces := {s | s ∈ K ∧ F s ≤ t}
  isRelLowerSet_faces := fun _ hs ↦ ⟨K.nonempty_of_mem hs.1, fun _ hus hune ↦
    ⟨(K.isRelLowerSet_faces hs.1).2 hus hune, (hF hus).trans hs.2⟩⟩

theorem mem_faceSublevel {F : Finset ι → ℝ} {hF : Monotone F} {t : ℝ} {s : Finset ι} :
    s ∈ K.faceSublevel F hF t ↔ s ∈ K ∧ F s ≤ t := Iff.rfl

/-- The `ℝ`-indexed filtration of `K` by sublevel sets of a monotone face function. -/
def faceFiltration (F : Finset ι → ℝ) (hF : Monotone F) : ℝ →o PreAbstractSimplicialComplex ι :=
  ⟨K.faceSublevel F hF, fun _ _ h _ hs ↦ ⟨hs.1, hs.2.trans h⟩⟩

theorem mem_faceFiltration {F : Finset ι → ℝ} {hF : Monotone F} {t : ℝ} {s : Finset ι} :
    s ∈ K.faceFiltration F hF t ↔ s ∈ K ∧ F s ≤ t := Iff.rfl

/-- If `G ≤ F + ε` on the faces of `K`, the `F`-filtration at `t` is contained in the
`G`-filtration at `t + ε`. -/
theorem faceFiltration_le_shift {F G : Finset ι → ℝ} {hF : Monotone F} {hG : Monotone G}
    {ε : ℝ≥0} (h : ∀ s ∈ K, G s ≤ F s + ε) (t : ℝ) :
    K.faceFiltration F hF t ≤ K.faceFiltration G hG (Real.shift ε t) := fun s hs ↦ by
  refine ⟨hs.1, (h s hs.1).trans ?_⟩
  change F s + ε ≤ t + ε
  linarith [hs.2]

variable [LinearOrder ι]
variable {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C]
  [CategoryWithHomology C] (R : C)

/-- Face functions within `ε` of each other on the faces of `K` have `ε`-interleaved persistent
homology, in every degree and with any coefficients. -/
noncomputable def faceInterleaving {F G : Finset ι → ℝ} (hF : Monotone F) (hG : Monotone G)
    {ε : ℝ≥0} (h : ∀ s ∈ K, |F s - G s| ≤ ε) (n : ℕ) :
    Interleaving (persistentHomology R (K.faceFiltration F hF) n)
      (persistentHomology R (K.faceFiltration G hG) n) (Real.shift ε) (Real.shift ε)
      (Real.le_shift ε) (Real.le_shift ε) :=
  Interleaving.ofLE R
    (K.faceFiltration_le_shift fun s hs ↦ by linarith [(abs_le.1 (h s hs)).1])
    (K.faceFiltration_le_shift fun s hs ↦ by linarith [(abs_le.1 (h s hs)).2]) n

theorem interleavingDist_faceFiltration_le {F G : Finset ι → ℝ} (hF : Monotone F)
    (hG : Monotone G) {ε : ℝ≥0} (h : ∀ s ∈ K, |F s - G s| ≤ ε) (n : ℕ) :
    interleavingDist (persistentHomology R (K.faceFiltration F hF) n)
      (persistentHomology R (K.faceFiltration G hG) n) ≤ ε :=
  iInf₂_le ε ⟨K.faceInterleaving R hF hG h n⟩

variable (k : Type u) [Field k]

/-- The bars of the persistent homology of a face filtration of a complex on finitely many
vertices are of the form `[b, d)`. -/
theorem isIco_bar_faceFiltration [Finite ι] {F : Finset ι → ℝ} (hF : Monotone F) (n : ℕ)
    {κ : Type*}
    (D : BarcodeDecomposition κ (persistentHomology (ModuleCat.of k k) (K.faceFiltration F hF) n))
    (i : κ) : (D.bar i).IsIco := by
  classical
  have := Fintype.ofFinite ι
  refine D.isIco_bar_of_bijective (Finset.univ.image F) (fun s t h hC ↦ ?_) (fun t ht ↦ ?_) i
  · -- No value of `F` in `(s, t]`: the two complexes agree, so the map is an isomorphism.
    have hts : K.faceFiltration F hF t ≤ K.faceFiltration F hF s := fun σ hσ ↦
      ⟨hσ.1, hC (F σ) (Finset.mem_image_of_mem F (Finset.mem_univ σ)) hσ.2⟩
    have : IsIso ((K.faceFiltration F hF).monotone.functor.map (homOfLE h)) :=
      ⟨⟨homOfLE hts, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
    have : IsIso ((persistentHomology (ModuleCat.of k k) (K.faceFiltration F hF) n).map
        (homOfLE h)) :=
      inferInstanceAs (IsIso ((homologyFunctor ι (ModuleCat.of k k) n).map
        ((K.faceFiltration F hF).monotone.functor.map (homOfLE h))))
    exact ConcreteCategory.bijective_of_isIso _
  · -- Below every value of `F` the complex has no faces, hence no homology.
    refine ModuleCat.subsingleton_of_isZero (isZero_homology_of_card_le _ _ (d := 0)
      (fun σ hσ ↦ ?_) (Nat.zero_le n))
    exact absurd hσ.2
      (not_le.2 (ht _ (Finset.mem_image_of_mem F (Finset.mem_univ σ))))

/-- **Stability of face filtrations.** If two monotone face functions differ by at most `ε` on
the faces of a complex on finitely many vertices, then any barcodes of their degree-`n`
persistent homology are within bottleneck distance `ε`. -/
theorem bottleneckDist_faceFiltration_le [Finite ι] {F G : Finset ι → ℝ} (hF : Monotone F)
    (hG : Monotone G) {ε : ℝ≥0} (h : ∀ s ∈ K, |F s - G s| ≤ ε) (n : ℕ) {κ κ' : Type*}
    [Finite κ] [Finite κ']
    (D : BarcodeDecomposition κ (persistentHomology (ModuleCat.of k k) (K.faceFiltration F hF) n))
    (E : BarcodeDecomposition κ'
      (persistentHomology (ModuleCat.of k k) (K.faceFiltration G hG) n)) :
    bottleneckDist D.bar E.bar ≤ ε :=
  (D.bottleneckDist_le_interleavingDist E (K.isIco_bar_faceFiltration k hF n D)
    (K.isIco_bar_faceFiltration k hG n E)).trans (K.interleavingDist_faceFiltration_le _ hF hG h n)

end PreAbstractSimplicialComplex

/-! ### The Vietoris–Rips filtration over `ℝ` -/

namespace PreAbstractSimplicialComplex

variable {ι : Type u} {X : Type*} [PseudoMetricSpace X] (p : ι → X)

/-- The diameter of the image of a finite set of indices is monotone in the set. -/
theorem monotone_diam_image : Monotone fun s : Finset ι ↦ Metric.diam (p '' (s : Set ι)) :=
  fun _ t h ↦ Metric.diam_mono (Set.image_mono (Finset.coe_subset.2 h))
    ((t.finite_toSet.image p).isBounded)

/-- A nonempty set of indices has image of diameter at most `r` iff its points are pairwise
within `r` of each other. -/
theorem diam_image_le_iff {s : Finset ι} (hs : s.Nonempty) {r : ℝ} :
    Metric.diam (p '' (s : Set ι)) ≤ r ↔ ∀ i ∈ s, ∀ j ∈ s, dist (p i) (p j) ≤ r := by
  have hb := (s.finite_toSet.image p).isBounded
  constructor
  · exact fun h i hi j hj ↦ (Metric.dist_le_diam_of_mem hb (Set.mem_image_of_mem p hi)
      (Set.mem_image_of_mem p hj)).trans h
  · intro h
    obtain ⟨i₀, hi₀⟩ := hs
    have hr : 0 ≤ r := by simpa using h i₀ hi₀ i₀ hi₀
    refine Metric.diam_le_of_forall_dist_le hr ?_
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    exact h i hi j hj

/-- If distances in `q` exceed those in `p` by at most `δ`, so do diameters. -/
theorem diam_image_le_add {Y : Type*} [PseudoMetricSpace Y] (q : ι → Y) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j) + δ) (s : Finset ι) :
    Metric.diam (q '' (s : Set ι)) ≤ Metric.diam (p '' (s : Set ι)) + δ := by
  have hb := (s.finite_toSet.image p).isBounded
  refine Metric.diam_le_of_forall_dist_le (add_nonneg Metric.diam_nonneg hδ) ?_
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  have := Metric.dist_le_diam_of_mem hb (Set.mem_image_of_mem p hi) (Set.mem_image_of_mem p hj)
  linarith [h i j]

/-- The Vietoris–Rips filtration indexed by `ℝ`: at time `r`, the nonempty sets of indices whose
points have diameter at most `r`. It is empty for `r < 0` and equals `vietorisRips p r` for
`r ≥ 0`. -/
noncomputable def vietorisRipsFiltration : ℝ →o PreAbstractSimplicialComplex ι :=
  (⊤ : PreAbstractSimplicialComplex ι).faceFiltration _ (monotone_diam_image p)

theorem mem_vietorisRipsFiltration {r : ℝ} {s : Finset ι} :
    s ∈ vietorisRipsFiltration p r ↔ s.Nonempty ∧ ∀ i ∈ s, ∀ j ∈ s, dist (p i) (p j) ≤ r :=
  ⟨fun h ↦ ⟨h.1, (diam_image_le_iff p h.1).1 h.2⟩, fun h ↦ ⟨h.1, (diam_image_le_iff p h.1).2 h.2⟩⟩

/-- For `r ≥ 0` the Vietoris–Rips filtration is the Vietoris–Rips complex at scale `r`. -/
theorem vietorisRipsFiltration_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    vietorisRipsFiltration p r = vietorisRips p r := by
  refine SetLike.ext fun s ↦ ?_
  rw [mem_vietorisRipsFiltration, mem_vietorisRips]
  refine and_congr_right fun _ ↦ ⟨fun h i hi j hj _ ↦ h i hi j hj, fun h i hi j hj ↦ ?_⟩
  rcases eq_or_ne i j with rfl | hne
  · rwa [dist_self]
  · exact h i hi j hj hne

variable [LinearOrder ι] (k : Type u) [Field k]

/-- **Rips stability** (Chazal–de Silva–Oudot). If `p : ι → X` and `q : ι → Y` are finite point
clouds, possibly in different metric spaces, whose pairwise distances differ by at most `δ`, then
any barcodes of their degree-`n` Vietoris–Rips persistent homology are within bottleneck
distance `δ`. -/
theorem bottleneckDist_vietorisRips_le [Finite ι] {Y : Type*} [PseudoMetricSpace Y] (q : ι → Y)
    {δ : ℝ≥0} (h : ∀ i j, |dist (p i) (p j) - dist (q i) (q j)| ≤ δ) (n : ℕ) {κ κ' : Type*}
    [Finite κ] [Finite κ']
    (D : BarcodeDecomposition κ
      (persistentHomology (ModuleCat.of k k) (vietorisRipsFiltration p) n))
    (E : BarcodeDecomposition κ'
      (persistentHomology (ModuleCat.of k k) (vietorisRipsFiltration q) n)) :
    bottleneckDist D.bar E.bar ≤ δ := by
  refine (⊤ : PreAbstractSimplicialComplex ι).bottleneckDist_faceFiltration_le k
    (monotone_diam_image p) (monotone_diam_image q) (fun s _ ↦ abs_le.2 ⟨?_, ?_⟩) n D E
  · linarith [diam_image_le_add p q δ.coe_nonneg
      (fun i j ↦ by linarith [(abs_le.1 (h i j)).1]) s]
  · linarith [diam_image_le_add q p δ.coe_nonneg
      (fun i j ↦ by linarith [(abs_le.1 (h i j)).2]) s]

/-- **Rips stability for perturbations.** Moving every point of a finite point cloud by at most
`ε` moves the barcodes of Vietoris–Rips persistent homology by at most `2ε` in bottleneck
distance. -/
theorem bottleneckDist_vietorisRips_le_of_dist_le [Finite ι] (q : ι → X) {ε : ℝ≥0}
    (h : ∀ i, dist (p i) (q i) ≤ ε) (n : ℕ) {κ κ' : Type*} [Finite κ] [Finite κ']
    (D : BarcodeDecomposition κ
      (persistentHomology (ModuleCat.of k k) (vietorisRipsFiltration p) n))
    (E : BarcodeDecomposition κ'
      (persistentHomology (ModuleCat.of k k) (vietorisRipsFiltration q) n)) :
    bottleneckDist D.bar E.bar ≤ (2 * ε : ℝ≥0) := by
  refine bottleneckDist_vietorisRips_le p k q (fun i j ↦ ?_) n D E
  have := dist_dist_dist_le (p i) (p j) (q i) (q j)
  rw [Real.dist_eq] at this
  push_cast
  linarith [h i, h j]

end PreAbstractSimplicialComplex
