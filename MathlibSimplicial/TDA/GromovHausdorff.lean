/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson
-/
module

public import MathlibSimplicial.TDA.PersistentContiguity
public import MathlibSimplicial.TDA.RipsStability
public import Mathlib.Topology.MetricSpace.GromovHausdorff

/-!
# Gromov–Hausdorff stability of Vietoris–Rips persistence

The **Rips stability theorem** in its Gromov–Hausdorff form (Chazal–de Silva–Oudot; for finite
metric spaces, Chazal–Cohen-Steiner–Guibas–Mémoli–Oudot): for finite metric spaces `X` and `Y`,
the barcodes of their Vietoris–Rips persistent homology satisfy

  `d_B(Rips X, Rips Y) ≤ 2 * d_GH(X, Y)`.

Here `Rips X` at scale `r` consists of the finite sets of diameter at most `r`, and `d_GH` is
Mathlib's `GromovHausdorff.ghDist`. `RipsStability.lean` proves the case of two point clouds with
the same index set. Here the index sets are unrelated.

## Proof

A **correspondence** between point clouds `p : ι → X` and `q : κ → Y` is a relation `C` between
`ι` and `κ` in which every element of either side is related to something (`Relator.BiTotal C`).
Its *distortion* is at most `δ` when related pairs have distances that differ by at most `δ`.

1. Choose `f : ι → κ` and `g : κ → ι` inside `C`. Distances change by at most `δ` under `f` and
   `g`, so both are simplicial from scale `r` to scale `r + δ`. For a face `s` at scale `r`, the
   set `s ∪ g(f(s))` has diameter at most `r + 2δ`, so `g ∘ f` is contiguous to the identity.
   Hence `f` and `g` give a `δ`-interleaving (`vietorisRipsInterleavingOfBiTotal`). This works
   for infinite point clouds too.
2. The Gromov–Hausdorff distance is attained by isometric copies of `X` and `Y` in one compact
   space. Relating points at distance at most `d_GH(X, Y)` there gives a correspondence of
   distortion at most `2 * d_GH(X, Y)`
   (`GromovHausdorff.exists_biTotal_abs_dist_sub_dist_le`).
3. Algebraic stability turns the interleaving into a matching of barcodes.

Duplicated points are the case `δ = 0`: if `e : ι → κ` is surjective, the clouds `q ∘ e` and `q`
have isomorphic Rips persistent homology (`persistentHomologyVietorisRipsCompIso`).

## Main declarations

* `PreAbstractSimplicialComplex.vietorisRipsInterleavingOfBiTotal`,
  `PreAbstractSimplicialComplex.bottleneckDist_vietorisRips_le_of_biTotal`: stability for a
  correspondence.
* `PreAbstractSimplicialComplex.persistentHomologyVietorisRipsCompIso`: duplicating points does
  not change Rips persistent homology.
* `GromovHausdorff.exists_biTotal_abs_dist_sub_dist_le`: a correspondence of distortion at most
  `2 * ghDist X Y`.
* `PreAbstractSimplicialComplex.interleavingDist_vietorisRips_le_ghDist`,
  `PreAbstractSimplicialComplex.bottleneckDist_vietorisRips_le_ghDist`: Gromov–Hausdorff
  stability.

## References

* F. Chazal, D. Cohen-Steiner, L. Guibas, F. Mémoli, S. Oudot, *Gromov–Hausdorff stable signatures
  for shapes using persistence*, 2009.
* F. Chazal, V. de Silva, S. Oudot, *Persistence stability for geometric complexes*, 2014.
-/

@[expose] public section

open CategoryTheory NNReal ENNReal

universe u

/-! ### A correspondence realizing the Gromov–Hausdorff distance -/

namespace GromovHausdorff

variable (X Y : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MetricSpace Y] [CompactSpace Y] [Nonempty Y]

/-- Between compact metric spaces there is a correspondence whose distortion is at most twice
their Gromov–Hausdorff distance. -/
theorem exists_biTotal_abs_dist_sub_dist_le :
    ∃ C : X → Y → Prop, Relator.BiTotal C ∧ ∀ x y x' y', C x y → C x' y' →
      |dist x x' - dist y y'| ≤ 2 * ghDist X Y := by
  set Φ := optimalGHInjl X Y
  set Ψ := optimalGHInjr X Y
  have hΦ : Isometry Φ := isometry_optimalGHInjl X Y
  have hΨ : Isometry Ψ := isometry_optimalGHInjr X Y
  have hcΦ := isCompact_range hΦ.continuous
  have hcΨ := isCompact_range hΨ.continuous
  have hfin : Metric.hausdorffEDist (Set.range Φ) (Set.range Ψ) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (Set.range_nonempty Φ)
      (Set.range_nonempty Ψ) hcΦ.isBounded hcΨ.isBounded
  have hopt : Metric.hausdorffDist (Set.range Φ) (Set.range Ψ) = ghDist X Y :=
    hausdorffDist_optimal
  refine ⟨fun x y ↦ dist (Φ x) (Ψ y) ≤ ghDist X Y, ⟨fun x ↦ ?_, fun y ↦ ?_⟩,
    fun x y x' y' h h' ↦ ?_⟩
  · -- The distance from `Φ x` to the compact set `range Ψ` is attained.
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hcΨ.exists_infDist_eq_dist (Set.range_nonempty Ψ) (Φ x)
    refine ⟨y, ?_⟩
    change dist (Φ x) (Ψ y) ≤ _
    rw [← hy, ← hopt]
    exact Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self x) hfin
  · obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hcΦ.exists_infDist_eq_dist (Set.range_nonempty Φ) (Ψ y)
    refine ⟨x, ?_⟩
    change dist (Φ x) (Ψ y) ≤ _
    rw [dist_comm, ← hx, ← hopt, Metric.hausdorffDist_comm]
    rw [Metric.hausdorffEDist_comm] at hfin
    exact Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self y) hfin
  · rw [← hΦ.dist_eq x x', ← hΨ.dist_eq y y', ← Real.dist_eq]
    linarith [dist_dist_dist_le (Φ x) (Φ x') (Ψ y) (Ψ y')]

end GromovHausdorff

namespace PreAbstractSimplicialComplex

variable {ι κ : Type u} {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  (p : ι → X) (q : κ → Y)

/-! ### Stability for correspondences -/

section Correspondence

variable {p q}

/-- A function whose graph lies in a correspondence of distortion at most `δ` sends faces at
scale `r` to faces at scale `r + δ`. -/
theorem image_mem_vietorisRipsFiltration [DecidableEq κ] {f : ι → κ} {δ r : ℝ}
    (h : ∀ i i', |dist (p i) (p i') - dist (q (f i)) (q (f i'))| ≤ δ) {s : Finset ι}
    (hs : s ∈ vietorisRipsFiltration p r) : s.image f ∈ vietorisRipsFiltration q (r + δ) := by
  rw [mem_vietorisRipsFiltration] at hs ⊢
  refine ⟨hs.1.image f, ?_⟩
  simp only [Finset.forall_mem_image]
  exact fun i hi i' hi' ↦ by linarith [hs.2 i hi i' hi', (abs_le.1 (h i i')).1]

/-- If `f : ι → κ` and `g : κ → ι` lie in a correspondence of distortion at most `δ`, then
`g ∘ f` is contiguous to the identity, from scale `r` to scale `r + δ + δ`. -/
theorem union_image_mem_vietorisRipsFiltration [DecidableEq ι] [DecidableEq κ]
    {C : ι → κ → Prop} {δ r : ℝ}
    (hC : ∀ i j i' j', C i j → C i' j' → |dist (p i) (p i') - dist (q j) (q j')| ≤ δ)
    {f : ι → κ} {g : κ → ι} (hf : ∀ i, C i (f i)) (hg : ∀ j, C (g j) j) {s : Finset ι}
    (hs : s ∈ vietorisRipsFiltration p r) :
    s ∪ (s.image f).image g ∈ vietorisRipsFiltration p (r + δ + δ) := by
  rw [mem_vietorisRipsFiltration] at hs ⊢
  obtain ⟨i₀, hi₀⟩ := hs.1
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hC _ _ _ _ (hf i₀) (hf i₀))
  -- Every point of the union is related to `f i` for some `i ∈ s`.
  have key : ∀ x ∈ s ∪ (s.image f).image g, ∃ i ∈ s, C x (f i) := fun x hx ↦ by
    simp only [Finset.mem_union, Finset.mem_image, exists_exists_and_eq_and] at hx
    obtain hx | ⟨i, hi, rfl⟩ := hx
    exacts [⟨x, hx, hf x⟩, ⟨i, hi, hg _⟩]
  refine ⟨hs.1.mono Finset.subset_union_left, fun x hx x' hx' ↦ ?_⟩
  obtain ⟨i, hi, hxi⟩ := key x hx
  obtain ⟨i', hi', hxi'⟩ := key x' hx'
  linarith [hs.2 i hi i' hi', (abs_le.1 (hC _ _ _ _ (hf i) (hf i'))).1,
    (abs_le.1 (hC _ _ _ _ hxi hxi')).2]

variable [LinearOrder ι] [LinearOrder κ] (R : Type u) [Ring R]

/-- A correspondence of distortion at most `δ` between two point clouds, of any size, gives a
`δ`-interleaving of their Vietoris–Rips persistent homology. -/
noncomputable def vietorisRipsInterleavingOfBiTotal {C : ι → κ → Prop} (hC : Relator.BiTotal C)
    {δ : ℝ≥0} (h : ∀ i j i' j', C i j → C i' j' → |dist (p i) (p i') - dist (q j) (q j')| ≤ δ)
    (n : ℕ) :
    Interleaving (persistentHomology (ModuleCat.of R R) (vietorisRipsFiltration p) n)
      (persistentHomology (ModuleCat.of R R) (vietorisRipsFiltration q) n)
      (Real.shift δ) (Real.shift δ) (Real.le_shift δ) (Real.le_shift δ) :=
  have hf := fun i ↦ (hC.1 i).choose_spec
  have hg := fun j ↦ (hC.2 j).choose_spec
  have h' : ∀ j i j' i', C i j → C i' j' → |dist (q j) (q j') - dist (p i) (p i')| ≤ δ :=
    fun j i j' i' hij hij' ↦ abs_sub_comm (dist (p i) (p i')) _ ▸ h i j i' j' hij hij'
  .ofContiguous R (fun i ↦ (hC.1 i).choose) (fun j ↦ (hC.2 j).choose)
    (fun _ _ hs ↦ image_mem_vietorisRipsFiltration (fun i i' ↦ h _ _ _ _ (hf i) (hf i')) hs)
    (fun _ _ hs ↦ image_mem_vietorisRipsFiltration (fun j j' ↦ h' _ _ _ _ (hg j) (hg j')) hs)
    (fun _ _ hs ↦ union_image_mem_vietorisRipsFiltration h hf hg hs)
    (fun _ _ hs ↦ union_image_mem_vietorisRipsFiltration (C := fun j i ↦ C i j) h' hg hf hs) n

theorem interleavingDist_vietorisRips_le_of_biTotal {C : ι → κ → Prop} (hC : Relator.BiTotal C)
    {δ : ℝ≥0} (h : ∀ i j i' j', C i j → C i' j' → |dist (p i) (p i') - dist (q j) (q j')| ≤ δ)
    (n : ℕ) :
    interleavingDist (persistentHomology (ModuleCat.of R R) (vietorisRipsFiltration p) n)
      (persistentHomology (ModuleCat.of R R) (vietorisRipsFiltration q) n) ≤ δ :=
  iInf₂_le δ ⟨vietorisRipsInterleavingOfBiTotal R hC h n⟩

/-- **Rips stability for correspondences.** If a correspondence between two finite point clouds
has distortion at most `δ`, any barcodes of their degree-`n` Vietoris–Rips persistent homology are
within bottleneck distance `δ`. The clouds may have different numbers of points. -/
theorem bottleneckDist_vietorisRips_le_of_biTotal [Finite ι] [Finite κ] (k : Type u) [Field k]
    {C : ι → κ → Prop} (hC : Relator.BiTotal C) {δ : ℝ≥0}
    (h : ∀ i j i' j', C i j → C i' j' → |dist (p i) (p i') - dist (q j) (q j')| ≤ δ) (n : ℕ)
    {B B' : Type*} [Finite B] [Finite B']
    (D : BarcodeDecomposition B
      (persistentHomology (ModuleCat.of k k) (vietorisRipsFiltration p) n))
    (E : BarcodeDecomposition B'
      (persistentHomology (ModuleCat.of k k) (vietorisRipsFiltration q) n)) :
    bottleneckDist D.bar E.bar ≤ δ :=
  (D.bottleneckDist_le_interleavingDist E (isIco_bar_faceFiltration _ k _ n D)
    (isIco_bar_faceFiltration _ k _ n E)).trans
    (interleavingDist_vietorisRips_le_of_biTotal k hC h n)

end Correspondence

/-! ### Duplicating points -/

/-- **Duplicating points does not change Rips persistence.** If `e : ι → κ` is surjective, the
cloud `q ∘ e`, which lists each point `q j` once for every element of the fibre `e ⁻¹' {j}`, has
the same Vietoris–Rips persistent homology as `q`. -/
noncomputable def persistentHomologyVietorisRipsCompIso [LinearOrder ι] [LinearOrder κ]
    (R : Type u) [Ring R] {e : ι → κ} (he : Function.Surjective e) (n : ℕ) :
    persistentHomology (ModuleCat.of R R) (vietorisRipsFiltration (q ∘ e)) n ≅
      persistentHomology (ModuleCat.of R R) (vietorisRipsFiltration q) n :=
  have h : ∀ i j i' j', e i = j → e i' = j' →
      |dist ((q ∘ e) i) ((q ∘ e) i') - dist (q j) (q j')| ≤ 0 := by
    rintro i _ i' _ rfl rfl
    simp
  have h' : ∀ j i j' i', e i = j → e i' = j' →
      |dist (q j) (q j') - dist ((q ∘ e) i) ((q ∘ e) i')| ≤ 0 := by
    rintro _ i _ i' rfl rfl
    simp
  have hg := Function.surjInv_eq he
  persistentHomologyIsoOfContiguous R e (Function.surjInv he)
    (fun r _ hs ↦ by
      simpa using image_mem_vietorisRipsFiltration (fun i i' ↦ h i _ i' _ rfl rfl) hs)
    (fun r _ hs ↦ by
      simpa using image_mem_vietorisRipsFiltration (p := q) (q := q ∘ e)
        (fun j j' ↦ h' j _ j' _ (hg j) (hg j')) hs)
    (fun r _ hs ↦ by
      simpa using union_image_mem_vietorisRipsFiltration h (fun _ ↦ rfl) hg hs)
    (fun r _ hs ↦ by
      simpa using union_image_mem_vietorisRipsFiltration (C := fun j i ↦ e i = j) h' hg
        (fun _ ↦ rfl) hs) n

/-! ### Gromov–Hausdorff stability -/

section GromovHausdorff

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {p : ι → X} {q : κ → Y}
  [LinearOrder ι] [LinearOrder κ]

/-- **Gromov–Hausdorff stability, interleaving form.** For compact metric spaces `X` and `Y`,
finite or not, the Vietoris–Rips persistent homology of `X` and of `Y` are within interleaving
distance `2 * d_GH(X, Y)`. The points of `X` and `Y` are listed by surjections `p` and `q` from
linearly ordered types; if `X` itself carries a linear order, `p` can be the identity. -/
theorem interleavingDist_vietorisRips_le_ghDist (R : Type u) [Ring R]
    (hp : Function.Surjective p) (hq : Function.Surjective q) (n : ℕ) :
    interleavingDist (persistentHomology (ModuleCat.of R R) (vietorisRipsFiltration p) n)
      (persistentHomology (ModuleCat.of R R) (vietorisRipsFiltration q) n) ≤
        ENNReal.ofReal (2 * GromovHausdorff.ghDist X Y) := by
  obtain ⟨C, hC, h⟩ := GromovHausdorff.exists_biTotal_abs_dist_sub_dist_le X Y
  refine interleavingDist_vietorisRips_le_of_biTotal R (C := fun i j ↦ C (p i) (q j))
    ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    (fun i j i' j' hij hij' ↦ (h _ _ _ _ hij hij').trans (Real.le_coe_toNNReal _)) n
  · obtain ⟨y, hy⟩ := hC.1 (p i)
    obtain ⟨j, rfl⟩ := hq y
    exact ⟨j, hy⟩
  · obtain ⟨x, hx⟩ := hC.2 (q j)
    obtain ⟨i, rfl⟩ := hp x
    exact ⟨i, hx⟩

/-- **Gromov–Hausdorff stability of Vietoris–Rips persistence.** For finite metric spaces `X` and
`Y`, any barcodes of their degree-`n` Vietoris–Rips persistent homology are within bottleneck
distance `2 * d_GH(X, Y)`. -/
theorem bottleneckDist_vietorisRips_le_ghDist [Finite ι] [Finite κ] (k : Type u) [Field k]
    (hp : Function.Surjective p) (hq : Function.Surjective q) (n : ℕ)
    {B B' : Type*} [Finite B] [Finite B']
    (D : BarcodeDecomposition B
      (persistentHomology (ModuleCat.of k k) (vietorisRipsFiltration p) n))
    (E : BarcodeDecomposition B'
      (persistentHomology (ModuleCat.of k k) (vietorisRipsFiltration q) n)) :
    bottleneckDist D.bar E.bar ≤ ENNReal.ofReal (2 * GromovHausdorff.ghDist X Y) :=
  (D.bottleneckDist_le_interleavingDist E (isIco_bar_faceFiltration _ k _ n D)
    (isIco_bar_faceFiltration _ k _ n E)).trans
    (interleavingDist_vietorisRips_le_ghDist k hp hq n)

end GromovHausdorff

end PreAbstractSimplicialComplex
