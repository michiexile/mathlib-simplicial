/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Affine chains and their barycentric subdivision

To compare singular homology with a nerve we have to cut singular simplices into small pieces. The
combinatorics takes place in a convex space `Y`: an *affine simplex* of `Y` is just the tuple of its
vertices, `v : Fin (n + 1) → Y`, and an affine chain is a finitely supported function from such
tuples to the coefficient ring `R`.

* `affineBoundary` is the alternating sum of the faces, `v ∘ i.succAbove` being `v` with the `i`-th
  vertex left out.
* `affineCone y` adds the vertex `y` in front. The basic identity is `∂ (cone y c) = c - cone y (∂
  c)` in positive degrees.
* `affineSubdivision` is defined by recursion on the degree: a simplex is subdivided by coning the
  subdivided boundary off at the barycenter. `affineHomotopy` is a chain homotopy from the identity
  to the subdivision (`affineBoundary_affineHomotopy`).
* The simplices of the `n`-dimensional subdivision are smaller by the factor `n / (n + 1)`
  (`affineSubdivision_single_mem`). Sizes are measured after an affine map `p : Y → E` to a normed
  space, because `Y` itself has no metric.

In Mathlib, `Convexity.ConvexSpace ℝ Y` is the structure of a set in which convex combinations make
sense, and `StdSimplex ℝ (Fin (n + 1))` is the standard simplex. A convex combination of the points
`v i` with weights `s` is `iConvexComb s v`.

## Main declarations

* `AlgebraicTopology.affineBoundary`, `AlgebraicTopology.affineCone`.
* `AlgebraicTopology.affineSubdivision`, `AlgebraicTopology.affineHomotopy`.
* `AlgebraicTopology.affineSubdivision_iterate_mem`.
-/

@[expose] public section

open Convexity Finsupp

namespace AlgebraicTopology

variable (R : Type*) [Ring R] {Y Z E : Type*}

/-! ### Boundary and cone -/

/-- The boundary of affine chains. -/
noncomputable def affineBoundary (n : ℕ) :
    ((Fin (n + 2) → Y) →₀ R) →ₗ[R] ((Fin (n + 1) → Y) →₀ R) :=
  linearCombination R fun v ↦ ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • single (v ∘ i.succAbove) 1

theorem affineBoundary_single {n : ℕ} (v : Fin (n + 2) → Y) :
    affineBoundary R n (single v 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • single (v ∘ i.succAbove) 1 := by
  simp [affineBoundary]

/-- The sum of the coefficients of a `0`-chain. -/
noncomputable def affineAugmentation : ((Fin 1 → Y) →₀ R) →ₗ[R] R := linearCombination R fun _ ↦ 1

/-- The cone on an affine chain: add the vertex `y` in front of every simplex. -/
noncomputable def affineCone (y : Y) (n : ℕ) :
    ((Fin (n + 1) → Y) →₀ R) →ₗ[R] ((Fin (n + 2) → Y) →₀ R) :=
  lmapDomain R R (Fin.cons (α := fun _ ↦ Y) y)

theorem affineCone_single (y : Y) {n : ℕ} (v : Fin (n + 1) → Y) (r : R) :
    affineCone R y n (single v r) = single (Fin.cons (α := fun _ ↦ Y) y v) r := mapDomain_single

theorem affineBoundary_affineCone_zero (y : Y) (c : (Fin 1 → Y) →₀ R) :
    affineBoundary R 0 (affineCone R y 0 c) =
      c - affineAugmentation R c • single (fun _ ↦ y) 1 := by
  suffices h : affineBoundary R 0 ∘ₗ affineCone R y 0 =
      LinearMap.id - (affineAugmentation R).smulRight (single (fun _ ↦ y) 1) from
    LinearMap.congr_fun h c
  refine lhom_ext' fun v ↦ LinearMap.ext_ring ?_
  have h₁ : (Fin.cons (α := fun _ ↦ Y) y v) ∘ (1 : Fin 2).succAbove = fun _ ↦ y := by
    ext i; obtain rfl := Subsingleton.elim i 0; rfl
  simp [affineCone_single, affineBoundary_single, Fin.sum_univ_two, h₁, affineAugmentation,
    sub_eq_add_neg]

theorem affineBoundary_affineCone_succ (y : Y) {n : ℕ} (c : (Fin (n + 2) → Y) →₀ R) :
    affineBoundary R (n + 1) (affineCone R y (n + 1) c) =
      c - affineCone R y n (affineBoundary R n c) := by
  suffices h : affineBoundary R (n + 1) ∘ₗ affineCone R y (n + 1) =
      LinearMap.id - affineCone R y n ∘ₗ affineBoundary R n from LinearMap.congr_fun h c
  refine lhom_ext' fun v ↦ LinearMap.ext_ring ?_
  have h₀ : (Fin.cons (α := fun _ ↦ Y) y v) ∘ (0 : Fin (n + 3)).succAbove = v := by
    ext i; simp
  have h₁ : ∀ i : Fin (n + 2), (Fin.cons (α := fun _ ↦ Y) y v) ∘ i.succ.succAbove =
      Fin.cons (α := fun _ ↦ Y) y (v ∘ i.succAbove) := fun i ↦ by
    ext j
    refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp
  simp only [LinearMap.comp_apply, lsingle_apply, affineCone_single, affineBoundary_single,
    LinearMap.sub_apply, LinearMap.id_apply, map_sum, map_zsmul]
  rw [Fin.sum_univ_succ, h₀]
  simp only [h₁, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one,
    neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem affineAugmentation_affineBoundary (c : (Fin 2 → Y) →₀ R) :
    affineAugmentation R (affineBoundary R 0 c) = 0 := by
  suffices h : affineAugmentation R ∘ₗ affineBoundary R 0 = (0 : ((Fin 2 → Y) →₀ R) →ₗ[R] R) from
    LinearMap.congr_fun h c
  refine lhom_ext' fun v ↦ LinearMap.ext_ring ?_
  simp [affineBoundary_single, Fin.sum_univ_two, affineAugmentation]

/-- The boundary of a boundary is zero. The proof is by induction: every simplex is the cone on one
of its faces. -/
theorem affineBoundary_affineBoundary (n : ℕ) (c : (Fin (n + 3) → Y) →₀ R) :
    affineBoundary R n (affineBoundary R (n + 1) c) = 0 := by
  suffices h : affineBoundary R n ∘ₗ affineBoundary R (n + 1) =
      (0 : ((Fin (n + 3) → Y) →₀ R) →ₗ[R] _) from LinearMap.congr_fun h c
  refine lhom_ext' fun v ↦ LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, lsingle_apply, ← Fin.cons_self_tail v,
    ← affineCone_single, affineBoundary_affineCone_succ, map_sub]
  cases n with
  | zero =>
    rw [affineBoundary_affineCone_zero, affineAugmentation_affineBoundary]
    simp
  | succ n =>
    rw [affineBoundary_affineCone_succ, affineBoundary_affineBoundary n]
    simp

/-! ### Maps -/

/-- The map on affine chains induced by a map of vertices. -/
noncomputable def affineChainMap (f : Y → Z) (n : ℕ) :
    ((Fin (n + 1) → Y) →₀ R) →ₗ[R] ((Fin (n + 1) → Z) →₀ R) :=
  lmapDomain R R fun v ↦ f ∘ v

theorem affineChainMap_single (f : Y → Z) {n : ℕ} (v : Fin (n + 1) → Y) (r : R) :
    affineChainMap R f n (single v r) = single (f ∘ v) r := mapDomain_single

theorem affineChainMap_affineBoundary (f : Y → Z) {n : ℕ} (c : (Fin (n + 2) → Y) →₀ R) :
    affineChainMap R f n (affineBoundary R n c) =
      affineBoundary R n (affineChainMap R f (n + 1) c) := by
  suffices h : affineChainMap R f n ∘ₗ affineBoundary R n =
      affineBoundary R n ∘ₗ affineChainMap R f (n + 1) from LinearMap.congr_fun h c
  refine lhom_ext' fun v ↦ LinearMap.ext_ring ?_
  simp [affineBoundary_single, affineChainMap_single, Function.comp_assoc]

theorem affineChainMap_affineCone (f : Y → Z) (y : Y) {n : ℕ} (c : (Fin (n + 1) → Y) →₀ R) :
    affineChainMap R f (n + 1) (affineCone R y n c) =
      affineCone R (f y) n (affineChainMap R f n c) := by
  suffices h : affineChainMap R f (n + 1) ∘ₗ affineCone R y n =
      affineCone R (f y) n ∘ₗ affineChainMap R f n from LinearMap.congr_fun h c
  refine lhom_ext' fun v ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, affineCone_single, affineChainMap_single]
  congr 1
  ext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp

/-! ### Barycentric subdivision -/

variable [ConvexSpace ℝ Y] [ConvexSpace ℝ Z]

/-- The barycenter of an affine simplex. -/
noncomputable def affineBarycenter {n : ℕ} (v : Fin (n + 1) → Y) : Y :=
  iConvexComb (StdSimplex.barycenter : StdSimplex ℝ (Fin (n + 1))) v

theorem map_affineBarycenter {f : Y → Z} (hf : IsAffineMap ℝ f) {n : ℕ} (v : Fin (n + 1) → Y) :
    f (affineBarycenter v) = affineBarycenter (f ∘ v) := hf.map_iConvexComb _ _

/-- The barycentric subdivision of affine chains: cone the subdivided boundary off at the
barycenter. -/
noncomputable def affineSubdivision :
    (n : ℕ) → ((Fin (n + 1) → Y) →₀ R) →ₗ[R] ((Fin (n + 1) → Y) →₀ R)
  | 0 => LinearMap.id
  | n + 1 => linearCombination R fun v ↦
      affineCone R (affineBarycenter v) n (affineSubdivision n (affineBoundary R n (single v 1)))

/-- The chain homotopy between the identity and the barycentric subdivision. -/
noncomputable def affineHomotopy :
    (n : ℕ) → ((Fin (n + 1) → Y) →₀ R) →ₗ[R] ((Fin (n + 2) → Y) →₀ R)
  | 0 => 0
  | n + 1 => linearCombination R fun v ↦ affineCone R (affineBarycenter v) (n + 1)
      (single v 1 - affineHomotopy n (affineBoundary R n (single v 1)))

theorem affineSubdivision_succ_single {n : ℕ} (v : Fin (n + 2) → Y) :
    affineSubdivision R (n + 1) (single v 1) =
      affineCone R (affineBarycenter v) n
        (affineSubdivision R n (affineBoundary R n (single v 1))) := by
  simp [affineSubdivision]

theorem affineHomotopy_succ_single {n : ℕ} (v : Fin (n + 2) → Y) :
    affineHomotopy R (n + 1) (single v 1) = affineCone R (affineBarycenter v) (n + 1)
      (single v 1 - affineHomotopy R n (affineBoundary R n (single v 1))) := by
  simp [affineHomotopy]

/-- Subdivision is a chain map. -/
theorem affineBoundary_affineSubdivision (n : ℕ) (c : (Fin (n + 2) → Y) →₀ R) :
    affineBoundary R n (affineSubdivision R (n + 1) c) =
      affineSubdivision R n (affineBoundary R n c) := by
  suffices h : affineBoundary R n ∘ₗ affineSubdivision R (n + 1) =
      affineSubdivision R n ∘ₗ affineBoundary (Y := Y) R n from LinearMap.congr_fun h c
  refine lhom_ext' fun v ↦ LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, lsingle_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, lsingle_apply, affineSubdivision_succ_single]
  cases n with
  | zero =>
    rw [affineBoundary_affineCone_zero]
    change _ - affineAugmentation R (affineBoundary R 0 _) • _ = _
    rw [affineAugmentation_affineBoundary, zero_smul, sub_zero]
  | succ n =>
    rw [affineBoundary_affineCone_succ, affineBoundary_affineSubdivision n,
      affineBoundary_affineBoundary, map_zero, map_zero, sub_zero]

theorem affineBoundary_affineHomotopy_zero (c : (Fin 1 → Y) →₀ R) :
    affineBoundary R 0 (affineHomotopy R 0 c) = c - affineSubdivision R 0 c := by
  simp [affineHomotopy, affineSubdivision]

/-- `∂ T + T ∂ = id - sd`. -/
theorem affineBoundary_affineHomotopy (n : ℕ) (c : (Fin (n + 2) → Y) →₀ R) :
    affineBoundary R (n + 1) (affineHomotopy R (n + 1) c) =
      c - affineSubdivision R (n + 1) c - affineHomotopy R n (affineBoundary R n c) := by
  suffices h : affineBoundary R (n + 1) ∘ₗ affineHomotopy R (n + 1) =
      LinearMap.id - affineSubdivision R (n + 1) -
        affineHomotopy R n ∘ₗ affineBoundary (Y := Y) R n from LinearMap.congr_fun h c
  refine lhom_ext' fun v ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.sub_apply, LinearMap.id_apply]
  rw [affineHomotopy_succ_single, affineBoundary_affineCone_succ, affineSubdivision_succ_single,
    map_sub]
  have key : affineBoundary R n (affineHomotopy R n (affineBoundary R n (single v 1))) =
      affineBoundary R n (single v 1) -
        affineSubdivision R n (affineBoundary R n (single v 1)) := by
    cases n with
    | zero => exact affineBoundary_affineHomotopy_zero R _
    | succ n =>
      rw [affineBoundary_affineHomotopy n, affineBoundary_affineBoundary, map_zero, sub_zero]
  rw [key, sub_sub_cancel]
  abel

theorem affineChainMap_affineSubdivision {f : Y → Z} (hf : IsAffineMap ℝ f) (n : ℕ)
    (c : (Fin (n + 1) → Y) →₀ R) : affineChainMap R f n (affineSubdivision R n c) =
      affineSubdivision R n (affineChainMap R f n c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    suffices h : affineChainMap R f (n + 1) ∘ₗ affineSubdivision R (n + 1) =
        affineSubdivision R (n + 1) ∘ₗ affineChainMap R f (n + 1) from LinearMap.congr_fun h c
    refine lhom_ext' fun v ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, lsingle_apply, affineChainMap_single,
      affineSubdivision_succ_single, affineChainMap_affineCone, ih, affineChainMap_affineBoundary,
      map_affineBarycenter hf]

theorem affineChainMap_affineHomotopy {f : Y → Z} (hf : IsAffineMap ℝ f) (n : ℕ)
    (c : (Fin (n + 1) → Y) →₀ R) : affineChainMap R f (n + 1) (affineHomotopy R n c) =
      affineHomotopy R n (affineChainMap R f n c) := by
  induction n with
  | zero => simp [affineHomotopy]
  | succ n ih =>
    suffices h : affineChainMap R f (n + 2) ∘ₗ affineHomotopy R (n + 1) =
        affineHomotopy R (n + 1) ∘ₗ affineChainMap R f (n + 1) from LinearMap.congr_fun h c
    refine lhom_ext' fun v ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, lsingle_apply, affineChainMap_single,
      affineHomotopy_succ_single, affineChainMap_affineCone, map_sub, ih,
      affineChainMap_affineBoundary, map_affineBarycenter hf]

/-! ### The simplices of the subdivision are small -/

section Small

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [ConvexSpace ℝ E] [IsModuleConvexSpace ℝ E]

theorem affineBarycenter_eq_sum {n : ℕ} (v : Fin (n + 1) → E) :
    affineBarycenter v = ((n : ℝ) + 1)⁻¹ • ∑ i, v i := by
  rw [affineBarycenter, iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp), Finset.smul_sum]
  simp [StdSimplex.weights_barycenter_apply]

theorem affineBarycenter_mem {n : ℕ} (v : Fin (n + 1) → E) :
    affineBarycenter v ∈ convexHull ℝ (Set.range v) := by
  rw [affineBarycenter_eq_sum, Finset.smul_sum]
  refine (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ by positivity) ?_
    fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩
  simp
  field_simp

/-- The barycenter of an `n`-simplex of diameter at most `D` has distance at most `n / (n + 1) * D`
from its points. -/
theorem dist_affineBarycenter_le {n : ℕ} {v : Fin (n + 1) → E} {D : ℝ}
    (hv : ∀ i j, dist (v i) (v j) ≤ D) {x : E} (hx : x ∈ convexHull ℝ (Set.range v)) :
    dist x (affineBarycenter v) ≤ n / (n + 1) * D := by
  have hball : convexHull ℝ (Set.range v) ⊆
      Metric.closedBall (affineBarycenter v) (n / (n + 1) * D) := by
    refine convexHull_min ?_ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, affineBarycenter_eq_sum]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have e : v j - ((n : ℝ) + 1)⁻¹ • ∑ i, v i = ((n : ℝ) + 1)⁻¹ • ∑ i, (v j - v i) := by
      rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      push_cast
      rw [inv_mul_cancel₀ hn, one_smul]
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, inv_mul_eq_div]
    gcongr
    rw [← Finset.sum_erase _ (a := j) (by simp)]
    refine (norm_sum_le_of_le _ fun i _ ↦ (dist_eq_norm (v j) (v i)) ▸ hv j i).trans ?_
    simp
  exact hball hx

/-- The affine simplices of `Y` whose vertices are sent by `p` into the convex hull of `s`, with
mutual distance at most `D`. -/
def smallSimplices (p : Y → E) (n : ℕ) (s : Set E) (D : ℝ) : Set (Fin (n + 1) → Y) :=
  {w | (∀ i, p (w i) ∈ convexHull ℝ s) ∧ ∀ i j, dist (p (w i)) (p (w j)) ≤ D}

/-- The simplices in the subdivision of an `n`-simplex of diameter `D` lie in its convex hull and
have diameter at most `n / (n + 1) * D`. -/
theorem affineSubdivision_single_mem {p : Y → E} (hp : IsAffineMap ℝ p) (n : ℕ)
    {v : Fin (n + 1) → Y} {D : ℝ} (hv : ∀ i j, dist (p (v i)) (p (v j)) ≤ D) :
    affineSubdivision R n (single v 1) ∈
      supported R R (smallSimplices p n (Set.range (p ∘ v)) (n / (n + 1) * D)) := by
  have hD : 0 ≤ D := dist_nonneg.trans (hv 0 0)
  induction n with
  | zero =>
    refine single_mem_supported R _ ⟨fun i ↦ subset_convexHull ℝ _ ⟨i, rfl⟩, fun i j ↦ ?_⟩
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    simp
  | succ n ih =>
    rw [affineSubdivision_succ_single, affineBoundary_single, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_zsmul, map_zsmul]
    refine Submodule.smul_of_tower_mem _ _ ?_
    have h := ih (v := v ∘ i.succAbove) fun _ _ ↦ hv _ _
    have hsub : convexHull ℝ (Set.range (p ∘ v ∘ i.succAbove)) ⊆
        convexHull ℝ (Set.range (p ∘ v)) :=
      convexHull_mono (Set.range_comp_subset_range i.succAbove (p ∘ v))
    have hle : (n : ℝ) / (n + 1) * D ≤ ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1) * D := by
      refine mul_le_mul_of_nonneg_right ?_ hD
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith
    have hb : ∀ x ∈ convexHull ℝ (Set.range (p ∘ v)),
        dist x (p (affineBarycenter v)) ≤ ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1) * D := fun x hx ↦ by
      rw [map_affineBarycenter hp]
      exact dist_affineBarycenter_le hv hx
    have h' := Submodule.mem_map_of_mem (f := affineCone R (affineBarycenter v) n) h
    rw [affineCone, lmapDomain_supported] at h'
    refine supported_mono ?_ h'
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨fun j ↦ ?_, fun j k ↦ ?_⟩
    · refine Fin.cases ?_ (fun j ↦ ?_) j
      · rw [Fin.cons_zero, map_affineBarycenter hp]
        exact affineBarycenter_mem _
      · exact hsub (hw.1 j)
    · refine Fin.cases ?_ (fun j ↦ ?_) j <;> refine Fin.cases ?_ (fun k ↦ ?_) k
      · simp only [Fin.cons_zero, dist_self]
        positivity
      · rw [dist_comm]
        exact hb _ (hsub (hw.1 k))
      · exact hb _ (hsub (hw.1 j))
      · exact (hw.2 j k).trans hle

/-- After `m` subdivisions, the simplices have diameter at most `(n / (n + 1)) ^ m * D`. -/
theorem affineSubdivision_iterate_mem {p : Y → E} (hp : IsAffineMap ℝ p) (n : ℕ)
    {v : Fin (n + 1) → Y} {D : ℝ} (hv : ∀ i j, dist (p (v i)) (p (v j)) ≤ D) (m : ℕ) :
    (affineSubdivision R n ^ m) (single v 1) ∈
      supported R R (smallSimplices p n (Set.range (p ∘ v)) (((n : ℝ) / (n + 1)) ^ m * D)) := by
  induction m with
  | zero =>
    refine single_mem_supported R _ ⟨fun i ↦ subset_convexHull ℝ _ ⟨i, rfl⟩, fun i j ↦ ?_⟩
    simpa using hv i j
  | succ m ih =>
    rw [pow_succ' (affineSubdivision R n), mul_apply_eq_comp]
    have : supported R R (smallSimplices p n (Set.range (p ∘ v)) (((n : ℝ) / (n + 1)) ^ m * D)) ≤
        (supported R R (smallSimplices p n (Set.range (p ∘ v))
          (((n : ℝ) / (n + 1)) ^ (m + 1) * D))).comap (affineSubdivision R n) := by
      rw [supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      refine supported_mono ?_ (affineSubdivision_single_mem R hp n hw.2)
      intro u hu
      refine ⟨fun i ↦ convexHull_min ?_ (convex_convexHull ℝ _) (hu.1 i), fun i j ↦ ?_⟩
      · rintro _ ⟨j, rfl⟩
        exact hw.1 j
      · exact (hu.2 i j).trans (le_of_eq (by ring))
    exact this ih

end Small

end AlgebraicTopology
