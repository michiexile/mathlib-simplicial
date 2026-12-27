/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.TDA.Computation
public import MathlibSimplicial.TDA.RealFiltrations
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Examples: Betti numbers and barcodes computed inside Lean

Each example gives a list of faces, lets the kernel check that the output of the persistence
algorithm is a reduced basis (`by decide +kernel`), and reads off the answer with
`FaceList.betti_eq` or `FaceList.persistenceBarcode_eq`. The results are theorems about the homology
defined in this library, not only the output of a program.

* `torus_betti`: the seven-vertex torus of Möbius has Betti numbers `1, 2, 1`.
* `projectivePlane_betti_two`, `projectivePlane_betti_rat`: the six-vertex projective plane has
  Betti numbers `1, 1, 1` over `ZMod 2`, but `1, 0, 0` over `ℚ`. So the Betti numbers of a complex
  depend on the field, because of torsion in the integral homology.
* `square_barcode_one`: the Vietoris–Rips filtration of the four corners of a unit square has
  one bar in degree one, `[1, √2)`: the loop appears when the sides do and is filled when the
  diagonals appear. In degree zero, there are three bars `[0, 1)` and the infinite bar `[0, ∞)`.
* `square_barcode_one_stable`: the same bar is stable. If the corners move by at most `ε`, the
  barcode in degree one stays within bottleneck distance `2ε` of `[1, √2)`.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex FaceList

open scoped NNReal

namespace FaceList.Examples

/-! ### The torus -/

/-- The triangulation of the torus with seven vertices: the triangles are `{i, i + 1, i + 3}` and
`{i, i + 2, i + 3}` modulo `7`. -/
def torus : FaceList (Fin 7) :=
  .ofFacets [[0, 1, 3], [1, 2, 4], [2, 3, 5], [3, 4, 6], [0, 4, 5], [1, 5, 6], [0, 2, 6],
    [0, 2, 3], [1, 3, 4], [2, 4, 5], [3, 5, 6], [0, 4, 6], [0, 1, 5], [1, 2, 6]]

theorem torus_isValid : torus.IsValid := by decide +kernel

theorem torus_isReduction : torus.IsReduction (torus.reduction ℚ) := by decide +kernel

/-- The rational Betti numbers of the torus are `1, 2, 1`. -/
theorem torus_betti :
    (List.range 4).map ((toComplex torus_isValid).betti ℚ) = [1, 2, 1, 0] :=
  (List.map_congr_left fun n _ ↦ betti_eq torus_isValid torus_isReduction (fun _ ↦ .rfl) n).trans
    (by decide +kernel)

/-! ### The projective plane: Betti numbers depend on the field -/

/-- The triangulation of the projective plane with six vertices. -/
def projectivePlane : FaceList (Fin 6) :=
  .ofFacets [[0, 1, 2], [0, 1, 3], [0, 2, 4], [0, 3, 5], [0, 4, 5], [1, 2, 5], [1, 3, 4], [1, 4, 5],
    [2, 3, 4], [2, 3, 5]]

theorem projectivePlane_isValid : projectivePlane.IsValid := by decide +kernel

theorem projectivePlane_betti_two :
    (List.range 4).map ((toComplex projectivePlane_isValid).betti (ZMod 2)) = [1, 1, 1, 0] :=
  (List.map_congr_left fun n _ ↦ betti_eq projectivePlane_isValid
    (R := projectivePlane.reduction (ZMod 2)) (by decide +kernel) (fun _ ↦ .rfl) n).trans
      (by decide +kernel)

theorem projectivePlane_betti_rat :
    (List.range 4).map ((toComplex projectivePlane_isValid).betti ℚ) = [1, 0, 0, 0] :=
  (List.map_congr_left fun n _ ↦ betti_eq projectivePlane_isValid
    (R := projectivePlane.reduction ℚ) (by decide +kernel) (fun _ ↦ .rfl) n).trans
      (by decide +kernel)

/-! ### The Vietoris–Rips barcode of a square -/

/-- The corners of the unit square, in cyclic order. -/
noncomputable def corner : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]]

/-- The faces of the tetrahedron on the corners, in the order in which they enter the Vietoris–Rips
filtration: vertices, sides, diagonals and triangles, tetrahedron. -/
def square : FaceList (Fin 4) :=
  [[0], [1], [2], [3], [0, 1], [1, 2], [2, 3], [0, 3], [0, 2], [1, 3], [0, 1, 2], [0, 2, 3],
    [0, 1, 3], [1, 2, 3], [0, 1, 2, 3]]

theorem square_isValid : square.IsValid := by decide +kernel

theorem square_isReduction : square.IsReduction (square.reduction (ZMod 2)) := by decide +kernel

/-- The three values of distances between corners. -/
noncomputable def scale (l : ℕ) : ℝ≥0 := if l = 0 then 0 else if l = 1 then 1 else NNReal.sqrt 2

theorem scale_monotone : Monotone scale := by
  refine monotone_nat_of_le_succ fun l ↦ ?_
  match l with
  | 0 => simp [scale]
  | 1 => simp [scale]
  | l + 2 => simp [scale]

/-- The combinatorial distance of two corners: `0`, `1` for a side and `2` for a diagonal. -/
def cornerLevel (i j : Fin 4) : ℕ := if i = j then 0 else if i + 2 = j then 2 else 1

/-- The stage at which the face number `i` of `square` enters. -/
def squareLevel (i : ℕ) : ℕ := if i < 4 then 0 else if i < 8 then 1 else 2

theorem dist_corner (i j : Fin 4) : dist (corner i) (corner j) = scale (cornerLevel i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [corner, scale, cornerLevel, EuclideanSpace.dist_eq, Fin.sum_univ_two, one_add_one_eq_two]

theorem exists_face_square : ∀ s : Finset (Fin 4), s.Nonempty →
    ∃ j : Fin square.length, square.face j = s := by decide +kernel

theorem squareLevel_eq : ∀ j : Fin square.length, squareLevel j =
    (square.face j).sup fun a ↦ (square.face j).sup (cornerLevel a) := by decide +kernel

/-- The list `square` enumerates the Vietoris–Rips filtration of the corners. -/
theorem square_enumerates :
    ReducedBasis.Enumerates (ripsFiltration corner) square.face
      fun j ↦ scale (squareLevel j) where
  injective := square_isValid.injective_face
  monotone i j hij := scale_monotone (by revert i j; decide +kernel)
  mem_iff {t s} := by
    have key : ∀ s : Finset (Fin 4), s.Nonempty →
        ((∀ i ∈ s, ∀ j ∈ s, i ≠ j → dist (corner i) (corner j) ≤ (t : ℝ)) ↔
          scale (s.sup fun a ↦ s.sup (cornerLevel a)) ≤ t) := by
      intro s hs
      constructor
      · intro h
        obtain ⟨a, ha, ea⟩ := exists_mem_eq_sup s hs fun a ↦ s.sup (cornerLevel a)
        obtain ⟨b, hb, eb⟩ := exists_mem_eq_sup s hs (cornerLevel a)
        rw [ea, eb]
        by_cases hab : a = b
        · simp [hab, cornerLevel, scale]
        · have := h a ha b hb hab
          rwa [dist_corner, NNReal.coe_le_coe] at this
      · intro h a ha b hb _
        rw [dist_corner, NNReal.coe_le_coe]
        exact (scale_monotone ((le_sup (f := cornerLevel a) hb).trans
          (le_sup (f := fun a ↦ s.sup (cornerLevel a)) ha))).trans h
    refine (mem_vietorisRips corner).trans ?_
    constructor
    · rintro ⟨hs, h⟩
      obtain ⟨j, rfl⟩ := exists_face_square s hs
      exact ⟨j, rfl, (squareLevel_eq j).symm ▸ (key _ hs).1 h⟩
    · rintro ⟨j, rfl, h⟩
      have hs : (square.face j).Nonempty := (toComplex square_isValid).nonempty_of_mem ⟨j, rfl⟩
      rw [squareLevel_eq] at h
      exact ⟨hs, (key _ hs).2 h⟩

theorem one_lt_sqrt_two : (1 : ℝ≥0) < NNReal.sqrt 2 := by
  rw [← NNReal.sqrt_one]
  exact NNReal.sqrt_lt_sqrt.2 one_lt_two

/-- In degree zero, three components merge with the others at scale `1`. -/
theorem square_barcode_zero :
    persistenceBarcode (ZMod 2) (ripsFiltration corner) 0 =
      {Set.Ici 0, Set.Ico 0 1, Set.Ico 0 1, Set.Ico 0 1} := by
  classical
  have h : square.bars (square.reduction (ZMod 2)) 0 =
    [(0, none), (1, some 4), (2, some 5), (3, some 6)] := by decide +kernel
  rw [persistenceBarcode_eq square_isValid square_isReduction
    (τ := fun j ↦ scale (squareLevel j)) square_enumerates 0, h]
  simp [interval, squareLevel, scale]
  rfl

/-- In degree one, there is one loop, which lives from scale `1` to scale `√2`. The other two
pairs found by the algorithm are born and die at `√2`, so they do not count as bars. -/
theorem square_barcode_one :
    persistenceBarcode (ZMod 2) (ripsFiltration corner) 1 = {Set.Ico 1 (NNReal.sqrt 2)} := by
  classical
  have h : square.bars (square.reduction (ZMod 2)) 1 =
    [(7, some 11), (8, some 10), (9, some 12)] := by decide +kernel
  rw [persistenceBarcode_eq square_isValid square_isReduction
    (τ := fun j ↦ scale (squareLevel j)) square_enumerates 1, h]
  have h₂ := one_lt_sqrt_two
  simp [interval, squareLevel, scale, h₂]

/-- The barcode in degree one, for the filtration indexed by `ℝ` instead of `ℝ≥0`. -/
theorem square_barcode_one_real :
    persistenceBarcode (ZMod 2) (vietorisRipsFiltration corner) 1 = {Set.Ico 1 √2} := by
  rw [persistenceBarcode_vietorisRipsFiltration, square_barcode_one, Multiset.map_singleton]
  simp [NNReal.image_coe_Ico]

/-- **The computed bar is stable.** If four points of the plane are within `ε` of the corners of
the unit square, their Vietoris–Rips barcode in degree one is within `2ε` of the single bar
`[1, √2)`. -/
theorem square_barcode_one_stable (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) {ε : ℝ≥0}
    (h : ∀ i, dist (corner i) (q i) ≤ ε) :
    ({Set.Ico 1 √2} : Multiset (Set ℝ)).bottleneckDist
      (persistenceBarcode (ZMod 2) (vietorisRipsFiltration q) 1) ≤ (2 * ε : ℝ≥0) := by
  rw [← square_barcode_one_real]
  exact bottleneckDist_persistenceBarcode_vietorisRips_le_of_dist_le (ZMod 2) corner q h 1

end FaceList.Examples
