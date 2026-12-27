/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.Topology.Homotopy.Contractible
public import MathlibSimplicial.AlgebraicTopology.SingularHomology.Subdivision

/-!
# Spaces with vanishing reduced homology

A space `X` is *acyclic up to degree `n`* (`TopCat.IsAcyclicUpTo`) if every reduced singular cycle
of degree at most `n` is a boundary. This is the hypothesis on the intersections of the cover in the
nerve lemma. It holds in all degrees for contractible spaces
(`TopCat.isAcyclicUpTo_of_contractible`), and up to degree `n` for path-connected spaces whose
singular homology vanishes in degrees `1, …, n` (`TopCat.isAcyclicUpTo_of_pathConnected`). By the
Hurewicz theorem (not in Mathlib) the `n`-connected spaces are examples.

For contractible spaces the proof uses Mathlib's homotopy invariance of singular homology: the
identity and a constant map induce the same map on homology, and the constant map factors through a
point.

## Main declarations

* `TopCat.IsAcyclicUpTo`.
* `TopCat.isAcyclicUpTo_of_contractible`, `TopCat.isAcyclicUpTo_of_pathConnected`.
-/

@[expose] public section

open CategoryTheory Convexity Simplicial Module AlgebraicTopology Limits

universe u

namespace TopCat

variable (R : Type u) [Ring R] (X : TopCat.{u})

/-- The chain map induced by a continuous map. -/
noncomputable abbrev singularChainMap {X Y : TopCat.{u}} (f : X ⟶ Y) :
    X.singularChains R ⟶ Y.singularChains R :=
  SSet.chainComplexMap (toSSet.map f) (ModuleCat.of R R)

/-- Every reduced singular cycle of degree at most `n` is a boundary. -/
def IsAcyclicUpTo (n : ℕ) : Prop :=
  ∀ k ≤ n, ∀ z : (X.singularChains R).X k,
    ChainComplex.IsReducedCycleOf ((toSSet.obj X).augmentation R) k z →
      ∃ w, (X.singularChains R).boundary k w = z

variable {X} in
theorem IsAcyclicUpTo.mono {n m : ℕ} (h : X.IsAcyclicUpTo R n) (hm : m ≤ n) :
    X.IsAcyclicUpTo R m := fun k hk ↦ h k (hk.trans hm)

variable {R X}

/-- In positive degrees, a cycle in a complex with vanishing homology is a boundary. -/
theorem exists_boundary_of_subsingleton_homology {C : ChainComplex (ModuleCat.{u} R) ℕ} {k : ℕ}
    (h : Subsingleton (C.homology (k + 1))) {z : C.X (k + 1)} (hz : C.boundary k z = 0) :
    ∃ w, C.boundary (k + 1) w = z :=
  ChainComplex.cycleClass_eq_zero_iff (z := ⟨z, ChainComplex.mem_cycleSubmodule_succ.2 hz⟩) |>.1
    (Subsingleton.elim _ _)

/-- Two points joined by a path are homologous. -/
theorem exists_boundary_eq_sub_of_path {x y : toSSet.obj X _⦋0⦌}
    (γ : Path (simplexMap x (StdSimplex.single 0)) (simplexMap y (StdSimplex.single 0))) :
    ∃ w, (X.singularChains R).boundary 0 w =
      (toSSet.obj X).chainBasis R 0 y - (toSSet.obj X).chainBasis R 0 x := by
  let σ : C(StdSimplex ℝ (Fin 2), X) :=
    ⟨fun s ↦ γ (StdSimplex.homeomorphI s), by fun_prop⟩
  refine ⟨(toSSet.obj X).chainBasis R 1 (ofSimplexMap σ), ?_⟩
  refine ((toSSet.obj X).boundary_chainBasis R _).trans ?_
  have h₀ : (toSSet.obj X).δ 0 (ofSimplexMap σ) = y := by
    refine (X.toSSetObjEquiv _).injective (ContinuousMap.ext fun z ↦ ?_)
    obtain rfl : z = StdSimplex.single 0 := Subsingleton.elim _ _
    change γ (StdSimplex.homeomorphI (StdSimplex.map (0 : Fin 2).succAbove (.single 0))) = _
    rw [StdSimplex.map_single, show StdSimplex.homeomorphI (.single ((0 : Fin 2).succAbove 0)) = 1
      from Subtype.ext (by rw [StdSimplex.homeomorphI_apply_coe]; simp)]
    exact γ.target
  have h₁ : (toSSet.obj X).δ 1 (ofSimplexMap σ) = x := by
    refine (X.toSSetObjEquiv _).injective (ContinuousMap.ext fun z ↦ ?_)
    obtain rfl : z = StdSimplex.single 0 := Subsingleton.elim _ _
    change γ (StdSimplex.homeomorphI (StdSimplex.map (1 : Fin 2).succAbove (.single 0))) = _
    rw [StdSimplex.map_single, show StdSimplex.homeomorphI (.single ((1 : Fin 2).succAbove 0)) = 0
      from Subtype.ext (by rw [StdSimplex.homeomorphI_apply_coe]; simp)]
    exact γ.source
  simp [Fin.sum_univ_two, h₀, h₁, sub_eq_add_neg]

/-- In a path-connected space, a `0`-chain with coefficient sum `0` is a boundary. -/
theorem exists_boundary_of_augmentation_eq_zero [PathConnectedSpace X]
    {z : (X.singularChains R).X 0} (hz : (toSSet.obj X).augmentation R z = 0) :
    ∃ w, (X.singularChains R).boundary 0 w = z := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  let y : toSSet.obj X _⦋0⦌ := ofSimplexMap (.const _ x₀)
  suffices h : ∀ z : (X.singularChains R).X 0, ∃ w, (X.singularChains R).boundary 0 w =
      z - (toSSet.obj X).augmentation R z • (toSSet.obj X).chainBasis R 0 y by
    obtain ⟨w, hw⟩ := h z
    exact ⟨w, by rw [hw, hz, zero_smul, sub_zero]⟩
  intro z
  have hz : z ∈ Submodule.span R (Set.range ((toSSet.obj X).chainBasis R 0)) :=
    ((toSSet.obj X).chainBasis R 0).span_eq ▸ Submodule.mem_top
  induction hz using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add z z' _ _ h h' =>
    obtain ⟨w, hw⟩ := h
    obtain ⟨w', hw'⟩ := h'
    exact ⟨w + w', by rw [map_add, hw, hw', map_add, add_smul]; abel⟩
  | smul r z _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨r • w, by rw [map_smul, hw, map_smul, smul_sub, smul_assoc]⟩
  | mem z hz =>
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨w, hw⟩ := exists_boundary_eq_sub_of_path (R := R)
      (PathConnectedSpace.somePath (simplexMap y (.single 0)) (simplexMap x (.single 0)))
    exact ⟨w, by rw [hw, SSet.augmentation_chainBasis, one_smul]⟩

/-- A path-connected space whose singular homology vanishes in degrees `1, …, n` is acyclic up to
degree `n`. -/
theorem isAcyclicUpTo_of_pathConnected [PathConnectedSpace X] {n : ℕ}
    (h : ∀ k < n, Subsingleton ((X.singularChains R).homology (k + 1))) :
    X.IsAcyclicUpTo R n := by
  intro k hk z hz
  cases k with
  | zero => exact exists_boundary_of_augmentation_eq_zero hz
  | succ k => exact exists_boundary_of_subsingleton_homology (h k hk) hz

theorem subsingleton_homology_of_contractible [ContractibleSpace X] (k : ℕ) :
    Subsingleton ((X.singularChains R).homology (k + 1)) := by
  obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic X
  let P : TopCat.{u} := TopCat.of PUnit
  let q : X ⟶ P := TopCat.const PUnit.unit
  let p : P ⟶ X := TopCat.const x₀
  have hP : IsZero ((P.singularChains R).homology (k + 1)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{u} R) (k + 1)
      (ModuleCat.of R R) P (Nat.succ_ne_zero k)
  have e : HomologicalComplex.homologyMap (singularChainMap R (𝟙 X)) (k + 1) =
      HomologicalComplex.homologyMap (singularChainMap R (q ≫ p)) (k + 1) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (f := 𝟙 X) (g := q ≫ p) H
      (ModuleCat.of R R) (k + 1)
  have e' : HomologicalComplex.homologyMap (singularChainMap R (q ≫ p)) (k + 1) = 0 := by
    rw [singularChainMap, Functor.map_comp, SSet.chainComplexMap, Functor.map_comp,
      HomologicalComplex.homologyMap_comp]
    exact (congrArg (· ≫ _) (hP.eq_of_tgt _ 0)).trans zero_comp
  have e'' : HomologicalComplex.homologyMap (singularChainMap R (𝟙 X)) (k + 1) = 𝟙 _ := by
    rw [singularChainMap, toSSet.map_id, SSet.chainComplexMap, CategoryTheory.Functor.map_id,
      HomologicalComplex.homologyMap_id]
  exact ModuleCat.subsingleton_of_isZero
    ((IsZero.iff_id_eq_zero _).2 (e''.symm.trans (e.trans e')))

/-- A contractible space is acyclic in all degrees. -/
theorem isAcyclicUpTo_of_contractible [ContractibleSpace X] (n : ℕ) : X.IsAcyclicUpTo R n :=
  isAcyclicUpTo_of_pathConnected fun k _ ↦ subsingleton_homology_of_contractible k

end TopCat
