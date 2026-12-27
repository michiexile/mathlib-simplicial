/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import MathlibSimplicial.AlgebraicTopology.SimplicialSet.Homology.ChainBasis
public import MathlibSimplicial.AlgebraicTopology.SingularHomology.AffineChains

/-!
# The small simplices theorem

Let `U i` be an open cover of a topological space `X`. The singular simplices whose image lies in
some `U i` form a simplicial subset of the singular simplicial set of `X`
(`TopCat.smallSingular U`). The **small simplices theorem** says that the inclusion induces
isomorphisms on homology (`TopCat.homologyMap_smallSingular_bijective`). It is the technical heart
of excision, of the Mayer–Vietoris sequence, and here of the nerve lemma for open covers.

## Proof

A singular simplex `σ : Δⁿ → X` turns affine chains of the convex space `Δⁿ` into singular chains
of `X`: a tuple `w` of points of `Δⁿ` is sent to `σ` composed with the affine map that has `w` as
its vertices (`TopCat.affineToSingular`). The subdivision of `σ` is the image of the subdivided
simplex `Δⁿ` (`TopCat.singularSubdivision`), and the chain homotopy between the subdivision and
the identity is obtained in the same way (`TopCat.singularHomotopy`). Both identities follow from
the ones for affine chains in `AffineChains.lean`.

After enough subdivisions every simplex is small (`TopCat.exists_subdivision_mem_small`): by
Lebesgue's number lemma applied to the cover `σ⁻¹(U i)` of the compact space `Δⁿ`, it is enough to
make the affine simplices in `Δⁿ` small, and they shrink by the factor `n / (n + 1)` in each
subdivision.

In Lean, `TopCat.toSSet.obj X` is the singular simplicial set, and `X.toSSetObjEquiv` identifies its
simplices with continuous maps `C(StdSimplex ℝ (Fin (n + 1)), X)`.

## Main declarations

* `TopCat.singularSubdivision`, `TopCat.singularHomotopy`.
* `TopCat.smallSingular`, `TopCat.homologyMap_smallSingular_bijective`.
-/

@[expose] public section

open CategoryTheory Convexity Simplicial Module AlgebraicTopology Finsupp

universe u w

namespace TopCat

variable (R : Type u) [Ring R] {X : TopCat.{u}}

/-- The singular chains of `X` with coefficients in the ring `R`. -/
noncomputable abbrev singularChains (X : TopCat.{u}) : ChainComplex (ModuleCat.{u} R) ℕ :=
  (toSSet.obj X).moduleChainComplex R

/-- A singular simplex, as a continuous map. -/
noncomputable abbrev simplexMap {n : ℕ} (x : toSSet.obj X _⦋n⦌) :
    C(StdSimplex ℝ (Fin (n + 1)), X) :=
  X.toSSetObjEquiv _ x

/-- A continuous map from the standard simplex, as a singular simplex. -/
noncomputable abbrev ofSimplexMap {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    toSSet.obj X _⦋n⦌ :=
  (X.toSSetObjEquiv (Opposite.op ⦋n⦌)).symm σ

theorem ofSimplexMap_simplexMap {n : ℕ} (x : toSSet.obj X _⦋n⦌) : ofSimplexMap (simplexMap x) = x :=
  Equiv.symm_apply_apply _ _

theorem simplexMap_ofSimplexMap {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    simplexMap (ofSimplexMap σ) = σ :=
  Equiv.apply_symm_apply _ _

/-! ### From affine chains to singular chains -/

theorem continuous_affineMapMk {n m : ℕ} (w : Fin (m + 1) → StdSimplex ℝ (Fin (n + 1))) :
    Continuous (StdSimplex.affineMapMk (R := ℝ) w) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff]
  refine continuous_pi fun i ↦ ?_
  refine StdSimplex.continuous_of_isAffineMap (R := ℝ) (E := ℝ) _ ?_
  have h := (IsAffineMap.linearMap (R := ℝ) (FunLike.evalLinearMap ℝ (Fin (n + 1) →₀ ℝ) i)).comp
    ((StdSimplex.isAffineMap_weights ℝ (Fin (n + 1))).comp
      (StdSimplex.affineMapMk (R := ℝ) w).isAffineMap)
  exact h

/-- The affine map of standard simplices with given vertices, as a continuous map. -/
noncomputable def affineContinuousMap {n m : ℕ} (w : Fin (m + 1) → StdSimplex ℝ (Fin (n + 1))) :
    C(StdSimplex ℝ (Fin (m + 1)), StdSimplex ℝ (Fin (n + 1))) :=
  ⟨StdSimplex.affineMapMk (R := ℝ) w, continuous_affineMapMk w⟩

/-- The vertices of the standard simplex. -/
noncomputable def stdVertices (n : ℕ) : Fin (n + 1) → StdSimplex ℝ (Fin (n + 1)) :=
  StdSimplex.single

theorem affineContinuousMap_stdVertices (n : ℕ) :
    affineContinuousMap (stdVertices n) = ContinuousMap.id _ := by
  ext x : 1
  exact StdSimplex.iConvexComb_single x

theorem affineContinuousMap_comp {n m k : ℕ} (w : Fin (m + 1) → StdSimplex ℝ (Fin (n + 1)))
    (u : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) :
    (affineContinuousMap w).comp (affineContinuousMap u) =
      affineContinuousMap (affineContinuousMap w ∘ u) := by
  ext x : 1
  exact (StdSimplex.affineMapMk (R := ℝ) w).isAffineMap.map_iConvexComb x u

theorem affineContinuousMap_comp_stdVertices {n m : ℕ}
    (w : Fin (m + 1) → StdSimplex ℝ (Fin (n + 1))) :
    affineContinuousMap w ∘ stdVertices m = w :=
  funext fun i ↦ StdSimplex.affineMapMk_single (R := ℝ) w i

theorem isAffineMap_affineContinuousMap {n m : ℕ} (w : Fin (m + 1) → StdSimplex ℝ (Fin (n + 1))) :
    IsAffineMap ℝ (affineContinuousMap w) := (StdSimplex.affineMapMk (R := ℝ) w).isAffineMap

/-- A continuous map `σ : Δⁿ → X` sends affine chains of `Δⁿ` to singular chains of `X`. -/
noncomputable def affineToSingular {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) (m : ℕ) :
    ((Fin (m + 1) → StdSimplex ℝ (Fin (n + 1))) →₀ R) →ₗ[R] (X.singularChains R).X m :=
  linearCombination R fun w ↦
    (toSSet.obj X).chainBasis R m (ofSimplexMap (σ.comp (affineContinuousMap w)))

theorem affineToSingular_single {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) {m : ℕ}
    (w : Fin (m + 1) → StdSimplex ℝ (Fin (n + 1))) :
    affineToSingular R σ m (single w 1) =
      (toSSet.obj X).chainBasis R m (ofSimplexMap (σ.comp (affineContinuousMap w))) := by
  simp [affineToSingular]

theorem affineToSingular_stdVertices {n : ℕ} (x : toSSet.obj X _⦋n⦌) :
    affineToSingular R (simplexMap x) n (single (stdVertices n) 1) =
      (toSSet.obj X).chainBasis R n x := by
  rw [affineToSingular_single, affineContinuousMap_stdVertices, ContinuousMap.comp_id,
    ofSimplexMap_simplexMap]

theorem δ_ofSimplexMap {n m : ℕ} (σ : C(StdSimplex ℝ (Fin (n + 1)), X))
    (w : Fin (m + 2) → StdSimplex ℝ (Fin (n + 1))) (i : Fin (m + 2)) :
    (toSSet.obj X).δ i (ofSimplexMap (σ.comp (affineContinuousMap w))) =
      ofSimplexMap (σ.comp (affineContinuousMap (w ∘ i.succAbove))) := by
  refine (X.toSSetObjEquiv _).injective (ContinuousMap.ext fun z ↦ ?_)
  exact congrArg σ (iConvexComb_map z i.succAbove w)

/-- The passage from affine to singular chains commutes with the boundary. -/
theorem boundary_affineToSingular {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) (m : ℕ)
    (c : (Fin (m + 2) → StdSimplex ℝ (Fin (n + 1))) →₀ R) :
    (X.singularChains R).boundary m (affineToSingular R σ (m + 1) c) =
      affineToSingular R σ m (affineBoundary R m c) := by
  suffices h : (X.singularChains R).boundary m ∘ₗ affineToSingular R σ (m + 1) =
      affineToSingular R σ m ∘ₗ affineBoundary R m from LinearMap.congr_fun h c
  refine lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, affineToSingular_single, affineBoundary_single,
    map_sum, map_zsmul]
  refine ((toSSet.obj X).boundary_chainBasis R _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [δ_ofSimplexMap]

theorem affineToSingular_comp {n m : ℕ} (σ : C(StdSimplex ℝ (Fin (n + 1)), X))
    (w : Fin (m + 1) → StdSimplex ℝ (Fin (n + 1))) (k : ℕ)
    (c : (Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) →₀ R) :
    affineToSingular R (σ.comp (affineContinuousMap w)) k c =
      affineToSingular R σ k (affineChainMap R (affineContinuousMap w) k c) := by
  suffices h : affineToSingular R (σ.comp (affineContinuousMap w)) k =
      affineToSingular R σ k ∘ₗ affineChainMap R (affineContinuousMap w) k from
    LinearMap.congr_fun h c
  refine lhom_ext' fun u ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, affineToSingular_single, affineChainMap_single]
  rw [ContinuousMap.comp_assoc, affineContinuousMap_comp]

/-! ### Subdivision of singular chains -/

variable (X) in
/-- The barycentric subdivision of singular chains. -/
noncomputable def singularSubdivision (n : ℕ) :
    (X.singularChains R).X n →ₗ[R] (X.singularChains R).X n :=
  ((toSSet.obj X).chainBasis R n).constr ℕ fun x ↦
    affineToSingular R (simplexMap x) n (affineSubdivision R n (single (stdVertices n) 1))

variable (X) in
/-- The chain homotopy between the identity and the subdivision of singular chains. -/
noncomputable def singularHomotopy (n : ℕ) :
    (X.singularChains R).X n →ₗ[R] (X.singularChains R).X (n + 1) :=
  ((toSSet.obj X).chainBasis R n).constr ℕ fun x ↦
    affineToSingular R (simplexMap x) (n + 1) (affineHomotopy R n (single (stdVertices n) 1))

theorem singularSubdivision_affineToSingular {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) (m : ℕ)
    (c : (Fin (m + 1) → StdSimplex ℝ (Fin (n + 1))) →₀ R) :
    singularSubdivision R X m (affineToSingular R σ m c) =
      affineToSingular R σ m (affineSubdivision R m c) := by
  suffices h : singularSubdivision R X m ∘ₗ affineToSingular R σ m =
      affineToSingular R σ m ∘ₗ affineSubdivision R m from LinearMap.congr_fun h c
  refine lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, affineToSingular_single]
  rw [singularSubdivision, Basis.constr_basis, simplexMap_ofSimplexMap, affineToSingular_comp,
    affineChainMap_affineSubdivision R (isAffineMap_affineContinuousMap w),
    affineChainMap_single, affineContinuousMap_comp_stdVertices]

theorem singularHomotopy_affineToSingular {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) (m : ℕ)
    (c : (Fin (m + 1) → StdSimplex ℝ (Fin (n + 1))) →₀ R) :
    singularHomotopy R X m (affineToSingular R σ m c) =
      affineToSingular R σ (m + 1) (affineHomotopy R m c) := by
  suffices h : singularHomotopy R X m ∘ₗ affineToSingular R σ m =
      affineToSingular R σ (m + 1) ∘ₗ affineHomotopy R m from LinearMap.congr_fun h c
  refine lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, affineToSingular_single]
  rw [singularHomotopy, Basis.constr_basis, simplexMap_ofSimplexMap, affineToSingular_comp,
    affineChainMap_affineHomotopy R (isAffineMap_affineContinuousMap w),
    affineChainMap_single, affineContinuousMap_comp_stdVertices]

/-- To prove an equality of linear maps on singular chains, it is enough to check it on images of
affine chains. -/
theorem singularChains_hom_ext {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}
    {f g : (X.singularChains R).X n →ₗ[R] M}
    (h : ∀ (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) c,
      f (affineToSingular R σ n c) = g (affineToSingular R σ n c)) : f = g :=
  ((toSSet.obj X).chainBasis R n).ext fun x ↦ by
    rw [← affineToSingular_stdVertices]
    exact h _ _

theorem boundary_singularSubdivision (n : ℕ) (c : (X.singularChains R).X (n + 1)) :
    (X.singularChains R).boundary n (singularSubdivision R X (n + 1) c) =
      singularSubdivision R X n ((X.singularChains R).boundary n c) := by
  suffices h : (X.singularChains R).boundary n ∘ₗ singularSubdivision R X (n + 1) =
      singularSubdivision R X n ∘ₗ (X.singularChains R).boundary n from LinearMap.congr_fun h c
  refine singularChains_hom_ext R fun σ c ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, singularSubdivision_affineToSingular,
    boundary_affineToSingular, boundary_affineToSingular, singularSubdivision_affineToSingular,
    affineBoundary_affineSubdivision]

/-- On cycles, the homotopy shows that the subdivision is homologous to the identity. -/
theorem boundary_singularHomotopy {n : ℕ} {z : (X.singularChains R).X n}
    (hz : z ∈ (X.singularChains R).cycleSubmodule n) :
    (X.singularChains R).boundary n (singularHomotopy R X n z) =
      z - singularSubdivision R X n z := by
  cases n with
  | zero =>
    suffices h : (X.singularChains R).boundary 0 ∘ₗ singularHomotopy R X 0 =
        LinearMap.id - singularSubdivision R X 0 from LinearMap.congr_fun h z
    refine singularChains_hom_ext R fun σ c ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.sub_apply, singularHomotopy_affineToSingular,
      boundary_affineToSingular, singularSubdivision_affineToSingular,
      affineBoundary_affineHomotopy_zero, map_sub, LinearMap.id_apply]
  | succ n =>
    have h : (X.singularChains R).boundary (n + 1) ∘ₗ singularHomotopy R X (n + 1) =
        LinearMap.id - singularSubdivision R X (n + 1) -
          singularHomotopy R X n ∘ₗ (X.singularChains R).boundary n := by
      refine singularChains_hom_ext R fun σ c ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        singularHomotopy_affineToSingular, boundary_affineToSingular, boundary_affineToSingular,
        singularSubdivision_affineToSingular, singularHomotopy_affineToSingular,
        affineBoundary_affineHomotopy, map_sub, map_sub, LinearMap.id_apply]
    have hz' : (X.singularChains R).boundary n z = 0 := ChainComplex.mem_cycleSubmodule_succ.1 hz
    refine (LinearMap.congr_fun h z).trans ?_
    rw [LinearMap.sub_apply, LinearMap.comp_apply, hz', map_zero, sub_zero]
    rfl

/-! ### Small simplices -/

variable {ι : Type w} (U : ι → Set X)

/-- The singular simplices whose image is contained in some member of the family `U`. -/
def smallSingular : (toSSet.obj X).Subcomplex where
  obj n := {x | ∃ i, Set.range (X.toSSetObjEquiv n x) ⊆ U i}
  map := by
    rintro n m f x ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨_, rfl⟩

theorem mem_smallSingular {n : ℕ} {x : toSSet.obj X _⦋n⦌} :
    x ∈ (smallSingular U).obj (Opposite.op ⦋n⦌) ↔ ∃ i, Set.range (simplexMap x) ⊆ U i := Iff.rfl

/-- The submodule of small singular chains. -/
noncomputable def smallChains (n : ℕ) : Submodule R ((X.singularChains R).X n) :=
  Submodule.span R ((toSSet.obj X).chainBasis R n '' (smallSingular U).obj (Opposite.op ⦋n⦌))

variable {U}

theorem affineToSingular_mem_small {n : ℕ} {σ : C(StdSimplex ℝ (Fin (n + 1)), X)} {i : ι}
    (hσ : Set.range σ ⊆ U i) (m : ℕ) (c : (Fin (m + 1) → StdSimplex ℝ (Fin (n + 1))) →₀ R) :
    affineToSingular R σ m c ∈ smallChains R U m := by
  rw [affineToSingular, linearCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun w _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, ⟨i, ?_⟩, rfl⟩)
  rw [Equiv.apply_symm_apply]
  exact (Set.range_comp_subset_range _ σ).trans hσ

theorem singularSubdivision_mem_small {n : ℕ} {c : (X.singularChains R).X n}
    (hc : c ∈ smallChains R U n) : singularSubdivision R X n c ∈ smallChains R U n := by
  refine (Submodule.span_le (p := (smallChains R U n).comap (singularSubdivision R X n))).2 ?_ hc
  rintro _ ⟨x, ⟨i, hi⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, singularSubdivision, Basis.constr_basis]
  exact affineToSingular_mem_small R hi _ _

theorem singularHomotopy_mem_small {n : ℕ} {c : (X.singularChains R).X n}
    (hc : c ∈ smallChains R U n) : singularHomotopy R X n c ∈ smallChains R U (n + 1) := by
  refine (Submodule.span_le (p := (smallChains R U (n + 1)).comap (singularHomotopy R X n))).2 ?_ hc
  rintro _ ⟨x, ⟨i, hi⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, singularHomotopy, Basis.constr_basis]
  exact affineToSingular_mem_small R hi _ _

theorem singularSubdivision_pow_mem_small {n : ℕ} {c : (X.singularChains R).X n}
    (hc : c ∈ smallChains R U n) (m : ℕ) :
    (singularSubdivision R X n ^ m) c ∈ smallChains R U n := by
  induction m with
  | zero => exact hc
  | succ m ih =>
    rw [pow_succ' (singularSubdivision R X n), mul_apply_eq_comp]
    exact singularSubdivision_mem_small R ih

theorem singularSubdivision_pow_affineToSingular {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n + 1)), X))
    (m k : ℕ) (c : (Fin (m + 1) → StdSimplex ℝ (Fin (n + 1))) →₀ R) :
    (singularSubdivision R X m ^ k) (affineToSingular R σ m c) =
      affineToSingular R σ m ((affineSubdivision R m ^ k) c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ' (singularSubdivision R X m), mul_apply_eq_comp, ih,
      singularSubdivision_affineToSingular, pow_succ' (affineSubdivision R m), mul_apply_eq_comp]

/-- The points of the standard simplex, as vectors. -/
def weightVector (n : ℕ) (x : StdSimplex ℝ (Fin (n + 1))) : Fin (n + 1) → ℝ := x.weights

theorem isAffineMap_weightVector (n : ℕ) : IsAffineMap ℝ (weightVector n) :=
  (IsAffineMap.linearMap (R := ℝ) (Finsupp.lcoeFun (R := ℝ) (M := ℝ) (α := Fin (n + 1)))).comp
    (StdSimplex.isAffineMap_weights ℝ (Fin (n + 1)))

/-- **Lebesgue's number lemma for a singular simplex.** Affine simplices in `Δⁿ` of small diameter
are sent into a member of the cover. -/
theorem exists_lebesgue_number (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ) {n : ℕ}
    (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    ∃ δ > 0, ∀ w ∈ smallSimplices (weightVector n) n Set.univ δ,
      ∃ i, Set.range (σ.comp (affineContinuousMap w)) ⊆ U i := by
  let e := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1)))
  let m : PseudoMetricSpace (StdSimplex ℝ (Fin (n + 1))) :=
    (PseudoMetricSpace.induced (weightVector n) inferInstance).replaceTopology e.eq_induced
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (s := Set.univ) (c := fun i ↦ σ ⁻¹' U i)
    isCompact_univ (fun i ↦ (hU i).preimage σ.continuous)
    (by rw [← Set.preimage_iUnion, hcov, Set.preimage_univ])
  refine ⟨δ / 2, half_pos hδ, fun w hw ↦ ?_⟩
  obtain ⟨i, hi⟩ := h (w 0) (Set.mem_univ _)
  refine ⟨i, ?_⟩
  rintro _ ⟨x, rfl⟩
  refine hi (?_ : dist (weightVector n (affineContinuousMap w x)) (weightVector n (w 0)) < δ)
  have hx : weightVector n (affineContinuousMap w x) ∈ convexHull ℝ (Set.range
      (weightVector n ∘ w)) := by
    have := (isAffineMap_weightVector n).map_iConvexComb x w
    refine (this : weightVector n (affineContinuousMap w x) = _) ▸ ?_
    rw [iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ x.weights_nonneg i) x.total_of_fintype
      fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩
  have hball : convexHull ℝ (Set.range (weightVector n ∘ w)) ⊆
      Metric.closedBall (weightVector n (w 0)) (δ / 2) := by
    refine convexHull_min ?_ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    exact hw.2 j 0
  exact (Metric.mem_closedBall.1 (hball hx)).trans_lt (half_lt_self hδ)

/-- After enough subdivisions, every singular chain is small. -/
theorem exists_subdivision_mem_small (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ) {n : ℕ}
    (c : (X.singularChains R).X n) :
    ∃ m, (singularSubdivision R X n ^ m) c ∈ smallChains R U n := by
  have key : ∀ x : toSSet.obj X _⦋n⦌, ∃ m,
      (singularSubdivision R X n ^ m) ((toSSet.obj X).chainBasis R n x) ∈ smallChains R U n := by
    intro x
    obtain ⟨δ, hδ, h⟩ := exists_lebesgue_number hU hcov (simplexMap x)
    have hr : (n : ℝ) / (n + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    let d : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j ↦
      dist (weightVector n (stdVertices n i)) (weightVector n (stdVertices n j))
    let D : ℝ := ∑ i, ∑ j, d i j
    have hD : ∀ i j, d i j ≤ D := fun i j ↦
      (Finset.single_le_sum (f := d i) (fun _ _ ↦ dist_nonneg) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i ↦ ∑ j, d i j)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Finset.mem_univ i))
    have ht : Filter.Tendsto (fun m : ℕ ↦ ((n : ℝ) / (n + 1)) ^ m * D) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).mul_const D
    obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
    refine ⟨m, ?_⟩
    rw [← affineToSingular_stdVertices, singularSubdivision_pow_affineToSingular]
    have hmem := affineSubdivision_iterate_mem R (isAffineMap_weightVector n) n hD m
    rw [affineToSingular, linearCombination_apply]
    refine Submodule.finsuppSum_mem _ _ _ _ fun w hw ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, ?_, rfl⟩)
    have hw' := hmem (Finsupp.mem_support_iff.2 hw)
    refine (mem_smallSingular U).2 ?_
    rw [simplexMap_ofSimplexMap]
    exact h w ⟨fun i ↦ subset_convexHull ℝ _ (Set.mem_univ _), fun i j ↦ (hw'.2 i j).trans hm.le⟩
  suffices h : ∀ c ∈ Submodule.span R (Set.range ((toSSet.obj X).chainBasis R n)),
      ∃ m, ∀ k ≥ m, (singularSubdivision R X n ^ k) c ∈ smallChains R U n by
    obtain ⟨m, hm⟩ := h c (((toSSet.obj X).chainBasis R n).span_eq ▸ Submodule.mem_top)
    exact ⟨m, hm m le_rfl⟩
  intro c hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, rfl⟩ := hc
    obtain ⟨m, hm⟩ := key x
    refine ⟨m, fun k hk ↦ ?_⟩
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, pow_add (singularSubdivision R X n), mul_apply_eq_comp]
    exact singularSubdivision_pow_mem_small R hm l
  | zero => exact ⟨0, fun k _ ↦ by rw [map_zero]; exact zero_mem _⟩
  | add c c' _ _ h h' =>
    obtain ⟨m, hm⟩ := h
    obtain ⟨m', hm'⟩ := h'
    refine ⟨max m m', fun k hk ↦ ?_⟩
    rw [map_add]
    exact add_mem (hm k ((le_max_left _ _).trans hk)) (hm' k ((le_max_right _ _).trans hk))
  | smul r c _ h =>
    obtain ⟨m, hm⟩ := h
    exact ⟨m, fun k hk ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ (hm k hk)⟩

theorem singularSubdivision_mem_cycleSubmodule {n : ℕ} {z : (X.singularChains R).X n}
    (hz : z ∈ (X.singularChains R).cycleSubmodule n) :
    singularSubdivision R X n z ∈ (X.singularChains R).cycleSubmodule n := by
  cases n with
  | zero => exact ChainComplex.mem_cycleSubmodule_zero _
  | succ n =>
    refine ChainComplex.mem_cycleSubmodule_succ.2 ((boundary_singularSubdivision R n z).trans ?_)
    exact (congrArg _ (ChainComplex.mem_cycleSubmodule_succ.1 hz)).trans (map_zero _)

/-- A cycle is homologous to each of its iterated subdivisions, by a small chain if it is small. -/
theorem exists_boundary_eq_sub_subdivision_pow {n : ℕ} {z : (X.singularChains R).X n}
    (hz : z ∈ (X.singularChains R).cycleSubmodule n) (m : ℕ) :
    ∃ w, (z ∈ smallChains R U n → w ∈ smallChains R U (n + 1)) ∧
      (X.singularChains R).boundary n w = z - (singularSubdivision R X n ^ m) z := by
  induction m generalizing z with
  | zero => exact ⟨0, fun _ ↦ zero_mem _, by rw [map_zero]; exact (sub_self z).symm⟩
  | succ m ih =>
    obtain ⟨w, hw, hw'⟩ := ih (singularSubdivision_mem_cycleSubmodule R hz)
    refine ⟨singularHomotopy R X n z + w, fun h ↦ add_mem (singularHomotopy_mem_small R h)
      (hw (singularSubdivision_mem_small R h)), ?_⟩
    rw [map_add, boundary_singularHomotopy R hz, hw', pow_succ (singularSubdivision R X n),
      mul_apply_eq_comp, sub_add_sub_cancel]

/-- **The small simplices theorem.** For an open cover `U` of `X`, the inclusion of the singular
simplices contained in some `U i` induces isomorphisms on homology. -/
theorem homologyMap_smallSingular_bijective (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ)
    (n : ℕ) : Function.Bijective
      (HomologicalComplex.homologyMap (SSet.chainComplexMap (smallSingular U).ι
        (ModuleCat.of R R)) n) := by
  let j := SSet.chainComplexMap (smallSingular U).ι (ModuleCat.of R R)
  have hj : ∀ k, Function.Injective (j.f k) := fun k ↦
    SSet.chainComplexMap_injective R Subtype.val_injective
  have hj' : ∀ {k} {c : (X.singularChains R).X k}, c ∈ smallChains R U k → ∃ c', j.f k c' = c :=
    fun hc ↦ SSet.exists_chainComplexMap_eq R (f := (smallSingular U).ι)
      (fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩) hc
  have hjs : ∀ {k} (c), j.f k c ∈ smallChains R U k := fun c ↦
    SSet.chainComplexMap_mem_span R (f := (smallSingular U).ι) (fun x _ ↦ x.property)
      (SSet.mem_span_chainBasis_univ R c)
  have comm : ∀ k c, (X.singularChains R).boundary k (j.f (k + 1) c) =
      j.f k ((SSet.moduleChainComplex (smallSingular U) R).boundary k c) := fun k c ↦
    ConcreteCategory.congr_hom (j.comm (k + 1) k) c
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
    obtain ⟨z, rfl⟩ := ChainComplex.cycleClass_surjective _ n a
    rw [ChainComplex.homologyMap_cycleClass, ChainComplex.cycleClass_eq_zero_iff] at ha
    obtain ⟨c, hc⟩ := ha
    obtain ⟨m, hm⟩ := exists_subdivision_mem_small R hU hcov c
    obtain ⟨c', hc'⟩ := hj' hm
    have hz : j.f n z.val ∈ (X.singularChains R).cycleSubmodule n :=
      ChainComplex.map_mem_cycleSubmodule n j z.property
    obtain ⟨w, hw, hw'⟩ := exists_boundary_eq_sub_subdivision_pow (U := U) R hz m
    obtain ⟨w', rfl⟩ := hj' (hw (hjs _))
    have hpow : ∀ m, (X.singularChains R).boundary n ((singularSubdivision R X (n + 1) ^ m) c) =
        (singularSubdivision R X n ^ m) ((X.singularChains R).boundary n c) := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ' (singularSubdivision R X (n + 1)), mul_apply_eq_comp,
          boundary_singularSubdivision, ih, pow_succ' (singularSubdivision R X n),
          mul_apply_eq_comp]
    refine ChainComplex.cycleClass_eq_zero_iff.2 ⟨w' + c', hj n ?_⟩
    refine (comm n _).symm.trans ?_
    rw [map_add, map_add, hw', hc', hpow]
    refine (congrArg (_ + ·) (congrArg _ hc)).trans ?_
    exact sub_add_cancel _ _
  · intro a
    obtain ⟨z, rfl⟩ := ChainComplex.cycleClass_surjective _ n a
    obtain ⟨m, hm⟩ := exists_subdivision_mem_small R hU hcov z.val
    obtain ⟨c, hc⟩ := hj' hm
    obtain ⟨w, -, hw⟩ := exists_boundary_eq_sub_subdivision_pow (U := U) R z.property m
    have hcyc : ∀ m, (singularSubdivision R X n ^ m) z.val ∈
        (X.singularChains R).cycleSubmodule n := fun m ↦ by
      induction m with
      | zero => exact z.property
      | succ m ih =>
        rw [pow_succ' (singularSubdivision R X n), mul_apply_eq_comp]
        exact singularSubdivision_mem_cycleSubmodule R ih
    have hc' : c ∈ (SSet.moduleChainComplex (smallSingular U) R).cycleSubmodule n := by
      cases n with
      | zero => exact ChainComplex.mem_cycleSubmodule_zero _
      | succ n =>
        refine ChainComplex.mem_cycleSubmodule_succ.2 (hj n ?_)
        refine (comm n c).symm.trans ?_
        rw [hc, map_zero]
        exact ChainComplex.mem_cycleSubmodule_succ.1 (hcyc m)
    refine ⟨ChainComplex.cycleClass _ n ⟨c, hc'⟩, ?_⟩
    rw [ChainComplex.homologyMap_cycleClass]
    refine (ChainComplex.cycleClass_eq_of_boundary ⟨w, hw.trans ?_⟩).symm
    exact congrArg (z.val - ·) hc.symm

end TopCat
