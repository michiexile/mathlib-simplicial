/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import MathlibSimplicial.Algebra.Homology.CarriedMaps

/-!
# The basis of simplices of a simplicial chain complex

Mathlib defines the chain complex of a simplicial set `X` with coefficients in an object of any
suitable category, and describes the `n`-chains by the universal property of a coproduct. With
coefficients in a ring `R` the `n`-chains are a free module, and the simplices are a basis
(`SSet.chainBasis`). This is the form in which the acyclic carrier theorem and the nerve lemma of
this library take their input.

To build the basis we need a linear isomorphism with `X _⦋n⦌ →₀ R`. One direction is the linear
combination of simplices, the other comes from the universal property. The equalities
`SSet.ιChainComplex_d` and `SSet.ι_chainComplexMap_f` of Mathlib become formulas for the boundary
and for induced maps on basis elements.

## Main declarations

* `SSet.chainBasis`, `SSet.boundary_chainBasis`, `SSet.chainComplexMap_chainBasis`.
* `SSet.augmentation`: the sum of the coefficients of a `0`-chain.
-/

@[expose] public section

open CategoryTheory Limits Simplicial Module

universe u

namespace SSet

variable (X : SSet.{u}) {Y : SSet.{u}} (R : Type u) [Ring R]

/-- The simplicial chain complex of `X` with coefficients in the ring `R`. -/
noncomputable abbrev moduleChainComplex : ChainComplex (ModuleCat.{u} R) ℕ :=
  X.chainComplex (ModuleCat.of R R)

variable {X} in
/-- A simplex, as a chain. -/
noncomputable def simplexChain {n : ℕ} (x : X _⦋n⦌) : (X.moduleChainComplex R).X n :=
  (X.ιChainComplex (R := ModuleCat.of R R) x).hom (1 : R)

/-- The map from chains to finitely supported functions on simplices. -/
noncomputable def chainsToFinsupp (n : ℕ) :
    (X.moduleChainComplex R).X n ⟶ ModuleCat.of R (X _⦋n⦌ →₀ R) :=
  (X.isColimitChainComplexXCofan (ModuleCat.of R R) n).desc
    (Cofan.mk _ fun x ↦ ModuleCat.ofHom (Finsupp.lsingle x))

theorem ι_chainsToFinsupp {n : ℕ} (x : X _⦋n⦌) :
    X.ιChainComplex x ≫ X.chainsToFinsupp R n = ModuleCat.ofHom (Finsupp.lsingle x) :=
  (X.isColimitChainComplexXCofan (ModuleCat.of R R) n).fac _ ⟨x⟩

theorem chainsToFinsupp_simplexChain {n : ℕ} (x : X _⦋n⦌) :
    X.chainsToFinsupp R n (simplexChain R x) = Finsupp.single x 1 :=
  ConcreteCategory.congr_hom (X.ι_chainsToFinsupp R x) (1 : R)

/-- The `n`-chains are the finitely supported functions on the `n`-simplices. -/
noncomputable def chainsEquivFinsupp (n : ℕ) :
    (X.moduleChainComplex R).X n ≃ₗ[R] (X _⦋n⦌ →₀ R) :=
  LinearEquiv.ofLinearMap (X.chainsToFinsupp R n).hom
    (Finsupp.linearCombination R (simplexChain R))
    (Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring (by
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
        one_smul, LinearMap.id_apply]
      exact X.chainsToFinsupp_simplexChain R x))
    (by
      suffices h : X.chainsToFinsupp R n ≫
          ModuleCat.ofHom (Finsupp.linearCombination R (simplexChain R)) = 𝟙 _ from
        congrArg ModuleCat.Hom.hom h
      refine chainComplex_hom_ext fun x ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      change Finsupp.linearCombination R (simplexChain R)
        (X.chainsToFinsupp R n (simplexChain R x)) = simplexChain R x
      rw [chainsToFinsupp_simplexChain, Finsupp.linearCombination_single, one_smul])

/-- The simplices are a basis of the chains. -/
noncomputable def chainBasis (n : ℕ) : Basis (X _⦋n⦌) R ((X.moduleChainComplex R).X n) :=
  Basis.ofRepr (X.chainsEquivFinsupp R n)

theorem chainBasis_apply {n : ℕ} (x : X _⦋n⦌) : X.chainBasis R n x = simplexChain R x := by
  refine (X.chainsEquivFinsupp R n).injective ?_
  rw [chainBasis, Basis.coe_ofRepr, LinearEquiv.apply_symm_apply]
  exact (X.chainsToFinsupp_simplexChain R x).symm

/-- The boundary of a simplex is the alternating sum of its faces. -/
theorem boundary_chainBasis {n : ℕ} (x : X _⦋n + 1⦌) :
    (X.moduleChainComplex R).boundary n (X.chainBasis R (n + 1) x) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • X.chainBasis R n (X.δ i x) := by
  have h := congrArg (fun f ↦ (ModuleCat.Hom.hom f) (1 : R))
    (X.ιChainComplex_d (ModuleCat.of R R) x)
  simp only [chainBasis_apply]
  refine Eq.trans h ?_
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  rfl

variable {X}

/-- A map of simplicial sets sends simplices to simplices. -/
theorem chainComplexMap_chainBasis (f : X ⟶ Y) {n : ℕ} (x : X _⦋n⦌) :
    (chainComplexMap f (ModuleCat.of R R)).f n (X.chainBasis R n x) =
      Y.chainBasis R n (f.app _ x) := by
  rw [chainBasis_apply, chainBasis_apply]
  exact ConcreteCategory.congr_hom
    (ι_chainComplexMap_f (f := f) (R := ModuleCat.of R R) (x := x)) (1 : R)

theorem chainsEquivFinsupp_chainComplexMap (f : X ⟶ Y) {n : ℕ} (c : (X.moduleChainComplex R).X n) :
    Y.chainsEquivFinsupp R n ((chainComplexMap f (ModuleCat.of R R)).f n c) =
      Finsupp.mapDomain (f.app _) (X.chainsEquivFinsupp R n c) := by
  suffices h : (Y.chainsEquivFinsupp R n).toLinearMap ∘ₗ
      ((chainComplexMap f (ModuleCat.of R R)).f n).hom =
      Finsupp.lmapDomain R R (f.app _) ∘ₗ (X.chainsEquivFinsupp R n).toLinearMap from
    LinearMap.congr_fun h c
  have e : ∀ (Z : SSet.{u}) (z : Z _⦋n⦌),
      Z.chainsEquivFinsupp R n (Z.chainBasis R n z) = Finsupp.single z 1 := fun Z z ↦
    (Z.chainBasis R n).repr_self z
  refine (X.chainBasis R n).ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  exact (congrArg _ (chainComplexMap_chainBasis R f x)).trans (e _ _)

/-- An injective map of simplicial sets induces injective maps on chains. -/
theorem chainComplexMap_injective {f : X ⟶ Y} {n : ℕ}
    (hf : Function.Injective (f.app (Opposite.op ⦋n⦌))) :
    Function.Injective ((chainComplexMap f (ModuleCat.of R R)).f n) := fun c c' h ↦ by
  refine (X.chainsEquivFinsupp R n).injective (Finsupp.mapDomain_injective hf ?_)
  rw [← chainsEquivFinsupp_chainComplexMap, ← chainsEquivFinsupp_chainComplexMap, h]

/-- A combination of simplices in the image of `f` is the image of a chain. -/
theorem exists_chainComplexMap_eq {f : X ⟶ Y} {n : ℕ} {P : Set (Y _⦋n⦌)}
    (hP : ∀ y ∈ P, ∃ x, f.app _ x = y) {c : (Y.moduleChainComplex R).X n}
    (hc : c ∈ Submodule.span R (Y.chainBasis R n '' P)) :
    ∃ c', (chainComplexMap f (ModuleCat.of R R)).f n c' = c := by
  refine (Submodule.span_le
    (p := LinearMap.range ((chainComplexMap f (ModuleCat.of R R)).f n).hom)).2 ?_ hc
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, rfl⟩ := hP y hy
  exact ⟨X.chainBasis R n x, chainComplexMap_chainBasis R f x⟩

theorem chainComplexMap_mem_span {f : X ⟶ Y} {n : ℕ} {P : Set (Y _⦋n⦌)} {Q : Set (X _⦋n⦌)}
    (hP : ∀ x ∈ Q, f.app _ x ∈ P) {c : (X.moduleChainComplex R).X n}
    (hc : c ∈ Submodule.span R (X.chainBasis R n '' Q)) :
    (chainComplexMap f (ModuleCat.of R R)).f n c ∈
      Submodule.span R (Y.chainBasis R n '' P) := by
  refine (Submodule.span_le (p := (Submodule.span R (Y.chainBasis R n '' P)).comap
    ((chainComplexMap f (ModuleCat.of R R)).f n).hom)).2 ?_ hc
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.subset_span ⟨_, hP x hx, (chainComplexMap_chainBasis R f x).symm⟩

theorem mem_span_chainBasis_univ {n : ℕ} (c : (X.moduleChainComplex R).X n) :
    c ∈ Submodule.span R (X.chainBasis R n '' Set.univ) := by
  rw [Set.image_univ, (X.chainBasis R n).span_eq]
  trivial

variable (X) in
/-- The augmentation: the sum of the coefficients of a `0`-chain. -/
noncomputable def augmentation : (X.moduleChainComplex R).X 0 →ₗ[R] R :=
  (X.chainBasis R 0).constr ℕ fun _ ↦ 1

theorem augmentation_chainBasis (x : X _⦋0⦌) : X.augmentation R (X.chainBasis R 0 x) = 1 :=
  Basis.constr_basis _ _ _ _

theorem augmentation_boundary (c : (X.moduleChainComplex R).X 1) :
    X.augmentation R ((X.moduleChainComplex R).boundary 0 c) = 0 := by
  suffices h : X.augmentation R ∘ₗ (X.moduleChainComplex R).boundary 0 = 0 from
    LinearMap.congr_fun h c
  refine (X.chainBasis R 1).ext fun x ↦ ?_
  rw [LinearMap.comp_apply, boundary_chainBasis]
  simp [Fin.sum_univ_two, augmentation_chainBasis]

theorem augmentation_chainComplexMap (f : X ⟶ Y) (c : (X.moduleChainComplex R).X 0) :
    Y.augmentation R ((chainComplexMap f (ModuleCat.of R R)).f 0 c) = X.augmentation R c := by
  suffices h : Y.augmentation R ∘ₗ ((chainComplexMap f (ModuleCat.of R R)).f 0).hom =
      X.augmentation R from LinearMap.congr_fun h c
  refine (X.chainBasis R 0).ext fun x ↦ ?_
  rw [LinearMap.comp_apply, augmentation_chainBasis]
  exact (congrArg _ (chainComplexMap_chainBasis R f x)).trans (augmentation_chainBasis R _)

end SSet
