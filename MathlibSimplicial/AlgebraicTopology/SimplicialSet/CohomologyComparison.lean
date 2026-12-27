/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.Algebra.Homology.HomCohomology
public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.Cochains
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Category.Grp.Abelian

/-!
# The definitions of simplicial cohomology agree

This library has met cohomology in three forms:

* `SSet.cohomology X R M n` (`Homology/Cochains.lean`) is the homology of the cochain complex
  `Hom(C(X; R), M)`, in Mathlib's sense. It is an abelian group and is defined for coefficients in
  any preadditive category. Discrete Morse theory for cohomology is stated for it.
* `SSet.Cohomology X R n` (`CohomologyRing.lean`) consists of functions on simplices, cocycles
  modulo coboundaries. It is an `R`-module and carries the cup product, and persistent cohomology
  uses it.
* `ChainComplex.HomCohomology R C M n` (`HomCohomology.lean`) consists of maps `Cₙ ⟶ M`, cocycles
  modulo coboundaries, for any chain complex `C`.

The third one is a bridge between the other two:

  `X.Cohomology R n ≃ₗ[R] HomCohomology R C(X; R) R n ≃+ X.cohomology R R n`.

The first isomorphism is `SSet.Cohomology.equivHomCohomology`. It identifies a function on
simplices with the linear map on the free module `Cₙ(X; R)` with these values on the basis. The
second one is `ChainComplex.HomCohomology.addEquivHomology`. It compares the explicit quotient with
Mathlib's abstract homology. Both are natural, and the composite is
`SSet.Cohomology.addEquivCohomology`.

## Main declarations

* `ChainComplex.homCochainComplex`, `ChainComplex.HomCohomology.addEquivHomology`.
* `SSet.Cohomology.equivHomCohomology`, `SSet.Cohomology.equivHomCohomology_map`.
* `SSet.Cohomology.addEquivCohomology`, `SSet.Cohomology.addEquivCohomology_map`.
-/

@[expose] public section

open CategoryTheory Limits Opposite Simplicial

universe u v w

namespace ChainComplex

variable {𝒞 : Type w} [Category.{v} 𝒞] [Preadditive 𝒞] (R : Type u) [CommRing R] [Linear R 𝒞]
  (C C' : ChainComplex 𝒞 ℕ) (M : 𝒞) (n : ℕ)

/-- The cochain complex `Hom(C, M)` of abelian groups. -/
noncomputable abbrev homCochainComplex :
    HomologicalComplex AddCommGrpCat.{v} (ComplexShape.down ℕ).symm :=
  ((preadditiveYoneda.obj M).mapHomologicalComplex _).obj
    ((HomologicalComplex.opFunctor 𝒞 _).obj (op C))

/-- The map of cochain complexes induced by a chain map. -/
noncomputable abbrev homCochainComplexMap {C C' : ChainComplex 𝒞 ℕ} (f : C ⟶ C') :
    C'.homCochainComplex M ⟶ C.homCochainComplex M :=
  ((preadditiveYoneda.obj M).mapHomologicalComplex _).map
    ((HomologicalComplex.opFunctor 𝒞 _).map f.op)

namespace HomCohomology

variable {C C' M n}

theorem symm_next : (ComplexShape.down ℕ).symm.next n = n + 1 :=
  (ComplexShape.down ℕ).symm.next_eq' (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)

variable (C M n) in
/-- The cocycles, as a morphism into the abstract cycles of `Hom(C, M)`. -/
noncomputable def toCycles :
    AddCommGrpCat.of (C.homCocycles R M n) ⟶ (C.homCochainComplex M).cycles n :=
  (C.homCochainComplex M).liftCycles
    (AddCommGrpCat.ofHom (C.homCocycles R M n).subtype.toAddMonoidHom) (n + 1) symm_next
    (by ext φ; exact φ.property)

variable (C M n) in
/-- The class of a cocycle in the abstract homology of `Hom(C, M)`. -/
noncomputable def toHomology : C.homCocycles R M n →+ (C.homCochainComplex M).homology n :=
  (toCycles R C M n ≫ (C.homCochainComplex M).homologyπ n).hom

theorem iCycles_toCycles (φ : C.homCocycles R M n) :
    (C.homCochainComplex M).iCycles n (toCycles R C M n φ) = φ.val :=
  ConcreteCategory.congr_hom ((C.homCochainComplex M).liftCycles_i
    (AddCommGrpCat.ofHom (C.homCocycles R M n).subtype.toAddMonoidHom) (n + 1) symm_next _) φ

theorem iCycles_injective : Function.Injective ((C.homCochainComplex M).iCycles n) :=
  (AddCommGrpCat.mono_iff_injective _).1 inferInstance

theorem toHomology_surjective : Function.Surjective (toHomology R C M n) := by
  intro x
  obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective ((C.homCochainComplex M).homologyπ n)).1
    inferInstance x
  have hz : (C.homCochainComplex M).iCycles n z ∈ C.homCocycles R M n :=
    ConcreteCategory.congr_hom ((C.homCochainComplex M).iCycles_d n (n + 1)) z
  refine ⟨⟨_, hz⟩, ?_⟩
  change (C.homCochainComplex M).homologyπ n (toCycles R C M n ⟨_, hz⟩) = _
  congr 1
  exact iCycles_injective (iCycles_toCycles R _)

theorem toHomology_eq_zero_iff (φ : C.homCocycles R M n) :
    toHomology R C M n φ = 0 ↔ φ.val ∈ C.homCoboundaries R M n := by
  have hprev : (ComplexShape.down ℕ).symm.prev n = (ComplexShape.down ℕ).next n := rfl
  constructor
  · intro h
    have hex : (ShortComplex.mk _ _ ((C.homCochainComplex M).toCycles_comp_homologyπ
        ((ComplexShape.down ℕ).next n) n)).Exact :=
      ShortComplex.exact_of_g_is_cokernel _
        ((C.homCochainComplex M).homologyIsCokernel _ n hprev)
    obtain ⟨ψ, hψ⟩ := (ShortComplex.ab_exact_iff _).1 hex (toCycles R C M n φ) h
    refine ⟨ψ, ?_⟩
    rw [← iCycles_toCycles R φ]
    exact (ConcreteCategory.congr_hom ((C.homCochainComplex M).toCycles_i _ n) ψ).symm.trans
      (congrArg ((C.homCochainComplex M).iCycles n) hψ)
  · rintro ⟨ψ, hψ⟩
    have e : toCycles R C M n φ = (C.homCochainComplex M).toCycles _ n ψ :=
      iCycles_injective ((iCycles_toCycles R φ).trans (hψ.symm.trans
        (ConcreteCategory.congr_hom ((C.homCochainComplex M).toCycles_i _ n) ψ).symm))
    exact (congrArg ((C.homCochainComplex M).homologyπ n) e).trans
      (ConcreteCategory.congr_hom ((C.homCochainComplex M).toCycles_comp_homologyπ _ n) ψ)

variable (C M n) in
/-- The explicit cohomology of `C` with coefficients in `M` is the homology, in Mathlib's sense, of
the cochain complex `Hom(C, M)`. -/
noncomputable def addEquivHomology :
    HomCohomology R C M n ≃+ (C.homCochainComplex M).homology n :=
  AddEquiv.ofBijective
    (QuotientAddGroup.lift _ (toHomology R C M n) fun φ hφ ↦ (toHomology_eq_zero_iff R φ).2 hφ)
    ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ by
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      exact (Submodule.Quotient.mk_eq_zero _).2 ((toHomology_eq_zero_iff R φ).1 ha), fun x ↦ by
      obtain ⟨φ, rfl⟩ := toHomology_surjective R x
      exact ⟨Submodule.Quotient.mk φ, rfl⟩⟩

theorem addEquivHomology_mk (φ : C.X n ⟶ M) (hφ : C.d (n + 1) n ≫ φ = 0) :
    addEquivHomology R C M n (mk R φ hφ) = toHomology R C M n ⟨φ, hφ⟩ := rfl

/-- The comparison `HomCohomology.addEquivHomology` is natural in the chain complex. -/
theorem addEquivHomology_map (f : C ⟶ C') (a : HomCohomology R C' M n) :
    addEquivHomology R C M n (map R f M n a) =
      HomologicalComplex.homologyMap (homCochainComplexMap M f) n
        (addEquivHomology R C' M n a) := by
  obtain ⟨φ, hφ, rfl⟩ := mk_surjective R a
  rw [map_mk, addEquivHomology_mk, addEquivHomology_mk]
  have e : toCycles R C M n ⟨f.f n ≫ φ, d_comp_f_comp_eq_zero f hφ⟩ =
      HomologicalComplex.cyclesMap (homCochainComplexMap M f) n (toCycles R C' M n ⟨φ, hφ⟩) := by
    apply iCycles_injective
    rw [iCycles_toCycles]
    refine Eq.trans ?_ (ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (homCochainComplexMap M f) n) _).symm
    exact (congrArg ((homCochainComplexMap M f).f n) (iCycles_toCycles R ⟨φ, hφ⟩)).symm
  exact (congrArg ((C.homCochainComplex M).homologyπ n) e).trans
    (ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (homCochainComplexMap M f) n) _).symm

end HomCohomology

end ChainComplex

namespace SSet.Cohomology

variable (X Y : SSet.{u}) (R : Type u) [CommRing R] (n : ℕ)

/-- Functions on the `n`-simplices of `X` are the linear maps on `Cₙ(X; R)`. -/
noncomputable def cochainEquivHom :
    (X _⦋n⦌ → R) ≃ₗ[R] ((X.chainComplex (ModuleCat.of R R)).X n ⟶ ModuleCat.of R R) where
  toFun c := ModuleCat.ofHom ((X.chainsDualEquiv n).symm c)
  map_add' _ _ := ModuleCat.hom_ext (map_add (X.chainsDualEquiv n).symm _ _)
  map_smul' _ _ := ModuleCat.hom_ext (map_smul (X.chainsDualEquiv n).symm _ _)
  invFun φ := X.chainsDualEquiv n φ.hom
  left_inv c := (X.chainsDualEquiv n).apply_symm_apply c
  right_inv φ := ModuleCat.hom_ext ((X.chainsDualEquiv n).symm_apply_apply φ.hom)

variable {X Y R n}

theorem cochainEquivHom_symm_apply
    (φ : (X.chainComplex (ModuleCat.of R R)).X n ⟶ ModuleCat.of R R) :
    (cochainEquivHom X R n).symm φ = X.chainsDualEquiv n φ.hom := rfl

theorem cochainEquivHom_coboundary (c : X _⦋n⦌ → R) :
    cochainEquivHom X R (n + 1) (X.coboundary R n c) =
      (X.chainComplex (ModuleCat.of R R)).d (n + 1) n ≫ cochainEquivHom X R n c := by
  apply (cochainEquivHom X R (n + 1)).symm.injective
  rw [LinearEquiv.symm_apply_apply, cochainEquivHom_symm_apply, ModuleCat.hom_comp]
  refine Eq.trans ?_ (chainsDualEquiv_comp_d _).symm
  exact congrArg _ (LinearEquiv.apply_symm_apply (X.chainsDualEquiv n) c).symm

theorem cochainEquivHom_cochainMap (f : X ⟶ Y) (c : Y _⦋n⦌ → R) :
    cochainEquivHom X R n (cochainMap R f n c) =
      (chainComplexMap f (ModuleCat.of R R)).f n ≫ cochainEquivHom Y R n c := by
  apply (cochainEquivHom X R n).symm.injective
  rw [LinearEquiv.symm_apply_apply, cochainEquivHom_symm_apply, ModuleCat.hom_comp]
  refine Eq.trans ?_ (chainsDualEquiv_comp_chainComplexMap f _).symm
  exact congrArg _ (LinearEquiv.apply_symm_apply (Y.chainsDualEquiv n) c).symm

theorem cochainEquivHom_mem_homCocycles_iff (c : X _⦋n⦌ → R) :
    cochainEquivHom X R n c ∈ (X.chainComplex (ModuleCat.of R R)).homCocycles R
      (ModuleCat.of R R) n ↔ c ∈ X.cocycles R n := by
  rw [ChainComplex.mem_homCocycles, ← cochainEquivHom_coboundary, LinearEquiv.map_eq_zero_iff,
    mem_cocycles]

theorem cochainEquivHom_mem_homCoboundaries_iff (c : X _⦋n⦌ → R) :
    cochainEquivHom X R n c ∈ (X.chainComplex (ModuleCat.of R R)).homCoboundaries R
      (ModuleCat.of R R) n ↔ c ∈ X.coboundaries R n := by
  cases n with
  | zero =>
    rw [ChainComplex.mem_homCoboundaries_zero, LinearEquiv.map_eq_zero_iff, coboundaries_zero,
      Submodule.mem_bot]
  | succ n =>
    rw [ChainComplex.mem_homCoboundaries_iff (ChainComplex.next_nat_succ n), coboundaries_succ,
      LinearMap.mem_range, (cochainEquivHom X R n).surjective.exists]
    refine exists_congr fun b ↦ ?_
    rw [← cochainEquivHom_coboundary, EmbeddingLike.apply_eq_iff_eq]

variable (X R n)

/-- **`SSet.Cohomology` is the cohomology of the chain complex**: functions on simplices modulo
coboundaries, and linear maps on chains modulo coboundaries, give isomorphic modules. -/
noncomputable def equivHomCohomology :
    X.Cohomology R n ≃ₗ[R] ChainComplex.HomCohomology R (X.chainComplex (ModuleCat.of R R))
      (ModuleCat.of R R) n :=
  Submodule.Quotient.equiv _ _
    ((cochainEquivHom X R n).ofSubmodules _ _ (by
      ext φ
      rw [Submodule.mem_map_equiv, ← cochainEquivHom_mem_homCocycles_iff,
        LinearEquiv.apply_symm_apply]))
    (by
      ext φ
      rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_comap]
      refine (cochainEquivHom_mem_homCoboundaries_iff _).symm.trans ?_
      exact (congrArg (· ∈ _) (LinearEquiv.apply_symm_apply (cochainEquivHom X R n) φ.val)).to_iff)

variable {X n}

/-- The comparison is natural in the simplicial set. -/
theorem equivHomCohomology_map (f : X ⟶ Y) (a : Y.Cohomology R n) :
    equivHomCohomology X R n (map R f n a) =
      ChainComplex.HomCohomology.map R (chainComplexMap f (ModuleCat.of R R)) _ n
        (equivHomCohomology Y R n a) := by
  obtain ⟨c, rfl⟩ := mk_surjective n a
  exact congrArg Submodule.Quotient.mk (Subtype.ext (cochainEquivHom_cochainMap f c.val))

variable (X n)

/-- **The two definitions of simplicial cohomology agree**: `SSet.Cohomology`, defined with
functions on simplices, is isomorphic as an abelian group to `SSet.cohomology`, the homology of the
cochain complex `Hom(C(X; R), R)`. -/
noncomputable def addEquivCohomology :
    X.Cohomology R n ≃+ X.cohomology (ModuleCat.of R R) (ModuleCat.of R R) n :=
  (equivHomCohomology X R n).toAddEquiv.trans
    (ChainComplex.HomCohomology.addEquivHomology R (X.chainComplex (ModuleCat.of R R)) _ n)

variable {X n}

/-- The comparison `SSet.Cohomology.addEquivCohomology` is natural in the simplicial set. -/
theorem addEquivCohomology_map (f : X ⟶ Y) (a : Y.Cohomology R n) :
    addEquivCohomology X R n (map R f n a) =
      (cohomologyFunctor (ModuleCat.of R R) (ModuleCat.of R R) n).map f.op
        (addEquivCohomology Y R n a) :=
  (congrArg (ChainComplex.HomCohomology.addEquivHomology R _ _ n)
    (equivHomCohomology_map R f a)).trans
    (ChainComplex.HomCohomology.addEquivHomology_map R _ _)

end SSet.Cohomology
