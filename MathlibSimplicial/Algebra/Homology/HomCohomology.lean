/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialSet.UniversalCoefficient
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Cohomology of a chain complex, element by element

For a chain complex `C` of `R`-modules, its cohomology with coefficients in an `R`-module `M` is
computed from the modules `Hom_R(Cₙ, M)`:

* an `n`-cocycle is a map `φ : Cₙ ⟶ M` with `d ≫ φ = 0`;
* an `n`-coboundary is a map of the form `d ≫ ψ` with `ψ : Cₙ₋₁ ⟶ M`;
* `ChainComplex.HomCohomology R C M n` is the quotient module.

For the chains of a simplicial set and `M = R` this is `SSet.Cohomology` (functions on simplices).
The version here also applies to complexes that do not have simplices as a basis, such as the
relative chains of a pair, and the statements that only use linear algebra become shorter.

The definition only uses that maps `Cₙ ⟶ M` can be added and multiplied by elements of `R`. So we
allow `C` and `M` to live in any `R`-linear category, not only in `ModuleCat R`. The other example
we need is the category of persistence modules, where `C` is the chain complex of a filtration and
`M` plays the role of the graded module `k[t]` (`TDA/GlobalDuality.lean`).

Over a field, cohomology with coefficients in `k` is the dual of homology
(`ChainComplex.homCohomologyEquivDual`), naturally in `C`
(`ChainComplex.homCohomologyToDual_map`).

## Implementation notes

The degree below `n` is written `(ComplexShape.down ℕ).next n`. It is `n - 1` for `n > 0`, and in
degree `0` the differential `C.d 0 _` is zero, so no case distinction is needed to say that there
are no coboundaries in degree `0`.

Cochains are morphisms `C.X n ⟶ M` and not bare linear maps. The class `CategoryTheory.Linear R 𝒞`
says that these morphisms form an `R`-module and that composition is bilinear; precomposition with
a fixed morphism is then the linear map `CategoryTheory.Linear.leftComp`.

## Main declarations

* `ChainComplex.homCocycles`, `ChainComplex.homCoboundaries`, `ChainComplex.HomCohomology`.
* `ChainComplex.HomCohomology.map`, `ChainComplex.HomCohomology.mapCoeff`: functoriality in the
  complex and in the coefficients.
* `ChainComplex.HomCohomology.map_eq_of_homotopy`,
  `ChainComplex.HomCohomology.equivOfHomotopyEquiv`: homotopy invariance.
* `ChainComplex.HomCohomology.congr`: compatible isomorphisms of cochain modules induce an
  isomorphism on cohomology.
* `ChainComplex.homCohomologyEquivDual`: over a field, `Hⁿ(C; k) ≃ Hom_k(Hₙ(C), k)`.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace ChainComplex

section CommRing

variable {𝒞 : Type w} [Category.{v} 𝒞] [Preadditive 𝒞] (R : Type u) [CommRing R] [Linear R 𝒞]
  (C C' C'' : ChainComplex 𝒞 ℕ) (M M' : 𝒞) (n : ℕ)

/-- The `n`-cocycles of `C` with values in `M`: maps on `Cₙ` that vanish on boundaries. -/
noncomputable def homCocycles : Submodule R (C.X n ⟶ M) :=
  LinearMap.ker (Linear.leftComp R M (C.d (n + 1) n))

/-- The `n`-coboundaries of `C` with values in `M`: maps on `Cₙ` that factor through `d`. -/
noncomputable def homCoboundaries : Submodule R (C.X n ⟶ M) :=
  LinearMap.range (Linear.leftComp R M (C.d n ((ComplexShape.down ℕ).next n)))

variable {R C M n} in
theorem mem_homCocycles {φ : C.X n ⟶ M} :
    φ ∈ C.homCocycles R M n ↔ C.d (n + 1) n ≫ φ = 0 := Iff.rfl

variable {R C M n} in
theorem mem_homCoboundaries {φ : C.X n ⟶ M} :
    φ ∈ C.homCoboundaries R M n ↔ ∃ ψ, C.d n ((ComplexShape.down ℕ).next n) ≫ ψ = φ := Iff.rfl

variable {R C M n} in
/-- Coboundaries, with the lower degree `j` given separately. -/
theorem mem_homCoboundaries_iff {j : ℕ} (hj : (ComplexShape.down ℕ).next n = j) {φ : C.X n ⟶ M} :
    φ ∈ C.homCoboundaries R M n ↔ ∃ ψ, C.d n j ≫ ψ = φ := by
  subst hj
  rfl

variable {R C M} in
/-- There are no nonzero coboundaries in degree `0`. -/
theorem mem_homCoboundaries_zero {φ : C.X 0 ⟶ M} : φ ∈ C.homCoboundaries R M 0 ↔ φ = 0 := by
  rw [mem_homCoboundaries_iff ChainComplex.next_nat_zero, C.shape 0 0 (by simp)]
  simp only [Limits.zero_comp, eq_comm, exists_const]

theorem homCoboundaries_le_homCocycles : C.homCoboundaries R M n ≤ C.homCocycles R M n := by
  rintro _ ⟨ψ, rfl⟩
  rw [mem_homCocycles, Linear.leftComp_apply, C.d_comp_d_assoc, Limits.zero_comp]

/-- The cohomology of the chain complex `C` with coefficients in `M`: cocycles modulo
coboundaries. -/
abbrev HomCohomology : Type v :=
  C.homCocycles R M n ⧸ (C.homCoboundaries R M n).comap (C.homCocycles R M n).subtype

namespace HomCohomology

variable {C C' C'' M M' n}

/-- The class of a cocycle. -/
noncomputable def mk (φ : C.X n ⟶ M) (hφ : C.d (n + 1) n ≫ φ = 0) : HomCohomology R C M n :=
  Submodule.Quotient.mk ⟨φ, hφ⟩

theorem mk_surjective (a : HomCohomology R C M n) : ∃ φ hφ, mk R φ hφ = a := by
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact ⟨φ, hφ, rfl⟩

theorem mk_eq_mk_iff {φ ψ : C.X n ⟶ M} {hφ : C.d (n + 1) n ≫ φ = 0}
    {hψ : C.d (n + 1) n ≫ ψ = 0} : mk R φ hφ = mk R ψ hψ ↔ φ - ψ ∈ C.homCoboundaries R M n :=
  Submodule.Quotient.eq _

theorem comp_mem_homCocycles (f : C ⟶ C') {φ : C'.X n ⟶ M} (hφ : φ ∈ C'.homCocycles R M n) :
    Linear.leftComp R M (f.f n) φ ∈ C.homCocycles R M n := by
  rw [mem_homCocycles] at hφ ⊢
  rw [Linear.leftComp_apply, ← f.comm_assoc, hφ, Limits.comp_zero]

theorem comp_mem_homCoboundaries (f : C ⟶ C') {φ : C'.X n ⟶ M}
    (hφ : φ ∈ C'.homCoboundaries R M n) :
    Linear.leftComp R M (f.f n) φ ∈ C.homCoboundaries R M n := by
  obtain ⟨ψ, rfl⟩ := hφ
  exact ⟨f.f _ ≫ ψ, by simp⟩

theorem d_comp_f_comp_eq_zero (f : C ⟶ C') {φ : C'.X n ⟶ M} (hφ : C'.d (n + 1) n ≫ φ = 0) :
    C.d (n + 1) n ≫ f.f n ≫ φ = 0 := by
  rw [← f.comm_assoc, hφ, Limits.comp_zero]

/-- The map on cohomology induced by a chain map: precompose cochains with it. It reverses the
direction. -/
noncomputable def map (f : C ⟶ C') (M : 𝒞) (n : ℕ) :
    HomCohomology R C' M n →ₗ[R] HomCohomology R C M n :=
  Submodule.mapQ _ _ ((Linear.leftComp R M (f.f n)).restrict fun _ ↦ comp_mem_homCocycles R f)
    fun _ hφ ↦ comp_mem_homCoboundaries R f hφ

theorem map_mk (f : C ⟶ C') (φ : C'.X n ⟶ M) (hφ : C'.d (n + 1) n ≫ φ = 0) :
    map R f M n (mk R φ hφ) = mk R (f.f n ≫ φ) (d_comp_f_comp_eq_zero f hφ) := rfl

theorem map_id : map R (𝟙 C) M n = LinearMap.id := by
  ext a
  obtain ⟨φ, hφ, h⟩ := mk_surjective R (Submodule.Quotient.mk a)
  change map R (𝟙 C) M n (Submodule.Quotient.mk a) = Submodule.Quotient.mk a
  rw [← h, map_mk]
  congr 1
  simp

theorem map_comp (f : C ⟶ C') (g : C' ⟶ C'') : map R (f ≫ g) M n = map R f M n ∘ₗ map R g M n := by
  refine LinearMap.ext fun a ↦ ?_
  obtain ⟨φ, hφ, rfl⟩ := mk_surjective _ a
  rw [LinearMap.comp_apply, map_mk, map_mk, map_mk]
  congr 1
  simp

/-- Chain homotopic maps induce the same map on cohomology. If `f - g = d h + h d` and `φ` is a
cocycle, then `f ≫ φ - g ≫ φ` is `d ≫ (h ≫ φ)`, because `h d ≫ φ = 0`. -/
theorem map_eq_of_homotopy {f g : C ⟶ C'} (h : Homotopy f g) (M : 𝒞) (n : ℕ) :
    map R f M n = map R g M n := by
  refine LinearMap.ext fun a ↦ ?_
  obtain ⟨φ, hφ, rfl⟩ := mk_surjective R a
  rw [map_mk, map_mk, mk_eq_mk_iff, mem_homCoboundaries]
  refine ⟨h.hom ((ComplexShape.down ℕ).next n) n ≫ φ, ?_⟩
  have hprev : (ComplexShape.down ℕ).prev n = n + 1 := (ComplexShape.down ℕ).prev_eq' rfl
  have h₂ : prevD n h.hom ≫ φ = 0 := by
    rw [prevD_eq h.hom (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl), Category.assoc, hφ,
      Limits.comp_zero]
  rw [h.comm n, Preadditive.add_comp, Preadditive.add_comp, h₂, add_zero, add_sub_cancel_right]
  exact (Category.assoc _ _ _).symm

/-- A chain homotopy equivalence induces an isomorphism on cohomology, with any coefficients. -/
noncomputable def equivOfHomotopyEquiv (e : HomotopyEquiv C C') (M : 𝒞) (n : ℕ) :
    HomCohomology R C' M n ≃ₗ[R] HomCohomology R C M n :=
  LinearEquiv.ofLinearMap (map R e.hom M n) (map R e.inv M n)
    (by rw [← map_comp, map_eq_of_homotopy R e.homotopyHomInvId, map_id])
    (by rw [← map_comp, map_eq_of_homotopy R e.homotopyInvHomId, map_id])

@[simp]
theorem equivOfHomotopyEquiv_apply (e : HomotopyEquiv C C') (a : HomCohomology R C' M n) :
    equivOfHomotopyEquiv R e M n a = map R e.hom M n a := rfl

/-- A map `g : M ⟶ M'` of coefficients induces a map on cohomology, in the same direction. -/
noncomputable def mapCoeff (g : M ⟶ M') : HomCohomology R C M n →ₗ[R] HomCohomology R C M' n :=
  Submodule.mapQ _ _ ((Linear.rightComp R (C.X n) g).restrict fun φ hφ ↦ by
      rw [mem_homCocycles] at hφ ⊢
      rw [Linear.rightComp_apply, reassoc_of% hφ, Limits.zero_comp])
    fun φ ⟨ψ, hψ⟩ ↦ ⟨ψ ≫ g, by
      rw [Linear.leftComp_apply, ← Category.assoc]
      exact congrArg (· ≫ g) hψ⟩

theorem mapCoeff_mk (g : M ⟶ M') (φ : C.X n ⟶ M) (hφ : C.d (n + 1) n ≫ φ = 0) :
    mapCoeff R g (mk R φ hφ) =
      mk R (φ ≫ g) (by rw [reassoc_of% hφ, Limits.zero_comp]) := rfl

section Congr

variable {𝒟 : Type*} [Category* 𝒟] [Preadditive 𝒟] [Linear R 𝒟]
  {D : ChainComplex 𝒟 ℕ} {N : 𝒟}

/-- Linear maps from the cochains of `C` to those of `D` that commute with the differentials induce
a map on cohomology. The two complexes and the coefficients may live in different categories. -/
noncomputable def mapOfComm (e : ∀ n, (C.X n ⟶ M) →ₗ[R] (D.X n ⟶ N))
    (he : ∀ m n (φ : C.X n ⟶ M), e m (C.d m n ≫ φ) = D.d m n ≫ e n φ) (n : ℕ) :
    HomCohomology R C M n →ₗ[R] HomCohomology R D N n :=
  Submodule.mapQ _ _ ((e n).restrict fun φ hφ ↦ by
      rw [mem_homCocycles] at hφ ⊢
      rw [← he, hφ, map_zero])
    fun φ ⟨ψ, hψ⟩ ↦ ⟨e _ ψ, (he _ _ ψ).symm.trans (congrArg (e n) hψ)⟩

theorem mapOfComm_mk (e : ∀ n, (C.X n ⟶ M) →ₗ[R] (D.X n ⟶ N))
    (he : ∀ m n (φ : C.X n ⟶ M), e m (C.d m n ≫ φ) = D.d m n ≫ e n φ) (φ : C.X n ⟶ M)
    (hφ : C.d (n + 1) n ≫ φ = 0) :
    mapOfComm R e he n (mk R φ hφ) = mk R (e n φ) (by rw [← he, hφ, map_zero]) := rfl

/-- Linear isomorphisms between the cochains of `C` and those of `D` that commute with the
differentials induce an isomorphism on cohomology. -/
noncomputable def congr (e : ∀ n, (C.X n ⟶ M) ≃ₗ[R] (D.X n ⟶ N))
    (he : ∀ m n (φ : C.X n ⟶ M), e m (C.d m n ≫ φ) = D.d m n ≫ e n φ) (n : ℕ) :
    HomCohomology R C M n ≃ₗ[R] HomCohomology R D N n :=
  LinearEquiv.ofLinearMap (mapOfComm R (fun n ↦ (e n).toLinearMap) he n)
    (mapOfComm R (fun n ↦ (e n).symm.toLinearMap)
      (fun m n φ ↦ (e m).injective (by simp [he])) n)
    (LinearMap.ext fun a ↦ by
      obtain ⟨φ, hφ, rfl⟩ := mk_surjective _ a
      simp [mapOfComm_mk])
    (LinearMap.ext fun a ↦ by
      obtain ⟨φ, hφ, rfl⟩ := mk_surjective _ a
      simp [mapOfComm_mk])

theorem congr_mk (e : ∀ n, (C.X n ⟶ M) ≃ₗ[R] (D.X n ⟶ N))
    (he : ∀ m n (φ : C.X n ⟶ M), e m (C.d m n ≫ φ) = D.d m n ≫ e n φ) (φ : C.X n ⟶ M)
    (hφ : C.d (n + 1) n ≫ φ = 0) :
    congr R e he n (mk R φ hφ) = mk R (e n φ) (by rw [← he, hφ, map_zero]) := rfl

end Congr

end HomCohomology

end CommRing

section Field

variable {k : Type u} [Field k] (C C' : ChainComplex (ModuleCat.{u} k) ℕ) (n : ℕ)

theorem homologyFunctional_add {φ ψ : C.X n ⟶ ModuleCat.of k k} (hφ : C.d (n + 1) n ≫ φ = 0)
    (hψ : C.d (n + 1) n ≫ ψ = 0) :
    C.homologyFunctional n (φ + ψ) (by rw [Preadditive.comp_add, hφ, hψ, add_zero]) =
      C.homologyFunctional n φ hφ + C.homologyFunctional n ψ hψ := by
  rw [← cancel_epi (C.homologyπ n), Preadditive.comp_add]
  simp only [homologyπ_homologyFunctional, Preadditive.comp_add]

theorem homologyFunctional_smul (a : k) {φ : C.X n ⟶ ModuleCat.of k k}
    (hφ : C.d (n + 1) n ≫ φ = 0) :
    C.homologyFunctional n (a • φ) (by rw [Linear.comp_smul, hφ, smul_zero]) =
      a • C.homologyFunctional n φ hφ := by
  rw [← cancel_epi (C.homologyπ n), Linear.comp_smul]
  simp only [homologyπ_homologyFunctional, Linear.comp_smul]

/-- The pairing of cocycles with homology: `φ` sends the class of a cycle `z` to `φ z`. -/
noncomputable def homCocyclesToDual :
    C.homCocycles k (ModuleCat.of k k) n →ₗ[k] Module.Dual k (C.homology n) where
  toFun φ := (C.homologyFunctional n φ.val φ.property).hom
  map_add' φ ψ := congrArg ModuleCat.Hom.hom (C.homologyFunctional_add n φ.property ψ.property)
  map_smul' a φ := congrArg ModuleCat.Hom.hom (C.homologyFunctional_smul n a φ.property)

theorem homCocyclesToDual_eq_zero_iff (φ : C.homCocycles k (ModuleCat.of k k) n) :
    C.homCocyclesToDual n φ = 0 ↔ φ.val ∈ C.homCoboundaries k (ModuleCat.of k k) n := by
  have key : C.homCocyclesToDual n φ = 0 ↔ C.iCycles n ≫ φ.val = 0 := by
    rw [← C.homologyFunctional_eq_zero_iff n _ φ.property]
    exact ⟨fun h ↦ by ext1; exact h, fun h ↦ congrArg ModuleCat.Hom.hom h⟩
  have key' : φ.val ∈ C.homCoboundaries k (ModuleCat.of k k) n ↔
      φ.val.hom ∈ LinearMap.range (C.d n ((ComplexShape.down ℕ).next n)).hom.dualMap :=
    ⟨fun ⟨ψ, hψ⟩ ↦ ⟨ψ.hom, congrArg ModuleCat.Hom.hom hψ⟩,
      fun ⟨ψ, hψ⟩ ↦ ⟨ModuleCat.ofHom ψ, by ext1; exact hψ⟩⟩
  rw [key, key', C.iCycles_comp_eq_zero_iff n _ rfl,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
  rfl

/-- The universal coefficient map `Hⁿ(C; k) → Hom_k(Hₙ(C), k)`. -/
noncomputable def homCohomologyToDual :
    HomCohomology k C (ModuleCat.of k k) n →ₗ[k] Module.Dual k (C.homology n) :=
  Submodule.liftQ _ (C.homCocyclesToDual n)
    fun φ hφ ↦ (C.homCocyclesToDual_eq_zero_iff n φ).2 hφ

theorem homCohomologyToDual_bijective : Function.Bijective (homCohomologyToDual C n) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    exact (Submodule.Quotient.mk_eq_zero _).2 ((C.homCocyclesToDual_eq_zero_iff n φ).1 ha)
  · intro l
    obtain ⟨φ, hφ, h⟩ := C.homologyFunctional_surjective n (ModuleCat.ofHom l)
    exact ⟨HomCohomology.mk k φ hφ, congrArg ModuleCat.Hom.hom h⟩

/-- **Universal coefficients over a field**, for a chain complex of vector spaces:
`Hⁿ(C; k) ≃ Hom_k(Hₙ(C), k)`. -/
noncomputable def homCohomologyEquivDual :
    HomCohomology k C (ModuleCat.of k k) n ≃ₗ[k] Module.Dual k (C.homology n) :=
  LinearEquiv.ofBijective _ (homCohomologyToDual_bijective C n)

variable {C C'}

/-- **Naturality** of the universal coefficient map. -/
theorem homCohomologyToDual_map (f : C ⟶ C') (a : HomCohomology k C' (ModuleCat.of k k) n) :
    homCohomologyToDual C n (HomCohomology.map k f _ n a) =
      homCohomologyToDual C' n a ∘ₗ (HomologicalComplex.homologyMap f n).hom := by
  obtain ⟨φ, hφ, rfl⟩ := HomCohomology.mk_surjective _ a
  suffices H : C.homologyFunctional n (f.f n ≫ φ) (HomCohomology.d_comp_f_comp_eq_zero f hφ) =
      HomologicalComplex.homologyMap f n ≫ C'.homologyFunctional n φ hφ from
    congrArg ModuleCat.Hom.hom H
  rw [← cancel_epi (C.homologyπ n), homologyπ_homologyFunctional,
    HomologicalComplex.homologyπ_naturality_assoc, homologyπ_homologyFunctional,
    HomologicalComplex.cyclesMap_i_assoc]

end Field

end ChainComplex
