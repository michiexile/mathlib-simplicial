/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialSet.CohomologyRing
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Universal coefficients over a field: cohomology is dual to homology

For a simplicial set `X` and a field `k`, evaluating cocycles on cycles gives a pairing
`Hⁿ(X; k) × Hₙ(X; k) → k`, and the induced map

  `Hⁿ(X; k) → Hom_k(Hₙ(X; k), k)`

is an isomorphism, natural in `X` (`SSet.cohomologyEquivDual`, `SSet.cohomologyToDual_map`).
Here `Hⁿ(X; k)` is the concrete cohomology `SSet.Cohomology X k n` of `CohomologyRing.lean`, and
`Hₙ(X; k)` is Mathlib's `SSet.homology X (ModuleCat.of k k) n`. This is the bridge between the
cochain side of this project and Mathlib's homology of simplicial sets, and it is what makes
persistent cohomology and persistent homology have the same barcode (`TDA/PersistentCohomology`).

## Proof

Write `C` for Mathlib's chain complex of `X`, with `Cₙ = ⨁_{X_n} k`.

1. *Cochains are functionals on chains.* A linear map `Cₙ → k` is determined by its values on
   the basis vectors, one per simplex, so `Hom_k(Cₙ, k) ≃ (X _⦋n⦌ → k)`
   (`SSet.chainsDualEquiv`). Under this, composing with the boundary `d : Cₙ₊₁ → Cₙ` is the
   coboundary `δ` (`SSet.chainsDualEquiv_comp_d`).
2. *Functionals on homology.* For a chain complex `C` of vector spaces, every functional on
   `Hₙ(C)` comes from a functional `φ` on `Cₙ` that vanishes on boundaries
   (`ChainComplex.homologyFunctional_surjective`), and the functional on `Hₙ(C)` induced by `φ`
   is zero exactly when `φ` vanishes on cycles. The first statement needs a field: a functional
   on the cycles extends to all chains.
3. *Injectivity.* A functional vanishing on the cycles `ker (d : Cₙ → Cₙ₋₁)` factors through `d`
   (`LinearMap.range_dualMap_eq_dualAnnihilator_ker`, again over a field), which says that the
   corresponding cocycle is a coboundary.

## Main declarations

* `ChainComplex.homologyFunctional`: the functional on `Hₙ(C)` induced by `φ : Cₙ → k` with
  `φ ∘ d = 0`, and `ChainComplex.homologyFunctional_surjective`.
* `SSet.chainsDualEquiv`: `Hom_k(Cₙ(X; k), k) ≃ₗ (X _⦋n⦌ → k)`.
* `SSet.cohomologyToDual`, `SSet.cohomologyToDual_bijective`, `SSet.cohomologyEquivDual`:
  the universal coefficient isomorphism `Hⁿ(X; k) ≃ₗ Hom_k(Hₙ(X; k), k)`.
* `SSet.cohomologyToDual_map`: naturality.
-/

@[expose] public section

open CategoryTheory Limits Simplicial Opposite

universe u

namespace ChainComplex

variable {k : Type u} [Field k] (C : ChainComplex (ModuleCat.{u} k) ℕ) (n : ℕ)

/-- The functional on `Hₙ(C)` induced by a functional `φ : Cₙ → k` that vanishes on boundaries.
On the class of a cycle `z` its value is `φ z` (`ChainComplex.homologyπ_homologyFunctional`). -/
noncomputable def homologyFunctional (φ : C.X n ⟶ ModuleCat.of k k)
    (hφ : C.d (n + 1) n ≫ φ = 0) : C.homology n ⟶ ModuleCat.of k k :=
  C.homologyι n ≫ C.descOpcycles φ (n + 1) (by simp) hφ

@[reassoc (attr := simp)]
theorem homologyπ_homologyFunctional (φ : C.X n ⟶ ModuleCat.of k k)
    (hφ : C.d (n + 1) n ≫ φ = 0) :
    C.homologyπ n ≫ C.homologyFunctional n φ hφ = C.iCycles n ≫ φ := by
  simp [homologyFunctional]

theorem homologyFunctional_eq_zero_iff (φ : C.X n ⟶ ModuleCat.of k k)
    (hφ : C.d (n + 1) n ≫ φ = 0) :
    C.homologyFunctional n φ hφ = 0 ↔ C.iCycles n ≫ φ = 0 := by
  rw [← homologyπ_homologyFunctional, ← cancel_epi (C.homologyπ n), comp_zero]

/-- Over a field, every functional on `Hₙ(C)` is induced by a functional on `Cₙ` vanishing on
boundaries: extend from cycles to chains by a left inverse of the inclusion of cycles. -/
theorem homologyFunctional_surjective (l : C.homology n ⟶ ModuleCat.of k k) :
    ∃ (φ : C.X n ⟶ ModuleCat.of k k) (hφ : C.d (n + 1) n ≫ φ = 0),
      C.homologyFunctional n φ hφ = l := by
  obtain ⟨r, hr⟩ := (C.iCycles n).hom.exists_leftInverse_of_injective
    (ModuleCat.ker_eq_bot_of_mono _)
  have hr' : C.iCycles n ≫ ModuleCat.ofHom r = 𝟙 _ := by
    ext x
    exact LinearMap.congr_fun hr x
  refine ⟨ModuleCat.ofHom r ≫ C.homologyπ n ≫ l, ?_, ?_⟩
  · rw [← C.toCycles_i (n + 1) n, Category.assoc, reassoc_of% hr', C.toCycles_comp_homologyπ_assoc,
      zero_comp]
  · rw [← cancel_epi (C.homologyπ n), homologyπ_homologyFunctional, reassoc_of% hr']

/-- A functional `φ` on `Cₙ` vanishes on the cycles (the image of `iCycles`) if it vanishes on
every element of `ker (d : Cₙ → Cₘ)`, where `m` is the next index. -/
theorem iCycles_comp_eq_zero_iff (m : ℕ) (hm : (ComplexShape.down ℕ).next n = m)
    (φ : C.X n ⟶ ModuleCat.of k k) :
    C.iCycles n ≫ φ = 0 ↔ ∀ x, (C.d n m).hom x = 0 → φ.hom x = 0 := by
  constructor
  · intro h x hx
    let s : ModuleCat.of k k ⟶ C.X n := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x)
    have hs : s ≫ C.d n m = 0 := by
      ext
      simp [s, hx]
    have := congrArg (fun f ↦ (C.liftCycles s m hm hs ≫ f).hom 1) h
    simpa [s] using this
  · intro h
    ext z
    refine h _ ?_
    exact congrArg (fun f ↦ f.hom z) (C.iCycles_d n m)

end ChainComplex

namespace SSet

section CommRing

variable {k : Type u} [CommRing k] (X : SSet.{u})

/-- The linear map on `n`-chains sending the basis vector of each simplex `x` to `c x`. -/
noncomputable def chainsDesc {n : ℕ} (c : X _⦋n⦌ → k) :
    (X.chainComplex (ModuleCat.of k k)).X n ⟶ ModuleCat.of k k :=
  Sigma.desc fun x : X _⦋n⦌ ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton k k (c x))

@[reassoc (attr := simp)]
theorem ι_chainsDesc {n : ℕ} (c : X _⦋n⦌ → k) (x : X _⦋n⦌) :
    X.ιChainComplex x ≫ X.chainsDesc c =
      ModuleCat.ofHom (LinearMap.toSpanSingleton k k (c x)) :=
  Sigma.ι_comp_desc _ _

/-- Functionals on the simplicial `n`-chains are functions on `n`-simplices: a functional `φ`
corresponds to the function `x ↦ φ(x)`, its values on the basis vectors. -/
noncomputable def chainsDualEquiv (n : ℕ) :
    Module.Dual k ((X.chainComplex (ModuleCat.of k k)).X n) ≃ₗ[k] (X _⦋n⦌ → k) where
  toFun φ x := φ ((X.ιChainComplex (R := ModuleCat.of k k) x).hom 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := (X.chainsDesc c).hom
  left_inv φ := by
    have : X.chainsDesc (fun x ↦ φ ((X.ιChainComplex (R := ModuleCat.of k k) x).hom 1)) =
        ModuleCat.ofHom φ := by
      refine chainComplex_hom_ext fun x ↦ ?_
      rw [ι_chainsDesc]
      ext1
      exact LinearMap.ext_ring (by simp)
    simp only [this, ModuleCat.hom_ofHom]
  right_inv c := by
    funext x
    change (X.ιChainComplex x ≫ X.chainsDesc c).hom 1 = c x
    simp

variable {X}

theorem chainsDualEquiv_apply {n : ℕ}
    (φ : Module.Dual k ((X.chainComplex (ModuleCat.of k k)).X n)) (x : X _⦋n⦌) :
    X.chainsDualEquiv n φ x = φ ((X.ιChainComplex (R := ModuleCat.of k k) x).hom 1) := rfl

/-- Composing a functional with the boundary map is the coboundary of the corresponding
cochain. -/
theorem chainsDualEquiv_comp_d {n : ℕ}
    (φ : Module.Dual k ((X.chainComplex (ModuleCat.of k k)).X n)) :
    X.chainsDualEquiv (n + 1) (φ ∘ₗ ((X.chainComplex (ModuleCat.of k k)).d (n + 1) n).hom) =
      X.coboundary k n (X.chainsDualEquiv n φ) := by
  ext x
  simp only [chainsDualEquiv_apply, coboundary_apply, LinearMap.comp_apply]
  rw [← ModuleCat.comp_apply, ιChainComplex_d]
  simp [ModuleCat.hom_sum, Finset.sum_apply, zsmul_eq_mul]

/-- Pulling back cochains corresponds to composing functionals with the induced chain map. -/
theorem chainsDualEquiv_comp_chainComplexMap {Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ}
    (φ : Module.Dual k ((Y.chainComplex (ModuleCat.of k k)).X n)) :
    X.chainsDualEquiv n (φ ∘ₗ ((chainComplexMap f (ModuleCat.of k k)).f n).hom) =
      cochainMap k f n (Y.chainsDualEquiv n φ) := by
  ext x
  simp only [chainsDualEquiv_apply, cochainMap_apply, LinearMap.comp_apply]
  rw [← ModuleCat.comp_apply, ι_chainComplexMap_f]

/-- The functional on `n`-chains corresponding to an `n`-cochain, as a morphism. -/
noncomputable abbrev cochainFunctional {n : ℕ} (c : X _⦋n⦌ → k) :
    (X.chainComplex (ModuleCat.of k k)).X n ⟶ ModuleCat.of k k :=
  ModuleCat.ofHom ((X.chainsDualEquiv n).symm c)

theorem d_comp_cochainFunctional {n : ℕ} (c : X _⦋n⦌ → k) :
    (X.chainComplex (ModuleCat.of k k)).d (n + 1) n ≫ cochainFunctional c =
      cochainFunctional (X.coboundary k n c) := by
  ext1
  apply (X.chainsDualEquiv (n + 1)).injective
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearEquiv.apply_symm_apply]
  rw [chainsDualEquiv_comp_d, LinearEquiv.apply_symm_apply]

theorem cochainFunctional_eq_zero_iff {n : ℕ} (c : X _⦋n⦌ → k) :
    cochainFunctional c = 0 ↔ c = 0 := by
  constructor
  · intro h
    have := congrArg (fun f ↦ X.chainsDualEquiv n f.hom) h
    simpa using this
  · rintro rfl
    ext1
    simp

end CommRing

variable {k : Type u} [Field k] {X : SSet.{u}}

/-- The functional on `Hₙ(X; k)` induced by a cocycle, as a morphism: the class of a cycle `z`
goes to `c(z)`. -/
noncomputable def cocycleFunctional {n : ℕ} (c : X.cocycles k n) :
    SSet.homology X (ModuleCat.of k k) n ⟶ ModuleCat.of k k :=
  (X.chainComplex (ModuleCat.of k k)).homologyFunctional n (cochainFunctional c.val)
    (by rw [d_comp_cochainFunctional, c.property]; ext1; simp)

@[reassoc]
theorem homologyπ_cocycleFunctional {n : ℕ} (c : X.cocycles k n) :
    HomologicalComplex.homologyπ (X.chainComplex (ModuleCat.of k k)) n ≫ cocycleFunctional c =
      HomologicalComplex.iCycles (X.chainComplex (ModuleCat.of k k)) n ≫
        cochainFunctional c.val :=
  ChainComplex.homologyπ_homologyFunctional _ _ _ _

/-- The pairing of a cocycle with homology: the functional on `Hₙ(X; k)` induced by a cocycle. -/
noncomputable def cocycleToDual (n : ℕ) :
    X.cocycles k n →ₗ[k]
      Module.Dual k (SSet.homology X (ModuleCat.of k k) n : ModuleCat.{u} k) where
  toFun c := (cocycleFunctional c).hom
  map_add' c c' := by
    rw [← ModuleCat.hom_add]
    congr 1
    rw [← cancel_epi (HomologicalComplex.homologyπ (X.chainComplex (ModuleCat.of k k)) n),
      Preadditive.comp_add]
    simp only [homologyπ_cocycleFunctional, ← Preadditive.comp_add]
    congr 1
    ext1
    simp
  map_smul' a c := by
    rw [RingHom.id_apply, ← ModuleCat.hom_smul]
    congr 1
    rw [← cancel_epi (HomologicalComplex.homologyπ (X.chainComplex (ModuleCat.of k k)) n),
      Linear.comp_smul]
    simp only [homologyπ_cocycleFunctional, ← Linear.comp_smul]
    congr 1
    ext1
    simp

@[simp]
theorem cocycleToDual_apply {n : ℕ} (c : X.cocycles k n) :
    cocycleToDual n c = (cocycleFunctional c).hom := rfl

theorem cocycleToDual_eq_zero_iff {n : ℕ} (c : X.cocycles k n) :
    cocycleToDual n c = 0 ↔ (c : X _⦋n⦌ → k) ∈ X.coboundaries k n := by
  have key : cocycleToDual n c = 0 ↔
      HomologicalComplex.iCycles (X.chainComplex (ModuleCat.of k k)) n ≫
        cochainFunctional c.val = 0 := by
    rw [← ChainComplex.homologyFunctional_eq_zero_iff]
    exact ⟨fun h ↦ by ext1; exact h, fun h ↦ congrArg ModuleCat.Hom.hom h⟩
  rw [key]
  cases n with
  | zero =>
    rw [ChainComplex.iCycles_comp_eq_zero_iff _ 0 0 (by simp), coboundaries_zero,
      Submodule.mem_bot, ← cochainFunctional_eq_zero_iff]
    have hd : (X.chainComplex (ModuleCat.of k k)).d 0 0 = 0 :=
      (X.chainComplex (ModuleCat.of k k)).shape _ _ (by simp)
    simp only [hd, ModuleCat.hom_zero, LinearMap.zero_apply, forall_const]
    exact ⟨fun h ↦ by ext1; ext x; exact h x, fun h x ↦ by rw [h]; rfl⟩
  | succ m =>
    rw [ChainComplex.iCycles_comp_eq_zero_iff _ (m + 1) m (by simp)]
    constructor
    · intro h
      have hmem : ((X.chainsDualEquiv (m + 1)).symm c.val) ∈
          (LinearMap.ker ((X.chainComplex (ModuleCat.of k k)).d (m + 1) m).hom).dualAnnihilator :=
        (Submodule.mem_dualAnnihilator _).2 fun x hx ↦ h x hx
      rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
      obtain ⟨ψ, hψ⟩ := hmem
      refine ⟨X.chainsDualEquiv m ψ, ?_⟩
      have hψ' : ψ ∘ₗ ((X.chainComplex (ModuleCat.of k k)).d (m + 1) m).hom =
          (X.chainsDualEquiv (m + 1)).symm c.val := hψ
      rw [← chainsDualEquiv_comp_d, hψ', LinearEquiv.apply_symm_apply]
    · rintro ⟨b, hb⟩ x hx
      have : (X.chainsDualEquiv (m + 1)).symm c.val =
          ((X.chainsDualEquiv m).symm b) ∘ₗ
            ((X.chainComplex (ModuleCat.of k k)).d (m + 1) m).hom := by
        apply (X.chainsDualEquiv (m + 1)).injective
        rw [chainsDualEquiv_comp_d, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
          hb]
      change ((X.chainsDualEquiv (m + 1)).symm c.val) x = 0
      rw [this, LinearMap.comp_apply, hx, map_zero]

variable (X k) in
/-- The universal coefficient map `Hⁿ(X; k) → Hom_k(Hₙ(X; k), k)`: a cocycle `c` sends the class
of a cycle `z` to `c(z)`. -/
noncomputable def cohomologyToDual (n : ℕ) :
    X.Cohomology k n →ₗ[k] Module.Dual k (SSet.homology X (ModuleCat.of k k) n : ModuleCat.{u} k) :=
  Submodule.liftQ _ (cocycleToDual n) fun c hc ↦ (cocycleToDual_eq_zero_iff c).2 hc

@[simp]
theorem cohomologyToDual_mk {n : ℕ} (c : X.cocycles k n) :
    X.cohomologyToDual k n (Cohomology.mk X k n c) = cocycleToDual n c := rfl

variable (k) in
/-- **Universal coefficients over a field**: the map `Hⁿ(X; k) → Hom_k(Hₙ(X; k), k)` is
bijective. -/
theorem cohomologyToDual_bijective (n : ℕ) : Function.Bijective (X.cohomologyToDual k n) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    obtain ⟨c, rfl⟩ := Cohomology.mk_surjective n a
    rw [Cohomology.mk_eq_zero_iff, ← cocycleToDual_eq_zero_iff]
    exact ha
  · intro l
    obtain ⟨φ, hφ, h⟩ := (X.chainComplex (ModuleCat.of k k)).homologyFunctional_surjective n
      (ModuleCat.ofHom l)
    have hc : X.chainsDualEquiv n φ.hom ∈ X.cocycles k n := by
      rw [mem_cocycles, ← chainsDualEquiv_comp_d, ← ModuleCat.hom_comp, hφ, ModuleCat.hom_zero,
        map_zero]
    refine ⟨Cohomology.mk X k n ⟨_, hc⟩, ?_⟩
    rw [cohomologyToDual_mk]
    have : cochainFunctional (X.chainsDualEquiv n φ.hom) = φ := by
      ext1
      simp
    rw [cocycleToDual_apply, cocycleFunctional]
    simp_rw [this, h]
    rfl

variable (X k) in
/-- **Universal coefficients over a field**: `Hⁿ(X; k) ≃ₗ Hom_k(Hₙ(X; k), k)`. -/
noncomputable def cohomologyEquivDual (n : ℕ) :
    X.Cohomology k n ≃ₗ[k] Module.Dual k (SSet.homology X (ModuleCat.of k k) n : ModuleCat.{u} k) :=
  LinearEquiv.ofBijective _ (X.cohomologyToDual_bijective k n)

@[simp]
theorem cohomologyEquivDual_apply {n : ℕ} (a : X.Cohomology k n) :
    X.cohomologyEquivDual k n a = X.cohomologyToDual k n a := rfl

/-- **Naturality** of the universal coefficient map: for `f : X ⟶ Y`, the pairing of the
pulled-back class `f^* a` with `z` is the pairing of `a` with `f_* z`. -/
theorem cohomologyToDual_map {Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ} (a : Y.Cohomology k n) :
    X.cohomologyToDual k n (Cohomology.map k f n a) =
      (Y.cohomologyToDual k n a) ∘ₗ (SSet.homologyMap f (ModuleCat.of k k) n).hom := by
  obtain ⟨c, rfl⟩ := Cohomology.mk_surjective n a
  rw [Cohomology.map_mk, cohomologyToDual_mk, cohomologyToDual_mk]
  let c' : X.cocycles k n :=
      ⟨cochainMap k f n c.val, Cohomology.cochainMap_mem_cocycles f c.property⟩
  suffices H : cocycleFunctional c' =
      SSet.homologyMap f (ModuleCat.of k k) n ≫ cocycleFunctional c from
    congrArg ModuleCat.Hom.hom H
  rw [← cancel_epi (HomologicalComplex.homologyπ (X.chainComplex (ModuleCat.of k k)) n),
    homologyπ_cocycleFunctional, SSet.homologyMap, HomologicalComplex.homologyπ_naturality_assoc,
    homologyπ_cocycleFunctional, HomologicalComplex.cyclesMap_i_assoc]
  congr 1
  ext1
  apply (X.chainsDualEquiv n).injective
  simp only [c', ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearEquiv.apply_symm_apply]
  rw [chainsDualEquiv_comp_chainComplexMap, LinearEquiv.apply_symm_apply]

end SSet
