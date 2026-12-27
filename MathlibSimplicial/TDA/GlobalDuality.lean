/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.TDA.RelativeCohomology
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Global duality: maps into `k[t]` compute relative cohomology

A persistence module over `ℕ` is a graded module over the polynomial ring `k[t]`, where `t` acts by
the structure maps. So there are two ways to dualize it: vector space by vector space, with
`Hom_k(-, k)`, or as a module, with `Hom_{k[t]}(-, k[t])`. The first gives absolute cohomology
(`PersistentCohomology.lean`). This file shows that the second gives **relative** cohomology. It is
the "global" duality of de Silva, Morozov and Vejdemo-Johansson, *Dualities in persistent
(co)homology* (2011).

## The role of `k[t]` for a general index order

We keep the index set `T` an arbitrary linear order and work with persistence modules
`T ⥤ ModuleCat k` instead of graded `k[t]`-modules. The replacement for `k[t]`, with its generator
moved to degree `s`, is the **free persistence module** `PersistenceModule.free k s`: it is `k` from
time `s` on and `0` before. For `T = ℤ` this is `k[t]` shifted by `s`, and a homogeneous element
of `Hom_{k[t]}(V, k[t])` is a morphism `V ⟶ free k s` for some `s`. So the family

  `s ↦ Hom(V, free k s)`

is the module `Hom_{k[t]}(V, k[t])`, written degree by degree. For `s' ≤ s` there is an inclusion
`free k s ⟶ free k s'` (multiplication by a power of `t`), so the family is a persistence module
over the order dual `Tᵒᵈ`.

## The theorem

Let `F` be a filtration inside `A` with `F t₁ = A` for some `t₁`. Its chains form a complex
`filteredChains k F` of persistence modules, and in degree `n` a morphism `Cₙ(F) ⟶ free k s` is the
same as a cochain on `A` that vanishes on all simplices that are born before `s`
(`PreAbstractSimplicialComplex.relativeCochainEquiv`). Therefore

  `Hⁿ(Hom(C(F), free k s)) ≃ Hⁿ(A, F_{<s}; k)`, where `F_{<s} = ⋃_{t < s} F t`,

naturally in `s` (`PreAbstractSimplicialComplex.globalDualityEquiv`,
`PreAbstractSimplicialComplex.globalDualityEquiv_map`). Over a field this determines the barcode
(`PreAbstractSimplicialComplex.barcode_globalCohomology`).

The strict inequality `t < s` cannot be avoided: `free k s` is already nonzero at time `s`, so a
simplex born exactly at `s` can be sent to the generator. Its effect is that half-open bars
`[b, d)` turn into bars `(b, d]`.

`GlobalDualityExt.lean` explains, one bar at a time, why the bounded bars move up by one degree.

## Main declarations

* `PersistenceModule.free`, `PersistenceModule.homQuotientToFree_bijective`.
* `PreAbstractSimplicialComplex.openFiltration`: the filtration `s ↦ F_{<s}`.
* `PreAbstractSimplicialComplex.filteredChains`: chains of a filtration as a complex of
  persistence modules.
* `PreAbstractSimplicialComplex.globalCohomology`: `s ↦ Hⁿ(Hom(C(F), free k s))`.
* `PreAbstractSimplicialComplex.globalDualityEquiv`,
  `PreAbstractSimplicialComplex.barcode_globalCohomology`.
-/

@[expose] public section

open CategoryTheory Limits Opposite Simplicial

universe u v w

namespace PersistenceModule

variable (k : Type u) [CommRing k] {T : Type w}

/-- All of `k` if `s ≤ t`, and `0` otherwise. -/
def freeSubmodule [LE T] (s t : T) : Submodule k k where
  carrier := {c | ¬ s ≤ t → c = 0}
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  zero_mem' _ := rfl
  smul_mem' a _ hb h := by rw [hb h, smul_zero]

variable [Preorder T]

theorem freeSubmodule_mono (s : T) {t t' : T} (h : t ≤ t') :
    freeSubmodule k s t ≤ freeSubmodule k s t' :=
  fun _ hc hs ↦ hc fun h' ↦ hs (h'.trans h)

theorem freeSubmodule_anti {s s' : T} (h : s' ≤ s) (t : T) :
    freeSubmodule k s t ≤ freeSubmodule k s' t :=
  fun _ hc hs ↦ hc fun h' ↦ hs (h.trans h')

/-- The **free persistence module** with one generator, born at `s`: it is `k` from time `s` on
and `0` before. -/
@[simps]
def free (s : T) : T ⥤ ModuleCat.{u} k where
  obj t := ModuleCat.of k (freeSubmodule k s t)
  map h := ModuleCat.ofHom (Submodule.inclusion (freeSubmodule_mono k s (leOfHom h)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- For `s' ≤ s` the free module born at `s` is a submodule of the one born at `s'`. -/
@[simps]
def freeMap {s s' : T} (h : s' ≤ s) : free k s ⟶ free k s' where
  app t := ModuleCat.ofHom (Submodule.inclusion (freeSubmodule_anti k h t))
  naturality _ _ _ := rfl

variable {k}

/-- Every value of `free k s` includes into `k`. -/
def freeι (s t : T) : (free k s).obj t ⟶ ModuleCat.of k k :=
  ModuleCat.ofHom (freeSubmodule k s t).subtype

theorem hom_free_naturality {V : T ⥤ ModuleCat.{u} k} {s : T} (η : V ⟶ free k s) {t t' : T}
    (h : t ≤ t') : V.map (homOfLE h) ≫ η.app t' ≫ freeι s t' = η.app t ≫ freeι s t := by
  rw [← Category.assoc, η.naturality]
  rfl

theorem hom_free_eq_zero {V : T ⥤ ModuleCat.{u} k} {s t : T} (h : ¬ s ≤ t) (η : V ⟶ free k s) :
    η.app t ≫ freeι s t = 0 := by
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ (η.app t x).property h)

theorem hom_free_ext {V : T ⥤ ModuleCat.{u} k} {s : T} {η θ : V ⟶ free k s}
    (h : ∀ t, η.app t ≫ freeι s t = θ.app t ≫ freeι s t) : η = θ := by
  ext t : 2
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (congrArg (fun f ↦ f.hom x) (h t)))

/-- A map into `free k s` is a compatible family of functionals `V t → k` that are zero unless
`s ≤ t`. -/
def homFreeMk {V : T ⥤ ModuleCat.{u} k} {s : T} (φ : ∀ t, V.obj t ⟶ ModuleCat.of k k)
    (hφ : ∀ ⦃t t'⦄ (h : t ≤ t'), V.map (homOfLE h) ≫ φ t' = φ t)
    (h₀ : ∀ t, ¬ s ≤ t → φ t = 0) : V ⟶ free k s where
  app t := ModuleCat.ofHom ((φ t).hom.codRestrict (freeSubmodule k s t)
    fun x h ↦ congrArg (fun f ↦ f.hom x) (h₀ t h))
  naturality t t' h := by
    ext x : 2
    exact Subtype.ext (congrArg (fun f ↦ f.hom x) (hφ (leOfHom h)))

@[reassoc (attr := simp)]
theorem homFreeMk_app_ι {V : T ⥤ ModuleCat.{u} k} {s : T} (φ : ∀ t, V.obj t ⟶ ModuleCat.of k k)
    (hφ : ∀ ⦃t t'⦄ (h : t ≤ t'), V.map (homOfLE h) ≫ φ t' = φ t)
    (h₀ : ∀ t, ¬ s ≤ t → φ t = 0) (t : T) :
    (homFreeMk φ hφ h₀).app t ≫ freeι s t = φ t := rfl

end PersistenceModule

namespace PersistenceModule

variable {k : Type u} [CommRing k] {T : Type w} [LinearOrder T] {S : T ⥤ ModuleCat.{u} k}
  {M Q : ModuleCat.{u} k} (i : ∀ t, S.obj t ⟶ M)
  (hi : ∀ ⦃t t' : T⦄ (h : t ≤ t'), S.map (homOfLE h) ≫ i t' = i t) (q : M ⟶ Q) {s : T}
  (hq : LinearMap.ker q.hom = ⨆ t : {t // t < s}, LinearMap.range (i t).hom)

include hq in
theorem comp_eq_zero_of_not_le {t : T} (h : ¬ s ≤ t) : i t ≫ q = 0 := by
  ext x
  have : (i t).hom x ∈ LinearMap.ker q.hom := by
    rw [hq]
    exact Submodule.mem_iSup_of_mem (⟨t, not_le.1 h⟩ : {t // t < s}) ⟨x, rfl⟩
  exact this

/-- Restricting a functional on the quotient `Q` of `M` to the submodules `S t`. -/
def homQuotientToFree : (Q ⟶ ModuleCat.of k k) →ₗ[k] (S ⟶ free k s) where
  toFun φ := homFreeMk (fun t ↦ i t ≫ q ≫ φ)
    (fun _ _ h ↦ by rw [← Category.assoc, hi h])
    (fun t h ↦ by rw [← Category.assoc, comp_eq_zero_of_not_le i q hq h, zero_comp])
  map_add' φ ψ := hom_free_ext fun t ↦ by
    simp only [homFreeMk_app_ι, NatTrans.app_add, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' a φ := hom_free_ext fun t ↦ by
    simp only [homFreeMk_app_ι, NatTrans.app_smul, Linear.smul_comp, Linear.comp_smul,
      RingHom.id_apply]

theorem homQuotientToFree_app_ι (φ : Q ⟶ ModuleCat.of k k) (t : T) :
    (homQuotientToFree i hi q hq φ).app t ≫ freeι s t = i t ≫ q ≫ φ := rfl

/-- **Maps into the free module born at `s` are functionals that vanish on everything born before
`s`.** Let the `S t` be compatibly embedded in `M`, with `S t ≅ M` from time `t₁` on, and let `Q` be
the quotient of `M` by the images of the `S t` with `t < s`. Then `Hom(S, free k s) ≃ Hom(Q, k)`. -/
theorem homQuotientToFree_bijective {t₁ : T} (h₁ : ∀ t, t₁ ≤ t → IsIso (i t))
    (hsurj : Function.Surjective q.hom) :
    Function.Bijective (homQuotientToFree i hi q hq) := by
  have := h₁ _ (le_max_right s t₁)
  have : Epi q := (ModuleCat.epi_iff_surjective _).2 hsurj
  constructor
  · intro φ ψ h
    have h' := congrArg (fun η ↦ η.app (max s t₁) ≫ freeι s (max s t₁)) h
    simpa only [homQuotientToFree_app_ι, cancel_epi] using h'
  · intro η
    let ψ : M ⟶ ModuleCat.of k k := inv (i (max s t₁)) ≫ η.app (max s t₁) ≫ freeι s (max s t₁)
    -- `ψ` restricts to `η` on every `S t`: compare at the later time `max (max s t₁) t`.
    have hψ (t : T) : i t ≫ ψ = η.app t ≫ freeι s t := by
      have := h₁ _ ((le_max_right s t₁).trans (le_max_left (max s t₁) t))
      have e₁ := hi (le_max_left (max s t₁) t)
      have e₂ := hom_free_naturality η (le_max_left (max s t₁) t)
      have e₃ : ψ = inv (i (max (max s t₁) t)) ≫ η.app _ ≫ freeι s (max (max s t₁) t) := by
        rw [← cancel_epi (i (max s t₁)), IsIso.hom_inv_id_assoc, ← e₂]
        conv_rhs => rw [← e₁]
        simp
      rw [e₃, ← hi (le_max_right (max s t₁) t), Category.assoc, IsIso.hom_inv_id_assoc,
        hom_free_naturality]
    have hker : LinearMap.ker q.hom ≤ LinearMap.ker ψ.hom := by
      rw [hq, iSup_le_iff]
      rintro ⟨t, ht⟩ _ ⟨x, rfl⟩
      exact congrArg (fun f ↦ f.hom x) ((hψ t).trans (hom_free_eq_zero (not_le.2 ht) η))
    let φ : Q ⟶ ModuleCat.of k k := ModuleCat.ofHom
      ((LinearMap.ker q.hom).liftQ ψ.hom hker ∘ₗ
        (q.hom.quotKerEquivOfSurjective hsurj).symm.toLinearMap)
    have hφ : q ≫ φ = ψ := by
      ext x
      have : (q.hom.quotKerEquivOfSurjective hsurj).symm (q.hom x) =
          Submodule.Quotient.mk x := by
        rw [LinearEquiv.symm_apply_eq]
        rfl
      change (LinearMap.ker q.hom).liftQ ψ.hom hker
        ((q.hom.quotKerEquivOfSurjective hsurj).symm (q.hom x)) = _
      rw [this, Submodule.liftQ_apply]
    exact ⟨φ, hom_free_ext fun t ↦ by rw [homQuotientToFree_app_ι, hφ, hψ]⟩

end PersistenceModule

/-! ### The chain complex of a filtration as a complex of persistence modules -/

/-- A family of chain complexes indexed by `T`, read as a chain complex of `T`-indexed families. -/
@[simps]
def ChainComplex.ofFunctor {T : Type*} [Category* T] {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞]
    (G : T ⥤ ChainComplex 𝒞 ℕ) : ChainComplex (T ⥤ 𝒞) ℕ where
  X n := G ⋙ HomologicalComplex.eval _ _ n
  d m n := { app t := (G.obj t).d m n }
  shape m n h := by
    ext t
    exact (G.obj t).shape m n h
  d_comp_d' _ _ _ _ _ := by
    ext t
    exact (G.obj t).d_comp_d _ _ _

namespace PreAbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι] {T : Type w} [LinearOrder T]

/-- The filtration `s ↦ F_{<s}`, the union of the complexes `F t` with `t < s`. -/
def openFiltration (F : T →o PreAbstractSimplicialComplex ι) :
    T →o PreAbstractSimplicialComplex ι where
  toFun s := ⨆ t : {t // t < s}, F t
  monotone' _ _ h := iSup_le fun t ↦
    le_iSup (fun t : {t // t < _} ↦ F t.val) ⟨t.val, t.property.trans_le h⟩

omit [LinearOrder ι] in
theorem le_openFiltration (F : T →o PreAbstractSimplicialComplex ι) {t s : T} (h : t < s) :
    F t ≤ openFiltration F s :=
  le_iSup (fun t : {t // t < s} ↦ F t.val) ⟨t, h⟩

omit [LinearOrder ι] in
theorem mem_openFiltration {F : T →o PreAbstractSimplicialComplex ι} {s : T} {σ : Finset ι} :
    σ ∈ openFiltration F s ↔ ∃ t < s, σ ∈ F t := by
  change σ ∈ (⨆ t : {t // t < s}, F t.val) ↔ _
  have h : σ ∈ (⨆ t : {t // t < s}, F t.val) ↔
      σ ∈ ⋃ K ∈ Set.range (fun t : {t // t < s} ↦ F t.val), K.faces := Iff.rfl
  rw [h]
  simp only [Set.mem_iUnion, Set.mem_range, exists_prop]
  exact ⟨fun ⟨_, ⟨t, rfl⟩, h⟩ ↦ ⟨t.val, t.property, h⟩, fun ⟨t, ht, h⟩ ↦ ⟨_, ⟨⟨t, ht⟩, rfl⟩, h⟩⟩

omit [LinearOrder ι] in
theorem openFiltration_le {A : PreAbstractSimplicialComplex ι}
    {F : T →o PreAbstractSimplicialComplex ι} (hF : ∀ t, F t ≤ A) (s : T) :
    openFiltration F s ≤ A := iSup_le fun t ↦ hF t

variable (k : Type u) [CommRing k] {A : PreAbstractSimplicialComplex ι}
  (F : T →o PreAbstractSimplicialComplex ι) (hF : ∀ t, F t ≤ A)

/-- The simplicial chain complex of a filtration, as a chain complex of persistence modules. In
degree `n` it is the persistence module `t ↦ Cₙ(F t; k)`. -/
noncomputable def filteredChains : ChainComplex (T ⥤ ModuleCat.{u} k) ℕ :=
  ChainComplex.ofFunctor (F.monotone.functor ⋙ toSSetFunctor ι ⋙
    (SSet.chainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k k))

/-- The inclusion `Cₙ(F t) → Cₙ(A)`. -/
noncomputable def filteredChainsι (n : ℕ) (t : T) :
    ((filteredChains k F).X n).obj t ⟶ (A.toSSet.chainComplex (ModuleCat.of k k)).X n :=
  (SSet.chainComplexMap (toSSetMap (hF t)) (ModuleCat.of k k)).f n

theorem filteredChainsι_naturality (n : ℕ) ⦃s t : T⦄ (h : s ≤ t) :
    ((filteredChains k F).X n).map (homOfLE h) ≫ filteredChainsι k F hF n t =
      filteredChainsι k F hF n s := by
  have : SSet.chainComplexMap (toSSetMap (F.monotone h)) (ModuleCat.of k k) ≫
      SSet.chainComplexMap (toSSetMap (hF t)) (ModuleCat.of k k) =
      SSet.chainComplexMap (toSSetMap (hF s)) (ModuleCat.of k k) :=
    (((SSet.chainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k k)).map_comp _ _).symm
  exact congrArg (fun f ↦ HomologicalComplex.Hom.f f n) this

theorem shortExact_relativeChains {K L : PreAbstractSimplicialComplex ι} (h : K ≤ L) (n : ℕ) :
    (((pair h).chainComplexShortComplex (ModuleCat.of k k)).map
      (HomologicalComplex.eval (ModuleCat.{u} k) _ n)).ShortExact :=
  ((pair h).shortExact_chainComplexShortComplex (ModuleCat.of k k)).map_of_exact _

/-- The projection `Cₙ(A) → Cₙ(A)/Cₙ(F_{<s})`. -/
noncomputable def toRelativeOpenChains (n : ℕ) (s : T) :
    (A.toSSet.chainComplex (ModuleCat.of k k)).X n ⟶
      ((relativeChains k A (openFiltration F) (openFiltration_le hF)).obj s).X n :=
  ((pair (openFiltration_le hF s)).chainComplexπ (ModuleCat.of k k)).f n

theorem surjective_toRelativeOpenChains (n : ℕ) (s : T) :
    Function.Surjective (toRelativeOpenChains k F hF n s).hom :=
  (ModuleCat.epi_iff_surjective _).1 (shortExact_relativeChains k (openFiltration_le hF s) n).epi_g

theorem ker_toRelativeOpenChains (n : ℕ) (s : T) :
    LinearMap.ker (toRelativeOpenChains k F hF n s).hom =
      ⨆ t : {t // t < s}, LinearMap.range (filteredChainsι k F hF n t).hom := by
  let j : ((openFiltration F s).toSSet.chainComplex (ModuleCat.of k k)).X n ⟶
      (A.toSSet.chainComplex (ModuleCat.of k k)).X n :=
    (SSet.chainComplexMap (toSSetMap (openFiltration_le hF s)) (ModuleCat.of k k)).f n
  have hker : LinearMap.range j.hom = LinearMap.ker (toRelativeOpenChains k F hF n s).hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
      (shortExact_relativeChains k (openFiltration_le hF s) n).exact
  rw [← hker]
  apply le_antisymm
  · -- A simplex of `F_{<s}` is a simplex of some `F t` with `t < s`.
    set N := ⨆ t : {t // t < s}, LinearMap.range (filteredChainsι k F hF n t.val).hom with hN
    have h0 : j ≫ ModuleCat.ofHom N.mkQ = 0 := by
      refine SSet.chainComplex_hom_ext fun x ↦ ?_
      obtain ⟨t, ht, hx⟩ := mem_openFiltration.1 x.property
      let y : (F t).toSSet _⦋n⦌ := ⟨x.val, hx⟩
      have e : (openFiltration F s).toSSet.ιChainComplex (R := ModuleCat.of k k) x ≫ j =
          (F t).toSSet.ιChainComplex y ≫ filteredChainsι k F hF n t :=
        (SSet.ι_chainComplexMap_f _ _ _ _ x).trans 
          (SSet.ι_chainComplexMap_f _ _ (toSSetMap (hF t)) _ y).symm
      rw [reassoc_of% e, comp_zero]
      refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
      exact (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.mem_iSup_of_mem (⟨t, ht⟩ : {t // t < s}) ⟨_, rfl⟩)
    rintro _ ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).1 (congrArg (fun f ↦ f.hom x) h0)
  · refine iSup_le fun t ↦ ?_
    have : filteredChainsι k F hF n t.val =
        (SSet.chainComplexMap (toSSetMap (le_openFiltration F t.property)) (ModuleCat.of k k)).f n
          ≫ j :=
      congrArg (fun f ↦ HomologicalComplex.Hom.f f n)
        (((SSet.chainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k k)).map_comp
          (toSSetMap (le_openFiltration F t.property)) (toSSetMap (openFiltration_le hF s)))
    rw [this]
    exact LinearMap.range_comp_le_range _ _

theorem isIso_filteredChainsι {t₁ : T} (h₁ : F t₁ = A) (n : ℕ) (t : T) (h : t₁ ≤ t) :
    IsIso (filteredChainsι k F hF n t) := by
  have : IsIso (toSSetMap (hF t)) := by
    have hA : F t = A := le_antisymm (hF t) (h₁ ▸ F.monotone h)
    exact ⟨toSSetMap hA.ge, rfl, rfl⟩
  exact inferInstanceAs (IsIso ((HomologicalComplex.eval _ _ n).map
    (((SSet.chainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k k)).map
      (toSSetMap (hF t)))))

/-- The `n`-cochains of `A` that vanish on `F_{<s}` are the maps of persistence modules
`Cₙ(F) → free k s`. -/
noncomputable def relativeCochainEquiv {t₁ : T} (h₁ : F t₁ = A) (n : ℕ) (s : T) :
    (((relativeChains k A (openFiltration F) (openFiltration_le hF)).obj s).X n ⟶
      ModuleCat.of k k) ≃ₗ[k] ((filteredChains k F).X n ⟶ PersistenceModule.free k s) :=
  LinearEquiv.ofBijective _ (PersistenceModule.homQuotientToFree_bijective
    (filteredChainsι k F hF n) (filteredChainsι_naturality k F hF n)
    (toRelativeOpenChains k F hF n s) (ker_toRelativeOpenChains k F hF n s)
    (isIso_filteredChainsι k F hF h₁ n) (surjective_toRelativeOpenChains k F hF n s))

/-- **Global duality**: `Hⁿ(A, F_{<s}; k) ≃ Hⁿ(Hom(C(F), free k s))`. The right-hand side is the
degree-`s` part of the cohomology of `Hom_{k[t]}(C(F), k[t])`. -/
noncomputable def globalDualityEquiv {t₁ : T} (h₁ : F t₁ = A) (n : ℕ) (s : T) :
    ChainComplex.HomCohomology k
        ((relativeChains k A (openFiltration F) (openFiltration_le hF)).obj s)
        (ModuleCat.of k k) n ≃ₗ[k]
      ChainComplex.HomCohomology k (filteredChains k F) (PersistenceModule.free k s) n :=
  ChainComplex.HomCohomology.congr k (relativeCochainEquiv k F hF h₁ · s) (fun m n φ ↦ by
    apply PersistenceModule.hom_free_ext
    intro t
    have h₂ : filteredChainsι k F hF m t ≫ (A.toSSet.chainComplex (ModuleCat.of k k)).d m n =
        ((filteredChains k F).d m n).app t ≫ filteredChainsι k F hF n t :=
      (SSet.chainComplexMap (toSSetMap (hF t)) (ModuleCat.of k k)).comm m n
    have h₃ : toRelativeOpenChains k F hF m s ≫
        ((relativeChains k A (openFiltration F) (openFiltration_le hF)).obj s).d m n =
        (A.toSSet.chainComplex (ModuleCat.of k k)).d m n ≫ toRelativeOpenChains k F hF n s :=
      ((pair (openFiltration_le hF s)).chainComplexπ (ModuleCat.of k k)).comm m n
    change filteredChainsι k F hF m t ≫ toRelativeOpenChains k F hF m s ≫ _ ≫ φ =
      ((filteredChains k F).d m n).app t ≫ filteredChainsι k F hF n t ≫
        toRelativeOpenChains k F hF n s ≫ φ
    rw [reassoc_of% h₃, reassoc_of% h₂]) n

theorem relativeChains_map_naturality (n : ℕ) {s' s : T} (h : s' ≤ s) :
    toRelativeOpenChains k F hF n s' ≫
      ((relativeChains k A (openFiltration F) (openFiltration_le hF)).map (homOfLE h)).f n =
      toRelativeOpenChains k F hF n s := by
  have h₁ := congrArg (fun f ↦ HomologicalComplex.Hom.f f n)
    (((SSetPair.chainComplexFunctorπ (ModuleCat.{u} k)).app (ModuleCat.of k k)).naturality
      ((filtrationPair A (openFiltration F) (openFiltration_le hF)).map (homOfLE h)))
  refine h₁.symm.trans ?_
  have h₂ : SSet.chainComplexMap (𝟙 A.toSSet) (ModuleCat.of k k) = 𝟙 _ :=
    ((SSet.chainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k k)).map_id _
  exact (congrArg (fun f ↦ HomologicalComplex.Hom.f f n ≫ toRelativeOpenChains k F hF n s) h₂).trans
    (Category.id_comp _)

/-- Global duality is natural in `s`: restricting a relative class from `F_{<s}` to `F_{<s'}`
corresponds to composing with the inclusion `free k s ⟶ free k s'`. -/
theorem globalDualityEquiv_map {t₁ : T} (h₁ : F t₁ = A) (n : ℕ) {s' s : T} (h : s' ≤ s)
    (a : ChainComplex.HomCohomology k
      ((relativeChains k A (openFiltration F) (openFiltration_le hF)).obj s)
      (ModuleCat.of k k) n) :
    globalDualityEquiv k F hF h₁ n s' (ChainComplex.HomCohomology.map k
      ((relativeChains k A (openFiltration F) (openFiltration_le hF)).map (homOfLE h)) _ n a) =
      ChainComplex.HomCohomology.mapCoeff k (PersistenceModule.freeMap k h)
        (globalDualityEquiv k F hF h₁ n s a) := by
  obtain ⟨φ, hφ, rfl⟩ := ChainComplex.HomCohomology.mk_surjective _ a
  rw [ChainComplex.HomCohomology.map_mk, globalDualityEquiv, globalDualityEquiv,
    ChainComplex.HomCohomology.congr_mk, ChainComplex.HomCohomology.congr_mk,
    ChainComplex.HomCohomology.mapCoeff_mk]
  congr 1
  apply PersistenceModule.hom_free_ext
  intro t
  change filteredChainsι k F hF n t ≫ toRelativeOpenChains k F hF n s' ≫ _ ≫ φ =
    filteredChainsι k F hF n t ≫ toRelativeOpenChains k F hF n s ≫ φ
  rw [reassoc_of% (relativeChains_map_naturality k F hF n h)]

theorem globalDualityEquiv_symm_map {t₁ : T} (h₁ : F t₁ = A) (n : ℕ) {s' s : T} (h : s' ≤ s)
    (b : ChainComplex.HomCohomology k (filteredChains k F) (PersistenceModule.free k s) n) :
    (globalDualityEquiv k F hF h₁ n s').symm
        (ChainComplex.HomCohomology.mapCoeff k (PersistenceModule.freeMap k h) b) =
      ChainComplex.HomCohomology.map k
        ((relativeChains k A (openFiltration F) (openFiltration_le hF)).map (homOfLE h)) _ n
        ((globalDualityEquiv k F hF h₁ n s).symm b) := by
  rw [LinearEquiv.symm_apply_eq, globalDualityEquiv_map, LinearEquiv.apply_symm_apply]

/-- The persistence module `s ↦ Hⁿ(Hom(C(F), free k s))` over `Tᵒᵈ`: the cohomology of
`Hom_{k[t]}(C(F), k[t])`, degree by degree. -/
noncomputable def globalCohomology (n : ℕ) : Tᵒᵈ ⥤ ModuleCat.{max u w} k where
  obj s := ModuleCat.of k
    (ChainComplex.HomCohomology k (filteredChains k F) (PersistenceModule.free k s.ofDual) n)
  map {s s'} h := ModuleCat.ofHom (ChainComplex.HomCohomology.mapCoeff k
    (PersistenceModule.freeMap k (leOfHom h : s'.ofDual ≤ s.ofDual)))
  map_id s := by
    ext1
    refine LinearMap.ext fun a ↦ ?_
    obtain ⟨φ, hφ, rfl⟩ := ChainComplex.HomCohomology.mk_surjective _ a
    rfl
  map_comp f g := by
    ext1
    refine LinearMap.ext fun a ↦ ?_
    obtain ⟨φ, hφ, rfl⟩ := ChainComplex.HomCohomology.mk_surjective _ a
    rfl

end PreAbstractSimplicialComplex

/-- Transport of a barcode decomposition along compatible linear isomorphisms. Unlike
`BarcodeDecomposition.ofIso` this allows the two persistence modules to live in different
universes. -/
noncomputable def BarcodeDecomposition.ofLinearEquiv {k : Type u} [Field k] {T : Type*} [Preorder T]
    {κ : Type*} {V : T ⥤ ModuleCat.{v} k} {W : T ⥤ ModuleCat.{w} k} (D : BarcodeDecomposition κ V)
    (e : ∀ t, V.obj t ≃ₗ[k] W.obj t)
    (he : ∀ ⦃s t⦄ (h : s ≤ t) x, e t ((V.map (homOfLE h)).hom x) =
      (W.map (homOfLE h)).hom (e s x)) : BarcodeDecomposition κ W where
  bar := D.bar
  nonempty_bar := D.nonempty_bar
  basis t := (D.basis t).map (e t)
  map_basis s t h i := by
    classical
    rw [Module.Basis.map_apply, ← he, D.map_basis]
    split_ifs with ht
    · rw [Module.Basis.map_apply]
    · rw [map_zero]

namespace PreAbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι] {T : Type w} [LinearOrder T] (k : Type u) [Field k]
  {A : PreAbstractSimplicialComplex ι} {F : T →o PreAbstractSimplicialComplex ι} [Finite ι]

/-- **The barcode of global cohomology** is the barcode of the relative homology of the filtration
`F_{<s}`: over a field, `Hom_{k[t]}(C(F), k[t])` has the relative barcode. -/
theorem barcode_globalCohomology (hF : ∀ t, F t ≤ A) {t₁ : T} (h₁ : F t₁ = A) {n : ℕ} {κ : Type*}
    [Fintype κ] (E : BarcodeDecomposition κ (globalCohomology k F n)) :
    E.barcode = (relativePersistenceBarcode k A (openFiltration F) (openFiltration_le hF) n).map
      (OrderDual.ofDual ⁻¹' ·) := by
  let E' : BarcodeDecomposition κ (relativePersistentCohomology k A (openFiltration F)
      (openFiltration_le hF) n) :=
    E.ofLinearEquiv (fun s ↦ (globalDualityEquiv k F hF h₁ n s.ofDual).symm)
      fun _ _ h x ↦ globalDualityEquiv_symm_map k F hF h₁ n h x
  exact barcode_relativePersistentCohomology k E'

end PreAbstractSimplicialComplex
