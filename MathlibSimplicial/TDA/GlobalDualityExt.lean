/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.TDA.GlobalDuality
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Global duality for a single bar: `Hom` and `Ext¹` into `k[t]`

`GlobalDuality.lean` shows that the cohomology of `Hom_{k[t]}(C(F), k[t])` is relative cohomology.
Compared with absolute homology its bounded bars sit one degree higher, and its unbounded bars in
the same degree. This file explains the difference in algebraic terms, following the universal
coefficient theorem: over `k[t]`, cohomology in degree `n` is built from

  `Hom_{k[t]}(Hₙ, k[t])` and `Ext¹_{k[t]}(Hₙ₋₁, k[t])`,

and for one bar at a time

* an unbounded bar `[b, ∞)`, the free module `free k b`, has `Hom(free k b, free k s) = k` for
  `s ≤ b` and no `Ext¹`: it contributes `(-∞, b]`, in the same degree
  (`PersistenceModule.freeHomEquiv`, `PersistenceModule.subsingleton_ext_free`);
* a bounded bar `[b, d)`, the quotient of `free k b` by `free k d`, has no nonzero map to a free
  module, but `Ext¹(k[b, d), free k s) = k` for `b < s ≤ d`: it contributes `(b, d]`, one degree
  higher (`PersistenceModule.hom_bar_free_eq_zero`, `PersistenceModule.extBarEquiv`,
  `PersistenceModule.subsingleton_ext_bar`).

`Ext` is Mathlib's `CategoryTheory.Abelian.Ext`, taken in the abelian category `T ⥤ ModuleCat k` of
persistence modules. The only input about it is the long exact sequence for

  `0 → free k d → free k b → k[b, d) → 0`

and the fact that free persistence modules are projective.

## Main declarations

* `PersistenceModule.freeHomEquiv`: `Hom(free k s, V) ≃ V s`; free modules are projective.
* `PersistenceModule.bar`: the interval module `k[b, d)` as a quotient of free modules.
* `PersistenceModule.extBarEquiv`, `PersistenceModule.subsingleton_ext_bar`.
-/

@[expose] public section

open CategoryTheory Limits Abelian

universe u w w'

/-! ### `Ext¹` from a projective presentation -/

namespace CategoryTheory.ShortComplex.ShortExact

variable {𝒞 : Type*} [Category* 𝒞] [Abelian 𝒞] [HasExt.{w'} 𝒞] {S : ShortComplex 𝒞}
  (hS : S.ShortExact) (Y : 𝒞)

/-- The connecting map `Hom(X₁, Y) → Ext¹(X₃, Y)` of a short exact sequence. -/
noncomputable def extClassComp : (S.X₁ ⟶ Y) →+ Ext S.X₃ Y 1 :=
  (hS.extClass.precomp Y (add_zero 1)).comp Ext.addEquiv₀.symm.toAddMonoidHom

theorem extClassComp_apply (f : S.X₁ ⟶ Y) :
    extClassComp hS Y f = hS.extClass.comp (Ext.mk₀ f) (add_zero 1) := rfl

theorem extClassComp_surjective [Projective S.X₂] : Function.Surjective (extClassComp hS Y) := by
  intro x
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS Y x
    (Ext.eq_zero_of_projective _) (add_zero 1)
  obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective y
  exact ⟨f, rfl⟩

theorem extClassComp_eq_zero_iff (f : S.X₁ ⟶ Y) :
    extClassComp hS Y f = 0 ↔ ∃ g : S.X₂ ⟶ Y, S.f ≫ g = f := by
  rw [extClassComp_apply]
  constructor
  · intro hf
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS Y (Ext.mk₀ f) (add_zero 1) hf
    obtain ⟨g, rfl⟩ := Ext.addEquiv₀.symm.surjective y
    refine ⟨g, Ext.addEquiv₀.symm.injective ?_⟩
    exact (Ext.mk₀_comp_mk₀ S.f g).symm.trans hy
  · rintro ⟨g, rfl⟩
    rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero]
    simp

end CategoryTheory.ShortComplex.ShortExact

open ShortComplex.ShortExact

namespace PersistenceModule

variable {k : Type u} [CommRing k] {T : Type w} [LinearOrder T]

/-- The generator of `free k s`, at any time `t ≥ s`. -/
def gen {s t : T} (h : s ≤ t) : (free k s).obj t := ⟨1, fun h' ↦ absurd h h'⟩

theorem free_map_gen {s t t' : T} (h : s ≤ t) (h' : t ≤ t') :
    ((free k s).map (homOfLE h')).hom (gen h) = gen (h.trans h') := rfl

theorem hom_ext_free {V : T ⥤ ModuleCat.{u} k} {s : T} {f g : free k s ⟶ V}
    (h : (f.app s).hom (gen le_rfl) = (g.app s).hom (gen le_rfl)) : f = g := by
  ext t : 2
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  by_cases ht : s ≤ t
  · have hc : c = c.val • gen ht := Subtype.ext (mul_one c.val).symm
    have key (f : free k s ⟶ V) : (f.app t).hom (gen ht) =
        (V.map (homOfLE ht)).hom ((f.app s).hom (gen le_rfl)) :=
      congrArg (fun φ ↦ φ.hom (gen le_rfl)) (f.naturality (homOfLE ht))
    rw [hc, map_smul, map_smul, key f, key g, h]
  · have hc : c = 0 := Subtype.ext (c.property ht)
    rw [hc, map_zero, map_zero]

open scoped Classical in
/-- The morphism `free k s ⟶ V` that sends the generator to `x : V s`. -/
noncomputable def freeDesc {V : T ⥤ ModuleCat.{u} k} {s : T} (x : V.obj s) : free k s ⟶ V where
  app t := ModuleCat.ofHom (if h : s ≤ t then
    (LinearMap.toSpanSingleton k _ ((V.map (homOfLE h)).hom x)) ∘ₗ (freeSubmodule k s t).subtype
    else 0)
  naturality t t' f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
    by_cases ht : s ≤ t
    · have ht' := ht.trans (leOfHom f)
      have : (V.map f).hom ((V.map (homOfLE ht)).hom x) = (V.map (homOfLE ht')).hom x :=
        congrArg (fun φ ↦ φ.hom x) (V.map_comp (homOfLE ht) f).symm
      simp only [ht, ht', dite_true]
      change c.val • (V.map (homOfLE ht')).hom x =
        (V.map f).hom (c.val • (V.map (homOfLE ht)).hom x)
      rw [map_smul, this]
    · have hc : c = 0 := Subtype.ext (c.property ht)
      rw [hc, map_zero, map_zero]

@[simp]
theorem freeDesc_app_gen {V : T ⥤ ModuleCat.{u} k} {s : T} (x : V.obj s) :
    ((freeDesc x).app s).hom (gen le_rfl) = x := by
  simp only [freeDesc, le_refl, dite_true]
  exact (one_smul k _).trans (congrArg (fun φ ↦ φ.hom x) (V.map_id s))

/-- **Yoneda for free persistence modules**: a map out of `free k s` is an element of `V s`. -/
noncomputable def freeHomEquiv (V : T ⥤ ModuleCat.{u} k) (s : T) :
    (free k s ⟶ V) ≃ₗ[k] V.obj s where
  toFun f := (f.app s).hom (gen le_rfl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := freeDesc
  left_inv _ := hom_ext_free (freeDesc_app_gen _)
  right_inv := freeDesc_app_gen

/-- Free persistence modules are projective: to lift a map along a surjection, lift the image of
the generator. -/
instance (s : T) : Projective (free k s) where
  factors {E X} f e _ := by
    obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app e).1 ‹_› s)
      ((f.app s).hom (gen le_rfl))
    exact ⟨freeDesc y, hom_ext_free ((congrArg (e.app s).hom (freeDesc_app_gen y)).trans hy)⟩

theorem subsingleton_ext_free [HasExt.{w'} (T ⥤ ModuleCat.{u} k)] (b : T)
    (V : T ⥤ ModuleCat.{u} k) (n : ℕ) : Subsingleton (Ext (free k b) V (n + 1)) :=
  Ext.subsingleton_of_projective _ _ _

/-- The interval module `k[b, d)`: one class that is born at `b` and dies at `d`. It is the
quotient of `free k b` by `free k d`. -/
noncomputable def bar (k : Type u) [CommRing k] {b d : T} (h : b ≤ d) : T ⥤ ModuleCat.{u} k :=
  cokernel (freeMap k h)

/-- The free resolution `0 → free k d → free k b → k[b, d) → 0`. -/
noncomputable def barShortComplex (k : Type u) [CommRing k] {b d : T} (h : b ≤ d) :
    ShortComplex (T ⥤ ModuleCat.{u} k) :=
  ShortComplex.mk (freeMap k h) (cokernel.π (freeMap k h)) (cokernel.condition _)

instance {b d : T} (h : b ≤ d) : Mono (freeMap k h) :=
  (NatTrans.mono_iff_mono_app _).2 fun t ↦ (ModuleCat.mono_iff_injective _).2
    (Submodule.inclusion_injective (freeSubmodule_anti k h t))

theorem barShortComplex_shortExact {b d : T} (h : b ≤ d) :
    (barShortComplex k h).ShortExact where
  exact := ShortComplex.exact_cokernel _
  mono_f := inferInstanceAs (Mono (freeMap k h))
  epi_g := coequalizer.π_epi

/-- A map between free modules is multiplication by a scalar, which does not change when we
restrict it to a submodule `free k d`. So restriction is injective. -/
theorem freeMap_comp_injective {b d s : T} (h : b ≤ d) :
    Function.Injective fun f : free k b ⟶ free k s ↦ freeMap k h ≫ f := by
  intro f g hfg
  refine hom_ext_free (Subtype.ext ?_)
  have key (f : free k b ⟶ free k s) : ((f.app b).hom (gen le_rfl)).val =
      (((freeMap k h ≫ f).app d).hom (gen le_rfl)).val :=
    (congrArg (fun φ ↦ (φ.hom (gen le_rfl)).val) (f.naturality (homOfLE h))).symm
  rw [key f, key g]
  exact congrArg (fun f : free k d ⟶ free k s ↦ ((f.app d).hom (gen le_rfl)).val) hfg

/-- A bounded bar has no nonzero map to a free module. -/
theorem hom_bar_free_eq_zero {b d s : T} (h : b ≤ d) (f : bar k h ⟶ free k s) : f = 0 := by
  have : Epi (cokernel.π (freeMap k h)) := coequalizer.π_epi
  refine (cancel_epi (cokernel.π (freeMap k h))).1 (Eq.trans ?_ comp_zero.symm)
  apply freeMap_comp_injective h
  exact (cokernel.condition_assoc (freeMap k h) f).trans (zero_comp.trans comp_zero.symm)

/-- `Hom(free k b, free k s) = 0` for `b < s`: the generator would have to go to a class that is
not born yet. -/
theorem hom_free_free_eq_zero {b s : T} (h : b < s) (f : free k b ⟶ free k s) : f = 0 :=
  hom_ext_free (Subtype.ext (((f.app b).hom (gen le_rfl)).property (not_le.2 h)))

/-- `Hom(free k d, free k s) ≃ k` for `s ≤ d`. -/
noncomputable def homFreeFreeEquiv {d s : T} (h : s ≤ d) : (free k d ⟶ free k s) ≃ₗ[k] k :=
  freeHomEquiv (free k s) d ≪≫ₗ
    LinearEquiv.ofEq _ _ (eq_top_iff.2 fun _ _ h' ↦ absurd h h') ≪≫ₗ Submodule.topEquiv

variable [HasExt.{w'} (T ⥤ ModuleCat.{u} k)]

theorem ext_bar_eq_zero_iff {b d : T} (h : b ≤ d) (s : T) (f : free k d ⟶ free k s) :
    extClassComp (barShortComplex_shortExact (k := k) h) (free k s) f = 0 ↔
      ∃ g : free k b ⟶ free k s, freeMap k h ≫ g = f :=
  extClassComp_eq_zero_iff (barShortComplex_shortExact (k := k) h) (free k s) f

theorem extClassComp_bar_surjective {b d : T} (h : b ≤ d) (s : T) :
    Function.Surjective (extClassComp (barShortComplex_shortExact (k := k) h) (free k s)) :=
  have : Projective (barShortComplex k h).X₂ := inferInstanceAs (Projective (free k b))
  extClassComp_surjective _ _

/-- `Ext¹(k[b, d), free k s) = 0` unless `b < s ≤ d`. -/
theorem subsingleton_ext_bar {b d s : T} (h : b ≤ d) (hs : ¬ (b < s ∧ s ≤ d)) :
    Subsingleton (Ext (bar k h) (free k s) 1) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨f, rfl⟩ := extClassComp_bar_surjective h s x
  refine (ext_bar_eq_zero_iff h s f).2 ?_
  by_cases hsd : s ≤ d
  · have hsb : s ≤ b := not_lt.1 fun h' ↦ hs ⟨h', hsd⟩
    let c : k := ((f.app d).hom (gen le_rfl)).val
    let g : free k b ⟶ free k s := freeDesc ⟨c, fun h' ↦ absurd hsb h'⟩
    refine ⟨g, hom_ext_free (Subtype.ext ?_)⟩
    have hg : (g.app b).hom (gen le_rfl) = ⟨c, fun h' ↦ absurd hsb h'⟩ := freeDesc_app_gen _
    have hg' : ((g.app b).hom (gen le_rfl)).val = c := congrArg Subtype.val hg
    have : (g.app d).hom (gen h) = ((free k s).map (homOfLE h)).hom ((g.app b).hom (gen le_rfl)) :=
      congrArg (fun φ ↦ φ.hom (gen le_rfl)) (g.naturality (homOfLE h))
    exact (congrArg Subtype.val this).trans hg'
  · exact ⟨0, hom_ext_free (Subtype.ext (((f.app d).hom (gen le_rfl)).property hsd).symm)⟩

/-- **A bounded bar moves up by one degree**: `Ext¹(k[b, d), free k s) ≃ k` for `b < s ≤ d`. So
`[b, d)` in degree `n` becomes the bar `(b, d]` in degree `n + 1`. -/
noncomputable def extBarEquiv {b d s : T} (h : b ≤ d) (hbs : b < s) (hsd : s ≤ d) :
    k ≃+ Ext (bar k h) (free k s) 1 :=
  (homFreeFreeEquiv hsd).symm.toAddEquiv.trans
    (AddEquiv.ofBijective (extClassComp (barShortComplex_shortExact (k := k) h) (free k s))
      ⟨(injective_iff_map_eq_zero _).2 fun f hf ↦ by
        obtain ⟨g, rfl⟩ := (ext_bar_eq_zero_iff h s f).1 hf
        rw [hom_free_free_eq_zero hbs g]
        exact comp_zero, extClassComp_bar_surjective h s⟩)

end PersistenceModule
