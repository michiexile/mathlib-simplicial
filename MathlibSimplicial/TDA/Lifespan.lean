/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.TDA.InducedMatching
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Persistence modules cut out by some of the bars

A barcode decomposition of a persistence module `V` writes it as a direct sum of interval modules.
Keeping only some of the bars gives a direct summand. In practice such a summand arises as a
submodule or as a quotient of `V` that was defined in another way, and one wants to recognize it.
This file provides the tools:

* if `α : K ⟶ V` is injective, and at every `t` its image is spanned by the basis vectors of the
  bars satisfying `p`, then the bars of `K` are the bars of `V` satisfying `p`
  (`BarcodeDecomposition.ofMono`);
* if `q : V ⟶ Q` is surjective, and at every `t` its kernel is spanned by the basis vectors of the
  bars *not* satisfying `p`, then the bars of `Q` are the bars of `V` satisfying `p`
  (`BarcodeDecomposition.ofEpi`).

The motivating examples are the "lifespan" parts of a persistence module (Bauer–Schmahl). The
classes in `V t` that die by the time `t₁` form the kernel of `V t → V t₁`, which is spanned by the
bars not alive at `t₁` (`BarcodeDecomposition.ker_map_eq_barSpan`). Dividing `V t` by the classes
that are alive since `t₀` leaves the bars not alive at `t₀`
(`BarcodeDecomposition.range_map_eq_barSpan`).

## Main declarations

* `BarcodeDecomposition.ofMono`, `BarcodeDecomposition.ofEpi`.
* `BarcodeDecomposition.ker_map_eq_barSpan`, `BarcodeDecomposition.range_map_eq_barSpan`.
* `BarcodeDecomposition.map_univ_subtype_bar`: selecting bars corresponds to `Multiset.filter`.
-/

@[expose] public section

open CategoryTheory Module

universe v u w

namespace BarcodeDecomposition

variable {k : Type u} [Field k] {T : Type*} [Preorder T] {V K Q : T ⥤ ModuleCat.{v} k} {ι : Type w}
  (D : BarcodeDecomposition ι V)

/-- The subspace of `V t` spanned by the basis vectors of the bars satisfying `p`. -/
noncomputable def barSpan (p : ι → Prop) (t : T) : Submodule k (V.obj t) :=
  Submodule.span k (D.basis t '' {i | p i.val})

theorem basis_mem_barSpan {p : ι → Prop} {t : T} (i : {i // t ∈ D.bar i}) (hi : p i.val) :
    D.basis t i ∈ D.barSpan p t :=
  Submodule.subset_span ⟨i, hi, rfl⟩

theorem of_basis_mem_barSpan {p : ι → Prop} {t : T} (i : {i // t ∈ D.bar i})
    (h : D.basis t i ∈ D.barSpan p t) : p i.val := by
  rw [barSpan, Basis.mem_span_image, Basis.repr_self] at h
  exact h (Finsupp.mem_support_iff.2 (by simp) : i ∈ _)

/-- The classes that die by time `t` are spanned by the bars that are not alive at `t`. -/
theorem ker_map_eq_barSpan {s t : T} (h : s ≤ t) :
    LinearMap.ker (V.map (homOfLE h)).hom = D.barSpan (fun i ↦ t ∉ D.bar i) s := by
  ext x
  rw [LinearMap.mem_ker, D.map_eq_zero_iff, barSpan, Basis.mem_span_image]

/-- The classes alive since time `s` are spanned by the bars alive at `s`. -/
theorem range_map_eq_barSpan {s t : T} (h : s ≤ t) :
    LinearMap.range (V.map (homOfLE h)).hom = D.barSpan (fun i ↦ s ∈ D.bar i) t := by
  classical
  rw [LinearMap.range_eq_map, ← (D.basis s).span_eq, Submodule.map_span, barSpan]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, D.map_basis]
    split_ifs with ht
    · exact Submodule.subset_span ⟨⟨i.val, ht⟩, i.property, rfl⟩
    · exact zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨⟨i.val, hi⟩, rfl⟩,
      (D.map_basis h _).trans (dite_eq_left i.property)⟩

section OfMono

variable (p : ι → Prop) (α : K ⟶ V) (hα : ∀ t, Function.Injective (α.app t).hom)
  (hr : ∀ t, LinearMap.range (α.app t).hom = D.barSpan p t)

/-- **Bars of a submodule**: if `K` is a persistence submodule of `V` spanned by the bars satisfying
`p`, its bars are the bars of `V` satisfying `p`. -/
noncomputable def ofMono : BarcodeDecomposition {i // p i} K :=
  have hex (t : T) (i : {i : {i // p i} // t ∈ D.bar i.val}) :
      ∃ x, (α.app t).hom x = D.basis t ⟨i.val.val, i.property⟩ := by
    rw [← LinearMap.mem_range, hr]
    exact D.basis_mem_barSpan _ i.val.property
  let b (t : T) (i : {i : {i // p i} // t ∈ D.bar i.val}) : K.obj t := (hex t i).choose
  have hb (t : T) (i) : (α.app t).hom (b t i) = D.basis t ⟨i.val.val, i.property⟩ :=
      (hex t i).choose_spec
  { bar i := D.bar i.val
    nonempty_bar i := D.nonempty_bar i.val
    basis t := Basis.mk (v := b t)
      (by
        refine LinearIndependent.of_comp (α.app t).hom ?_
        have : (α.app t).hom ∘ b t = D.basis t ∘ fun i ↦ ⟨i.val.val, i.property⟩ := funext (hb t)
        rw [this]
        exact (D.basis t).linearIndependent.comp _ fun i j hij ↦
          Subtype.ext (Subtype.ext (congrArg (·.val) hij)))
      (by
        intro x _
        have hx : (α.app t).hom x ∈ D.barSpan p t := hr t ▸ LinearMap.mem_range_self _ x
        have hle : D.barSpan p t ≤ (Submodule.span k (Set.range (b t))).map (α.app t).hom := by
          rw [barSpan, Submodule.span_le]
          rintro _ ⟨i, hi, rfl⟩
          exact ⟨b t ⟨⟨i.val, hi⟩, i.property⟩, Submodule.subset_span ⟨_, rfl⟩, hb t _⟩
        obtain ⟨y, hy, hyx⟩ := hle hx
        exact hα t hyx ▸ hy)
    map_basis s t h i := by
      classical
      simp only [Basis.mk_apply]
      apply hα t
      have hnat : (α.app t).hom ((K.map (homOfLE h)).hom (b s i)) =
          (V.map (homOfLE h)).hom ((α.app s).hom (b s i)) :=
        congrArg (fun f ↦ f.hom (b s i)) (α.naturality (homOfLE h))
      rw [hnat, hb, D.map_basis]
      split_ifs with ht
      · exact (hb t ⟨i.val, ht⟩).symm
      · rw [map_zero] }

@[simp]
theorem ofMono_bar (i : {i // p i}) : (D.ofMono p α hα hr).bar i = D.bar i.val := rfl

end OfMono

section OfEpi

variable (p : ι → Prop) (q : V ⟶ Q) (hq : ∀ t, Function.Surjective (q.app t).hom)
  (hk : ∀ t, LinearMap.ker (q.app t).hom = D.barSpan (fun i ↦ ¬ p i) t)

/-- **Bars of a quotient**: if `Q` is the quotient of `V` by the span of the bars not satisfying
`p`, its bars are the bars of `V` satisfying `p`. -/
noncomputable def ofEpi : BarcodeDecomposition {i // p i} Q :=
  let b (t : T) (i : {i : {i // p i} // t ∈ D.bar i.val}) : Q.obj t :=
    (q.app t).hom (D.basis t ⟨i.val.val, i.property⟩)
  { bar i := D.bar i.val
    nonempty_bar i := D.nonempty_bar i.val
    basis t := Basis.mk (v := b t)
      (by
        have hli : LinearIndependent k
            fun i : {i : {i // p i} // t ∈ D.bar i.val} ↦ D.basis t ⟨i.val.val, i.property⟩ :=
          (D.basis t).linearIndependent.comp _ fun i j hij ↦
            Subtype.ext (Subtype.ext (congrArg (·.val) hij))
        refine hli.map ?_
        rw [hk, barSpan]
        have : Set.range (fun i : {i : {i // p i} // t ∈ D.bar i.val} ↦
            D.basis t ⟨i.val.val, i.property⟩) =
            D.basis t '' {i | p i.val} := by
          ext x
          constructor
          · rintro ⟨i, rfl⟩
            exact ⟨_, i.val.property, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            exact ⟨⟨⟨i.val, hi⟩, i.property⟩, rfl⟩
        rw [this]
        exact (D.basis t).linearIndependent.disjoint_span_image
          (Set.disjoint_left.2 fun i hi hi' ↦ hi' hi))
      (by
        intro y _
        obtain ⟨x, rfl⟩ := hq t y
        have hle : LinearMap.range (q.app t).hom ≤ Submodule.span k (Set.range (b t)) := by
          rw [LinearMap.range_eq_map, ← (D.basis t).span_eq, Submodule.map_span, Submodule.span_le]
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          by_cases hi : p i.val
          · exact Submodule.subset_span ⟨⟨⟨i.val, hi⟩, i.property⟩, rfl⟩
          · have : D.basis t i ∈ LinearMap.ker (q.app t).hom := by
              rw [hk]
              exact D.basis_mem_barSpan i hi
            rw [SetLike.mem_coe, LinearMap.mem_ker.1 this]
            exact zero_mem _
        exact hle (LinearMap.mem_range_self _ x))
    map_basis s t h i := by
      classical
      simp only [Basis.mk_apply]
      have hnat : (Q.map (homOfLE h)).hom ((q.app s).hom (D.basis s ⟨i.val.val, i.property⟩)) =
          (q.app t).hom ((V.map (homOfLE h)).hom (D.basis s ⟨i.val.val, i.property⟩)) :=
        (congrArg (fun f ↦ f.hom (D.basis s ⟨i.val.val, i.property⟩))
          (q.naturality (homOfLE h))).symm
      refine hnat.trans ?_
      rw [D.map_basis]
      split_ifs with ht
      · rfl
      · rw [map_zero] }

@[simp]
theorem ofEpi_bar (i : {i // p i}) : (D.ofEpi p q hq hk).bar i = D.bar i.val := rfl

end OfEpi

omit [Preorder T] in
/-- Keeping the bars satisfying `p` corresponds to `Multiset.filter` on barcodes. -/
theorem map_univ_subtype_bar {ι : Type*} [Fintype ι] (A : ι → Set T) (P : Set T → Prop)
    [DecidablePred P] :
    (Finset.univ : Finset {i // P (A i)}).val.map (fun i ↦ A i.val) =
      ((Finset.univ : Finset ι).val.map A).filter P := by
  rw [Multiset.filter_map]
  exact Finset.univ_val_map_subtype_restrict A (fun i ↦ P (A i))

/-- If `V s → V t` is bijective, the same bars are alive at `s` and at `t`. -/
theorem mem_bar_iff_of_bijective {s t : T} (h : s ≤ t)
    (hb : Function.Bijective (V.map (homOfLE h)).hom) (i : ι) : s ∈ D.bar i ↔ t ∈ D.bar i := by
  classical
  constructor
  · intro hs
    by_contra ht
    have := (D.map_basis h ⟨i, hs⟩).trans (dite_eq_right ht)
    exact (D.basis s).ne_zero ⟨i, hs⟩ (hb.1 (this.trans (map_zero _).symm))
  · intro ht
    have hx : D.basis t ⟨i, ht⟩ ∈ D.barSpan (fun i ↦ s ∈ D.bar i) t := by
      rw [← D.range_map_eq_barSpan h, LinearMap.range_eq_top.2 hb.2]
      trivial
    exact D.of_basis_mem_barSpan _ hx

section Quotient

variable {M : ModuleCat.{v} k} {κ : Type w} (b : Basis κ k M) (q : ∀ t, M ⟶ Q.obj t)
  (hnat : ∀ ⦃s t : T⦄ (h : s ≤ t), q s ≫ Q.map (homOfLE h) = q t)
  (hq : ∀ t, Function.Surjective (q t).hom) (U : κ → Set T)
  (hU : ∀ t, LinearMap.ker (q t).hom = Submodule.span k (b '' {i | t ∈ U i}))
  (hne : ∀ i, (U i)ᶜ.Nonempty)

/-- **Bars of a growing quotient of a fixed space**: suppose every `Q t` is a quotient of one
vector space `M`, by the span of those members `b i` of a fixed basis with `t ∈ U i`. Then `Q` has
one bar for each `i`, namely the complement of `U i`: the class of `b i` is there until it is
divided out. -/
noncomputable def ofQuotient : BarcodeDecomposition κ Q where
  bar i := (U i)ᶜ
  nonempty_bar := hne
  basis t := Basis.mk (v := fun i : {i // t ∈ (U i)ᶜ} ↦ (q t).hom (b i.val))
    (by
      refine (b.linearIndependent.comp _ Subtype.val_injective).map ?_
      rw [hU, Set.range_comp]
      refine b.linearIndependent.disjoint_span_image (Set.disjoint_left.2 ?_)
      rintro _ ⟨i, rfl⟩ hi
      exact i.property hi)
    (by
      intro y _
      obtain ⟨x, rfl⟩ := hq t y
      have hle : LinearMap.range (q t).hom ≤
          Submodule.span k (Set.range fun i : {i // t ∈ (U i)ᶜ} ↦ (q t).hom (b i.val)) := by
        rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        by_cases hi : t ∈ U i
        · have : b i ∈ LinearMap.ker (q t).hom := by
            rw [hU]
            exact Submodule.subset_span ⟨i, hi, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker.1 this]
          exact zero_mem _
        · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      exact hle (LinearMap.mem_range_self _ x))
  map_basis s t h i := by
    classical
    rw [Basis.mk_apply]
    have h₁ : (Q.map (homOfLE h)).hom ((q s).hom (b i.val)) = (q t).hom (b i.val) :=
      congrArg (fun f ↦ f.hom (b i.val)) (hnat h)
    refine h₁.trans ?_
    split_ifs with ht
    · rw [Basis.mk_apply]
    · have : b i.val ∈ LinearMap.ker (q t).hom := by
        rw [hU]
        exact Submodule.subset_span ⟨_, not_not.1 ht, rfl⟩
      exact this

@[simp]
theorem ofQuotient_bar (i : κ) : (ofQuotient b q hnat hq U hU hne).bar i = (U i)ᶜ := rfl

end Quotient

end BarcodeDecomposition

/-! ### Persistence modules over a linear order with a limit or a colimit -/

namespace BarcodeDecomposition

variable {k : Type u} [Field k] {T : Type*} [LinearOrder T] {V V' W : T ⥤ ModuleCat.{v} k}
  {ι κ : Type*} {M M' : ModuleCat.{v} k}

section Cocone

variable (D : BarcodeDecomposition ι V) (φ : ∀ t, V.obj t ⟶ M)
  (hφ : ∀ ⦃s t : T⦄ (h : s ≤ t), V.map (homOfLE h) ≫ φ t = φ s) {t₁ : T}
  (h₁ : ∀ t, t₁ ≤ t → Function.Bijective (φ t).hom)

include hφ h₁

theorem bijective_map_of_cocone {s t : T} (hs : t₁ ≤ s) (h : s ≤ t) :
    Function.Bijective (V.map (homOfLE h)).hom := by
  have h' : (φ t).hom ∘ (V.map (homOfLE h)).hom = (φ s).hom :=
    congrArg (fun f ↦ (f.hom : V.obj s → M)) (hφ h)
  exact (Function.Bijective.of_comp_iff' (h₁ t (hs.trans h)) _).1 (h' ▸ h₁ s hs)

/-- Suppose `V` maps to `M`, and these maps are isomorphisms from time `t₁` on. Then the kernel of
`V t → M` is spanned by the bars that do not contain `t₁`. -/
theorem ker_eq_barSpan (t : T) :
    LinearMap.ker (φ t).hom = D.barSpan (fun i ↦ t₁ ∉ D.bar i) t := by
  rcases le_total t t₁ with h | h
  · rw [← D.ker_map_eq_barSpan h, ← hφ h, ModuleCat.hom_comp,
      LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 (h₁ t₁ le_rfl).1)]
  · rw [LinearMap.ker_eq_bot.2 (h₁ t h).1, eq_comm, barSpan, Submodule.span_eq_bot]
    rintro _ ⟨i, hi, rfl⟩
    exact absurd ((D.mem_bar_iff_of_bijective h
      (bijective_map_of_cocone φ hφ h₁ le_rfl h) i.val).2 i.property) hi

/-- Suppose `V` maps to `M`, and these maps are isomorphisms from time `t₁` on. Then the bars
containing `t₁` give a basis of `M`, and the image of `V t → M` is spanned by those members whose
bar contains `t`. -/
theorem range_eq_span (t : T) :
    LinearMap.range (φ t).hom = Submodule.span k
      ((D.basis t₁).map (LinearEquiv.ofBijective _ (h₁ t₁ le_rfl)) '' {i | t ∈ D.bar i.val}) := by
  have him : ((D.basis t₁).map (LinearEquiv.ofBijective _ (h₁ t₁ le_rfl)) ''
      {i | t ∈ D.bar i.val}) = (φ t₁).hom '' (D.basis t₁ '' {i | t ∈ D.bar i.val}) := by
    rw [Set.image_image]
    rfl
  rw [him, ← Submodule.map_span]
  rcases le_total t t₁ with h | h
  · change _ = (D.barSpan (fun i ↦ t ∈ D.bar i) t₁).map _
    rw [← D.range_map_eq_barSpan h, ← LinearMap.range_comp, ← ModuleCat.hom_comp, hφ h]
  · have : {i : {i // t₁ ∈ D.bar i} | t ∈ D.bar i.val} = Set.univ :=
      Set.eq_univ_of_forall fun i ↦ (D.mem_bar_iff_of_bijective h
        (bijective_map_of_cocone φ hφ h₁ le_rfl h) i.val).1 i.property
    rw [this, Set.image_univ, Basis.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.2 (h₁ t h).2, LinearMap.range_eq_top.2 (h₁ t₁ le_rfl).2]

end Cocone

section Cone

variable (E : BarcodeDecomposition κ W) (ψ : ∀ t, M ⟶ W.obj t)
  (hψ : ∀ ⦃s t : T⦄ (h : s ≤ t), ψ s ≫ W.map (homOfLE h) = ψ t) {t₀ : T}
  (h₀ : ∀ t, t ≤ t₀ → Function.Bijective (ψ t).hom)

include hψ h₀

/-- Suppose `M` maps to `W`, and these maps are isomorphisms up to time `t₀`. Then the image of
`M → W t` is spanned by the bars that contain `t₀`. -/
theorem range_eq_barSpan (t : T) :
    LinearMap.range (ψ t).hom = E.barSpan (fun i ↦ t₀ ∈ E.bar i) t := by
  rcases le_total t₀ t with h | h
  · rw [← E.range_map_eq_barSpan h, ← hψ h, ModuleCat.hom_comp, LinearMap.range_comp,
      LinearMap.range_eq_top.2 (h₀ t₀ le_rfl).2, Submodule.map_top]
  · have hb : Function.Bijective (W.map (homOfLE h)).hom := by
      have h' : (W.map (homOfLE h)).hom ∘ (ψ t).hom = (ψ t₀).hom :=
        congrArg (fun f ↦ (f.hom : M → W.obj t₀)) (hψ h)
      exact (Function.Bijective.of_comp_iff _ (h₀ t h)).1 (h' ▸ h₀ t₀ le_rfl)
    rw [LinearMap.range_eq_top.2 (h₀ t h).2, eq_comm, eq_top_iff, ← (E.basis t).span_eq, barSpan]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨i, (E.mem_bar_iff_of_bijective h hb i.val).1 i.property, rfl⟩

end Cone

section Exact

open Limits

theorem injective_image_ι_app {V W : T ⥤ ModuleCat.{v} k} (f : V ⟶ W) (t : T) :
    Function.Injective ((image.ι f).app t).hom :=
  (ModuleCat.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance t)

theorem surjective_factorThruImage_app {V W : T ⥤ ModuleCat.{v} k} (f : V ⟶ W) (t : T) :
    Function.Surjective ((factorThruImage f).app t).hom :=
  (ModuleCat.epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app _).1 inferInstance t)

theorem range_image_ι_app {V W : T ⥤ ModuleCat.{v} k} (f : V ⟶ W) (t : T) :
    LinearMap.range ((image.ι f).app t).hom = LinearMap.range (f.app t).hom := by
  have h : (factorThruImage f).app t ≫ (image.ι f).app t = f.app t := by
    rw [← NatTrans.comp_app, image.fac]
  rw [← h, ModuleCat.hom_comp, LinearMap.range_comp,
    LinearMap.range_eq_top.2 (surjective_factorThruImage_app f t), Submodule.map_top]

theorem ker_factorThruImage_app {V W : T ⥤ ModuleCat.{v} k} (f : V ⟶ W) (t : T) :
    LinearMap.ker ((factorThruImage f).app t).hom = LinearMap.ker (f.app t).hom := by
  have h : (factorThruImage f).app t ≫ (image.ι f).app t = f.app t := by
    rw [← NatTrans.comp_app, image.fac]
  rw [← h, ModuleCat.hom_comp, LinearMap.ker_comp_of_ker_eq_bot]
  exact LinearMap.ker_eq_bot.2 (injective_image_ι_app f t)

open scoped Classical in
/-- **Bars across a connecting map.** Let `M → W t → V t → M'` be exact, naturally in `t`, where
`M → W t` is an isomorphism up to time `t₀` and `V t → M'` is an isomorphism from time `t₁` on.
Then the bars of `W` that miss `t₀` are the bars of `V` that miss `t₁`. -/
theorem filter_barcode_eq_of_exact [Fintype ι] [Fintype κ] (D : BarcodeDecomposition ι V)
    (E : BarcodeDecomposition κ W)
    (φ : ∀ t, V.obj t ⟶ M') (hφ : ∀ ⦃s t : T⦄ (h : s ≤ t), V.map (homOfLE h) ≫ φ t = φ s)
    {t₁ : T} (h₁ : ∀ t, t₁ ≤ t → Function.Bijective (φ t).hom)
    (ψ : ∀ t, M ⟶ W.obj t) (hψ : ∀ ⦃s t : T⦄ (h : s ≤ t), ψ s ≫ W.map (homOfLE h) = ψ t)
    {t₀ : T} (h₀ : ∀ t, t ≤ t₀ → Function.Bijective (ψ t).hom)
    (δ : W ⟶ V) (hW : ∀ t, LinearMap.range (ψ t).hom = LinearMap.ker (δ.app t).hom)
    (hV : ∀ t, LinearMap.range (δ.app t).hom = LinearMap.ker (φ t).hom) :
    E.barcode.filter (t₀ ∉ ·) = D.barcode.filter (t₁ ∉ ·) := by
  let D' := D.ofMono (fun i ↦ t₁ ∉ D.bar i) (image.ι δ)
    (injective_image_ι_app _)
    (fun t ↦ by rw [range_image_ι_app, hV, D.ker_eq_barSpan φ hφ h₁])
  let E' := E.ofEpi (fun i ↦ t₀ ∉ E.bar i) (factorThruImage δ)
    (surjective_factorThruImage_app _)
    (fun t ↦ by
      rw [ker_factorThruImage_app, ← hW, E.range_eq_barSpan ψ hψ h₀]
      simp only [not_not])
  have h := E'.barcode_eq D'
  rw [barcode, barcode] at h
  exact (map_univ_subtype_bar E.bar (t₀ ∉ ·)).symm.trans
    (h.trans (map_univ_subtype_bar D.bar (t₁ ∉ ·)))

open scoped Classical in
/-- **Bars across a fixed space.** Let `V t → M → W t` be exact, naturally in `t`, where
`V t → M` is an isomorphism from time `t₁` on and `M → W t` is an isomorphism up to time `t₀`.
Then the bars of `W` that contain `t₀` are the complements of the bars of `V` that contain `t₁`. -/
theorem filter_barcode_eq_map_compl [Fintype ι] [Fintype κ] (D : BarcodeDecomposition ι V)
    (E : BarcodeDecomposition κ W)
    (φ : ∀ t, V.obj t ⟶ M) (hφ : ∀ ⦃s t : T⦄ (h : s ≤ t), V.map (homOfLE h) ≫ φ t = φ s)
    {t₁ : T} (h₁ : ∀ t, t₁ ≤ t → Function.Bijective (φ t).hom)
    (ψ : ∀ t, M ⟶ W.obj t) (hψ : ∀ ⦃s t : T⦄ (h : s ≤ t), ψ s ≫ W.map (homOfLE h) = ψ t)
    {t₀ : T} (h₀ : ∀ t, t ≤ t₀ → Function.Bijective (ψ t).hom)
    (hM : ∀ t, LinearMap.range (φ t).hom = LinearMap.ker (ψ t).hom) :
    E.barcode.filter (t₀ ∈ ·) = (D.barcode.filter (t₁ ∈ ·)).map compl := by
  let Ψ : (Functor.const T).obj M ⟶ W :=
    { app := ψ
      naturality s t f := by
        exact (Category.id_comp _).trans (hψ (leOfHom f)).symm }
  let E' := E.ofMono (fun i ↦ t₀ ∈ E.bar i) (image.ι Ψ)
    (injective_image_ι_app _)
    (fun t ↦ by
      rw [range_image_ι_app]
      exact E.range_eq_barSpan ψ hψ h₀ t)
  let b := (D.basis t₁).map (LinearEquiv.ofBijective _ (h₁ t₁ le_rfl))
  have hker (t : T) : LinearMap.ker (ψ t).hom = Submodule.span k (b '' {i | t ∈ D.bar i.val}) :=
    (hM t).symm.trans (D.range_eq_span φ hφ h₁ t)
  let D' : BarcodeDecomposition {i // t₁ ∈ D.bar i} (image Ψ) :=
    ofQuotient b (fun t ↦ (factorThruImage Ψ).app t)
      (fun s t h ↦ by
        rw [← (factorThruImage Ψ).naturality, Functor.const_obj_map]
        exact Category.id_comp _)
      (surjective_factorThruImage_app _) (fun i ↦ D.bar i.val)
      (fun t ↦ (ker_factorThruImage_app Ψ t).trans (hker t))
      (fun i ↦ ⟨t₀, fun hi ↦ b.ne_zero i <| (h₀ t₀ le_rfl).1 <| by
        rw [map_zero, ← LinearMap.mem_ker, hker]
        exact Submodule.subset_span ⟨i, hi, rfl⟩⟩)
  have h := E'.barcode_eq D'
  rw [barcode, barcode] at h
  refine (map_univ_subtype_bar E.bar (t₀ ∈ ·)).symm.trans (h.trans ?_)
  rw [barcode, ← map_univ_subtype_bar D.bar (t₁ ∈ ·), Multiset.map_map]
  rfl

end Exact

end BarcodeDecomposition
