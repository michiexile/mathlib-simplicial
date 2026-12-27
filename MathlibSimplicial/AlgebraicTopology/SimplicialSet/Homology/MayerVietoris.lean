/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialSet.Homology.RelativeConnecting
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# The Mayer–Vietoris sequence and excision for simplicial sets

Consider a pushout square of simplicial sets in which `t` is injective:
```
X₁ --t--> X₂
|         |
l         r
v         v
X₃ --b--> X₄
```
The main example is `X₁ = A ∩ B`, `X₂ = A`, `X₃ = B`, `X₄ = A ∪ B`.

Chains in degree `n` are a coproduct of copies of the coefficients `R` over the `n`-simplices, and
this construction preserves colimits. So the chain complexes form a pushout square as well
(`SSet.isPushout_chainComplexMap`). Both results of this file are read off from that square:

* **Mayer–Vietoris.** The square gives a short exact sequence of chain complexes
  `0 → C(X₁) → C(X₂) ⊞ C(X₃) → C(X₄) → 0`, and its long exact homology sequence is the
  Mayer–Vietoris sequence.
* **Excision.** A pushout square induces an isomorphism on the cokernels of its horizontal maps, so
  `Hₙ(X₂, X₁) ≅ Hₙ(X₄, X₃)`.

Here `⊞` is Mathlib's notation for a biproduct, the categorical version of a direct sum. A map into
`A ⊞ B` is given by its two components as `biprod.lift f g`, and a map out of it as
`biprod.desc f g`.

## Main declarations

* `CategoryTheory.IsPushout.isIso_of_isColimit_cokernelCofork`: a pushout square identifies the
  cokernels of its horizontal maps.
* `SSet.isPushout_chainComplexMap`.
* `SSet.mayerVietorisδ` and the exactness statements `SSet.mayerVietoris_exact₁`,
  `SSet.mayerVietoris_exact₂`, `SSet.mayerVietoris_exact₃`.
* `SSet.isIso_mayerVietorisδ`, `SSet.mayerVietorisδ_naturality`.
* `SSetPair.isIso_homologyMap_of_isPushout`: excision.
-/

@[expose] public section

open CategoryTheory Limits Simplicial

universe w

/-- A pushout square induces an isomorphism between the cokernels of its horizontal maps. -/
theorem CategoryTheory.IsPushout.isIso_of_isColimit_cokernelCofork {C : Type*} [Category* C]
    [HasZeroMorphisms C] {K₁ K₂ K₃ K₄ Q Q' : C} {t : K₁ ⟶ K₂} {l : K₁ ⟶ K₃} {r : K₂ ⟶ K₄}
    {b : K₃ ⟶ K₄} (sq : IsPushout t l r b) {p : K₂ ⟶ Q} {q : K₄ ⟶ Q'} (hp : t ≫ p = 0)
    (hq : b ≫ q = 0) (cp : IsColimit (CokernelCofork.ofπ p hp))
    (cq : IsColimit (CokernelCofork.ofπ q hq)) (φ : Q ⟶ Q') (h : r ≫ q = p ≫ φ) : IsIso φ := by
  let g : K₄ ⟶ Q := sq.desc p 0 (by rw [hp, comp_zero])
  have hg : b ≫ g = 0 := sq.inr_desc _ _ _
  have hg' : r ≫ g = p := sq.inl_desc _ _ _
  let k : Q' ⟶ Q := cq.desc (CokernelCofork.ofπ g hg)
  have hk : q ≫ k = g := cq.fac (CokernelCofork.ofπ g hg) WalkingParallelPair.one
  have : Epi p := epi_of_isColimit_cofork cp
  have : Epi q := epi_of_isColimit_cofork cq
  refine ⟨k, ?_, ?_⟩
  · rw [← cancel_epi p, ← Category.assoc, ← h, Category.assoc, hk, hg', Category.comp_id]
  · rw [← cancel_epi q, ← Category.assoc, hk, Category.comp_id]
    refine sq.hom_ext ?_ ?_
    · rw [← Category.assoc, hg', h]
    · rw [← Category.assoc, hg, zero_comp, hq]

namespace SSet

variable {A : Type*} [Category* A] [HasCoproducts.{w} A] [Abelian A] (R : A)

noncomputable instance : PreservesColimitsOfShape WalkingSpan
    ((SSet.chainComplexFunctor.{w} A).obj R) :=
  HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n ↦
    inferInstanceAs (PreservesColimitsOfShape WalkingSpan
      ((evaluation SimplexCategoryᵒᵖ (Type w)).obj (.op ⦋n⦌) ⋙ sigmaConst.obj R))

variable {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}

/-- A pushout square of simplicial sets gives a pushout square of chain complexes. -/
theorem isPushout_chainComplexMap (sq : IsPushout t l r b) :
    IsPushout (chainComplexMap t R) (chainComplexMap l R) (chainComplexMap r R)
      (chainComplexMap b R) :=
  sq.map ((SSet.chainComplexFunctor A).obj R)

theorem mono_chainComplexMap (f : X₁ ⟶ X₂) [Mono f] : Mono (chainComplexMap f R) :=
  inferInstanceAs (Mono (SSet.chainComplexMap (SSetPair.of f).hom R))

theorem mono_of_isPushout (sq : IsPushout t l r b) [Mono t] : Mono b :=
  (MorphismProperty.monomorphisms SSet).of_isPushout sq.flip ‹Mono t›

/-- The short complex `C(X₁) → C(X₂) ⊞ C(X₃) → C(X₄)` of chain complexes. -/
noncomputable abbrev mayerVietorisShortComplex (sq : CommSq t l r b) :
    ShortComplex (ChainComplex A ℕ) :=
  ShortComplex.mk (X₁ := X₁.chainComplex R) (X₂ := X₂.chainComplex R ⊞ X₃.chainComplex R)
    (X₃ := X₄.chainComplex R)
    (biprod.lift (chainComplexMap t R) (-chainComplexMap l R))
    (biprod.desc (chainComplexMap r R) (chainComplexMap b R)) (by
      rw [biprod.lift_desc, Preadditive.neg_comp, ← Functor.map_comp, ← Functor.map_comp, sq.w,
        add_neg_cancel])

/-- The sequence `0 → C(X₁) → C(X₂) ⊞ C(X₃) → C(X₄) → 0` is exact. -/
theorem shortExact_mayerVietoris (sq : IsPushout t l r b) [Mono t] :
    (mayerVietorisShortComplex R sq.toCommSq).ShortExact where
  exact := (isPushout_chainComplexMap R sq).exact_shortComplex
  mono_f := by
    have := mono_chainComplexMap R t
    have h := biprod.lift_fst (chainComplexMap t R) (-chainComplexMap l R)
    exact mono_of_mono_fac h
  epi_g := (isPushout_chainComplexMap R sq).epi_shortComplex_g

noncomputable instance (n : ℕ) : PreservesBinaryBiproducts
    (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) n) :=
  preservesBinaryBiproducts_of_preservesBiproducts _

/-- The map `Hₙ(X₁) → Hₙ(X₂) ⊞ Hₙ(X₃)` of the Mayer–Vietoris sequence, `x ↦ (t x, -l x)`. -/
noncomputable def mayerVietorisι (t : X₁ ⟶ X₂) (l : X₁ ⟶ X₃) (n : ℕ) :
    X₁.homology R n ⟶ X₂.homology R n ⊞ X₃.homology R n :=
  biprod.lift (SSet.homologyMap t R n) (-SSet.homologyMap l R n)

/-- The map `Hₙ(X₂) ⊞ Hₙ(X₃) → Hₙ(X₄)` of the Mayer–Vietoris sequence, `(x, y) ↦ r x + b y`. -/
noncomputable def mayerVietorisπ (r : X₂ ⟶ X₄) (b : X₃ ⟶ X₄) (n : ℕ) :
    X₂.homology R n ⊞ X₃.homology R n ⟶ X₄.homology R n :=
  biprod.desc (SSet.homologyMap r R n) (SSet.homologyMap b R n)

/-- Homology commutes with the biproduct in the middle of the Mayer–Vietoris sequence. -/
noncomputable def homologyBiprodIso (X Y : SSet.{w}) (n : ℕ) :
    (X.chainComplex R ⊞ Y.chainComplex R).homology n ≅ X.homology R n ⊞ Y.homology R n :=
  (HomologicalComplex.homologyFunctor A _ n).mapBiprod _ _

theorem homologyMap_shortComplex_f (sq : IsPushout t l r b) (n : ℕ) :
    HomologicalComplex.homologyMap (mayerVietorisShortComplex R sq.toCommSq).f n ≫
      (homologyBiprodIso R X₂ X₃ n).hom = mayerVietorisι R t l n :=
  (biprod.map_lift_mapBiprod (HomologicalComplex.homologyFunctor A _ n) _ _
    (chainComplexMap t R) (-chainComplexMap l R)).trans (by simp [mayerVietorisι])

theorem homologyMap_shortComplex_g (sq : IsPushout t l r b) (n : ℕ) :
    (homologyBiprodIso R X₂ X₃ n).hom ≫ mayerVietorisπ R r b n =
      HomologicalComplex.homologyMap (mayerVietorisShortComplex R sq.toCommSq).g n :=
  biprod.mapBiprod_hom_desc (HomologicalComplex.homologyFunctor A _ n) _ _
    (chainComplexMap r R) (chainComplexMap b R)

/-- The connecting map `Hₙ(X₄) → Hₘ(X₁)` of the Mayer–Vietoris sequence, for `m + 1 = n`. -/
noncomputable def mayerVietorisδ (sq : IsPushout t l r b) [Mono t] (n m : ℕ)
    (h : m + 1 = n := by lia) : X₄.homology R n ⟶ X₁.homology R m :=
  (shortExact_mayerVietoris R sq).δ n m (by simpa)

@[reassoc (attr := simp)]
theorem mayerVietorisδ_comp_ι (sq : IsPushout t l r b) [Mono t] (n m : ℕ)
    (h : m + 1 = n := by lia) : mayerVietorisδ R sq n m h ≫ mayerVietorisι R t l m = 0 := by
  rw [← homologyMap_shortComplex_f R sq, ← Category.assoc]
  erw [(shortExact_mayerVietoris R sq).δ_comp n m (by simpa)]
  exact zero_comp

@[reassoc (attr := simp)]
theorem mayerVietorisι_comp_π (sq : IsPushout t l r b) (n : ℕ) :
    mayerVietorisι R t l n ≫ mayerVietorisπ R r b n = 0 := by
  simp [mayerVietorisι, mayerVietorisπ, ← SSet.homologyMap_comp, sq.w]

@[reassoc (attr := simp)]
theorem mayerVietorisπ_comp_δ (sq : IsPushout t l r b) [Mono t] (n m : ℕ)
    (h : m + 1 = n := by lia) : mayerVietorisπ R r b n ≫ mayerVietorisδ R sq n m h = 0 := by
  rw [← cancel_epi (homologyBiprodIso R X₂ X₃ n).hom, reassoc_of% homologyMap_shortComplex_g R sq,
    comp_zero]
  exact (shortExact_mayerVietoris R sq).comp_δ n m (by simpa)

/-- **Mayer–Vietoris**, exactness at `Hₘ(X₁)`. -/
theorem mayerVietoris_exact₁ (sq : IsPushout t l r b) [Mono t] (n m : ℕ)
    (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (mayerVietorisδ_comp_ι R sq n m h)).Exact :=
  (ShortComplex.exact_iff_of_iso (by
    exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (homologyBiprodIso R X₂ X₃ m)
      (by simp [mayerVietorisδ]) (by simpa using (homologyMap_shortComplex_f R sq m).symm))).1
    ((shortExact_mayerVietoris R sq).homology_exact₁ n m (by simpa))

/-- **Mayer–Vietoris**, exactness at `Hₙ(X₂) ⊞ Hₙ(X₃)`. -/
theorem mayerVietoris_exact₂ (sq : IsPushout t l r b) [Mono t] (n : ℕ) :
    (ShortComplex.mk _ _ (mayerVietorisι_comp_π R sq n)).Exact :=
  (ShortComplex.exact_iff_of_iso (by
    exact ShortComplex.isoMk (Iso.refl _) (homologyBiprodIso R X₂ X₃ n) (Iso.refl _)
      (by simpa using (homologyMap_shortComplex_f R sq n).symm)
      (by simpa using homologyMap_shortComplex_g R sq n))).1
    ((shortExact_mayerVietoris R sq).homology_exact₂ n)

/-- **Mayer–Vietoris**, exactness at `Hₙ(X₄)`. -/
theorem mayerVietoris_exact₃ (sq : IsPushout t l r b) [Mono t] (n m : ℕ)
    (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (mayerVietorisπ_comp_δ R sq n m h)).Exact :=
  (ShortComplex.exact_iff_of_iso (by
    exact ShortComplex.isoMk (homologyBiprodIso R X₂ X₃ n) (Iso.refl _) (Iso.refl _)
      (by simpa using homologyMap_shortComplex_g R sq n) (by simp [mayerVietorisδ]))).1
    ((shortExact_mayerVietoris R sq).homology_exact₃ n m (by simpa))

/-- If `X₂` and `X₃` have no homology in degrees `n` and `m`, where `m + 1 = n`, the connecting map
is an isomorphism `Hₙ(X₄) ≅ Hₘ(X₁)`. -/
theorem isIso_mayerVietorisδ (sq : IsPushout t l r b) [Mono t] (n m : ℕ) (h : m + 1 = n := by lia)
    (h₂ : IsZero (X₂.homology R n)) (h₃ : IsZero (X₃.homology R n))
    (h₂' : IsZero (X₂.homology R m)) (h₃' : IsZero (X₃.homology R m)) :
    IsIso (mayerVietorisδ R sq n m h) := by
  have hn : IsZero (X₂.homology R n ⊞ X₃.homology R n) := (biprod_isZero_iff _ _).2 ⟨h₂, h₃⟩
  have hm : IsZero (X₂.homology R m ⊞ X₃.homology R m) := (biprod_isZero_iff _ _).2 ⟨h₂', h₃'⟩
  have : Mono (mayerVietorisδ R sq n m h) :=
    (mayerVietoris_exact₃ R sq n m h).mono_g (hn.eq_of_src _ _)
  have : Epi (mayerVietorisδ R sq n m h) :=
    (mayerVietoris_exact₁ R sq n m h).epi_f (hm.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The connecting map of the Mayer–Vietoris sequence is natural in the square. -/
theorem mayerVietorisδ_naturality {Y₁ Y₂ Y₃ Y₄ : SSet.{w}} {t' : Y₁ ⟶ Y₂} {l' : Y₁ ⟶ Y₃}
    {r' : Y₂ ⟶ Y₄} {b' : Y₃ ⟶ Y₄} (sq : IsPushout t l r b) (sq' : IsPushout t' l' r' b')
    [Mono t] [Mono t'] (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) (f₄ : X₄ ⟶ Y₄)
    (ht : t ≫ f₂ = f₁ ≫ t') (hl : l ≫ f₃ = f₁ ≫ l') (hr : r ≫ f₄ = f₂ ≫ r')
    (hb : b ≫ f₄ = f₃ ≫ b') (n m : ℕ) (h : m + 1 = n := by lia) :
    mayerVietorisδ R sq n m h ≫ SSet.homologyMap f₁ R m =
      SSet.homologyMap f₄ R n ≫ mayerVietorisδ R sq' n m h := by
  let φ : mayerVietorisShortComplex R sq.toCommSq ⟶ mayerVietorisShortComplex R sq'.toCommSq :=
    { τ₁ := chainComplexMap f₁ R
      τ₂ := biprod.map (chainComplexMap f₂ R) (chainComplexMap f₃ R)
      τ₃ := chainComplexMap f₄ R
      comm₁₂ := by
        apply biprod.hom_ext
        · simp only [Category.assoc, biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc]
          rw [← Functor.map_comp, ← Functor.map_comp, ht]
        · simp only [Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc,
            Preadditive.comp_neg, Preadditive.neg_comp]
          rw [← Functor.map_comp, ← Functor.map_comp, hl]
      comm₂₃ := by
        apply biprod.hom_ext'
        · simp only [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc]
          rw [← Functor.map_comp, ← Functor.map_comp, hr]
        · simp only [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc]
          rw [← Functor.map_comp, ← Functor.map_comp, hb] }
  exact HomologicalComplex.HomologySequence.δ_naturality φ
    (shortExact_mayerVietoris R sq) (shortExact_mayerVietoris R sq') n m (by simpa using h)

end SSet

namespace SSetPair

variable {A : Type*} [Category* A] [HasCoproducts.{w} A] [Abelian A] (R : A)
variable {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}

/-- The map of pairs `(X₂, X₁) ⟶ (X₄, X₃)` given by a commutative square. -/
noncomputable def ofSquare [Mono t] [Mono b] (w : t ≫ r = l ≫ b) : of t ⟶ of b :=
  homMk l r w.symm

/-- In a pushout square the relative chain complexes of the two horizontal maps agree. -/
theorem isIso_chainComplexMap_of_isPushout [Mono t] [Mono b] (sq : IsPushout t l r b) :
    IsIso (chainComplexMap (ofSquare sq.w) R) :=
  (SSet.isPushout_chainComplexMap R sq).isIso_of_isColimit_cokernelCofork
    ((of t).chainComplex_condition R) ((of b).chainComplex_condition R)
    ((of t).isColimitCokernelCoforkChainComplex R) ((of b).isColimitCokernelCoforkChainComplex R)
    _ (chainComplexShortComplexMap R (ofSquare sq.w)).comm₂₃

/-- **Excision**: in a pushout square with `X₁ ⟶ X₂` injective, `Hₙ(X₂, X₁) ≅ Hₙ(X₄, X₃)`. -/
theorem isIso_homologyMap_of_isPushout [Mono t] [Mono b] (sq : IsPushout t l r b) (n : ℕ) :
    IsIso (SSetPair.homologyMap (ofSquare sq.w) R n) := by
  have := isIso_chainComplexMap_of_isPushout R sq
  exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap _ n))

end SSetPair
