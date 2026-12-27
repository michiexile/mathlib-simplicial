/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.Basic
public import MathlibSimplicial.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris

/-!
# Mayer–Vietoris and excision for simplicial complexes

For two complexes `K` and `L` on the same vertex type, `K ⊓ L` is their intersection and `K ⊔ L`
their union (Mathlib's lattice notation). This file specializes the results of
`SimplicialSet/Homology/MayerVietoris.lean` to them:

* the **Mayer–Vietoris sequence**
  `⋯ → Hₙ(K ⊓ L) → Hₙ(K) ⊞ Hₙ(L) → Hₙ(K ⊔ L) → Hₙ₋₁(K ⊓ L) → ⋯`;
* **excision**, `Hₙ(K, K ⊓ L) ≅ Hₙ(K ⊔ L, L)`.

All that has to be checked is that `K ↦ K.toSSet` turns intersections and unions of complexes into
intersections and unions of simplicial sets. For unions this is clear, since a face of `K ⊔ L` is a
face of `K` or a face of `L`.

The coefficients `R` are an object of any abelian category with coproducts, for example a module.

## Main declarations

* `PreAbstractSimplicialComplex.isPushout_toSSet`.
* `PreAbstractSimplicialComplex.mayerVietorisδ`,
  `PreAbstractSimplicialComplex.mayerVietoris_exact₁`,
  `PreAbstractSimplicialComplex.mayerVietoris_exact₂`,
  `PreAbstractSimplicialComplex.mayerVietoris_exact₃`.
* `PreAbstractSimplicialComplex.homologySupIso`: if `K` and `L` have no homology in degrees `n`
  and `n + 1`, then `Hₙ₊₁(K ⊔ L) ≅ Hₙ(K ⊓ L)`.
* `PreAbstractSimplicialComplex.pair`, `PreAbstractSimplicialComplex.excisionIso`.
-/

@[expose] public section

open CategoryTheory Limits

universe v u w

namespace PreAbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι] (K L : PreAbstractSimplicialComplex ι)

omit [LinearOrder ι] in
theorem mem_sup {s : Finset ι} : s ∈ K ⊔ L ↔ s ∈ K ∨ s ∈ L := Iff.rfl

omit [LinearOrder ι] in
theorem mem_inf {s : Finset ι} : s ∈ K ⊓ L ↔ s ∈ K ∧ s ∈ L := Iff.rfl

/-- `K ↦ K.nerveSubcomplex` turns the intersection and union of two complexes into those of
simplicial sets. -/
theorem bicartSq_nerveSubcomplex :
    SSet.Subcomplex.BicartSq (K ⊓ L).nerveSubcomplex K.nerveSubcomplex L.nerveSubcomplex
      (K ⊔ L).nerveSubcomplex where
  sup_eq := rfl
  inf_eq := rfl

/-- The square of `K ⊓ L`, `K`, `L` and `K ⊔ L` is a pushout of simplicial sets. -/
theorem isPushout_toSSet :
    IsPushout (toSSetMap (inf_le_left : K ⊓ L ≤ K)) (toSSetMap (inf_le_right : K ⊓ L ≤ L))
      (toSSetMap (le_sup_left : K ≤ K ⊔ L)) (toSSetMap (le_sup_right : L ≤ K ⊔ L)) :=
  (bicartSq_nerveSubcomplex K L).isPushout

variable {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C] (R : C)

/-- The map `Hₙ(K ⊓ L) → Hₙ(K) ⊞ Hₙ(L)`, `x ↦ (x, -x)`. -/
noncomputable abbrev mayerVietorisι (n : ℕ) :
    (K ⊓ L).homology R n ⟶ K.homology R n ⊞ L.homology R n :=
  SSet.mayerVietorisι R (toSSetMap inf_le_left) (toSSetMap inf_le_right) n

/-- The map `Hₙ(K) ⊞ Hₙ(L) → Hₙ(K ⊔ L)`, `(x, y) ↦ x + y`. -/
noncomputable abbrev mayerVietorisπ (n : ℕ) :
    K.homology R n ⊞ L.homology R n ⟶ (K ⊔ L).homology R n :=
  SSet.mayerVietorisπ R (toSSetMap le_sup_left) (toSSetMap le_sup_right) n

/-- The connecting map `Hₙ(K ⊔ L) → Hₘ(K ⊓ L)`, for `m + 1 = n`. -/
noncomputable abbrev mayerVietorisδ (n m : ℕ) (h : m + 1 = n := by lia) :
    (K ⊔ L).homology R n ⟶ (K ⊓ L).homology R m :=
  SSet.mayerVietorisδ R (isPushout_toSSet K L) n m h

/-- **Mayer–Vietoris for complexes**, exactness at `Hₘ(K ⊓ L)`. -/
theorem mayerVietoris_exact₁ (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk (mayerVietorisδ K L R n m h) (mayerVietorisι K L R m)
      (SSet.mayerVietorisδ_comp_ι R (isPushout_toSSet K L) n m h)).Exact :=
  SSet.mayerVietoris_exact₁ R (isPushout_toSSet K L) n m h

/-- **Mayer–Vietoris for complexes**, exactness at `Hₙ(K) ⊞ Hₙ(L)`. -/
theorem mayerVietoris_exact₂ (n : ℕ) :
    (ShortComplex.mk (mayerVietorisι K L R n) (mayerVietorisπ K L R n)
      (SSet.mayerVietorisι_comp_π R (isPushout_toSSet K L) n)).Exact :=
  SSet.mayerVietoris_exact₂ R (isPushout_toSSet K L) n

/-- **Mayer–Vietoris for complexes**, exactness at `Hₙ(K ⊔ L)`. -/
theorem mayerVietoris_exact₃ (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk (mayerVietorisπ K L R n) (mayerVietorisδ K L R n m h)
      (SSet.mayerVietorisπ_comp_δ R (isPushout_toSSet K L) n m h)).Exact :=
  SSet.mayerVietoris_exact₃ R (isPushout_toSSet K L) n m h

variable {K L} in
/-- If `K` and `L` have no homology in degrees `n` and `m`, where `m + 1 = n`, then
`Hₙ(K ⊔ L) ≅ Hₘ(K ⊓ L)`. -/
noncomputable def homologySupIso (n m : ℕ) (h : m + 1 = n := by lia)
    (hK : IsZero (K.homology R n)) (hL : IsZero (L.homology R n))
    (hK' : IsZero (K.homology R m)) (hL' : IsZero (L.homology R m)) :
    (K ⊔ L).homology R n ≅ (K ⊓ L).homology R m :=
  have := SSet.isIso_mayerVietorisδ R (isPushout_toSSet K L) n m h hK hL hK' hL'
  asIso (mayerVietorisδ K L R n m h)

variable {K L} in
/-- The connecting map of the Mayer–Vietoris sequence is natural for inclusions. -/
theorem mayerVietorisδ_naturality {K' L' : PreAbstractSimplicialComplex ι} (hK : K ≤ K')
    (hL : L ≤ L') (n m : ℕ) (h : m + 1 = n := by lia) :
    mayerVietorisδ K L R n m h ≫
        PreAbstractSimplicialComplex.homologyMap R (inf_le_inf hK hL) m =
      PreAbstractSimplicialComplex.homologyMap R (sup_le_sup hK hL) n ≫
        mayerVietorisδ K' L' R n m h :=
  SSet.mayerVietorisδ_naturality R (isPushout_toSSet K L) (isPushout_toSSet K' L')
    (toSSetMap (inf_le_inf hK hL)) (toSSetMap hK) (toSSetMap hL) (toSSetMap (sup_le_sup hK hL))
    rfl rfl rfl rfl n m h

/-! ### Relative homology and excision -/

variable {K L} in
/-- The pair of simplicial sets `(L, K)` for complexes `K ≤ L`. Its homology is the relative
homology `Hₙ(L, K)`. -/
noncomputable abbrev pair (h : K ≤ L) : SSetPair.{u} :=
  SSetPair.of (toSSetMap h)

/-- **Excision for complexes**: `Hₙ(K, K ⊓ L) ≅ Hₙ(K ⊔ L, L)`. -/
noncomputable def excisionIso (n : ℕ) :
    (pair (inf_le_left : K ⊓ L ≤ K)).homology R n ≅
      (pair (le_sup_right : L ≤ K ⊔ L)).homology R n :=
  have := SSetPair.isIso_homologyMap_of_isPushout R (isPushout_toSSet K L) n
  asIso (SSetPair.homologyMap (SSetPair.ofSquare (isPushout_toSSet K L).w) R n)

end PreAbstractSimplicialComplex
