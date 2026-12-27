/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.Algebra.Homology.HomCohomology
public import MathlibSimplicial.TDA.PersistentCohomology
public import MathlibSimplicial.TDA.RelativeBarcode

/-!
# Relative persistent cohomology and its barcode

For a filtration `F` inside a complex `A`, the relative cohomology `Hⁿ(A, F t; k)` is computed from
the cochains of `A` that vanish on `F t`. If `s ≤ t`, a cochain that vanishes on `F t` also
vanishes on `F s`, so relative cohomology is contravariant in `t`, like persistent cohomology: it
is a persistence module over the order dual `Tᵒᵈ`
(`PreAbstractSimplicialComplex.relativePersistentCohomology`).

With this the four theories of de Silva, Morozov and Vejdemo-Johansson, *Dualities in persistent
(co)homology* (2011), are all defined, and their barcodes determine each other:

* absolute homology and absolute cohomology have the same barcode
  (`PreAbstractSimplicialComplex.barcode_persistentCohomology`);
* relative homology and relative cohomology have the same barcode
  (`PreAbstractSimplicialComplex.barcode_relativePersistentCohomology`);
* the relative barcode is obtained from the absolute one by moving the bounded bars up by one
  degree and replacing the unbounded bars by their complements
  (`PreAbstractSimplicialComplex.relativePersistenceBarcode_succ`).

Combining the last two gives relative cohomology from absolute homology
(`PreAbstractSimplicialComplex.barcode_relativePersistentCohomology_succ`).

As a cochain on `A` that vanishes on `F t` is the same as a functional on the relative chains
`C(A)/C(F t)`, we define relative cohomology by applying `ChainComplex.HomCohomology` to Mathlib's
relative chain complex.

## Main declarations

* `PreAbstractSimplicialComplex.relativePersistentCohomology`.
* `PreAbstractSimplicialComplex.relativePersistentCohomologyIsoDual`.
* `PreAbstractSimplicialComplex.barcode_relativePersistentCohomology`.
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace ChainComplex

variable (k : Type u) [CommRing k]

/-- `C ↦ Hⁿ(C; k)` as a contravariant functor on chain complexes of `k`-modules. -/
@[simps]
noncomputable def homCohomologyFunctor (n : ℕ) :
    (ChainComplex (ModuleCat.{u} k) ℕ)ᵒᵖ ⥤ ModuleCat.{u} k where
  obj C := ModuleCat.of k (HomCohomology k C.unop (ModuleCat.of k k) n)
  map f := ModuleCat.ofHom (HomCohomology.map k f.unop (ModuleCat.of k k) n)
  map_id _ := by ext1; exact HomCohomology.map_id k
  map_comp f g := by ext1; exact HomCohomology.map_comp k g.unop f.unop

end ChainComplex

namespace PreAbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι] (k : Type u)

section Definition

variable {T : Type*} [Preorder T] [CommRing k] (A : PreAbstractSimplicialComplex ι)
  (F : T →o PreAbstractSimplicialComplex ι) (hF : ∀ t, F t ≤ A)

/-- The relative chain complexes `C(A)/C(F t)` of a filtration `F` inside `A`, as a functor of
`t`. -/
noncomputable def relativeChains : T ⥤ ChainComplex (ModuleCat.{u} k) ℕ :=
  filtrationPair A F hF ⋙ (SSetPair.chainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k k)

/-- **Relative persistent cohomology** `t ↦ Hⁿ(A, F t; k)` of a filtration `F` inside `A`, as a
persistence module over the order dual `Tᵒᵈ`. -/
noncomputable def relativePersistentCohomology (n : ℕ) : Tᵒᵈ ⥤ ModuleCat.{u} k :=
  (orderDualEquivalence T).functor ⋙ (relativeChains k A F hF).op ⋙
    ChainComplex.homCohomologyFunctor k n

end Definition

variable [Field k]

section Preorder

variable {T : Type*} [Preorder T] (A : PreAbstractSimplicialComplex ι)
  (F : T →o PreAbstractSimplicialComplex ι) (hF : ∀ t, F t ≤ A)

/-- Over a field, relative persistent cohomology is the pointwise dual of relative persistent
homology. -/
noncomputable def relativePersistentCohomologyIsoDual (n : ℕ) :
    relativePersistentCohomology k A F hF n ≅
      PersistenceModule.dual (relativePersistentHomology A F hF (ModuleCat.of k k) n) :=
  NatIso.ofComponents
    (fun t ↦ (ChainComplex.homCohomologyEquivDual
      ((relativeChains k A F hF).obj t.ofDual) n).toModuleIso)
    fun {s t} h ↦ by
      ext1
      ext a : 1
      exact ChainComplex.homCohomologyToDual_map _
        ((relativeChains k A F hF).map (homOfLE (leOfHom h : t.ofDual ≤ s.ofDual))) a

end Preorder

variable {T : Type*} [LinearOrder T] (A : PreAbstractSimplicialComplex ι)
  (F : T →o PreAbstractSimplicialComplex ι) (hF : ∀ t, F t ≤ A) [Finite ι]

/-- **Barcodes exist for relative persistent cohomology** over a field. -/
theorem relativePersistentCohomology_exists_barcodeDecomposition (n : ℕ) :
    ∃ (κ : Type) (_ : Finite κ),
      Nonempty (BarcodeDecomposition κ (relativePersistentCohomology k A F hF n)) := by
  obtain ⟨κ, _, ⟨D⟩⟩ := relativePersistentHomology_exists_barcodeDecomposition k A F hF n
  have := barcodeDecomposition_dual_aux D
  exact ⟨κ, inferInstance, ⟨D.dual.ofIso (relativePersistentCohomologyIsoDual k A F hF n).symm⟩⟩

variable {A F hF}

/-- **Relative persistent cohomology and relative persistent homology have the same barcode**,
each bar read as a subset of `Tᵒᵈ`. -/
theorem barcode_relativePersistentCohomology {n : ℕ} {κ : Type*} [Fintype κ]
    (E : BarcodeDecomposition κ (relativePersistentCohomology k A F hF n)) :
    E.barcode = (relativePersistenceBarcode k A F hF n).map (OrderDual.ofDual ⁻¹' ·) := by
  obtain ⟨κ', _, ⟨D⟩⟩ := relativePersistentHomology_exists_barcodeDecomposition k A F hF n
  have := barcodeDecomposition_dual_aux D
  let := Fintype.ofFinite κ'
  rw [← barcode_eq_relativePersistenceBarcode k A F hF D, ← BarcodeDecomposition.barcode_dual,
    ← BarcodeDecomposition.barcode_ofIso D.dual
      (relativePersistentCohomologyIsoDual k A F hF n).symm]
  exact E.barcode_eq _

open scoped Classical in
/-- **Relative cohomology from absolute homology**: if `F` starts empty and ends at `A`, the bars
of `Hᵐ⁺¹(A, F)` are the bars of `Hₘ(F)` that end, and the complements of the bars of `Hₘ₊₁(F)` that
do not. -/
theorem barcode_relativePersistentCohomology_succ {t₀ t₁ : T} (h₀ : F t₀ = ⊥) (h₁ : F t₁ = A)
    {m : ℕ} {κ : Type*} [Fintype κ]
    (E : BarcodeDecomposition κ (relativePersistentCohomology k A F hF (m + 1))) :
    E.barcode = ((persistenceBarcode k F m).filter (t₁ ∉ ·) +
      ((persistenceBarcode k F (m + 1)).filter (t₁ ∈ ·)).map compl).map
        (OrderDual.ofDual ⁻¹' ·) := by
  rw [barcode_relativePersistentCohomology, relativePersistenceBarcode_succ k hF h₀ h₁]

end PreAbstractSimplicialComplex
