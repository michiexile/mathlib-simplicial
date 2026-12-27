/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.CupProduct
public import MathlibSimplicial.AlgebraicTopology.SimplicialSet.UniversalCoefficient
public import MathlibSimplicial.TDA.PersistenceBarcode
public import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Persistent cohomology

Cohomology is contravariant, so a filtration `F : T →o PreAbstractSimplicialComplex ι` gives maps
`Hⁿ(F t) → Hⁿ(F s)` for `s ≤ t`, *backwards* in the filtration parameter. So persistent
cohomology is a persistence module over the order dual `Tᵒᵈ` (`T` with the order reversed):
`PreAbstractSimplicialComplex.persistentCohomology k F n : Tᵒᵈ ⥤ ModuleCat k`. Each `Hⁿ(F t)` is a
ring under the cup product, and the structure maps are ring maps
(`PreAbstractSimplicialComplex.persistentCohomology_map_cup`), so persistent cohomology carries
the cup product along the filtration.

## Same barcode as persistent homology

Over a field, universal coefficients (`SSet.cohomologyEquivDual`) give a natural isomorphism

  `Hⁿ(F t; k) ≅ Hom_k(Hₙ(F t; k), k)`,

so persistent cohomology is the **pointwise dual** of persistent homology
(`PreAbstractSimplicialComplex.persistentCohomologyIsoDual`). Here the dual of a persistence
module `V : T ⥤ ModuleCat k` is `PersistenceModule.dual V : Tᵒᵈ ⥤ ModuleCat k`, with
`(dual V)(t) = Hom_k(V t, k)` and the transposed structure maps.

Dualizing a barcode decomposition gives one with the same bars (`BarcodeDecomposition.dual`):
take dual bases. If `eᵢ` is the basis vector of bar `i` at `t` and `eᵢ*` the dual basis vector,
then the transpose of `V s → V t` sends `eᵢ*` at `t` to `eᵢ*` at `s` if bar `i` is alive at `s`,
and to `0` otherwise. That is the interval module of the same bar, read in the opposite
direction. So (`PreAbstractSimplicialComplex.barcode_persistentCohomology`):

  **the barcode of persistent cohomology is the barcode of persistent homology**,

with each bar `I ⊆ T` read as the same set in `Tᵒᵈ`. This is the result of de Silva, Morozov and
Vejdemo-Johansson, *Dualities in persistent (co)homology* (2011), in the form "persistent
cohomology is the pointwise (`Hom_k(-, k)`) dual". The other duality in that paper, the global
one coming from `Hom_{k[t]}(-, k[t])`, reverses the roles of births and deaths and gives relative
cohomology; see `RelativeCohomology.lean` and `GlobalDuality.lean`.

## Main declarations

* `SSet.cohomologyModuleFunctor`: `X ↦ Hⁿ(X; k)` as a functor `SSet ᵒᵖ ⥤ ModuleCat k`.
* `PreAbstractSimplicialComplex.persistentCohomology`,
  `PreAbstractSimplicialComplex.persistentCohomology_map_cup`.
* `PersistenceModule.dual`, `BarcodeDecomposition.dual`.
* `PreAbstractSimplicialComplex.persistentCohomologyIsoDual`.
* `PreAbstractSimplicialComplex.persistentCohomology_exists_barcodeDecomposition`,
  `PreAbstractSimplicialComplex.barcode_persistentCohomology`.
-/

@[expose] public section

open CategoryTheory Opposite

universe u v w

namespace SSet

variable (k : Type u) [CommRing k]

/-- The `n`-th cohomology `X ↦ Hⁿ(X; k)` as a functor `SSet ᵒᵖ ⥤ ModuleCat k`. -/
@[simps]
noncomputable def cohomologyModuleFunctor (n : ℕ) : SSet.{u}ᵒᵖ ⥤ ModuleCat.{u} k where
  obj X := ModuleCat.of k (X.unop.Cohomology k n)
  map φ := ModuleCat.ofHom (Cohomology.map k φ.unop n)
  map_id X := by ext1; exact Cohomology.map_id n
  map_comp φ ψ := by ext1; exact Cohomology.map_comp ψ.unop φ.unop n

end SSet

namespace PersistenceModule

variable {k : Type v} [Field k] {T : Type*} [Preorder T]

/-- The pointwise dual of a persistence module `V : T ⥤ ModuleCat k`: the persistence module over
`Tᵒᵈ` with `(dual V)(t) = Hom_k(V t, k)` and the transposes of the structure maps. -/
@[simps]
noncomputable def dual (V : T ⥤ ModuleCat.{v} k) : Tᵒᵈ ⥤ ModuleCat.{v} k where
  obj t := ModuleCat.of k (Module.Dual k (V.obj (OrderDual.ofDual t)))
  map {s t} h := ModuleCat.ofHom (V.map (homOfLE (leOfHom h))).hom.dualMap
  map_id t := by
    ext1
    refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
    simp only [ModuleCat.hom_id, LinearMap.id_apply]
    exact congrArg φ (V.map_homOfLE_refl_apply _)
  map_comp f g := by
    ext1
    refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    exact congrArg φ (V.map_homOfLE_apply_map_homOfLE _ _ _).symm

end PersistenceModule

namespace BarcodeDecomposition

variable {k : Type v} [Field k] {T : Type*} [Preorder T] {V : T ⥤ ModuleCat.{v} k} {ι : Type w}

open scoped Classical in
/-- **Dualizing a barcode decomposition.** If every `V t` has finitely many bars alive, the dual
bases give a barcode decomposition of `PersistenceModule.dual V` with the same bars, read in
`Tᵒᵈ`. -/
noncomputable def dual (D : BarcodeDecomposition ι V) [∀ t, Finite {i // t ∈ D.bar i}] :
    BarcodeDecomposition ι (PersistenceModule.dual V) where
  bar i := OrderDual.ofDual ⁻¹' D.bar i
  nonempty_bar i := D.nonempty_bar i
  basis t := (D.basis (OrderDual.ofDual t)).dualBasis
  map_basis s t h i := by
    apply (D.basis (OrderDual.ofDual t)).ext
    intro j
    change (D.basis (OrderDual.ofDual s)).dualBasis i
      ((V.map (homOfLE (show OrderDual.ofDual t ≤ OrderDual.ofDual s from h))).hom
        (D.basis (OrderDual.ofDual t) j)) = _
    rw [D.map_basis]
    by_cases hj : OrderDual.ofDual s ∈ D.bar j.val <;>
      by_cases hi : OrderDual.ofDual t ∈ D.bar i.val <;>
      simp only [hj, hi, dite_true, dite_false, Set.mem_preimage, map_zero]
    · erw [Module.Basis.dualBasis_apply_self, Module.Basis.dualBasis_apply_self]
      simp [Subtype.ext_iff, eq_comm]
    · erw [Module.Basis.dualBasis_apply_self]
      split_ifs with e
      · exact absurd (congrArg Subtype.val e ▸ j.property) hi
      · rfl
    · erw [Module.Basis.dualBasis_apply_self]
      split_ifs with e
      · exact absurd (congrArg Subtype.val e ▸ i.property) hj
      · rfl
    · rfl

@[simp]
theorem dual_bar (D : BarcodeDecomposition ι V) [∀ t, Finite {i // t ∈ D.bar i}] (i : ι) :
    D.dual.bar i = OrderDual.ofDual ⁻¹' D.bar i := rfl

theorem barcode_dual [Fintype ι] (D : BarcodeDecomposition ι V)
    [∀ t, Finite {i // t ∈ D.bar i}] :
    D.dual.barcode = D.barcode.map (OrderDual.ofDual ⁻¹' ·) := by
  simp only [barcode, Multiset.map_map]
  rfl

end BarcodeDecomposition

namespace PreAbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι] {T : Type*} [Preorder T] (k : Type u)

section CommRing

variable [CommRing k]

/-- The filtration `F`, read backwards: `t ↦ F t` as a functor from `Tᵒᵈ` to the opposite of the
poset of complexes. -/
@[simps]
def filtrationOp (F : T →o PreAbstractSimplicialComplex ι) :
    Tᵒᵈ ⥤ (PreAbstractSimplicialComplex ι)ᵒᵖ where
  obj t := op (F (OrderDual.ofDual t))
  map h := (homOfLE (F.monotone (leOfHom h))).op

/-- **Persistent cohomology** of a filtration: the persistence module `t ↦ Hⁿ(F t; k)` over the
order dual `Tᵒᵈ`, with the restriction maps `Hⁿ(F t) → Hⁿ(F s)` for `s ≤ t`. -/
noncomputable def persistentCohomology (F : T →o PreAbstractSimplicialComplex ι) (n : ℕ) :
    Tᵒᵈ ⥤ ModuleCat.{u} k :=
  filtrationOp F ⋙ (toSSetFunctor ι).op ⋙ SSet.cohomologyModuleFunctor k n

@[simp]
theorem persistentCohomology_obj (F : T →o PreAbstractSimplicialComplex ι) (n : ℕ) (t : Tᵒᵈ) :
    (persistentCohomology k F n).obj t = ModuleCat.of k ((F t.ofDual).Cohomology k n) := rfl

theorem persistentCohomology_map (F : T →o PreAbstractSimplicialComplex ι) (n : ℕ)
    {s t : Tᵒᵈ} (h : s ≤ t) :
    (persistentCohomology k F n).map (homOfLE h) =
      ModuleCat.ofHom (Cohomology.restrict k (F.monotone h) n) := rfl

/-- The structure maps of persistent cohomology preserve the cup product. -/
theorem persistentCohomology_map_cup (F : T →o PreAbstractSimplicialComplex ι) {s t : Tᵒᵈ}
    (h : s ≤ t) {p q n : ℕ} (hn : p + q = n) (a : (F s.ofDual).Cohomology k p)
    (b : (F s.ofDual).Cohomology k q) :
    ((persistentCohomology k F n).map (homOfLE h)).hom (SSet.Cohomology.cup hn a b) =
      SSet.Cohomology.cup hn (((persistentCohomology k F p).map (homOfLE h)).hom a)
        (((persistentCohomology k F q).map (homOfLE h)).hom b) :=
  SSet.Cohomology.map_cup _ hn a b

end CommRing

section Field

variable [Field k]

/-- Over a field, persistent cohomology is the pointwise dual of persistent homology
(universal coefficients, naturally in the filtration parameter). -/
noncomputable def persistentCohomologyIsoDual (F : T →o PreAbstractSimplicialComplex ι)
    (n : ℕ) :
    persistentCohomology k F n ≅
      PersistenceModule.dual (persistentHomology (ModuleCat.of k k) F n) :=
  NatIso.ofComponents (fun t ↦ ((F t.ofDual).toSSet.cohomologyEquivDual k n).toModuleIso)
    fun {s t} h ↦ by
      ext1
      ext a : 1
      exact SSet.cohomologyToDual_map _ a

variable {k} in
/-- Over a linear order, the bars of a barcode decomposition alive at `t` are finitely many when
there are finitely many bars. -/
theorem barcodeDecomposition_dual_aux {V : T ⥤ ModuleCat.{u} k} {κ : Type*} [Finite κ]
    (D : BarcodeDecomposition κ V) (t : T) : Finite {i // t ∈ D.bar i} :=
  Subtype.finite

variable {T' : Type*} [LinearOrder T']

/-- **Barcodes exist for persistent cohomology**, with finitely many bars: dualize a barcode
decomposition of persistent homology. -/
theorem persistentCohomology_exists_barcodeDecomposition [Finite ι]
    (F : T' →o PreAbstractSimplicialComplex ι) (n : ℕ) :
    ∃ (κ : Type) (_ : Finite κ),
      Nonempty (BarcodeDecomposition κ (persistentCohomology k F n)) := by
  obtain ⟨κ, _, ⟨D⟩⟩ := persistentHomology_exists_barcodeDecomposition k F n
  have := barcodeDecomposition_dual_aux D
  exact ⟨κ, inferInstance, ⟨D.dual.ofIso (persistentCohomologyIsoDual k F n).symm⟩⟩

/-- **Persistent cohomology and persistent homology have the same barcode.** Every barcode
decomposition of degree-`n` persistent cohomology has, as its barcode, the barcode of degree-`n`
persistent homology, each bar read as a subset of `T'ᵒᵈ`. -/
theorem barcode_persistentCohomology [Finite ι] {F : T' →o PreAbstractSimplicialComplex ι}
    {n : ℕ} {κ : Type*} [Fintype κ] (E : BarcodeDecomposition κ (persistentCohomology k F n)) :
    E.barcode = (persistenceBarcode k F n).map (OrderDual.ofDual ⁻¹' ·) := by
  obtain ⟨κ', _, ⟨D⟩⟩ := persistentHomology_exists_barcodeDecomposition k F n
  have := barcodeDecomposition_dual_aux D
  let := Fintype.ofFinite κ'
  rw [← barcode_eq_persistenceBarcode k D, ← BarcodeDecomposition.barcode_dual,
    ← BarcodeDecomposition.barcode_ofIso D.dual (persistentCohomologyIsoDual k F n).symm]
  exact E.barcode_eq _

end Field

end PreAbstractSimplicialComplex
