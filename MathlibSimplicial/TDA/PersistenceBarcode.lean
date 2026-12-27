/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.EulerPoincare
public import MathlibSimplicial.TDA.Barcode
public import MathlibSimplicial.TDA.Persistence

/-!
# Barcodes of persistent homology

For a filtration `F : T →o PreAbstractSimplicialComplex ι` over any linear order `T` (for example
`ℝ` or `ℝ≥0`), with finitely many vertices, and a field `k`, the persistent homology
`t ↦ Hₙ(F t; k)` has a barcode decomposition with finitely many bars, and the barcode is unique.

## Proof: discretization

A filtration on a finite vertex type takes only finitely many values, and since `T` is linearly
ordered those values form a finite chain `S = Set.range F` of complexes. The filtration factors
as `T → S → PreAbstractSimplicialComplex ι`, so its persistent homology is the pullback of the
persistent homology of the inclusion of `S`, a persistence module over a *finite* linear order.
That one decomposes by `BarcodeDecomposition.exists_of_finite`, and pulling back along the
monotone map `T → S` gives the decomposition over `T`
(`BarcodeDecomposition.exists_of_iso_comp`). Each bar is the preimage of a closed interval of
`S`: for a filtration indexed by `ℝ` with the usual closed sublevel conventions, a half-open
interval `[a, b)` or a ray `[a, ∞)`.

## Main declarations

* `PreAbstractSimplicialComplex.persistentHomology_exists_barcodeDecomposition`: existence.
* `PreAbstractSimplicialComplex.persistenceBarcode`: the barcode, as a multiset of bars.
* `PreAbstractSimplicialComplex.barcode_eq_persistenceBarcode`: any barcode decomposition has
  this barcode (uniqueness).
* `PreAbstractSimplicialComplex.persistentBetti_eq_card`: the persistent Betti number
  `β_n^{s,t}` counts the bars containing `s` and `t`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace PreAbstractSimplicialComplex

variable {ι : Type u}

/-- There are finitely many simplicial complexes on a finite vertex type. -/
instance [Finite ι] : Finite (PreAbstractSimplicialComplex ι) := by
  classical
  have := Fintype.ofFinite ι
  exact Finite.of_injective _ (SetLike.coe_injective (A := PreAbstractSimplicialComplex ι))

/-- The range of a monotone map out of a linear order is a chain, so it is linearly ordered. -/
@[instance_reducible]
noncomputable def linearOrderRange {T P : Type*} [LinearOrder T] [PartialOrder P] (F : T →o P) :
    LinearOrder (Set.range F) :=
  { (inferInstance : PartialOrder (Set.range F)) with
    le_total := by
      rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
      rcases le_total a b with h | h
      exacts [.inl (F.monotone h), .inr (F.monotone h)]
    toDecidableLE := Classical.decRel _ }

variable [LinearOrder ι] {T : Type*} [LinearOrder T] (k : Type u) [Field k]

/-- **Barcodes exist for persistent homology.** The persistent homology over a field of a
filtration of a complex with finitely many vertices, indexed by any linear order, has a barcode
decomposition with finitely many bars. -/
theorem persistentHomology_exists_barcodeDecomposition [Finite ι]
    (F : T →o PreAbstractSimplicialComplex ι) (n : ℕ) :
    ∃ (κ : Type) (_ : Finite κ),
      Nonempty (BarcodeDecomposition κ (persistentHomology (ModuleCat.of k k) F n)) := by
  let := linearOrderRange F
  -- The finite chain `S` of complexes that occur, and the factorization `T → S → complexes`.
  let G : Set.range F →o PreAbstractSimplicialComplex ι := ⟨Subtype.val, fun _ _ h ↦ h⟩
  let π : T →o Set.range F := ⟨Set.rangeFactorization F, fun _ _ h ↦ F.monotone h⟩
  have : ∀ s, FiniteDimensional k ((persistentHomology (ModuleCat.of k k) G n).obj s) :=
    fun s ↦ (s.val).finiteDimensional_homology k n
  exact BarcodeDecomposition.exists_of_iso_comp _ (persistentHomology (ModuleCat.of k k) G n) π
    (Iso.refl _)

/-- The barcode of the degree-`n` persistent homology of a filtration over a field: the multiset
of bars of any barcode decomposition (they all agree by `barcode_eq_persistenceBarcode`). -/
noncomputable def persistenceBarcode [Finite ι] (F : T →o PreAbstractSimplicialComplex ι)
    (n : ℕ) : Multiset (Set T) :=
  have h := persistentHomology_exists_barcodeDecomposition k F n
  haveI := h.choose_spec.fst
  letI := Fintype.ofFinite h.choose
  h.choose_spec.snd.some.barcode

/-- **Uniqueness**: every barcode decomposition of persistent homology has barcode
`persistenceBarcode k F n`. -/
theorem barcode_eq_persistenceBarcode [Finite ι] {F : T →o PreAbstractSimplicialComplex ι}
    {n : ℕ} {κ : Type*} [Fintype κ]
    (D : BarcodeDecomposition κ (persistentHomology (ModuleCat.of k k) F n)) :
    D.barcode = persistenceBarcode k F n :=
  have h := persistentHomology_exists_barcodeDecomposition k F n
  haveI := h.choose_spec.fst
  let := Fintype.ofFinite h.choose
  D.barcode_eq _

/-- The persistent Betti number `β_n^{s,t}` is the number of bars alive at both `s` and `t`. -/
theorem persistentBetti_eq_card {F : T →o PreAbstractSimplicialComplex ι} {n : ℕ} {κ : Type*}
    [Finite κ] (D : BarcodeDecomposition κ (persistentHomology (ModuleCat.of k k) F n))
    {s t : T} (h : s ≤ t) :
    persistentBetti k F n h = Nat.card {i // s ∈ D.bar i ∧ t ∈ D.bar i} :=
  D.finrank_range_map h

end PreAbstractSimplicialComplex
