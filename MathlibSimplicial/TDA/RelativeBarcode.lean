/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.Computations
public import MathlibSimplicial.TDA.AbsoluteRelative
public import MathlibSimplicial.TDA.Lifespan
public import MathlibSimplicial.TDA.PersistenceBarcode

/-!
# The barcode of relative persistent homology

Let `F` be a filtration inside a complex `A` with finitely many vertices, which starts empty
(`F t₀ = ⊥`) and ends at `A` (`F t₁ = A`). `AbsoluteRelative.lean` compares absolute persistent
homology `t ↦ Hₘ(F t)` and relative persistent homology `t ↦ Hₙ(A, F t)` as persistence modules.
This file states the comparison in terms of barcodes, which is how de Silva, Morozov and
Vejdemo-Johansson put it (*Dualities in persistent (co)homology*, 2011, Prop. 2.4):

* a bar of `Hₘ(F)` that is not alive at `t₁` (a class that is born and dies) is also a bar of
  `Hₘ₊₁(A, F)`, one degree higher
  (`PreAbstractSimplicialComplex.filter_relativePersistenceBarcode_succ`);
* a bar of `Hₙ(F)` that is alive at `t₁` (a class that survives in `A`), say `[b, ∞)`, gives the
  bar `(-∞, b)` of `Hₙ(A, F)` in the same degree
  (`PreAbstractSimplicialComplex.filter_relativePersistenceBarcode_map_compl`).

Together these describe all bars, so **the absolute and the relative barcode determine each
other** (`PreAbstractSimplicialComplex.relativePersistenceBarcode_succ` and
`PreAbstractSimplicialComplex.relativePersistenceBarcode_zero`).

A bar is a subset of the index order `T`, so the second statement says "complement" where the paper
says "`[b, ∞)` becomes `(-∞, b)`". No assumption on endpoints of bars is needed.

## Proof

The long exact sequence of the pair `(A, F t)` is natural in `t`:

  `Hₙ(F t) → Hₙ(A) → Hₙ(A, F t) → Hₙ₋₁(F t) → Hₙ₋₁(A)`,

and its terms `Hₙ(A)`, `Hₙ₋₁(A)` do not depend on `t`. The two statements are the general facts
`BarcodeDecomposition.filter_barcode_eq_map_compl` and
`BarcodeDecomposition.filter_barcode_eq_of_exact` of `Lifespan.lean`, applied to the first and the
last three terms.

## Main declarations

* `PreAbstractSimplicialComplex.relativePersistentHomology_exists_barcodeDecomposition`.
* `PreAbstractSimplicialComplex.relativePersistenceBarcode`.
* `PreAbstractSimplicialComplex.relativePersistenceBarcode_zero`,
  `PreAbstractSimplicialComplex.relativePersistenceBarcode_succ`.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace SSetPair

variable {k : Type u} [Field k] (P : SSetPair.{u}) (n : ℕ)

theorem range_homologyMap_eq_ker :
    LinearMap.range (SSet.homologyMap P.hom (ModuleCat.of k k) n).hom =
      LinearMap.ker (P.homologyπ (ModuleCat.of k k) n).hom :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 (P.homology_exact₂ (ModuleCat.of k k) n)

theorem range_homologyπ_eq_ker (m : ℕ) (h : m + 1 = n) :
    LinearMap.range (P.homologyπ (ModuleCat.of k k) n).hom =
      LinearMap.ker (P.homologyδ (ModuleCat.of k k) n m h).hom :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 (P.homology_exact₃ (ModuleCat.of k k) n m h)

theorem range_homologyδ_eq_ker (m : ℕ) (h : m + 1 = n) :
    LinearMap.range (P.homologyδ (ModuleCat.of k k) n m h).hom =
      LinearMap.ker (SSet.homologyMap P.hom (ModuleCat.of k k) m).hom :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 (P.homology_exact₁ (ModuleCat.of k k) n m h)

theorem surjective_homologyπ_zero :
    Function.Surjective (P.homologyπ (ModuleCat.of k k) 0).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

end SSetPair

namespace PreAbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι] (k : Type u) [Field k]

/-- Relative homology of a pair of complexes on a finite vertex type is finite-dimensional. -/
theorem finiteDimensional_homology_pair [Finite ι] {K A : PreAbstractSimplicialComplex ι}
    (h : K ≤ A) (n : ℕ) :
    FiniteDimensional k ((pair h).homology (ModuleCat.of k k) n : ModuleCat.{u} k) := by
  have : FiniteDimensional k ((pair h).right.homology (ModuleCat.of k k) n : ModuleCat.{u} k) :=
    A.finiteDimensional_homology k n
  cases n with
  | zero => exact Module.Finite.of_surjective _ ((pair h).surjective_homologyπ_zero (k := k))
  | succ m =>
    have : FiniteDimensional k ((pair h).left.homology (ModuleCat.of k k) m : ModuleCat.{u} k) :=
      K.finiteDimensional_homology k m
    have hk : FiniteDimensional k
        (LinearMap.ker ((pair h).homologyδ (ModuleCat.of k k) (m + 1) m rfl).hom) := by
      rw [← (pair h).range_homologyπ_eq_ker (k := k) (m + 1) m rfl]
      infer_instance
    have := Module.Finite.equiv (LinearMap.quotKerEquivRange
      ((pair h).homologyδ (ModuleCat.of k k) (m + 1) m rfl).hom).symm
    exact Module.Finite.of_submodule_quotient
      (LinearMap.ker ((pair h).homologyδ (ModuleCat.of k k) (m + 1) m rfl).hom)

variable {T : Type*} [LinearOrder T] (A : PreAbstractSimplicialComplex ι)
  (F : T →o PreAbstractSimplicialComplex ι) (hF : ∀ t, F t ≤ A)

/-- **Barcodes exist for relative persistent homology** over a field, with finitely many bars. -/
theorem relativePersistentHomology_exists_barcodeDecomposition [Finite ι] (n : ℕ) :
    ∃ (κ : Type) (_ : Finite κ), Nonempty (BarcodeDecomposition κ
      (relativePersistentHomology A F hF (ModuleCat.of k k) n)) := by
  let := linearOrderRange F
  let G : Set.range F →o PreAbstractSimplicialComplex ι := ⟨Subtype.val, fun _ _ h ↦ h⟩
  let π : T →o Set.range F := ⟨Set.rangeFactorization F, fun _ _ h ↦ F.monotone h⟩
  have hG : ∀ s, G s ≤ A := by
    rintro ⟨_, t, rfl⟩
    exact hF t
  have : ∀ s, FiniteDimensional k
      ((relativePersistentHomology A G hG (ModuleCat.of k k) n).obj s) :=
    fun s ↦ finiteDimensional_homology_pair k (hG s) n
  exact BarcodeDecomposition.exists_of_iso_comp _
    (relativePersistentHomology A G hG (ModuleCat.of k k) n) π (Iso.refl _)

/-- The barcode of relative persistent homology `t ↦ Hₙ(A, F t)` over a field. -/
noncomputable def relativePersistenceBarcode [Finite ι] (n : ℕ) : Multiset (Set T) :=
  have h := relativePersistentHomology_exists_barcodeDecomposition k A F hF n
  haveI := h.choose_spec.fst
  letI := Fintype.ofFinite h.choose
  h.choose_spec.snd.some.barcode

/-- Every barcode decomposition of relative persistent homology has barcode
`relativePersistenceBarcode`. -/
theorem barcode_eq_relativePersistenceBarcode [Finite ι] {n : ℕ} {κ : Type*} [Fintype κ]
    (D : BarcodeDecomposition κ (relativePersistentHomology A F hF (ModuleCat.of k k) n)) :
    D.barcode = relativePersistenceBarcode k A F hF n :=
  have h := relativePersistentHomology_exists_barcodeDecomposition k A F hF n
  haveI := h.choose_spec.fst
  let := Fintype.ofFinite h.choose
  D.barcode_eq _

variable {F}

theorem isZero_homology_of_eq_bot {K : PreAbstractSimplicialComplex ι} (hK : K = ⊥) (n : ℕ) :
    IsZero (K.homology (C := ModuleCat.{u} k) (ModuleCat.of k k) n) := by
  subst hK
  exact isZero_homology_of_card_le _ _ (d := 0) (fun _ h ↦ h.elim) (Nat.zero_le _)

theorem bijective_homologyMap_of_eq {K L : PreAbstractSimplicialComplex ι} (h : K ≤ L)
    (e : K = L) (n : ℕ) : Function.Bijective
      (PreAbstractSimplicialComplex.homologyMap (C := ModuleCat.{u} k) (ModuleCat.of k k) h n).hom
    := by
  subst e
  have : PreAbstractSimplicialComplex.homologyMap (C := ModuleCat.{u} k) (ModuleCat.of k k) h n =
      𝟙 _ := (homologyFunctor ι (ModuleCat.of k k) n).map_id K
  rw [this]
  exact Function.bijective_id

/-- `Hₙ(A) → Hₙ(A, ∅)` is an isomorphism. -/
theorem bijective_homologyπ_of_eq_bot {K A : PreAbstractSimplicialComplex ι} (h : K ≤ A)
    (hK : K = ⊥) (n : ℕ) :
    Function.Bijective ((pair h).homologyπ (ModuleCat.of k k) n).hom := by
  constructor
  · rw [← LinearMap.ker_eq_bot, ← SSetPair.range_homologyMap_eq_ker, LinearMap.range_eq_bot]
    exact congrArg ModuleCat.Hom.hom ((isZero_homology_of_eq_bot k hK n).eq_of_src _ 0)
  · cases n with
    | zero => exact SSetPair.surjective_homologyπ_zero _
    | succ m =>
      rw [← LinearMap.range_eq_top, SSetPair.range_homologyπ_eq_ker _ _ m rfl, LinearMap.ker_eq_top]
      exact congrArg ModuleCat.Hom.hom ((isZero_homology_of_eq_bot k hK m).eq_of_tgt _ 0)

section Correspondence

variable {A} {t₀ t₁ : T}

/-- The map `Hₙ(F t) → Hₙ(A)`, with source written as a value of persistent homology. -/
noncomputable def persistentHomologyToAmbient (n : ℕ) (t : T) :
    (persistentHomology (C := ModuleCat.{u} k) (ModuleCat.of k k) F n).obj t ⟶
      A.homology (ModuleCat.of k k) n :=
  PreAbstractSimplicialComplex.homologyMap (ModuleCat.of k k) (hF t) n

/-- The map `Hₙ(A) → Hₙ(A, F t)`, with target written as a value of relative persistent
homology. -/
noncomputable def ambientToRelative (n : ℕ) (t : T) :
    A.homology (C := ModuleCat.{u} k) (ModuleCat.of k k) n ⟶
      (relativePersistentHomology A F hF (ModuleCat.of k k) n).obj t :=
  ((filtrationPair A F hF).obj t).homologyπ (ModuleCat.of k k) n

/-- The connecting maps `Hₘ₊₁(A, F t) → Hₘ(F t)`, as a morphism of persistence modules. -/
noncomputable def relativePersistentHomologyδ (m : ℕ) :
    relativePersistentHomology A F hF (ModuleCat.of k k) (m + 1) ⟶
      persistentHomology (C := ModuleCat.{u} k) (ModuleCat.of k k) F m where
  app t := ((filtrationPair A F hF).obj t).homologyδ (ModuleCat.of k k) (m + 1) m rfl
  naturality _ _ f := (SSetPair.homologyδ_naturality (ModuleCat.of k k)
    ((filtrationPair A F hF).map f) (m + 1) m rfl).symm

theorem bijective_persistentHomologyToAmbient (h₁ : F t₁ = A) (n : ℕ) (t : T) (ht : t₁ ≤ t) :
    Function.Bijective (persistentHomologyToAmbient k hF n t).hom :=
  bijective_homologyMap_of_eq k (hF t) (le_antisymm (hF t) (h₁ ▸ F.monotone ht)) n

theorem bijective_ambientToRelative (h₀ : F t₀ = ⊥) (n : ℕ) (t : T) (ht : t ≤ t₀) :
    Function.Bijective (ambientToRelative k hF n t).hom :=
  bijective_homologyπ_of_eq_bot k (hF t) (le_bot_iff.1 (h₀ ▸ F.monotone ht)) n

theorem persistentHomologyToAmbient_naturality (n : ℕ) ⦃s t : T⦄ (h : s ≤ t) :
    (persistentHomology (ModuleCat.of k k) F n).map (homOfLE h) ≫
      persistentHomologyToAmbient k hF n t = persistentHomologyToAmbient k hF n s :=
  (homologyMap_comp _ (F.monotone h) (hF t) n).symm

theorem ambientToRelative_naturality (n : ℕ) ⦃s t : T⦄ (h : s ≤ t) :
    ambientToRelative k hF n s ≫
      (relativePersistentHomology A F hF (ModuleCat.of k k) n).map (homOfLE h) =
      ambientToRelative k hF n t :=
  (SSetPair.homologyπ_naturality (ModuleCat.of k k)
    ((filtrationPair A F hF).map (homOfLE h)) n).trans
    ((congrArg (· ≫ _) (SSet.homologyMap_id _ (ModuleCat.of k k) n)).trans (Category.id_comp _))

theorem range_persistentHomologyToAmbient (n : ℕ) (t : T) :
    LinearMap.range (persistentHomologyToAmbient k hF n t).hom =
      LinearMap.ker (ambientToRelative k hF n t).hom :=
  SSetPair.range_homologyMap_eq_ker ((filtrationPair A F hF).obj t) n

theorem range_ambientToRelative (m : ℕ) (t : T) :
    LinearMap.range (ambientToRelative k hF (m + 1) t).hom =
      LinearMap.ker ((relativePersistentHomologyδ k hF m).app t).hom :=
  SSetPair.range_homologyπ_eq_ker ((filtrationPair A F hF).obj t) (m + 1) m rfl

theorem range_relativePersistentHomologyδ (m : ℕ) (t : T) :
    LinearMap.range ((relativePersistentHomologyδ k hF m).app t).hom =
      LinearMap.ker (persistentHomologyToAmbient k hF m t).hom :=
  SSetPair.range_homologyδ_eq_ker ((filtrationPair A F hF).obj t) (m + 1) m rfl

variable [Finite ι]

open scoped Classical in
/-- **Bounded bars.** The bars of `Hₘ₊₁(A, F)` that are not alive at the start are the bars of
`Hₘ(F)` that are not alive at the end. -/
theorem filter_relativePersistenceBarcode_succ (h₀ : F t₀ = ⊥) (h₁ : F t₁ = A) (m : ℕ) :
    (relativePersistenceBarcode k A F hF (m + 1)).filter (t₀ ∉ ·) =
      (persistenceBarcode k F m).filter (t₁ ∉ ·) := by
  obtain ⟨κ, _, ⟨D⟩⟩ := persistentHomology_exists_barcodeDecomposition k F m
  obtain ⟨κ', _, ⟨E⟩⟩ := relativePersistentHomology_exists_barcodeDecomposition k A F hF (m + 1)
  let := Fintype.ofFinite κ
  let := Fintype.ofFinite κ'
  rw [← barcode_eq_persistenceBarcode k D, ← barcode_eq_relativePersistenceBarcode k A F hF E]
  exact D.filter_barcode_eq_of_exact E _ (persistentHomologyToAmbient_naturality k hF m)
    (bijective_persistentHomologyToAmbient k hF h₁ m) _
    (ambientToRelative_naturality k hF (m + 1)) (bijective_ambientToRelative k hF h₀ (m + 1))
    (relativePersistentHomologyδ k hF m) (range_ambientToRelative k hF m)
    (range_relativePersistentHomologyδ k hF m)

open scoped Classical in
/-- **Unbounded bars.** The bars of `Hₙ(A, F)` that are alive at the start are the complements of
the bars of `Hₙ(F)` that are alive at the end. -/
theorem filter_relativePersistenceBarcode_map_compl (h₀ : F t₀ = ⊥) (h₁ : F t₁ = A) (n : ℕ) :
    (relativePersistenceBarcode k A F hF n).filter (t₀ ∈ ·) =
      ((persistenceBarcode k F n).filter (t₁ ∈ ·)).map compl := by
  obtain ⟨κ, _, ⟨D⟩⟩ := persistentHomology_exists_barcodeDecomposition k F n
  obtain ⟨κ', _, ⟨E⟩⟩ := relativePersistentHomology_exists_barcodeDecomposition k A F hF n
  let := Fintype.ofFinite κ
  let := Fintype.ofFinite κ'
  rw [← barcode_eq_persistenceBarcode k D, ← barcode_eq_relativePersistenceBarcode k A F hF E]
  exact D.filter_barcode_eq_map_compl E _ (persistentHomologyToAmbient_naturality k hF n)
    (bijective_persistentHomologyToAmbient k hF h₁ n) _ (ambientToRelative_naturality k hF n)
    (bijective_ambientToRelative k hF h₀ n) (range_persistentHomologyToAmbient k hF n)

/-- In degree `0` every bar of relative homology is alive at the start: a relative `0`-cycle is
the class of a point of `A`. -/
theorem mem_of_mem_relativePersistenceBarcode_zero (h₀ : F t₀ = ⊥) {I : Set T}
    (hI : I ∈ relativePersistenceBarcode k A F hF 0) : t₀ ∈ I := by
  obtain ⟨κ, _, ⟨E⟩⟩ := relativePersistentHomology_exists_barcodeDecomposition k A F hF 0
  let := Fintype.ofFinite κ
  rw [← barcode_eq_relativePersistenceBarcode k A F hF E, BarcodeDecomposition.barcode,
    Multiset.mem_map] at hI
  obtain ⟨i, _, rfl⟩ := hI
  obtain ⟨t, ht⟩ := E.nonempty_bar i
  have h := E.range_eq_barSpan _ (ambientToRelative_naturality k hF 0)
    (bijective_ambientToRelative k hF h₀ 0) t
  have hmem : E.basis t ⟨i, ht⟩ ∈ E.barSpan (fun i ↦ t₀ ∈ E.bar i) t := by
    rw [← h]
    exact SSetPair.surjective_homologyπ_zero ((filtrationPair A F hF).obj t) _
  exact E.of_basis_mem_barSpan _ hmem

open scoped Classical in
/-- **The relative barcode from the absolute one**, in positive degrees: the bars of
`Hₘ₊₁(A, F)` are the bars of `Hₘ(F)` that end before `t₁`, and the complements of the bars of
`Hₘ₊₁(F)` that do not. -/
theorem relativePersistenceBarcode_succ (h₀ : F t₀ = ⊥) (h₁ : F t₁ = A) (m : ℕ) :
    relativePersistenceBarcode k A F hF (m + 1) =
      (persistenceBarcode k F m).filter (t₁ ∉ ·) +
        ((persistenceBarcode k F (m + 1)).filter (t₁ ∈ ·)).map compl := by
  rw [← filter_relativePersistenceBarcode_succ k hF h₀ h₁,
    ← filter_relativePersistenceBarcode_map_compl k hF h₀ h₁]
  exact ((add_comm _ _).trans (Multiset.filter_add_not _ _)).symm

open scoped Classical in
/-- **The relative barcode from the absolute one**, in degree `0`. -/
theorem relativePersistenceBarcode_zero (h₀ : F t₀ = ⊥) (h₁ : F t₁ = A) :
    relativePersistenceBarcode k A F hF 0 =
      ((persistenceBarcode k F 0).filter (t₁ ∈ ·)).map compl := by
  rw [← filter_relativePersistenceBarcode_map_compl k hF h₀ h₁, eq_comm, Multiset.filter_eq_self]
  exact fun I hI ↦ mem_of_mem_relativePersistenceBarcode_zero k hF h₀ hI

end Correspondence

end PreAbstractSimplicialComplex
