/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson
-/
module

public import MathlibSimplicial.TDA.Isometry
public import MathlibSimplicial.TDA.PersistenceBarcode
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Multiset.Fintype

/-!
# Metric properties of the interleaving and bottleneck distances

`TDA/Stability.lean` defines the interleaving distance between persistence modules over `ℝ` and the
bottleneck distance between families of bars. This file proves that they behave like distances.

## The interleaving distance

It is zero on isomorphic modules, symmetric, and satisfies the triangle inequality, for modules in
any category (`interleavingDist_self`, `interleavingDist_comm`, `interleavingDist_triangle`). The
last one composes an `ε`-interleaving with a `δ`-interleaving to an `(ε + δ)`-interleaving
(`Interleaving.trans`). Values are in `[0, ∞]`, so this is an extended pseudometric.

## The bottleneck distance

It is symmetric and zero on equal families without any assumption. The triangle inequality uses that
the bars are intervals (Mathlib: `Set.OrdConnected`), which holds for the bars of a barcode
decomposition.

## Endpoints

The definition of an `ε`-matching in `TDA/Stability.lean` compares *erosions* of bars: shrink one
bar by `ε` at both ends, and it has to fit in the other. The more common definition compares
endpoints: matched bars have endpoints within `ε`, and unmatched bars have length at most `2ε`. This
file introduces it as `EndpointMatching`, with endpoints in Mathlib's extended reals `EReal`, so
that infinite bars need no special treatment. The two definitions are not equivalent for a fixed
`ε`, because endpoints do not see whether a bar is open or closed, but they give the same distance
(`bottleneckDist_eq_iInf_endpointMatching`).

For finite families the infimum is attained (`exists_endpointMatching_bottleneckDist`). It follows
that finite barcodes made of bars `[b, d)` have distance `0` only if they are equal
(`bottleneckDist_eq_zero_iff`), and that persistence modules with such barcodes have distance `0`
only if they are isomorphic (`BarcodeDecomposition.interleavingDist_eq_zero_iff`).

## Multisets

`bottleneckDist` compares indexed families, while `persistenceBarcode` is a multiset.
`Multiset.bottleneckDist` bridges the two, and does not depend on how the bars are indexed
(`Multiset.bottleneckDist_map_univ`).

## Main declarations

* `PreAbstractSimplicialComplex.Interleaving.ofIso`,
  `PreAbstractSimplicialComplex.Interleaving.symm`,
  `PreAbstractSimplicialComplex.Interleaving.trans`.
* `interleavingDist_self`, `interleavingDist_comm`, `interleavingDist_triangle`,
  `interleavingDist_congr`.
* `bottleneckDist_self`, `bottleneckDist_comm`, `bottleneckDist_triangle`.
* `Set.leftEnd`, `Set.rightEnd`, `EndpointMatching`, `bottleneckDist_eq_iInf_endpointMatching`,
  `exists_endpointMatching_bottleneckDist`, `bottleneckDist_eq_zero_iff`.
* `Multiset.bottleneckDist`.
* `BarcodeDecomposition.nonempty_iso_iff_barcode_eq`: the barcode is a complete invariant.
* `BarcodeDecomposition.interleavingDist_eq_zero_iff`.
* `interleavingDist_persistentHomology_eq`: the isometry theorem for persistent homology.
-/

@[expose] public section

open CategoryTheory NNReal ENNReal

universe v u w

/-! ### Interleavings -/

namespace PreAbstractSimplicialComplex.Interleaving

variable {T : Type u} [Preorder T] {C : Type w} [Category.{v} C] {M N P : T ⥤ C}

/-- Isomorphic persistence modules are interleaved along the identity. -/
def ofIso (e : M ≅ N) :
    Interleaving M N OrderHom.id OrderHom.id (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) where
  φ t := e.hom.app t
  ψ t := e.inv.app t
  φ_naturality _ _ _ := e.hom.naturality _
  ψ_naturality _ _ _ := e.inv.naturality _
  φ_ψ t := (e.hom_inv_id_app t).trans (M.map_id t).symm
  ψ_φ t := (e.inv_hom_id_app t).trans (N.map_id t).symm

variable {α β γ δ : T →o T} {hα : ∀ t, t ≤ α t} {hβ : ∀ t, t ≤ β t} {hγ : ∀ t, t ≤ γ t}
  {hδ : ∀ t, t ≤ δ t}

/-- Exchange the two modules of an interleaving. -/
def symm (I : Interleaving M N α β hα hβ) : Interleaving N M β α hβ hα where
  φ := I.ψ
  ψ := I.φ
  φ_naturality := I.ψ_naturality
  ψ_naturality := I.φ_naturality
  φ_ψ := I.ψ_φ
  ψ_φ := I.φ_ψ

/-- Compose two interleavings. The shifts are composed as well. -/
def trans (I : Interleaving M N α β hα hβ) (J : Interleaving N P γ δ hγ hδ) :
    Interleaving M P (γ.comp α) (β.comp δ) (fun t ↦ (hα t).trans (hγ _))
      (fun t ↦ (hδ t).trans (hβ _)) where
  φ t := I.φ t ≫ J.φ (α t)
  ψ t := J.ψ t ≫ I.ψ (δ t)
  φ_naturality s t h :=
    ((CommSq.mk (I.φ_naturality h)).vert_comp ⟨J.φ_naturality (α.monotone h)⟩).w
  ψ_naturality s t h :=
    ((CommSq.mk (J.ψ_naturality h)).vert_comp ⟨I.ψ_naturality (δ.monotone h)⟩).w
  φ_ψ t := by
    have h1 := J.φ_ψ (α t)
    have h2 := I.ψ_naturality ((hγ (α t)).trans (hδ (γ (α t))))
    calc (I.φ t ≫ J.φ (α t)) ≫ J.ψ (γ (α t)) ≫ I.ψ (δ (γ (α t)))
        = I.φ t ≫ (J.φ (α t) ≫ J.ψ (γ (α t))) ≫ I.ψ (δ (γ (α t))) := by
          simp only [Category.assoc]
      _ = (I.φ t ≫ I.ψ (α t)) ≫ M.map (homOfLE (β.monotone
            ((hγ (α t)).trans (hδ (γ (α t)))))) := by
          rw [h1, h2, Category.assoc]
      _ = _ := by
          rw [I.φ_ψ, ← M.map_comp]
          rfl
  ψ_φ t := by
    have h1 := I.ψ_φ (δ t)
    have h2 := J.φ_naturality ((hβ (δ t)).trans (hα (β (δ t))))
    calc (J.ψ t ≫ I.ψ (δ t)) ≫ I.φ (β (δ t)) ≫ J.φ (α (β (δ t)))
        = J.ψ t ≫ (I.ψ (δ t) ≫ I.φ (β (δ t))) ≫ J.φ (α (β (δ t))) := by
          simp only [Category.assoc]
      _ = (J.ψ t ≫ J.φ (δ t)) ≫ P.map (homOfLE (γ.monotone
            ((hβ (δ t)).trans (hα (β (δ t)))))) := by
          rw [h1, h2, Category.assoc]
      _ = _ := by
          rw [J.ψ_φ, ← P.map_comp]
          rfl

end PreAbstractSimplicialComplex.Interleaving

open PreAbstractSimplicialComplex

theorem Real.shift_zero : Real.shift 0 = OrderHom.id := by
  ext t
  simp [Real.shift]

theorem Real.shift_comp_shift (ε δ : ℝ≥0) :
    (Real.shift δ).comp (Real.shift ε) = Real.shift (ε + δ) := by
  ext t
  exact (add_assoc t (ε : ℝ) δ).trans (by rw [← NNReal.coe_add]; rfl)

section InterleavingDist

variable {C : Type w} [Category.{v} C] {M N P : ℝ ⥤ C}

/-- `M` and `N` are `ε`-interleaved. -/
abbrev IsInterleaved (ε : ℝ≥0) (M N : ℝ ⥤ C) : Prop :=
  Nonempty (Interleaving M N (Real.shift ε) (Real.shift ε) (Real.le_shift ε) (Real.le_shift ε))

theorem interleavingDist_le {ε : ℝ≥0} (h : IsInterleaved ε M N) : interleavingDist M N ≤ ε :=
  iInf₂_le ε h

theorem IsInterleaved.of_iso (e : M ≅ N) : IsInterleaved 0 M N := by
  have : ∀ α : ℝ →o ℝ, α = OrderHom.id → ∀ (hα hα' : ∀ t, t ≤ α t),
      Nonempty (Interleaving M N α α hα hα') := by
    rintro _ rfl _ _
    exact ⟨Interleaving.ofIso e⟩
  exact this _ Real.shift_zero _ _

theorem IsInterleaved.symm {ε : ℝ≥0} (h : IsInterleaved ε M N) : IsInterleaved ε N M :=
  h.map Interleaving.symm

theorem IsInterleaved.trans {ε δ : ℝ≥0} (h : IsInterleaved ε M N) (h' : IsInterleaved δ N P) :
    IsInterleaved (ε + δ) M P := by
  have key : ∀ α β : ℝ →o ℝ, α = Real.shift (ε + δ) → β = Real.shift (ε + δ) →
      ∀ (hα : ∀ t, t ≤ α t) (hβ : ∀ t, t ≤ β t), Nonempty (Interleaving M P α β hα hβ) →
      IsInterleaved (ε + δ) M P := by
    rintro _ _ rfl rfl _ _ h
    exact h
  obtain ⟨I⟩ := h
  obtain ⟨J⟩ := h'
  exact key _ _ (Real.shift_comp_shift ε δ) (by rw [Real.shift_comp_shift, add_comm]) _ _
    ⟨I.trans J⟩

/-- Isomorphic persistence modules have interleaving distance `0`. -/
theorem interleavingDist_eq_zero_of_iso (e : M ≅ N) : interleavingDist M N = 0 :=
  le_antisymm ((interleavingDist_le (.of_iso e)).trans_eq ENNReal.coe_zero) zero_le

@[simp]
theorem interleavingDist_self (M : ℝ ⥤ C) : interleavingDist M M = 0 :=
  interleavingDist_eq_zero_of_iso (Iso.refl M)

theorem interleavingDist_comm (M N : ℝ ⥤ C) : interleavingDist M N = interleavingDist N M :=
  le_antisymm (le_iInf₂ fun _ h ↦ interleavingDist_le (IsInterleaved.symm h))
    (le_iInf₂ fun _ h ↦ interleavingDist_le (IsInterleaved.symm h))

/-- **The triangle inequality for the interleaving distance.** -/
theorem interleavingDist_triangle (M N P : ℝ ⥤ C) :
    interleavingDist M P ≤ interleavingDist M N + interleavingDist N P := by
  simp only [interleavingDist, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun δ h' ↦ le_iInf₂ fun ε h ↦ ?_
  rw [← ENNReal.coe_add]
  exact interleavingDist_le (IsInterleaved.trans h h')

/-- The interleaving distance only depends on the isomorphism classes of the modules. -/
theorem interleavingDist_congr {M' N' : ℝ ⥤ C} (e : M ≅ M') (e' : N ≅ N') :
    interleavingDist M N = interleavingDist M' N' := by
  have key : ∀ {M N M' N' : ℝ ⥤ C}, (M ≅ M') → (N ≅ N') →
      interleavingDist M N ≤ interleavingDist M' N' := fun {M N M' N'} e e' ↦ by
    have h1 := interleavingDist_triangle M M' N
    have h2 := interleavingDist_triangle M' N' N
    rw [interleavingDist_eq_zero_of_iso e, zero_add] at h1
    rw [interleavingDist_eq_zero_of_iso e'.symm, add_zero] at h2
    exact h1.trans h2
  exact le_antisymm (key e e') (key e.symm e'.symm)

end InterleavingDist

/-! ### The bottleneck distance -/

namespace BarcodeMatching

variable {ι κ μ : Type*} {A : ι → Set ℝ} {B : κ → Set ℝ} {C : μ → Set ℝ} {ε δ : ℝ}

/-- Match every bar with itself. -/
def refl (A : ι → Set ℝ) : BarcodeMatching 0 A A where
  rel := Eq
  biUnique := ⟨fun _ _ _ h h' ↦ h.trans h'.symm, fun _ _ _ h h' ↦ h.symm.trans h'⟩
  erosion_left_subset i j h t ht := by simpa [h] using ht.1
  erosion_right_subset i j h t ht := by simpa [h] using ht.1
  erosion_left_eq_empty i h := (h i rfl).elim
  erosion_right_eq_empty j h := (h j rfl).elim

/-- Exchange the two families. -/
def symm (m : BarcodeMatching ε A B) : BarcodeMatching ε B A where
  rel := flip m.rel
  biUnique := ⟨fun _ _ _ h h' ↦ m.biUnique.2 h h', fun _ _ _ h h' ↦ m.biUnique.1 h h'⟩
  erosion_left_subset _ _ h := m.erosion_right_subset h
  erosion_right_subset _ _ h := m.erosion_left_subset h
  erosion_left_eq_empty := m.erosion_right_eq_empty
  erosion_right_eq_empty := m.erosion_left_eq_empty

end BarcodeMatching

/-- Shrinking an interval by `ε + δ` leaves room `δ` around the points that remain after shrinking
it by `ε`. -/
theorem Set.OrdConnected.erosion_add {I : Set ℝ} (hI : I.OrdConnected) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ) {t : ℝ} (ht : t ∈ I.erosion (ε + δ)) :
    t - δ ∈ I.erosion ε ∧ t + δ ∈ I.erosion ε :=
  ⟨⟨by convert ht.1 using 1; ring, hI.out ht.1 ht.2 ⟨by linarith, by linarith⟩⟩,
    hI.out ht.1 ht.2 ⟨by linarith, by linarith⟩, by convert ht.2 using 1; ring⟩

namespace BarcodeMatching

variable {ι κ μ : Type*} {A : ι → Set ℝ} {B : κ → Set ℝ} {C : μ → Set ℝ} {ε δ : ℝ}

/-- Compose two matchings of families of intervals. A bar of `A` that is matched to an unmatched bar
of `B` becomes unmatched. -/
def trans (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hA : ∀ i, (A i).OrdConnected) (hC : ∀ l, (C l).OrdConnected)
    (m : BarcodeMatching ε A B) (m' : BarcodeMatching δ B C) : BarcodeMatching (ε + δ) A C where
  rel i l := ∃ j, m.rel i j ∧ m'.rel j l
  biUnique := by
    refine ⟨?_, ?_⟩
    · rintro i i' l ⟨j, h, h'⟩ ⟨j₁, h₁, h₁'⟩
      obtain rfl := m'.biUnique.1 h' h₁'
      exact m.biUnique.1 h h₁
    · rintro i l l' ⟨j, h, h'⟩ ⟨j₁, h₁, h₁'⟩
      obtain rfl := m.biUnique.2 h h₁
      exact m'.biUnique.2 h' h₁'
  erosion_left_subset := by
    rintro i l ⟨j, h, h'⟩ t ht
    obtain ⟨h1, h2⟩ := (hA i).erosion_add hε hδ ht
    exact m'.erosion_left_subset h' ⟨m.erosion_left_subset h h1, m.erosion_left_subset h h2⟩
  erosion_right_subset := by
    rintro i l ⟨j, h, h'⟩ t ht
    rw [add_comm] at ht
    obtain ⟨h1, h2⟩ := (hC l).erosion_add hδ hε ht
    exact m.erosion_right_subset h ⟨m'.erosion_right_subset h' h1, m'.erosion_right_subset h' h2⟩
  erosion_left_eq_empty i hi := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro t ht
    obtain ⟨h1, h2⟩ := (hA i).erosion_add hε hδ ht
    by_cases h : ∃ j, m.rel i j
    · obtain ⟨j, hj⟩ := h
      have := m'.erosion_left_eq_empty j fun l hl ↦ hi l ⟨j, hj, hl⟩
      exact Set.notMem_empty t (this ▸ show t ∈ (B j).erosion δ from
        ⟨m.erosion_left_subset hj h1, m.erosion_left_subset hj h2⟩)
    · exact Set.notMem_empty _ (m.erosion_left_eq_empty i (not_exists.1 h) ▸ h1)
  erosion_right_eq_empty l hl := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro t ht
    rw [add_comm] at ht
    obtain ⟨h1, h2⟩ := (hC l).erosion_add hδ hε ht
    by_cases h : ∃ j, m'.rel j l
    · obtain ⟨j, hj⟩ := h
      have := m.erosion_right_eq_empty j fun i hi ↦ hl i ⟨j, hi, hj⟩
      exact Set.notMem_empty t (this ▸ show t ∈ (B j).erosion ε from
        ⟨m'.erosion_right_subset hj h1, m'.erosion_right_subset hj h2⟩)
    · exact Set.notMem_empty _ (m'.erosion_right_eq_empty l (not_exists.1 h) ▸ h1)

end BarcodeMatching

section BottleneckDist

variable {ι κ μ : Type*}

@[simp]
theorem bottleneckDist_self (A : ι → Set ℝ) : bottleneckDist A A = 0 :=
  le_antisymm ((bottleneckDist_le (ε := 0) ⟨.refl A⟩).trans_eq ENNReal.coe_zero) zero_le

theorem bottleneckDist_comm (A : ι → Set ℝ) (B : κ → Set ℝ) :
    bottleneckDist A B = bottleneckDist B A :=
  le_antisymm (le_iInf₂ fun _ h ↦ bottleneckDist_le (h.map .symm))
    (le_iInf₂ fun _ h ↦ bottleneckDist_le (h.map .symm))

/-- **The triangle inequality for the bottleneck distance**, for families of intervals. -/
theorem bottleneckDist_triangle {A : ι → Set ℝ} (B : κ → Set ℝ) {C : μ → Set ℝ}
    (hA : ∀ i, (A i).OrdConnected) (hC : ∀ l, (C l).OrdConnected) :
    bottleneckDist A C ≤ bottleneckDist A B + bottleneckDist B C := by
  conv_rhs => rw [bottleneckDist, bottleneckDist]
  simp only [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun δ ⟨m'⟩ ↦ le_iInf₂ fun ε ⟨m⟩ ↦ ?_
  rw [← ENNReal.coe_add]
  exact bottleneckDist_le ⟨m.trans ε.2 δ.2 hA hC m'⟩

/-- Reindexing the first family of an `ε`-matching. -/
def BarcodeMatching.reindexLeft {ι' : Type*} {A : ι → Set ℝ} {B : κ → Set ℝ} {ε : ℝ}
    (m : BarcodeMatching ε A B) (e : ι' ≃ ι) : BarcodeMatching ε (A ∘ e) B where
  rel i j := m.rel (e i) j
  biUnique := ⟨fun _ _ _ h h' ↦ e.injective (m.biUnique.1 h h'),
    fun _ _ _ h h' ↦ m.biUnique.2 h h'⟩
  erosion_left_subset _ _ h := m.erosion_left_subset h
  erosion_right_subset _ _ h := m.erosion_right_subset h
  erosion_left_eq_empty i := m.erosion_left_eq_empty (e i)
  erosion_right_eq_empty j h := m.erosion_right_eq_empty j fun i hi ↦
    h (e.symm i) (by simpa using hi)

/-- Reindexing the bars does not change the bottleneck distance. -/
theorem bottleneckDist_comp_equiv {ι' : Type*} (A : ι → Set ℝ) (B : κ → Set ℝ) (e : ι' ≃ ι) :
    bottleneckDist (A ∘ e) B = bottleneckDist A B := by
  refine le_antisymm (le_iInf₂ fun _ h ↦ bottleneckDist_le (h.map (.reindexLeft · e)))
    (le_iInf₂ fun _ h ↦ bottleneckDist_le ?_)
  obtain ⟨m⟩ := h
  have := m.reindexLeft e.symm
  rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this
  exact ⟨this⟩

/-- Two families listing the same multiset differ by a reindexing. -/
theorem Fintype.exists_equiv_of_map_univ_eq {ι ι' α : Type*} [Fintype ι] [Fintype ι'] {A : ι → α}
    {A' : ι' → α}
    (h : (Finset.univ : Finset ι).val.map A = (Finset.univ : Finset ι').val.map A') :
    ∃ e : ι ≃ ι', A' ∘ e = A := by
  classical
  have key (b : α) : Nonempty ({i // A i = b} ≃ {i // A' i = b}) := by
    rw [← Fintype.card_eq, Fintype.card_subtype, Fintype.card_subtype]
    have := congrArg (Multiset.count b) h
    simp only [Multiset.count_map, eq_comm (a := b)] at this
    exact this
  let e := (Equiv.sigmaFiberEquiv A).symm.trans
    ((Equiv.sigmaCongrRight fun b ↦ (key b).some).trans (Equiv.sigmaFiberEquiv A'))
  exact ⟨e, funext fun i ↦ ((key (A i)).some ⟨i, rfl⟩).2⟩

/-- The bottleneck distance only depends on the *multisets* of bars. -/
theorem bottleneckDist_congr_left {ι' : Type*} [Fintype ι] [Fintype ι'] {A : ι → Set ℝ}
    {A' : ι' → Set ℝ} (B : κ → Set ℝ)
    (h : (Finset.univ : Finset ι).val.map A = (Finset.univ : Finset ι').val.map A') :
    bottleneckDist A B = bottleneckDist A' B := by
  obtain ⟨e, rfl⟩ := Fintype.exists_equiv_of_map_univ_eq h
  exact bottleneckDist_comp_equiv A' B e

end BottleneckDist

/-- The bottleneck distance between two barcodes given as multisets of bars. -/
noncomputable def Multiset.bottleneckDist (S T : Multiset (Set ℝ)) : ℝ≥0∞ :=
  _root_.bottleneckDist (fun i : S.ToType ↦ i.1) (fun j : T.ToType ↦ j.1)

/-- The bottleneck distance of two barcodes is the bottleneck distance of any two families listing
their bars. -/
theorem Multiset.bottleneckDist_map_univ {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → Set ℝ)
    (B : κ → Set ℝ) :
    ((Finset.univ : Finset ι).val.map A).bottleneckDist ((Finset.univ : Finset κ).val.map B) =
      _root_.bottleneckDist A B := by
  classical
  rw [Multiset.bottleneckDist, bottleneckDist_congr_left _ (Multiset.map_univ_coe _),
    bottleneckDist_comm, bottleneckDist_congr_left _ (Multiset.map_univ_coe _),
    bottleneckDist_comm]

/-! ### Endpoints -/

namespace Set

/-- The left endpoint of an interval, in `[-∞, ∞]`. -/
noncomputable def leftEnd (I : Set ℝ) : EReal := ⨅ t ∈ I, (t : EReal)

/-- The right endpoint of an interval, in `[-∞, ∞]`. -/
noncomputable def rightEnd (I : Set ℝ) : EReal := ⨆ t ∈ I, (t : EReal)

variable {I J : Set ℝ} {t : ℝ}

theorem leftEnd_le (h : t ∈ I) : I.leftEnd ≤ t := iInf₂_le t h

theorem le_rightEnd (h : t ∈ I) : (t : EReal) ≤ I.rightEnd :=
  le_iSup₂ (f := fun (t : ℝ) (_ : t ∈ I) ↦ (t : EReal)) t h

/-- A point strictly between the endpoints of an interval lies in it. -/
theorem OrdConnected.mem_of_lt_of_lt (hI : I.OrdConnected) (h : I.leftEnd < t)
    (h' : (t : EReal) < I.rightEnd) : t ∈ I := by
  obtain ⟨s, hs, hst⟩ : ∃ s ∈ I, (s : EReal) < t := by
    simpa [leftEnd, iInf_lt_iff] using h
  obtain ⟨u, hu, htu⟩ : ∃ u ∈ I, (t : EReal) < u := by
    simpa [rightEnd, lt_iSup_iff] using h'
  exact hI.out hs hu ⟨(EReal.coe_lt_coe_iff.1 hst).le, (EReal.coe_lt_coe_iff.1 htu).le⟩

end Set

/-- An `ε`-matching in terms of endpoints: matched bars have endpoints at distance at most `ε`, and
unmatched bars have length at most `2ε`. -/
structure EndpointMatching (ε : ℝ) {ι κ : Type*} (A : ι → Set ℝ) (B : κ → Set ℝ) where
  /-- The matching relation. -/
  rel : ι → κ → Prop
  biUnique : Relator.BiUnique rel
  leftEnd_le ⦃i : ι⦄ ⦃j : κ⦄ : rel i j → (A i).leftEnd ≤ (B j).leftEnd + ε
  leftEnd_le' ⦃i : ι⦄ ⦃j : κ⦄ : rel i j → (B j).leftEnd ≤ (A i).leftEnd + ε
  rightEnd_le ⦃i : ι⦄ ⦃j : κ⦄ : rel i j → (A i).rightEnd ≤ (B j).rightEnd + ε
  rightEnd_le' ⦃i : ι⦄ ⦃j : κ⦄ : rel i j → (B j).rightEnd ≤ (A i).rightEnd + ε
  length_left_le (i : ι) : (∀ j, ¬ rel i j) → (A i).rightEnd ≤ (A i).leftEnd + (2 * ε : ℝ)
  length_right_le (j : κ) : (∀ i, ¬ rel i j) → (B j).rightEnd ≤ (B j).leftEnd + (2 * ε : ℝ)

section Endpoints

variable {I J : Set ℝ} {ε ε' : ℝ}

/-- If the endpoints of `J` are within `ε` of those of `I`, then `J` contains `I` shrunk by more
than `ε`. -/
theorem Set.OrdConnected.erosion_subset_of_endpoints (hJ : J.OrdConnected) (h : ε < ε')
    (hl : J.leftEnd ≤ I.leftEnd + ε) (hr : I.rightEnd ≤ J.rightEnd + ε) :
    I.erosion ε' ⊆ J := by
  rintro t ⟨h1, h2⟩
  apply hJ.mem_of_lt_of_lt
  · calc J.leftEnd ≤ I.leftEnd + ε := hl
      _ ≤ ((t - ε' : ℝ) : EReal) + ε := by gcongr; exact leftEnd_le h1
      _ < t := by rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
  · by_contra hlt
    rw [not_lt] at hlt
    have : ((t + ε' : ℝ) : EReal) ≤ ((t + ε : ℝ) : EReal) :=
      calc ((t + ε' : ℝ) : EReal) ≤ I.rightEnd := le_rightEnd h2
        _ ≤ J.rightEnd + ε := hr
        _ ≤ t + ε := by gcongr
        _ = _ := (EReal.coe_add t ε).symm
    linarith [EReal.coe_le_coe_iff.1 this]

theorem Set.erosion_eq_empty_of_length (h : ε < ε')
    (hI : I.rightEnd ≤ I.leftEnd + (2 * ε : ℝ)) : I.erosion ε' = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro t ⟨h1, h2⟩
  have : ((t + ε' : ℝ) : EReal) ≤ ((t - ε' + 2 * ε : ℝ) : EReal) :=
    calc ((t + ε' : ℝ) : EReal) ≤ I.rightEnd := le_rightEnd h2
      _ ≤ I.leftEnd + (2 * ε : ℝ) := hI
      _ ≤ ((t - ε' : ℝ) : EReal) + (2 * ε : ℝ) := by gcongr; exact leftEnd_le h1
      _ = _ := (EReal.coe_add _ _).symm
  linarith [EReal.coe_le_coe_iff.1 this]

/-- An interval with empty `ε`-erosion has length at most `2ε`. -/
theorem Set.OrdConnected.length_le_of_erosion_eq_empty (hI : I.OrdConnected) (hε : 0 ≤ ε)
    (h : I.erosion ε = ∅) : I.rightEnd ≤ I.leftEnd + (2 * ε : ℝ) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨z, hz, hz'⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have hl : I.leftEnd < ((z - 2 * ε : ℝ) : EReal) := by
    by_contra h'
    rw [not_lt] at h'
    refine absurd hz (not_lt.2 ?_)
    calc (z : EReal) = ((z - 2 * ε : ℝ) : EReal) + (2 * ε : ℝ) := by
          rw [← EReal.coe_add]; congr 1; ring
      _ ≤ _ := by gcongr
  have hle : ((z - 2 * ε : ℝ) : EReal) ≤ z := EReal.coe_le_coe_iff.2 (by linarith)
  refine Set.notMem_empty (z - ε) (h ▸ ⟨?_, ?_⟩)
  · rw [show z - ε - ε = z - 2 * ε by ring]
    exact hI.mem_of_lt_of_lt hl (hle.trans_lt hz')
  · rw [sub_add_cancel]
    exact hI.mem_of_lt_of_lt (hl.trans_le hle) hz'

/-- If `I` has a nonempty `ε`-erosion which is contained in `J`, the endpoints of `J` are at most
`ε` further in than those of `I`. -/
theorem Set.OrdConnected.endpoints_le_of_erosion_subset (hI : I.OrdConnected) (hε : 0 ≤ ε)
    (hne : (I.erosion ε).Nonempty) (h : I.erosion ε ⊆ J) :
    J.leftEnd ≤ I.leftEnd + ε ∧ I.rightEnd ≤ J.rightEnd + ε := by
  obtain ⟨t, ht⟩ := hne
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨x, hx, hx'⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have hxt : x < t := EReal.coe_lt_coe_iff.1 (hx'.trans_le (leftEnd_le (h ht)))
    have hl : I.leftEnd < ((x - ε : ℝ) : EReal) := by
      by_contra h'
      rw [not_lt] at h'
      refine absurd hx (not_lt.2 ?_)
      calc (x : EReal) = ((x - ε : ℝ) : EReal) + ε := by
            rw [← EReal.coe_add, sub_add_cancel]
        _ ≤ _ := by gcongr
    have hr : ((x + ε : ℝ) : EReal) < I.rightEnd :=
      (EReal.coe_lt_coe_iff.2 (by linarith : x + ε < t + ε)).trans_le (le_rightEnd ht.2)
    have hle : ((x - ε : ℝ) : EReal) ≤ ((x + ε : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.2 (by linarith)
    exact absurd (leftEnd_le (h (show x ∈ I.erosion ε from
      ⟨hI.mem_of_lt_of_lt hl (hle.trans_lt hr), hI.mem_of_lt_of_lt (hl.trans_le hle) hr⟩)))
      (not_le.2 hx')
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨y, hy, hy'⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    -- `y = x + ε` for a point `x` to the right of `J`
    obtain ⟨x, rfl⟩ : ∃ x, y = x + ε := ⟨y - ε, by ring⟩
    have hx : J.rightEnd < x := by
      by_contra h'
      rw [not_lt] at h'
      refine absurd hy (not_lt.2 ?_)
      rw [EReal.coe_add]
      gcongr
    have hxt : t < x := EReal.coe_lt_coe_iff.1 ((le_rightEnd (h ht)).trans_lt hx)
    have hl : I.leftEnd < ((x - ε : ℝ) : EReal) :=
      (leftEnd_le ht.1).trans_lt (EReal.coe_lt_coe_iff.2 (by linarith : t - ε < x - ε))
    have hle : ((x - ε : ℝ) : EReal) ≤ ((x + ε : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.2 (by linarith)
    exact absurd (le_rightEnd (h (show x ∈ I.erosion ε from
      ⟨hI.mem_of_lt_of_lt hl (hle.trans_lt hy'), hI.mem_of_lt_of_lt (hl.trans_le hle) hy'⟩)))
      (not_le.2 hx)

theorem EReal.le_of_add_coe_le {x y : EReal} {c : ℝ} (h : x + c ≤ y + c) : x ≤ y := by
  by_contra hlt
  exact absurd h (not_le.2 (EReal.add_lt_add_right_coe (not_le.1 hlt) c))

/-- Bars that are `ε`-close in the sense of erosions, at least one of them longer than `2ε`, have
endpoints within `ε` of each other. -/
theorem Set.OrdConnected.endpoints_close (hI : I.OrdConnected) (hJ : J.OrdConnected) (hε : 0 ≤ ε)
    (hne : (I.erosion ε).Nonempty) (h : I.erosion ε ⊆ J) (h' : J.erosion ε ⊆ I) :
    (I.leftEnd ≤ J.leftEnd + ε ∧ J.leftEnd ≤ I.leftEnd + ε) ∧
      I.rightEnd ≤ J.rightEnd + ε ∧ J.rightEnd ≤ I.rightEnd + ε := by
  obtain ⟨h1, h2⟩ := hI.endpoints_le_of_erosion_subset hε hne h
  rcases (J.erosion ε).eq_empty_or_nonempty with hJe | hJne
  · have h3 := hJ.length_le_of_erosion_eq_empty hε hJe
    obtain ⟨t, ht⟩ := hne
    have h4 : I.leftEnd + (2 * ε : ℝ) ≤ I.rightEnd :=
      calc I.leftEnd + (2 * ε : ℝ) ≤ ((t - ε : ℝ) : EReal) + (2 * ε : ℝ) := by
            gcongr; exact leftEnd_le ht.1
        _ = ((t + ε : ℝ) : EReal) := by rw [← EReal.coe_add]; congr 1; ring
        _ ≤ _ := le_rightEnd ht.2
    refine ⟨⟨?_, h1⟩, h2, ?_⟩
    · refine EReal.le_of_add_coe_le (c := 2 * ε) ?_
      calc I.leftEnd + (2 * ε : ℝ) ≤ I.rightEnd := h4
        _ ≤ J.rightEnd + ε := h2
        _ ≤ J.leftEnd + (2 * ε : ℝ) + ε := by gcongr
        _ = _ := by rw [add_right_comm]
    · calc J.rightEnd ≤ J.leftEnd + (2 * ε : ℝ) := h3
        _ ≤ I.leftEnd + ε + (2 * ε : ℝ) := by gcongr
        _ = I.leftEnd + (2 * ε : ℝ) + ε := add_right_comm _ _ _
        _ ≤ _ := by gcongr
  · obtain ⟨h3, h4⟩ := hJ.endpoints_le_of_erosion_subset hε hJne h'
    exact ⟨⟨h3, h1⟩, h2, h4⟩

variable {ι κ : Type*} {A : ι → Set ℝ} {B : κ → Set ℝ}

/-- An endpoint matching remains one for larger `ε`. -/
def EndpointMatching.mono (m : EndpointMatching ε A B) (h : ε ≤ ε') : EndpointMatching ε' A B :=
  have h1 (x : EReal) : x + ε ≤ x + ε' := by gcongr
  have h2 (x : EReal) : x + (2 * ε : ℝ) ≤ x + (2 * ε' : ℝ) := by
    gcongr
  { rel := m.rel
    biUnique := m.biUnique
    leftEnd_le _ _ h := (m.leftEnd_le h).trans (h1 _)
    leftEnd_le' _ _ h := (m.leftEnd_le' h).trans (h1 _)
    rightEnd_le _ _ h := (m.rightEnd_le h).trans (h1 _)
    rightEnd_le' _ _ h := (m.rightEnd_le' h).trans (h1 _)
    length_left_le i h := (m.length_left_le i h).trans (h2 _)
    length_right_le j h := (m.length_right_le j h).trans (h2 _) }

/-- A matching in terms of endpoints is a matching in terms of erosions, for every larger `ε`. -/
def EndpointMatching.toBarcodeMatching (m : EndpointMatching ε A B) (h : ε < ε')
    (hA : ∀ i, (A i).OrdConnected) (hB : ∀ j, (B j).OrdConnected) : BarcodeMatching ε' A B where
  rel := m.rel
  biUnique := m.biUnique
  erosion_left_subset _ j hij :=
    (hB j).erosion_subset_of_endpoints h (m.leftEnd_le' hij) (m.rightEnd_le hij)
  erosion_right_subset i _ hij :=
    (hA i).erosion_subset_of_endpoints h (m.leftEnd_le hij) (m.rightEnd_le' hij)
  erosion_left_eq_empty i hi := Set.erosion_eq_empty_of_length h (m.length_left_le i hi)
  erosion_right_eq_empty j hj := Set.erosion_eq_empty_of_length h (m.length_right_le j hj)

/-- A matching in terms of erosions gives one in terms of endpoints. Matched pairs in which both
bars are shorter than `2ε` have to be dropped, since erosions say nothing about them. -/
def BarcodeMatching.toEndpointMatching (m : BarcodeMatching ε A B) (hε : 0 ≤ ε)
    (hA : ∀ i, (A i).OrdConnected) (hB : ∀ j, (B j).OrdConnected) : EndpointMatching ε A B :=
  have key : ∀ i j, m.rel i j ∧ (((A i).erosion ε).Nonempty ∨ ((B j).erosion ε).Nonempty) →
      ((A i).leftEnd ≤ (B j).leftEnd + ε ∧ (B j).leftEnd ≤ (A i).leftEnd + ε) ∧
        (A i).rightEnd ≤ (B j).rightEnd + ε ∧ (B j).rightEnd ≤ (A i).rightEnd + ε := by
    rintro i j ⟨hij, h | h⟩
    · exact (hA i).endpoints_close (hB j) hε h (m.erosion_left_subset hij)
        (m.erosion_right_subset hij)
    · have := (hB j).endpoints_close (hA i) hε h (m.erosion_right_subset hij)
        (m.erosion_left_subset hij)
      exact ⟨this.1.symm, this.2.symm⟩
  { rel i j := m.rel i j ∧ (((A i).erosion ε).Nonempty ∨ ((B j).erosion ε).Nonempty)
    biUnique := ⟨fun _ _ _ h h' ↦ m.biUnique.1 h.1 h'.1, fun _ _ _ h h' ↦ m.biUnique.2 h.1 h'.1⟩
    leftEnd_le i j h := (key i j h).1.1
    leftEnd_le' i j h := (key i j h).1.2
    rightEnd_le i j h := (key i j h).2.1
    rightEnd_le' i j h := (key i j h).2.2
    length_left_le _ hi := (hA _).length_le_of_erosion_eq_empty hε (by
      by_contra hne
      have hne := Set.nonempty_iff_ne_empty.2 hne
      exact hne.ne_empty (m.erosion_left_eq_empty _ fun j hj ↦ hi j ⟨hj, .inl hne⟩))
    length_right_le _ hj := (hB _).length_le_of_erosion_eq_empty hε (by
      by_contra hne
      have hne := Set.nonempty_iff_ne_empty.2 hne
      exact hne.ne_empty (m.erosion_right_eq_empty _ fun i hi ↦ hj i ⟨hi, .inr hne⟩)) }

/-- **The bottleneck distance in terms of endpoints.** -/
theorem bottleneckDist_eq_iInf_endpointMatching (hA : ∀ i, (A i).OrdConnected)
    (hB : ∀ j, (B j).OrdConnected) :
    bottleneckDist A B = ⨅ (ε : ℝ≥0) (_ : Nonempty (EndpointMatching ε A B)), (ε : ℝ≥0∞) := by
  refine le_antisymm (le_iInf₂ fun ε ⟨m⟩ ↦ ?_)
    (le_iInf₂ fun ε ⟨m⟩ ↦ iInf₂_le ε ⟨m.toEndpointMatching ε.2 hA hB⟩)
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  rw [← ENNReal.coe_add]
  exact bottleneckDist_le ⟨m.toBarcodeMatching (by simpa using hδ) hA hB⟩

theorem EReal.le_add_coe_of_forall_pos {x y : EReal} {d : ℝ}
    (h : ∀ δ > 0, ∃ δ' ≤ δ, x ≤ y + (d + δ' : ℝ)) : x ≤ y + d := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨u, hu, hux⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  obtain ⟨v, huv, hvx⟩ := EReal.lt_iff_exists_real_btwn.1 hux
  obtain ⟨δ', hδ', hx⟩ := h (v - u) (by linarith [EReal.coe_lt_coe_iff.1 huv])
  refine absurd hx (not_le.2 (lt_of_le_of_lt ?_ hvx))
  calc y + (d + δ' : ℝ) = y + d + δ' := by rw [EReal.coe_add, add_assoc]
    _ ≤ u + δ' := by gcongr
    _ = ((u + δ' : ℝ) : EReal) := (EReal.coe_add _ _).symm
    _ ≤ v := EReal.coe_le_coe_iff.2 (by linarith)

/-- For finite families the infimum defining the bottleneck distance is attained by a matching of
endpoints. -/
theorem exists_endpointMatching_bottleneckDist [Finite ι] [Finite κ] (hA : ∀ i, (A i).OrdConnected)
    (hB : ∀ j, (B j).OrdConnected) (h : bottleneckDist A B ≠ ∞) :
    Nonempty (EndpointMatching (bottleneckDist A B).toReal A B) := by
  set d := (bottleneckDist A B).toReal
  -- there are finitely many relations, so one of them works for arbitrarily small excess
  have h1 : ∀ n : ℕ, ∃ R : Set (ι × κ), ∃ m : EndpointMatching (d + 1 / (n + 1)) A B,
      {p : ι × κ | m.rel p.1 p.2} = R := by
    intro n
    have hd : 0 ≤ d := ENNReal.toReal_nonneg
    let r : ℝ≥0 := ⟨d + 1 / (n + 1), by positivity⟩
    have hlt : bottleneckDist A B < (r : ℝ≥0∞) := by
      rw [← ENNReal.toReal_lt_toReal h ENNReal.coe_ne_top]
      exact lt_add_of_pos_right d (by positivity)
    rw [bottleneckDist] at hlt
    simp only [iInf_lt_iff] at hlt
    obtain ⟨ε, ⟨m⟩, hε⟩ := hlt
    exact ⟨_, (m.toEndpointMatching ε.2 hA hB).mono (show (ε : ℝ) ≤ r from
      (ENNReal.coe_lt_coe.1 hε).le), rfl⟩
  choose R m hm using h1
  obtain ⟨R₀, hR₀⟩ := Finite.exists_infinite_fiber R
  have hrel (n : ℕ) (hn : R n = R₀) (i : ι) (j : κ) : (m n).rel i j ↔ (i, j) ∈ R₀ := by
    rw [← hn, ← hm n]
    rfl
  have hsmall (δ : ℝ) (hδ : 0 < δ) : ∃ n, R n = R₀ ∧ 1 / ((n : ℝ) + 1) ≤ δ := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    obtain ⟨n, hn, hNn⟩ := (Set.infinite_coe_iff.1 hR₀).exists_gt N
    refine ⟨n, hn, le_trans ?_ hN.le⟩
    gcongr
  have hclose (x y : EReal) (H : ∀ n, R n = R₀ → x ≤ y + (d + 1 / ((n : ℝ) + 1) : ℝ)) :
      x ≤ y + d :=
    EReal.le_add_coe_of_forall_pos fun δ hδ ↦ by
      obtain ⟨n, hn, hle⟩ := hsmall δ hδ
      exact ⟨_, hle, H n hn⟩
  have hlen (x y : EReal) (H : ∀ n, R n = R₀ → x ≤ y + (2 * (d + 1 / ((n : ℝ) + 1)) : ℝ)) :
      x ≤ y + (2 * d : ℝ) :=
    EReal.le_add_coe_of_forall_pos fun δ hδ ↦ by
      obtain ⟨n, hn, hle⟩ := hsmall (δ / 2) (by positivity)
      exact ⟨2 * (1 / ((n : ℝ) + 1)), by linarith, by rw [← mul_add]; exact H n hn⟩
  obtain ⟨n₀, hn₀, -⟩ := hsmall 1 one_pos
  exact ⟨{
    rel i j := (i, j) ∈ R₀
    biUnique := by
      have := (m n₀).biUnique
      exact ⟨fun _ _ _ h h' ↦ this.1 ((hrel n₀ hn₀ _ _).2 h) ((hrel n₀ hn₀ _ _).2 h'),
        fun _ _ _ h h' ↦ this.2 ((hrel n₀ hn₀ _ _).2 h) ((hrel n₀ hn₀ _ _).2 h')⟩
    leftEnd_le _ _ h := hclose _ _ fun n hn ↦ (m n).leftEnd_le ((hrel n hn _ _).2 h)
    leftEnd_le' _ _ h := hclose _ _ fun n hn ↦ (m n).leftEnd_le' ((hrel n hn _ _).2 h)
    rightEnd_le _ _ h := hclose _ _ fun n hn ↦ (m n).rightEnd_le ((hrel n hn _ _).2 h)
    rightEnd_le' _ _ h := hclose _ _ fun n hn ↦ (m n).rightEnd_le' ((hrel n hn _ _).2 h)
    length_left_le i h := hlen _ _ fun n hn ↦
      (m n).length_left_le i fun j hj ↦ h j ((hrel n hn _ _).1 hj)
    length_right_le j h := hlen _ _ fun n hn ↦
      (m n).length_right_le j fun i hi ↦ h i ((hrel n hn _ _).1 hi) }⟩

/-! ### Distance zero -/

/-- An endpoint matching with `ε = 0` in which every bar is matched is a bijection. -/
theorem EndpointMatching.exists_equiv (m : EndpointMatching 0 A B)
    (hA : ∀ i, (A i).leftEnd < (A i).rightEnd) (hB : ∀ j, (B j).leftEnd < (B j).rightEnd) :
    ∃ e : ι ≃ κ, ∀ i, (B (e i)).leftEnd = (A i).leftEnd ∧ (B (e i)).rightEnd = (A i).rightEnd := by
  have h1 (i : ι) : ∃ j, m.rel i j := by
    by_contra h
    have := m.length_left_le i (not_exists.1 h)
    rw [mul_zero, EReal.coe_zero, add_zero] at this
    exact absurd (hA i) (not_lt.2 this)
  have h2 (j : κ) : ∃ i, m.rel i j := by
    by_contra h
    have := m.length_right_le j (not_exists.1 h)
    rw [mul_zero, EReal.coe_zero, add_zero] at this
    exact absurd (hB j) (not_lt.2 this)
  choose f hf using h1
  choose g hg using h2
  refine ⟨⟨f, g, fun i ↦ m.biUnique.1 (hg _) (hf i), fun j ↦ m.biUnique.2 (hf _) (hg j)⟩,
    fun i ↦ ⟨?_, ?_⟩⟩
  · exact le_antisymm (by simpa using m.leftEnd_le' (hf i)) (by simpa using m.leftEnd_le (hf i))
  · exact le_antisymm (by simpa using m.rightEnd_le' (hf i)) (by simpa using m.rightEnd_le (hf i))

theorem Set.IsIco.nonempty (h : I.IsIco) : I.Nonempty := by
  obtain ⟨b, d, hbd, rfl⟩ := h
  exact ⟨b, le_rfl, hbd⟩

theorem Set.IsIco.ordConnected (h : I.IsIco) : I.OrdConnected := by
  obtain ⟨b, d, -, rfl⟩ := h
  exact ⟨fun s hs u hu t ht ↦ ⟨hs.1.trans ht.1, (WithTop.coe_le_coe.2 ht.2).trans_lt hu.2⟩⟩

theorem Set.IsIco.mem_iff (h : I.IsIco) {t : ℝ} :
    t ∈ I ↔ I.leftEnd ≤ t ∧ (t : EReal) < I.rightEnd := by
  have hI := h.ordConnected
  obtain ⟨b, d, hbd, rfl⟩ := h
  have hb : b ∈ {t : ℝ | b ≤ t ∧ (t : WithTop ℝ) < d} := ⟨le_rfl, hbd⟩
  have hl : Set.leftEnd {t : ℝ | b ≤ t ∧ (t : WithTop ℝ) < d} = b :=
    le_antisymm (leftEnd_le hb) (le_iInf₂ fun t ht ↦ EReal.coe_le_coe_iff.2 ht.1)
  constructor
  · intro ht
    refine ⟨leftEnd_le ht, ?_⟩
    obtain ⟨u, hu, hud⟩ : ∃ u : ℝ, t < u ∧ (u : WithTop ℝ) < d := by
      induction d using WithTop.recTopCoe with
      | top => exact ⟨t + 1, by linarith, WithTop.coe_lt_top _⟩
      | coe d =>
        have := WithTop.coe_lt_coe.1 ht.2
        exact ⟨(t + d) / 2, by linarith, WithTop.coe_lt_coe.2 (by linarith)⟩
    exact (EReal.coe_lt_coe_iff.2 hu).trans_le (le_rightEnd ⟨ht.1.trans hu.le, hud⟩)
  · rintro ⟨h1, h2⟩
    rcases h1.lt_or_eq with h1 | h1
    · exact hI.mem_of_lt_of_lt h1 h2
    · rw [hl, EReal.coe_eq_coe_iff] at h1
      exact h1 ▸ hb

/-- A bar `[b, d)` is determined by its endpoints. -/
theorem Set.IsIco.eq_of_endpoints (hI : I.IsIco) (hJ : J.IsIco) (hl : I.leftEnd = J.leftEnd)
    (hr : I.rightEnd = J.rightEnd) : I = J := by
  ext t
  rw [hI.mem_iff, hJ.mem_iff, hl, hr]

theorem Set.IsIco.leftEnd_lt_rightEnd (h : I.IsIco) : I.leftEnd < I.rightEnd := by
  obtain ⟨t, ht⟩ := h.nonempty
  exact (h.mem_iff.1 ht).1.trans_lt (h.mem_iff.1 ht).2

/-- **Finite barcodes at distance `0` are equal**, for bars of the form `[b, d)`. -/
theorem bottleneckDist_eq_zero_iff [Fintype ι] [Fintype κ] (hA : ∀ i, (A i).IsIco)
    (hB : ∀ j, (B j).IsIco) : bottleneckDist A B = 0 ↔
      (Finset.univ : Finset ι).val.map A = (Finset.univ : Finset κ).val.map B := by
  constructor
  · intro h
    obtain ⟨m⟩ := exists_endpointMatching_bottleneckDist (fun i ↦ (hA i).ordConnected)
      (fun j ↦ (hB j).ordConnected) (h ▸ ENNReal.zero_ne_top)
    rw [h, ENNReal.toReal_zero] at m
    obtain ⟨e, he⟩ := m.exists_equiv (fun i ↦ (hA i).leftEnd_lt_rightEnd)
      fun j ↦ (hB j).leftEnd_lt_rightEnd
    have hAB : A = B ∘ e :=
      funext fun i ↦ (hA i).eq_of_endpoints (hB _) (he i).1.symm (he i).2.symm
    rw [hAB, ← Multiset.map_map]
    exact congrArg _ (congrArg Finset.val (Finset.map_univ_equiv e))
  · intro h
    rw [bottleneckDist_congr_left B h, bottleneckDist_self]

end Endpoints

/-! ### Consequences for persistence modules -/

namespace BarcodeDecomposition

variable {k : Type u} [Field k] {ι κ : Type*} {M N : ℝ ⥤ ModuleCat.{v} k}

/-- Two persistence modules whose barcode decompositions differ by a reindexing are isomorphic. -/
noncomputable def isoOfEquiv {T : Type*} [Preorder T] {V W : T ⥤ ModuleCat.{v} k}
    (D : BarcodeDecomposition ι V) (E : BarcodeDecomposition κ W) (e : ι ≃ κ)
    (h : ∀ i, E.bar (e i) = D.bar i) : V ≅ W :=
  NatIso.ofComponents
    (fun t ↦ ((D.basis t).equiv (E.basis t)
      (e.subtypeEquiv fun i ↦ by rw [h])).toModuleIso)
    (fun {s t} f ↦ by
      change V.map (homOfLE (leOfHom f)) ≫ _ = _ ≫ W.map (homOfLE (leOfHom f))
      refine ModuleCat.hom_ext ((D.basis s).ext fun i ↦ ?_)
      classical
      have hi : t ∈ E.bar (e i.1) ↔ t ∈ D.bar i.1 := by rw [h]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_coe]
      rw [D.map_basis, Module.Basis.equiv_apply]
      by_cases ht : t ∈ D.bar i.1
      · rw [dite_eq_left ht, Module.Basis.equiv_apply]
        exact ((E.map_basis _ _).trans (dite_eq_left (hi.2 ht))).symm
      · rw [dite_eq_right ht, map_zero]
        exact ((E.map_basis _ _).trans (dite_eq_right (hi.not.2 ht))).symm)

/-- **The barcode is a complete invariant**: two persistence modules with finite barcode
decompositions are isomorphic iff their barcodes agree. -/
theorem nonempty_iso_iff_barcode_eq {T : Type*} [LinearOrder T] [Fintype ι] [Fintype κ]
    {V W : T ⥤ ModuleCat.{v} k} (D : BarcodeDecomposition ι V) (E : BarcodeDecomposition κ W) :
    Nonempty (V ≅ W) ↔ D.barcode = E.barcode := by
  refine ⟨fun ⟨e⟩ ↦ barcode_eq_of_iso e D E, fun h ↦ ?_⟩
  obtain ⟨e, he⟩ := Fintype.exists_equiv_of_map_univ_eq h
  exact ⟨isoOfEquiv D E e (congrFun he)⟩

/-- **Persistence modules at interleaving distance `0` are isomorphic**, if they have finite
barcodes with bars of the form `[b, d)`. -/
theorem interleavingDist_eq_zero_iff [Finite ι] [Finite κ] (D : BarcodeDecomposition ι M)
    (E : BarcodeDecomposition κ N) (hD : ∀ i, (D.bar i).IsIco) (hE : ∀ j, (E.bar j).IsIco) :
    interleavingDist M N = 0 ↔ Nonempty (M ≅ N) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  rw [interleavingDist_eq_bottleneckDist D E hD hE, bottleneckDist_eq_zero_iff hD hE,
    nonempty_iso_iff_barcode_eq D E]
  rfl

end BarcodeDecomposition

/-- **The isometry theorem for persistent homology**, in terms of `persistenceBarcode`. -/
theorem interleavingDist_persistentHomology_eq {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
    [Finite ι] [Finite κ] (k : Type u) [Field k] (F : ℝ →o PreAbstractSimplicialComplex ι)
    (G : ℝ →o PreAbstractSimplicialComplex κ) (n : ℕ)
    (hF : ∀ I ∈ persistenceBarcode k F n, I.IsIco) (hG : ∀ I ∈ persistenceBarcode k G n, I.IsIco) :
    interleavingDist (persistentHomology (ModuleCat.of k k) F n)
        (persistentHomology (ModuleCat.of k k) G n) =
      (persistenceBarcode k F n).bottleneckDist (persistenceBarcode k G n) := by
  obtain ⟨B, hB, ⟨D⟩⟩ := persistentHomology_exists_barcodeDecomposition k F n
  obtain ⟨B', hB', ⟨E⟩⟩ := persistentHomology_exists_barcodeDecomposition k G n
  have := Fintype.ofFinite B
  have := Fintype.ofFinite B'
  rw [← barcode_eq_persistenceBarcode k D] at hF ⊢
  rw [← barcode_eq_persistenceBarcode k E] at hG ⊢
  rw [BarcodeDecomposition.barcode, BarcodeDecomposition.barcode, Multiset.bottleneckDist_map_univ]
  exact D.interleavingDist_eq_bottleneckDist E
    (fun i ↦ hF _ (Multiset.mem_map_of_mem _ (Finset.mem_univ i)))
    (fun j ↦ hG _ (Multiset.mem_map_of_mem _ (Finset.mem_univ j)))
