/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.TDA.Distances
public import MathlibSimplicial.TDA.RelativeCohomology

/-!
# Stability of persistent cohomology and of relative persistence

`Stability.lean` compares persistence modules over `ℝ`. This file applies it to the other three
persistence modules of a filtration `F` (de Silva–Morozov–Vejdemo-Johansson):

* **persistent cohomology** `t ↦ Hⁿ(F t)`,
* **relative homology** `t ↦ Hₙ(A, F t)` of a filtration inside a complex `A`,
* **relative cohomology** `t ↦ Hⁿ(A, F t)`.

If two filtrations `F` and `G` satisfy `F t ⊆ G (t + ε)` and `G t ⊆ F (t + ε)`, then all four
barcodes of `F` are within bottleneck distance `ε` of those of `G`.

Bars of relative homology can start at `-∞`, so it matters that the stability theorem holds for bars
of any kind.

## The direction of cohomology

Cohomology is contravariant, so persistent cohomology is a persistence module over the order dual
`ℝᵒᵈ`: its structure maps go from `Hⁿ(F t)` to `Hⁿ(F s)` for `s ≤ t`. To speak about interleavings
we turn `V : ℝᵒᵈ ⥤ C` into a module over `ℝ` by negating the parameter: `V.negate t = V (-t)`
(`PersistenceModule.negate`). A shift by `ε` to the right remains a shift by `ε` to the right, now
because `-(t + ε) + ε = -t`. Bars `I` turn into `-I`.

The barcodes can be compared without negating: the barcode of persistent cohomology consists of the
same subsets of `ℝ` as that of persistent homology (`barcode_persistentCohomology`), and negation
does not change bottleneck distances (`bottleneckDist_neg`).

## Main declarations

* `PreAbstractSimplicialComplex.Interleaving.ofFunctor`: a functor of filtrations turns inclusions
  into interleavings.
* `PersistenceModule.negate`, `bottleneckDist_neg`.
* `PreAbstractSimplicialComplex.interleavingDist_negate_dual_le`: dualizing does not increase the
  interleaving distance.
* `PreAbstractSimplicialComplex.interleavingDist_persistentCohomology`: persistent cohomology and
  persistent homology have the same interleaving distances.
* `PreAbstractSimplicialComplex.bottleneckDist_persistentCohomology`.
* `PreAbstractSimplicialComplex.bottleneckDist_relativePersistenceBarcode_le`,
  `PreAbstractSimplicialComplex.bottleneckDist_relativePersistentCohomology_le`.
-/

@[expose] public section

open CategoryTheory NNReal ENNReal

universe v u w

/-! ### Negating the parameter -/

/-- Negation, as a monotone map from `ℝ` to its order dual. -/
def Real.negOrderHom : ℝ →o ℝᵒᵈ := ⟨fun t ↦ OrderDual.toDual (-t), fun _ _ h ↦ neg_le_neg h⟩

/-- A persistence module over `ℝᵒᵈ` (such as persistent cohomology) as a persistence module over
`ℝ`, by negating the parameter: `t ↦ V (-t)`. -/
def PersistenceModule.negate {C : Type w} [Category.{v} C] (V : ℝᵒᵈ ⥤ C) : ℝ ⥤ C :=
  Real.negOrderHom.monotone.functor ⋙ V

section Neg

variable {ι κ : Type*} {A : ι → Set ℝ} {B : κ → Set ℝ}

theorem Set.erosion_neg (I : Set ℝ) (ε : ℝ) :
    ((-·) ⁻¹' I : Set ℝ).erosion ε = (-·) ⁻¹' I.erosion ε := by
  ext t
  simp only [Set.erosion, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [and_comm, neg_sub, neg_add, sub_eq_neg_add, sub_eq_add_neg]

/-- A matching of barcodes is also a matching of the negated barcodes. -/
def BarcodeMatching.neg {ε : ℝ} (m : BarcodeMatching ε A B) :
    BarcodeMatching ε (fun i ↦ (-·) ⁻¹' A i) (fun j ↦ (-·) ⁻¹' B j) where
  rel := m.rel
  biUnique := m.biUnique
  erosion_left_subset _ _ h := by
    rw [Set.erosion_neg]; exact Set.preimage_mono (m.erosion_left_subset h)
  erosion_right_subset _ _ h := by
    rw [Set.erosion_neg]; exact Set.preimage_mono (m.erosion_right_subset h)
  erosion_left_eq_empty i h := by
    rw [Set.erosion_neg, m.erosion_left_eq_empty i h, Set.preimage_empty]
  erosion_right_eq_empty j h := by
    rw [Set.erosion_neg, m.erosion_right_eq_empty j h, Set.preimage_empty]

/-- Negating all bars does not change the bottleneck distance. -/
theorem bottleneckDist_neg (A : ι → Set ℝ) (B : κ → Set ℝ) :
    bottleneckDist (fun i ↦ (-·) ⁻¹' A i) (fun j ↦ (-·) ⁻¹' B j) = bottleneckDist A B := by
  refine le_antisymm (le_iInf₂ fun ε ⟨m⟩ ↦ bottleneckDist_le ⟨m.neg⟩)
    (le_iInf₂ fun ε ⟨m⟩ ↦ bottleneckDist_le ⟨?_⟩)
  have := m.neg
  simpa only [Set.preimage_preimage, neg_neg, Set.preimage_id'] using this

end Neg

/-- Negating the parameter of a barcode decomposition over `ℝᵒᵈ`. -/
noncomputable def BarcodeDecomposition.negate {k : Type*} [Field k] {ι : Type*}
    {V : ℝᵒᵈ ⥤ ModuleCat.{v} k} (D : BarcodeDecomposition ι V) :
    BarcodeDecomposition ι (PersistenceModule.negate V) where
  bar i := {t | OrderDual.toDual (-t) ∈ D.bar i}
  nonempty_bar i := by
    obtain ⟨t, ht⟩ := D.nonempty_bar i
    exact ⟨-t.ofDual, by simpa using ht⟩
  basis t := D.basis (OrderDual.toDual (-t))
  map_basis _ _ h i := D.map_basis (Real.negOrderHom.monotone h) i

namespace PreAbstractSimplicialComplex

/-! ### Interleavings from functors -/

/-- Let `F` and `G` be filtrations in a partial order `P` that are interleaved
(`F t ≤ G (α t)` and `G t ≤ F (β t)`). Then for every functor `H` on `P`, the persistence modules
`t ↦ H (F t)` and `t ↦ H (G t)` are interleaved. -/
def Interleaving.ofFunctor {T P : Type*} [Preorder T] [Preorder P] {C : Type w} [Category.{v} C]
    (H : P ⥤ C) {F G : T →o P} {α β : T →o T} {hα : ∀ t, t ≤ α t} {hβ : ∀ t, t ≤ β t}
    (hFG : ∀ t, F t ≤ G (α t)) (hGF : ∀ t, G t ≤ F (β t)) :
    Interleaving (F.monotone.functor ⋙ H) (G.monotone.functor ⋙ H) α β hα hβ where
  φ t := H.map (homOfLE (hFG t))
  ψ t := H.map (homOfLE (hGF t))
  φ_naturality s _ h := (H.map_comp _ _).symm.trans
    (H.map_comp (homOfLE (hFG s)) (homOfLE (G.monotone (α.monotone h))))
  ψ_naturality s _ h := (H.map_comp _ _).symm.trans
    (H.map_comp (homOfLE (hGF s)) (homOfLE (F.monotone (β.monotone h))))
  φ_ψ _ := (H.map_comp _ _).symm
  ψ_φ _ := (H.map_comp _ _).symm

variable {k : Type u} [Field k]

/-! ### Dual modules -/

section Extend

variable {C : Type w} [Category.{v} C] {M N : ℝ ⥤ C} {ε : ℝ≥0}
  (I : Interleaving M N (Real.shift ε) (Real.shift ε) (Real.le_shift ε) (Real.le_shift ε))

/-- The maps `M s ⟶ N t` for `s + ε ≤ t` that come from an `ε`-interleaving. They avoid having to
rewrite `N (-(t + ε) + ε)` as `N (-t)`. -/
def Interleaving.φ' {s t : ℝ} (h : Real.shift ε s ≤ t) : M.obj s ⟶ N.obj t :=
  I.φ s ≫ N.map (homOfLE h)

theorem Interleaving.map_φ' {s s' t : ℝ} (hs : s ≤ s') (h : Real.shift ε s' ≤ t) :
    M.map (homOfLE hs) ≫ I.φ' h = I.φ' (((Real.shift ε).monotone hs).trans h) := by
  rw [φ', ← Category.assoc, I.φ_naturality hs, Category.assoc, ← N.map_comp]
  rfl

theorem Interleaving.φ'_map {s t t' : ℝ} (h : Real.shift ε s ≤ t) (ht : t ≤ t') :
    I.φ' h ≫ N.map (homOfLE ht) = I.φ' (h.trans ht) := by
  rw [φ', Category.assoc, ← N.map_comp]
  rfl

theorem Interleaving.φ'_comp_φ'_symm {s t u : ℝ} (h : Real.shift ε s ≤ t)
    (h' : Real.shift ε t ≤ u) :
    I.φ' h ≫ I.symm.φ' h' =
      M.map (homOfLE ((Real.le_shift ε s).trans (h.trans ((Real.le_shift ε t).trans h')))) := by
  have h₁ : I.φ' h ≫ I.symm.φ' h' =
      I.φ s ≫ (N.map (homOfLE h) ≫ I.ψ t) ≫ M.map (homOfLE h') := by
    simp only [φ', Category.assoc]
    rfl
  have h₂ := I.ψ_naturality h
  have h₃ := I.φ_ψ s
  rw [h₁, h₂, Category.assoc, ← M.map_comp, ← Category.assoc]
  refine (congrArg (· ≫ _) h₃).trans ?_
  rw [← M.map_comp]
  rfl

end Extend

variable {k : Type u} [Field k]

/-- An `ε`-interleaving of `M` and `N` gives an `ε`-interleaving of the dual persistence modules,
with negated parameter. -/
noncomputable def Interleaving.negateDual {M N : ℝ ⥤ ModuleCat.{u} k} {ε : ℝ≥0}
    (I : Interleaving M N (Real.shift ε) (Real.shift ε) (Real.le_shift ε) (Real.le_shift ε)) :
    Interleaving (PersistenceModule.negate (PersistenceModule.dual (k := k) M))
      (PersistenceModule.negate (PersistenceModule.dual (k := k) N))
      (Real.shift ε) (Real.shift ε) (Real.le_shift ε) (Real.le_shift ε) :=
  have h : ∀ t : ℝ, -(t + (ε : ℝ)) + ε ≤ -t := fun t ↦ by linarith
  -- Dualizing an equation `f ≫ g = f' ≫ g'` between linear maps.
  have D : ∀ {X Y Y' Z : ModuleCat.{u} k} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z},
      f ≫ g = f' ≫ g' → ModuleCat.ofHom g.hom.dualMap ≫ ModuleCat.ofHom f.hom.dualMap =
        ModuleCat.ofHom g'.hom.dualMap ≫ ModuleCat.ofHom f'.hom.dualMap := by
    intro X Y Y' Z f g f' g' e
    ext φ x
    exact congrArg (fun l ↦ φ (l.hom x)) e
  have D' : ∀ {X Y Z : ModuleCat.{u} k} {f : X ⟶ Y} {g : Y ⟶ Z} {l : X ⟶ Z},
      f ≫ g = l → ModuleCat.ofHom g.hom.dualMap ≫ ModuleCat.ofHom f.hom.dualMap =
        ModuleCat.ofHom l.hom.dualMap := by
    intro X Y Z f g l e
    ext φ x
    exact congrArg (fun l ↦ φ (l.hom x)) e
  { φ t := ModuleCat.ofHom (I.symm.φ' (h t)).hom.dualMap
    ψ t := ModuleCat.ofHom (I.φ' (h t)).hom.dualMap
    φ_naturality s t hst := by
      exact D ((I.symm.φ'_map (h t) (neg_le_neg hst)).trans
        (I.symm.map_φ' (neg_le_neg (add_le_add_left hst _)) (h s)).symm)
    ψ_naturality s t hst := by
      exact D ((I.φ'_map (h t) (neg_le_neg hst)).trans
        (I.map_φ' (neg_le_neg (add_le_add_left hst _)) (h s)).symm)
    φ_ψ t := by exact D' (I.φ'_comp_φ'_symm (h _) (h t))
    ψ_φ t := by exact D' (I.symm.φ'_comp_φ'_symm (h _) (h t)) }

/-- Dualizing persistence modules does not increase the interleaving distance. -/
theorem interleavingDist_negate_dual_le (M N : ℝ ⥤ ModuleCat.{u} k) :
    interleavingDist (PersistenceModule.negate (PersistenceModule.dual (k := k) M))
      (PersistenceModule.negate (PersistenceModule.dual (k := k) N)) ≤ interleavingDist M N :=
  le_iInf₂ fun _ ⟨I⟩ ↦ interleavingDist_le ⟨I.negateDual⟩

/-- Negating the parameter turns isomorphic persistence modules into isomorphic ones. -/
def _root_.PersistenceModule.negateIso {C : Type w} [Category.{v} C] {V W : ℝᵒᵈ ⥤ C} (e : V ≅ W) :
    PersistenceModule.negate V ≅ PersistenceModule.negate W :=
  Functor.isoWhiskerLeft _ e

/-! ### Persistent cohomology -/

variable (k) {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]

/-- **Stability of persistent cohomology**, for filtrations of any size: the interleaving distance
between persistent cohomology modules is at most that between persistent homology modules. -/
theorem interleavingDist_persistentCohomology_le (F : ℝ →o PreAbstractSimplicialComplex ι)
    (G : ℝ →o PreAbstractSimplicialComplex κ) (n : ℕ) :
    interleavingDist (PersistenceModule.negate (persistentCohomology k F n))
      (PersistenceModule.negate (persistentCohomology k G n)) ≤
      interleavingDist (persistentHomology (ModuleCat.of k k) F n)
        (persistentHomology (ModuleCat.of k k) G n) := by
  exact (interleavingDist_congr
    (PersistenceModule.negateIso (persistentCohomologyIsoDual k F n))
    (PersistenceModule.negateIso (persistentCohomologyIsoDual k G n))).trans_le
      (interleavingDist_negate_dual_le _ _)

/-- As subsets of `ℝ`, the bars of persistent cohomology are the bars of persistent homology. -/
theorem map_preimage_bar_persistentCohomology [Finite ι] {F : ℝ →o PreAbstractSimplicialComplex ι}
    {n : ℕ} {B : Type*} [Fintype B] (D : BarcodeDecomposition B (persistentCohomology k F n)) :
    (Finset.univ.val.map fun i ↦ OrderDual.toDual ⁻¹' D.bar i) = persistenceBarcode k F n := by
  have := congrArg (Multiset.map (OrderDual.toDual ⁻¹' ·)) (barcode_persistentCohomology k D)
  rw [BarcodeDecomposition.barcode, Multiset.map_map, Multiset.map_map] at this
  exact this.trans (Multiset.map_id _)

variable {k} in
/-- The bottleneck distance between the barcodes of persistent cohomology, as subsets of `ℝ`, is
the bottleneck distance between the barcodes of persistent homology. -/
theorem bottleneckDist_persistentCohomology [Finite ι] [Finite κ]
    {F : ℝ →o PreAbstractSimplicialComplex ι} {G : ℝ →o PreAbstractSimplicialComplex κ} {n : ℕ}
    {B B' : Type*} [Finite B] [Finite B']
    (D : BarcodeDecomposition B (persistentCohomology k F n))
    (E : BarcodeDecomposition B' (persistentCohomology k G n)) :
    bottleneckDist (fun i ↦ OrderDual.toDual ⁻¹' D.bar i) (fun j ↦ OrderDual.toDual ⁻¹' E.bar j) =
      (persistenceBarcode k F n).bottleneckDist (persistenceBarcode k G n) := by
  have := Fintype.ofFinite B
  have := Fintype.ofFinite B'
  rw [← Multiset.bottleneckDist_map_univ, map_preimage_bar_persistentCohomology k D,
    map_preimage_bar_persistentCohomology k E]

/-- **Persistent cohomology and persistent homology have the same interleaving distances**, for
filtrations of finite complexes. -/
theorem interleavingDist_persistentCohomology [Finite ι] [Finite κ]
    (F : ℝ →o PreAbstractSimplicialComplex ι) (G : ℝ →o PreAbstractSimplicialComplex κ) (n : ℕ) :
    interleavingDist (PersistenceModule.negate (persistentCohomology k F n))
      (PersistenceModule.negate (persistentCohomology k G n)) =
      interleavingDist (persistentHomology (ModuleCat.of k k) F n)
        (persistentHomology (ModuleCat.of k k) G n) := by
  obtain ⟨B, _, ⟨D⟩⟩ := persistentCohomology_exists_barcodeDecomposition k F n
  obtain ⟨B', _, ⟨E⟩⟩ := persistentCohomology_exists_barcodeDecomposition k G n
  rw [D.negate.interleavingDist_eq_bottleneckDist E.negate,
    interleavingDist_persistentHomology_eq, ← bottleneckDist_persistentCohomology D E]
  exact bottleneckDist_neg (fun i ↦ OrderDual.toDual ⁻¹' D.bar i)
    (fun j ↦ OrderDual.toDual ⁻¹' E.bar j)

/-! ### Relative homology and cohomology -/

section Relative

variable (A : PreAbstractSimplicialComplex ι) {F G : ℝ →o PreAbstractSimplicialComplex ι}
  (hF : ∀ t, F t ≤ A) (hG : ∀ t, G t ≤ A)

/-- The pairs `(A, K)` for `K ≤ A`, as a functor of `K`. -/
noncomputable def pairFunctor : Set.Iic A ⥤ SSetPair.{u} :=
  filtrationPair A (T := Set.Iic A) ⟨Subtype.val, fun _ _ h ↦ h⟩ fun K ↦ K.property

/-- `ε`-interleaved filtrations inside `A` have `ε`-interleaved relative persistent homology, with
any coefficients. -/
noncomputable def relativeInterleaving {C : Type w} [Category.{v} C] [Limits.HasCoproducts.{u} C]
    [Abelian C] (R : C) {ε : ℝ≥0} (hFG : ∀ t, F t ≤ G (t + ε)) (hGF : ∀ t, G t ≤ F (t + ε))
    (n : ℕ) :
    Interleaving (relativePersistentHomology A F hF R n) (relativePersistentHomology A G hG R n)
      (Real.shift ε) (Real.shift ε) (Real.le_shift ε) (Real.le_shift ε) :=
  Interleaving.ofFunctor (pairFunctor A ⋙ SSetPair.homologyFunctor R n)
    (F := ⟨fun t ↦ ⟨F t, hF t⟩, fun _ _ h ↦ F.monotone h⟩)
    (G := ⟨fun t ↦ ⟨G t, hG t⟩, fun _ _ h ↦ G.monotone h⟩) hFG hGF

/-- **Stability of relative persistent homology**: if `F t ⊆ G (t + ε)` and `G t ⊆ F (t + ε)`,
the barcodes of `Hₙ(A, F)` and `Hₙ(A, G)` are within bottleneck distance `ε`. -/
theorem bottleneckDist_relativePersistenceBarcode_le [Finite ι] {ε : ℝ≥0}
    (hFG : ∀ t, F t ≤ G (t + ε)) (hGF : ∀ t, G t ≤ F (t + ε)) (n : ℕ) :
    (relativePersistenceBarcode k A F hF n).bottleneckDist
      (relativePersistenceBarcode k A G hG n) ≤ ε := by
  obtain ⟨B, _, ⟨D⟩⟩ := relativePersistentHomology_exists_barcodeDecomposition k A F hF n
  obtain ⟨B', _, ⟨E⟩⟩ := relativePersistentHomology_exists_barcodeDecomposition k A G hG n
  have := Fintype.ofFinite B
  have := Fintype.ofFinite B'
  rw [← barcode_eq_relativePersistenceBarcode k A F hF D,
    ← barcode_eq_relativePersistenceBarcode k A G hG E, BarcodeDecomposition.barcode,
    BarcodeDecomposition.barcode, Multiset.bottleneckDist_map_univ]
  exact (D.bottleneckDist_le_interleavingDist E).trans
    (interleavingDist_le ⟨relativeInterleaving A hF hG _ hFG hGF n⟩)

/-- As subsets of `ℝ`, the bars of relative persistent cohomology are the bars of relative
persistent homology. -/
theorem map_preimage_bar_relativePersistentCohomology [Finite ι] {n : ℕ} {B : Type*} [Fintype B]
    (D : BarcodeDecomposition B (relativePersistentCohomology k A F hF n)) :
    (Finset.univ.val.map fun i ↦ OrderDual.toDual ⁻¹' D.bar i) =
      relativePersistenceBarcode k A F hF n := by
  have := congrArg (Multiset.map (OrderDual.toDual ⁻¹' ·))
    (barcode_relativePersistentCohomology k D)
  rw [BarcodeDecomposition.barcode, Multiset.map_map, Multiset.map_map] at this
  exact this.trans (Multiset.map_id _)

variable {k} in
/-- **Stability of relative persistent cohomology**, with bars regarded as subsets of `ℝ`. -/
theorem bottleneckDist_relativePersistentCohomology_le [Finite ι] {ε : ℝ≥0}
    (hFG : ∀ t, F t ≤ G (t + ε)) (hGF : ∀ t, G t ≤ F (t + ε)) {n : ℕ}
    {B B' : Type*} [Finite B] [Finite B']
    (D : BarcodeDecomposition B (relativePersistentCohomology k A F hF n))
    (E : BarcodeDecomposition B' (relativePersistentCohomology k A G hG n)) :
    bottleneckDist (fun i ↦ OrderDual.toDual ⁻¹' D.bar i)
      (fun j ↦ OrderDual.toDual ⁻¹' E.bar j) ≤ ε := by
  have := Fintype.ofFinite B
  have := Fintype.ofFinite B'
  rw [← Multiset.bottleneckDist_map_univ, map_preimage_bar_relativePersistentCohomology k A hF D,
    map_preimage_bar_relativePersistentCohomology k A hG E]
  exact bottleneckDist_relativePersistenceBarcode_le k A hF hG hFG hGF n

end Relative

end PreAbstractSimplicialComplex
