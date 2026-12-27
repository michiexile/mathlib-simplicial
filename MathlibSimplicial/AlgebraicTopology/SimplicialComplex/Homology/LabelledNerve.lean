/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import MathlibSimplicial.Algebra.Homology.CarriedMaps
public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.Subdivision

/-!
# The nerve lemma for labelled chain complexes

The nerve lemma compares a space with the nerve of a cover. Its proof uses very little about the
space: only that every simplex knows which members of the cover contain it, and that passing to the
boundary can only make this index set larger. This file isolates that argument, so that it applies
to simplicial chains and to singular chains alike.

Let `C` be a chain complex of modules with a basis in each degree and an augmentation, and let `N`
be a simplicial complex on a set of indices `ι`. A *nerve labelling* (`NerveLabelling`) assigns to
each basis element `s` a face `σ s` of `N`, such that the boundary of `s` is a combination of basis
elements `t` with `σ s ⊆ σ t`. For a face `J` of `N`, the basis elements `s` with `J ⊆ σ s` span a
subcomplex `piece J`: this is the part of `C` that lies in the intersection of the members of the
cover indexed by `J`.

* There is a map on homology `NerveLabelling.toNerve : Hₙ(C) → Hₙ(N)`. No acyclicity is needed for
  its existence. It is natural for chain maps that enlarge labels
  (`NerveLabelling.toNerve_naturality`).
* If the pieces are acyclic in degrees up to `n`, this map is an isomorphism in degree `n`
  (`NerveLabelling.toNerve_bijective`). This is the version of the nerve lemma with highly connected
  intersections.

## Proof

As in `TDA/NerveLemma.lean` the comparison is made with the barycentric subdivision `sd N`, because
`s ↦ σ s` reverses inclusions. A basis element `s` is sent to the complex of chains of faces of `N`
above `σ s`, which is a cone and so acyclic. A chain `J₀ ⊂ ⋯ ⊂ Jₖ` of faces of `N` is sent back to
`piece J₀`. Both composites are carried by acyclic carriers that also carry the identity.

In Lean the acyclic carrier theorem is `ChainComplex.IsCarrier.exists_carriedMap` and
`ChainComplex.IsCarrier.exists_boundary_eq_sub`. The map `toNerve` is defined with
`Exists.choose`: the acyclic carrier theorem says that *some* chain map exists, `choose` picks one,
and `choose_spec` recalls what we know about it. The uniqueness part says that the choice does not
matter on homology.

## Main declarations

* `ChainComplex.NerveLabelling`, `ChainComplex.NerveLabelling.piece`.
* `ChainComplex.NerveLabelling.toNerve`, `ChainComplex.NerveLabelling.toNerve_bijective`,
  `ChainComplex.NerveLabelling.toNerve_naturality`.
-/

@[expose] public section

open CategoryTheory Module Finset PreAbstractSimplicialComplex

universe v v' u w

namespace PreAbstractSimplicialComplex

variable {κ : Type u} [LinearOrder κ] (R : Type u) [Ring R] (L : PreAbstractSimplicialComplex κ)

/-- The basis of the oriented chains given by the faces. -/
noncomputable def orientedBasis (n : ℕ) :
    Basis (L.facesOfDim n) R ((L.orientedChainComplex R).X n) :=
  (Finsupp.basisSingleOne : Basis (L.facesOfDim n) R (L.facesOfDim n →₀ R))

theorem orientedBasis_apply {n : ℕ} (t : L.facesOfDim n) :
    L.orientedBasis R n t = (Finsupp.single t 1 : L.facesOfDim n →₀ R) :=
  congrFun Finsupp.coe_basisSingleOne t

/-- The chains of `L` supported on `M`, as a family of submodules of the oriented chain complex. -/
noncomputable def orientedChainsIn (M : PreAbstractSimplicialComplex κ) (m : ℕ) :
    Submodule R ((L.orientedChainComplex R).X m) :=
  chainsIn R L M m

/-- The augmentation of the oriented chain complex. -/
noncomputable def orientedAugmentation : (L.orientedChainComplex R).X 0 →ₗ[R] R :=
  L.augmentation R

variable {R L}

theorem IsAcyclicIn.isAcyclicAt {M : PreAbstractSimplicialComplex κ} (h : IsAcyclicIn R L M)
    (n : ℕ) : ChainComplex.IsAcyclicAt (L.orientedAugmentation R) (L.orientedChainsIn R M) n := by
  intro z hz hz'
  refine h.exists_boundary n z hz ?_
  cases n with
  | zero => exact hz'
  | succ n => exact hz'

/-- The boundary of a face is a combination of its facets. -/
theorem orientedBasis_boundary_mem {n : ℕ} (t : L.facesOfDim (n + 1))
    {P : Set (L.facesOfDim n)} (hP : ∀ s : L.facesOfDim n, s.val ⊆ t.val → s ∈ P) :
    (L.orientedChainComplex R).boundary n (L.orientedBasis R (n + 1) t) ∈
      Submodule.span R (L.orientedBasis R n '' P) := by
  have key : L.orientedBoundary R n (Finsupp.single t 1) ∈
      Submodule.span R ((fun s ↦ (Finsupp.single s 1 : L.facesOfDim n →₀ R)) '' P) := by
    rw [orientedBoundary_single]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_of_tower_mem _ _
      (Submodule.subset_span ⟨faceErase t i, hP _ (erase_subset _ _), rfl⟩)
  have e : (L.orientedBasis R n : L.facesOfDim n → (L.orientedChainComplex R).X n) =
      fun s ↦ (Finsupp.single s 1 : L.facesOfDim n →₀ R) :=
    funext fun s ↦ L.orientedBasis_apply R s
  rw [orientedBasis_apply, e]
  exact key

end PreAbstractSimplicialComplex

namespace ChainComplex

variable {ι : Type u} [LinearOrder ι] {R : Type u} [Ring R]
  {C : ChainComplex (ModuleCat.{v} R) ℕ} {I : ℕ → Type w}

/-- A nerve labelling of a chain complex with basis `b` and augmentation `ε`: every basis element
has a label, a face of `N`, and the boundary of `b (n + 1) i` is a combination of basis elements
whose labels contain the label of `i`. -/
structure NerveLabelling (b : ∀ n, Basis (I n) R (C.X n)) (ε : C.X 0 →ₗ[R] R)
    (N : PreAbstractSimplicialComplex ι) where
  /-- The label of a basis element. -/
  label (n : ℕ) : I n → Finset ι
  label_mem (n : ℕ) (i : I n) : label n i ∈ N
  boundary_mem (n : ℕ) (i : I (n + 1)) : C.boundary n (b (n + 1) i) ∈
    Submodule.span R (b n '' {j | label (n + 1) i ⊆ label n j})
  augmentation_basis (i : I 0) : ε (b 0 i) = 1
  augmentation_boundary (x : C.X 1) : ε (C.boundary 0 x) = 0

namespace NerveLabelling

variable {b : ∀ n, Basis (I n) R (C.X n)} {ε : C.X 0 →ₗ[R] R}
  {N : PreAbstractSimplicialComplex ι} (σ : NerveLabelling b ε N)

/-- The part of `C` over a face `J` of the nerve: the span of the basis elements whose label
contains `J`. -/
noncomputable def piece (J : Finset ι) (m : ℕ) : Submodule R (C.X m) :=
  Submodule.span R (b m '' {i | J ⊆ σ.label m i})

omit [LinearOrder ι] in
theorem basis_mem_piece {J : Finset ι} {m : ℕ} {i : I m} (h : J ⊆ σ.label m i) :
    b m i ∈ σ.piece J m := Submodule.subset_span ⟨i, h, rfl⟩

omit [LinearOrder ι] in
theorem piece_anti {J J' : Finset ι} (h : J ⊆ J') (m : ℕ) : σ.piece J' m ≤ σ.piece J m :=
  Submodule.span_mono (Set.image_mono fun _ hi ↦ h.trans hi)

/-- The carrier from `C` to `sd N`: a basis element is sent to the chains of faces above its
label. -/
noncomputable def above (n : ℕ) (i : I n) (m : ℕ) :
    Submodule R ((N.barycentricSubdivision.orientedChainComplex R).X m) :=
  N.barycentricSubdivision.orientedChainsIn R (N.barycentricSubdivisionAbove (σ.label n i)) m

theorem isCarrier_above : IsCarrier b σ.above := fun n i ↦ by
  refine Submodule.span_mono (Set.image_mono ?_) (σ.boundary_mem n i)
  exact fun _ hj m ↦ chainsIn_mono R (barycentricSubdivisionAbove_anti hj) m

theorem isAcyclicAt_above (n : ℕ) (i : I n) (m : ℕ) :
    IsAcyclicAt (N.barycentricSubdivision.orientedAugmentation R) (σ.above n i) m :=
  (isAcyclicIn_barycentricSubdivisionAbove R (σ.label_mem n i)).isAcyclicAt m

theorem exists_augmentation_above (i : I 0) : ∃ v ∈ σ.above 0 i 0,
    N.barycentricSubdivision.orientedAugmentation R v = 1 := by
  obtain ⟨t, ht⟩ :=
    (isAcyclicIn_barycentricSubdivisionAbove R (σ.label_mem 0 i)).exists_vertex
  exact ⟨(Finsupp.single t 1 : _ →₀ R), single_mem_chainsIn R ht 1,
    augmentation_single _ R t 1⟩

theorem exists_toSubdivision (n : ℕ) :
    ∃ f : CarriedMap ε (N.barycentricSubdivision.orientedAugmentation R) n,
      ∀ k ≤ n, ∀ i, f.toFun k (b k i) ∈ σ.above k i k :=
  σ.isCarrier_above.exists_carriedMap n
    (fun i ↦ by rw [σ.augmentation_basis]; exact σ.exists_augmentation_above i)
    σ.augmentation_boundary fun k _ i ↦ σ.isAcyclicAt_above (k + 1) i k

/-- A map from `C` to the oriented chains of `sd N` that sends a basis element to chains of faces
above its label. -/
noncomputable def toSubdivision (n : ℕ) :
    CarriedMap ε (N.barycentricSubdivision.orientedAugmentation R) n :=
  (σ.exists_toSubdivision n).choose

theorem toSubdivision_mem {n k : ℕ} (hk : k ≤ n) (i : I k) :
    (σ.toSubdivision n).toFun k (b k i) ∈ σ.above k i k :=
  (σ.exists_toSubdivision n).choose_spec k hk i

/-- **The comparison map with the nerve**, `Hₙ(C) → Hₙ(sd N)`. -/
noncomputable def toNerveSubdivision (n : ℕ) :
    C.homology n →ₗ[R] (N.barycentricSubdivision.orientedChainComplex R).homology n :=
  (σ.toSubdivision (n + 1)).homologyMap n.lt_succ_self

/-! ### The way back -/

/-- The smallest member of a chain of faces. -/
noncomputable def bottom {n : ℕ} (t : N.barycentricSubdivision.facesOfDim n) : Finset ι :=
  ofColex (t.val.min' t.property.1.1)

theorem bottom_mem {n : ℕ} (t : N.barycentricSubdivision.facesOfDim n) : bottom t ∈ N :=
  t.property.1.2.1 _ (t.val.min'_mem _)

theorem bottom_anti {n m : ℕ} {s : N.barycentricSubdivision.facesOfDim n}
    {t : N.barycentricSubdivision.facesOfDim m} (h : s.val ⊆ t.val) : bottom t ⊆ bottom s :=
  ofColex_min'_subset t.property.1 (h (s.val.min'_mem _))

theorem mem_above_bottom {n : ℕ} (t : N.barycentricSubdivision.facesOfDim n) :
    t.val ∈ N.barycentricSubdivisionAbove (bottom t) :=
  ⟨t.property.1, fun _ hx ↦ ofColex_min'_subset t.property.1 hx⟩

theorem isCarrier_piece : IsCarrier (N.barycentricSubdivision.orientedBasis R)
    fun _ t ↦ σ.piece (bottom t) := fun _ t ↦
  orientedBasis_boundary_mem t fun _ hs m ↦ σ.piece_anti (bottom_anti hs) m

/-- If the pieces are acyclic in degrees below `n`, there is a map back, up to degree `n`. -/
theorem exists_ofSubdivision (n : ℕ) (hne : ∀ J ∈ N, ∃ v ∈ σ.piece J 0, ε v = 1)
    (h : ∀ J ∈ N, ∀ k < n, IsAcyclicAt ε (σ.piece J) k) :
    ∃ g : CarriedMap (N.barycentricSubdivision.orientedAugmentation R) ε n,
      ∀ k ≤ n, ∀ t, g.toFun k (N.barycentricSubdivision.orientedBasis R k t) ∈
        σ.piece (bottom t) k :=
  σ.isCarrier_piece.exists_carriedMap n
    (fun t ↦ by
      rw [orientedBasis_apply]
      obtain ⟨v, hv, hv'⟩ := hne _ (bottom_mem t)
      exact ⟨v, hv, hv'.trans (augmentation_single _ R t 1).symm⟩)
    (fun x ↦ augmentation_orientedBoundary _ R x) fun k hk t ↦ h _ (bottom_mem t) k hk

variable {σ}

/-- The composite `C → sd N → C` maps each basis element into the piece of its label. -/
theorem ofSubdivision_mem_piece {k m : ℕ}
    {g : (N.barycentricSubdivision.orientedChainComplex R).X m →ₗ[R] C.X m}
    (hg : ∀ t, g (N.barycentricSubdivision.orientedBasis R m t) ∈ σ.piece (bottom t) m) (i : I k)
    {x : (N.barycentricSubdivision.orientedChainComplex R).X m} (hx : x ∈ σ.above k i m) :
    g x ∈ σ.piece (σ.label k i) m := by
  have hx' : x ∈ Submodule.span R ((fun t ↦ (Finsupp.single t 1 : _ →₀ R)) ''
      {t : N.barycentricSubdivision.facesOfDim m |
        t.val ∈ N.barycentricSubdivisionAbove (σ.label k i)}) := by
    rw [← Finsupp.supported_eq_span_single]
    exact hx
  refine (Submodule.span_le (p := (σ.piece (σ.label k i) m).comap g)).2 ?_ hx'
  rintro _ ⟨t, ht, rfl⟩
  have := hg t
  rw [orientedBasis_apply] at this
  exact σ.piece_anti (ht.2 _ (t.val.min'_mem t.property.1.1)) m this

/-- The composite `sd N → C → sd N` maps each chain of faces into the chains above its smallest
member. -/
theorem toSubdivision_mem_above {J : Finset ι} {n m : ℕ} (hm : m ≤ n) {x : C.X m}
    (hx : x ∈ σ.piece J m) :
    (σ.toSubdivision n).toFun m x ∈ N.barycentricSubdivision.orientedChainsIn R
      (N.barycentricSubdivisionAbove J) m := by
  refine (Submodule.span_le (p := (N.barycentricSubdivision.orientedChainsIn R
    (N.barycentricSubdivisionAbove J) m).comap ((σ.toSubdivision n).toFun m))).2 ?_ hx
  rintro _ ⟨i, hi, rfl⟩
  exact chainsIn_mono R (barycentricSubdivisionAbove_anti hi) m (σ.toSubdivision_mem hm i)

variable (σ)

/-- **The nerve lemma for labelled chain complexes**, comparing with the subdivided nerve. -/
theorem toNerveSubdivision_bijective (n : ℕ) (hne : ∀ J ∈ N, ∃ v ∈ σ.piece J 0, ε v = 1)
    (h : ∀ J ∈ N, ∀ k ≤ n, IsAcyclicAt ε (σ.piece J) k) :
    Function.Bijective (σ.toNerveSubdivision n) := by
  obtain ⟨g, hg⟩ := σ.exists_ofSubdivision (n + 1) hne fun J hJ k hk ↦
    h J hJ k (Nat.lt_succ_iff.1 hk)
  let f := σ.toSubdivision (n + 1)
  have hf : ∀ k ≤ n + 1, ∀ i, f.toFun k (b k i) ∈ σ.above k i k := fun k hk ↦
    σ.toSubdivision_mem hk
  have h₁ : ∀ x, g.homologyMap n.lt_succ_self (f.homologyMap n.lt_succ_self x) = x := by
    intro x
    obtain ⟨z, rfl⟩ := C.cycleClass_surjective n x
    rw [CarriedMap.homologyMap_cycleClass, CarriedMap.homologyMap_cycleClass]
    refine cycleClass_eq_of_boundary ?_
    refine IsCarrier.exists_boundary_eq_sub (εC := ε) (εD := ε)
      (Φ := fun k i ↦ σ.piece (σ.label k i))
      (f := fun k ↦ g.toFun k ∘ₗ f.toFun k) (g := fun _ ↦ LinearMap.id)
      (fun x ↦ (g.augmentation _).trans (f.augmentation x)) (fun _ ↦ rfl)
      (fun k hk x ↦ (g.comm (by omega) _).trans (congrArg _ (f.comm (by omega) x)))
      (fun _ _ _ ↦ rfl) (fun k hk i ↦ ofSubdivision_mem_piece (hg k (by omega)) i
        (hf k (by omega) i))
      (fun k _ i ↦ σ.basis_mem_piece subset_rfl) (fun k i ↦ ?_)
      (fun k hk i ↦ h _ (σ.label_mem k i) k hk) z.property
    refine Submodule.span_mono (Set.image_mono ?_) (σ.boundary_mem k i)
    exact fun _ hj m ↦ σ.piece_anti hj m
  have h₂ : ∀ x, f.homologyMap n.lt_succ_self (g.homologyMap n.lt_succ_self x) = x := by
    intro x
    obtain ⟨z, rfl⟩ := cycleClass_surjective _ n x
    rw [CarriedMap.homologyMap_cycleClass, CarriedMap.homologyMap_cycleClass]
    refine cycleClass_eq_of_boundary ?_
    refine IsCarrier.exists_boundary_eq_sub (b := N.barycentricSubdivision.orientedBasis R)
      (εC := N.barycentricSubdivision.orientedAugmentation R)
      (εD := N.barycentricSubdivision.orientedAugmentation R)
      (Φ := fun k t ↦ N.barycentricSubdivision.orientedChainsIn R
        (N.barycentricSubdivisionAbove (bottom t)))
      (f := fun k ↦ f.toFun k ∘ₗ g.toFun k) (g := fun _ ↦ LinearMap.id)
      (fun x ↦ (f.augmentation _).trans (g.augmentation x)) (fun _ ↦ rfl)
      (fun k hk x ↦ (f.comm (by omega) _).trans (congrArg _ (g.comm (by omega) x)))
      (fun _ _ _ ↦ rfl) (fun k hk t ↦ toSubdivision_mem_above (by omega) (hg k (by omega) t))
      (fun k _ t ↦ ?_) (fun k t ↦ ?_)
      (fun k hk t ↦ (isAcyclicIn_barycentricSubdivisionAbove R (bottom_mem t)).isAcyclicAt k)
      z.property
    · rw [LinearMap.id_apply, orientedBasis_apply]
      exact single_mem_chainsIn R (mem_above_bottom t) 1
    · exact orientedBasis_boundary_mem t fun _ hs m ↦
        chainsIn_mono R (barycentricSubdivisionAbove_anti (bottom_anti hs)) m
  exact ⟨Function.LeftInverse.injective h₁, Function.RightInverse.surjective h₂⟩

/-- **The comparison map with the nerve**, `Hₙ(C) → Hₙ(N)`. -/
noncomputable def toNerve (n : ℕ) : C.homology n →ₗ[R]
    PreAbstractSimplicialComplex.homology (C := ModuleCat.{u} R) (ModuleCat.of R R) N n :=
  ((N.barycentricSubdivision.homologyIsoOriented R n).inv ≫
    (N.homologyIsoBarycentricSubdivision R n).inv).hom ∘ₗ σ.toNerveSubdivision n

/-- **The nerve lemma for labelled chain complexes.** If the piece of `C` over every face of `N` is
nonempty and acyclic in degrees up to `n`, the comparison map `Hₙ(C) → Hₙ(N)` is bijective. -/
theorem toNerve_bijective (n : ℕ) (hne : ∀ J ∈ N, ∃ v ∈ σ.piece J 0, ε v = 1)
    (h : ∀ J ∈ N, ∀ k ≤ n, IsAcyclicAt ε (σ.piece J) k) : Function.Bijective (σ.toNerve n) :=
  (ConcreteCategory.bijective_of_isIso ((N.barycentricSubdivision.homologyIsoOriented R n).inv ≫
    (N.homologyIsoBarycentricSubdivision R n).inv)).comp
    (σ.toNerveSubdivision_bijective n hne h)

/-! ### Naturality -/

section Naturality

variable {C' : ChainComplex (ModuleCat.{v} R) ℕ} {I' : ℕ → Type w}
  {b' : ∀ n, Basis (I' n) R (C'.X n)} {ε' : C'.X 0 →ₗ[R] R} {N' : PreAbstractSimplicialComplex ι}
  (σ' : NerveLabelling b' ε' N') (φ : C ⟶ C') (hN : N ≤ N')
  (hφ : ∀ n i, φ.f n (b n i) ∈ Submodule.span R (b' n '' {j | σ.label n i ⊆ σ'.label n j}))
  (hε : ∀ x, ε' (φ.f 0 x) = ε x)

include hφ hε in
theorem toNerveSubdivision_naturality (n : ℕ) (x : C.homology n) :
    σ'.toNerveSubdivision n (HomologicalComplex.homologyMap φ n x) =
      HomologicalComplex.homologyMap (orientedInclusion R (barycentricSubdivision_mono hN)) n
        (σ.toNerveSubdivision n x) := by
  obtain ⟨z, rfl⟩ := C.cycleClass_surjective n x
  let j := orientedInclusion R (barycentricSubdivision_mono hN)
  let f := σ.toSubdivision (n + 1)
  let f' := σ'.toSubdivision (n + 1)
  rw [toNerveSubdivision, toNerveSubdivision, CarriedMap.homologyMap_cycleClass,
    homologyMap_cycleClass, homologyMap_cycleClass, CarriedMap.homologyMap_cycleClass]
  refine cycleClass_eq_of_boundary ?_
  refine IsCarrier.exists_boundary_eq_sub (b := b) (εC := ε)
    (εD := N'.barycentricSubdivision.orientedAugmentation R)
    (Φ := fun k i ↦ N'.barycentricSubdivision.orientedChainsIn R
      (N'.barycentricSubdivisionAbove (σ.label k i)))
    (f := fun k ↦ f'.toFun k ∘ₗ (φ.f k).hom) (g := fun k ↦ (j.f k).hom ∘ₗ f.toFun k)
    (fun x ↦ (f'.augmentation _).trans (hε x))
    (fun x ↦ (LinearMap.congr_fun
      (augmentation_comp_inclChains R (barycentricSubdivision_mono hN)) _).trans (f.augmentation x))
    (fun k hk x ↦ (f'.comm (by omega) _).trans
      (congrArg _ (ConcreteCategory.congr_hom (φ.comm (k + 1) k) x)))
    (fun k hk x ↦ (ConcreteCategory.congr_hom (j.comm (k + 1) k) _).trans
      (congrArg (j.f k) (f.comm (by omega) x)))
    (fun k hk i ↦ ?_) (fun k hk i ↦ ?_) (fun k i ↦ ?_)
    (fun k hk i ↦ (isAcyclicIn_barycentricSubdivisionAbove R
      (hN (σ.label_mem k i))).isAcyclicAt k) z.property
  · exact toSubdivision_mem_above (σ := σ') (by omega) (hφ k i)
  · have h₁ : (f.toFun k (b k i)) ∈ σ.above k i k := σ.toSubdivision_mem (by omega) i
    refine chainsIn_mono R (?_ : N.barycentricSubdivisionAbove (σ.label k i) ≤ _) k
      (inclChains_mem_chainsIn_of_mem R (barycentricSubdivision_mono hN) h₁)
    exact fun _ hS ↦ ⟨barycentricSubdivision_mono hN hS.1, hS.2⟩
  · refine Submodule.span_mono (Set.image_mono ?_) (σ.boundary_mem k i)
    exact fun _ hj m ↦ chainsIn_mono R (barycentricSubdivisionAbove_anti hj) m

include hφ hε in
/-- **Naturality of the comparison map.** A chain map `φ : C ⟶ C'` that sends each basis element to
a combination of basis elements with larger labels commutes with the comparison maps. -/
theorem toNerve_naturality (n : ℕ) (x : C.homology n) :
    σ'.toNerve n (HomologicalComplex.homologyMap φ n x) =
      PreAbstractSimplicialComplex.homologyMap (ModuleCat.of R R) hN n (σ.toNerve n x) := by
  have e₁ := homologyMap_comp_homologyIsoOriented_hom R (barycentricSubdivision_mono hN) n
  have e₂ := homologyIsoBarycentricSubdivision_naturality R hN n
  have e : HomologicalComplex.homologyMap (orientedInclusion R (barycentricSubdivision_mono hN)) n ≫
      (N'.barycentricSubdivision.homologyIsoOriented R n).inv ≫
        (N'.homologyIsoBarycentricSubdivision R n).inv =
      ((N.barycentricSubdivision.homologyIsoOriented R n).inv ≫
        (N.homologyIsoBarycentricSubdivision R n).inv) ≫
        PreAbstractSimplicialComplex.homologyMap (ModuleCat.of R R) hN n := by
    rw [Category.assoc, Iso.eq_inv_comp, ← reassoc_of% e₁, Iso.hom_inv_id_assoc, Iso.eq_inv_comp,
      reassoc_of% e₂, Iso.hom_inv_id, Category.comp_id]
  refine (congrArg ((N'.barycentricSubdivision.homologyIsoOriented R n).inv ≫
    (N'.homologyIsoBarycentricSubdivision R n).inv)
    (σ.toNerveSubdivision_naturality σ' φ hN hφ hε n x)).trans ?_
  exact ConcreteCategory.congr_hom e (σ.toNerveSubdivision n x)

end Naturality

end NerveLabelling

end ChainComplex
