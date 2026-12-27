/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Basis.Defs
public import MathlibSimplicial.Algebra.Homology.CycleClass

/-!
# Acyclic carriers for chain complexes with a basis

`AlgebraicTopology/SimplicialComplex/Homology/AcyclicCarrier.lean` proves the acyclic carrier
theorem for oriented chains of simplicial complexes. For singular homology we need it for other
complexes, and for the version of the nerve lemma with highly connected intersections we need it
when the carriers are acyclic only up to some degree. This file proves such a version, for chain
complexes of modules with a chosen basis in each degree.

Let `C` be a chain complex with bases `b n`, and `D` any chain complex, both with an augmentation. A
*carrier* assigns to every basis element `i` of degree `n` a family of submodules `Φ n i m` of
`D.X m`. The carrier of a boundary has to be contained in the carrier: the boundary of `b (n + 1) i`
is a combination of `b n j` with `Φ n j ≤ Φ (n + 1) i` (`IsCarrier`). A family of linear maps
`f n : C.X n → D.X n` is *carried* by `Φ` if `f n (b n i) ∈ Φ n i n`.

* If the carriers of basis elements of degree `n + 1 ≤ N` are acyclic in degree `n`, there is a
  carried family `f` that commutes with the boundary in degrees up to `N`
  (`IsCarrier.exists_carriedMap`).
* If the carriers of basis elements of degree `n ≤ N` are acyclic in degree `n`, two such families
  agree on homology in degrees up to `N` (`IsCarrier.sub_mem_range_d`).

The families `f` are not chain maps, because nothing is said about degrees above `N`. They are
enough to compare homology in low degrees (`CarriedMap.homologyMap`).

## Main declarations

* `ChainComplex.IsReducedCycleOf`, `ChainComplex.IsAcyclicAt`
* `ChainComplex.CarriedMap`: maps in degrees up to `N` that commute with boundary and augmentation.
* `ChainComplex.IsCarrier`, `ChainComplex.IsCarrier.exists_carriedMap`,
  `ChainComplex.IsCarrier.sub_mem_range_d`.
* `ChainComplex.CarriedMap.homologyMap`.
-/

@[expose] public section

open CategoryTheory Module

universe v v' u w

namespace ChainComplex

variable {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{v} R) ℕ}
  {D : ChainComplex (ModuleCat.{v'} R) ℕ} (εC : C.X 0 →ₗ[R] R) (εD : D.X 0 →ₗ[R] R)

/-- The boundary map as a linear map. -/
abbrev boundary (C : ChainComplex (ModuleCat.{v} R) ℕ) (n : ℕ) : C.X (n + 1) →ₗ[R] C.X n :=
  (C.d (n + 1) n).hom

theorem boundary_boundary (C : ChainComplex (ModuleCat.{v} R) ℕ) (n : ℕ) (x : C.X (n + 2)) :
    C.boundary n (C.boundary (n + 1) x) = 0 :=
  ConcreteCategory.congr_hom (C.d_comp_d (n + 2) (n + 1) n) x

/-- A reduced cycle: in degree `0` a chain with augmentation zero, in positive degrees a cycle. -/
def IsReducedCycleOf : (n : ℕ) → C.X n → Prop
  | 0, z => εC z = 0
  | n + 1, z => C.boundary n z = 0

/-- A family of submodules is acyclic in degree `n` if every reduced cycle of degree `n` in it is
the boundary of a chain in it. -/
def IsAcyclicAt (A : ∀ m, Submodule R (D.X m)) (n : ℕ) : Prop :=
  ∀ z ∈ A n, IsReducedCycleOf εD n z → ∃ w ∈ A (n + 1), D.boundary n w = z

/-- Linear maps between chain complexes in all degrees that commute with the boundary in degrees up
to `N`, and with the augmentation. -/
structure CarriedMap (N : ℕ) where
  /-- The maps. -/
  toFun (n : ℕ) : C.X n →ₗ[R] D.X n
  augmentation (x : C.X 0) : εD (toFun 0 x) = εC x
  comm {n : ℕ} (hn : n < N) (x : C.X (n + 1)) :
    D.boundary n (toFun (n + 1) x) = toFun n (C.boundary n x)

namespace CarriedMap

variable {εC εD} {N : ℕ} (f : CarriedMap εC εD N)

theorem isReducedCycleOf {n : ℕ} (hn : n ≤ N) {z : C.X n} (hz : IsReducedCycleOf εC n z) :
    IsReducedCycleOf εD n (f.toFun n z) := by
  cases n with
  | zero => exact (f.augmentation z).trans hz
  | succ n => exact (f.comm hn z).trans ((congrArg _ hz).trans (map_zero _))

theorem mem_cycleSubmodule {n : ℕ} (hn : n ≤ N) {z : C.X n} (hz : z ∈ C.cycleSubmodule n) :
    f.toFun n z ∈ D.cycleSubmodule n := by
  cases n with
  | zero => exact mem_cycleSubmodule_zero _
  | succ n => exact mem_cycleSubmodule_succ.2 ((f.comm hn z).trans
      ((congrArg _ (mem_cycleSubmodule_succ.1 hz)).trans (map_zero _)))

/-- The map on cycles. -/
noncomputable def cycleMap {n : ℕ} (hn : n ≤ N) : C.cycleSubmodule n →ₗ[R] D.cycleSubmodule n :=
  (f.toFun n).restrict fun _ ↦ f.mem_cycleSubmodule hn

/-- The map on homology in degrees below `N`. -/
noncomputable def homologyMap {n : ℕ} (hn : n < N) : C.homology n →ₗ[R] D.homology n :=
  ((LinearMap.ker (C.cycleClass n)).liftQ (D.cycleClass n ∘ₗ f.cycleMap hn.le) fun z hz ↦ by
    obtain ⟨c, hc⟩ := cycleClass_eq_zero_iff.1 (LinearMap.mem_ker.1 hz)
    exact cycleClass_eq_zero_iff.2 ⟨f.toFun (n + 1) c,
      (f.comm hn c).trans (congrArg (f.toFun n) hc)⟩) ∘ₗ
    ((C.cycleClass n).quotKerEquivOfSurjective (C.cycleClass_surjective n)).symm.toLinearMap

theorem homologyMap_cycleClass {n : ℕ} (hn : n < N) (z : C.cycleSubmodule n) :
    f.homologyMap hn (C.cycleClass n z) = D.cycleClass n (f.cycleMap hn.le z) := by
  have : ((C.cycleClass n).quotKerEquivOfSurjective (C.cycleClass_surjective n)).symm
      (C.cycleClass n z) = Submodule.Quotient.mk z := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [homologyMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this]
  rfl

theorem homologyMap_eq_iff {n : ℕ} (hn : n < N) {φ : C.homology n →ₗ[R] D.homology n} :
    f.homologyMap hn = φ ↔
      ∀ z, D.cycleClass n (f.cycleMap hn.le z) = φ (C.cycleClass n z) := by
  refine ⟨fun h z ↦ by rw [← h, homologyMap_cycleClass], fun h ↦ LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨z, rfl⟩ := C.cycleClass_surjective n x
  rw [homologyMap_cycleClass, h]

end CarriedMap

/-- Two cycles that differ by a boundary have the same class. -/
theorem cycleClass_eq_of_boundary {n : ℕ} {z z' : C.cycleSubmodule n}
    (h : ∃ w, C.boundary n w = z.val - z'.val) : C.cycleClass n z = C.cycleClass n z' := by
  rw [← sub_eq_zero, ← map_sub]
  exact cycleClass_eq_zero_iff.2 h

variable {I : ℕ → Type w} (b : ∀ n, Basis (I n) R (C.X n))

/-- A carrier for a complex with basis: the boundary of a basis element is a combination of basis
elements with smaller carriers. -/
def IsCarrier (Φ : ∀ n, I n → ∀ m, Submodule R (D.X m)) : Prop :=
  ∀ n i, C.boundary n (b (n + 1) i) ∈
    Submodule.span R (b n '' {j | ∀ m, Φ n j m ≤ Φ (n + 1) i m})

namespace IsCarrier

variable {b} {Φ : ∀ n, I n → ∀ m, Submodule R (D.X m)} (hΦ : IsCarrier b Φ)

include hΦ in
/-- A map carried by `Φ` in degree `n` sends the boundary of `b (n + 1) i` into the carrier of
`i`. -/
theorem apply_boundary_mem {n m : ℕ} {f : C.X n →ₗ[R] D.X m} (hf : ∀ j, f (b n j) ∈ Φ n j m)
    (i : I (n + 1)) : f (C.boundary n (b (n + 1) i)) ∈ Φ (n + 1) i m := by
  refine (Submodule.span_le (p := (Φ (n + 1) i m).comap f)).2 ?_ (hΦ n i)
  rintro _ ⟨j, hj, rfl⟩
  exact hj m (hf j)

variable {εC εD}

include hΦ in
/-- **Acyclic carriers, existence.** -/
theorem exists_carriedMap (N : ℕ) (h₀ : ∀ i, ∃ v ∈ Φ 0 i 0, εD v = εC (b 0 i))
    (hεC : ∀ x, εC (C.boundary 0 x) = 0)
    (h : ∀ n < N, ∀ i : I (n + 1), IsAcyclicAt εD (Φ (n + 1) i) n) :
    ∃ f : CarriedMap εC εD N, ∀ n ≤ N, ∀ i, f.toFun n (b n i) ∈ Φ n i n := by
  induction N with
  | zero =>
    choose v hv hv' using h₀
    refine ⟨⟨fun n ↦ match n with
      | 0 => (b 0).constr ℕ v
      | _ + 1 => 0, fun x ↦ ?_, fun hn ↦ (Nat.not_lt_zero _ hn).elim⟩, fun n hn i ↦ ?_⟩
    · have : εD ∘ₗ (b 0).constr ℕ v = εC := (b 0).ext fun i ↦ by simp [hv']
      exact LinearMap.congr_fun this x
    · obtain rfl := Nat.le_zero.1 hn
      simpa using hv i
  | succ N ih =>
    obtain ⟨f, hf⟩ := ih fun n hn ↦ h n (hn.trans N.lt_succ_self)
    have key : ∀ i : I (N + 1), ∃ w ∈ Φ (N + 1) i (N + 1),
        D.boundary N w = f.toFun N (C.boundary N (b (N + 1) i)) := fun i ↦ by
      refine h N N.lt_succ_self i _ (hΦ.apply_boundary_mem (hf N le_rfl) i) ?_
      refine f.isReducedCycleOf le_rfl ?_
      cases N with
      | zero => exact hεC _
      | succ N => exact C.boundary_boundary N _
    choose w hw hw' using key
    let g : C.X (N + 1) →ₗ[R] D.X (N + 1) := (b (N + 1)).constr ℕ w
    have hg : ∀ x, D.boundary N (g x) = f.toFun N (C.boundary N x) := fun x ↦ by
      have : D.boundary N ∘ₗ g = f.toFun N ∘ₗ C.boundary N :=
        (b (N + 1)).ext fun i ↦ by simp [g, hw']
      exact LinearMap.congr_fun this x
    refine ⟨⟨fun n ↦ if e : n = N + 1 then e ▸ g else f.toFun n, fun x ↦ ?_, fun {n} hn x ↦ ?_⟩,
      fun n hn i ↦ ?_⟩
    · rw [dite_eq_right (by omega)]
      exact f.augmentation x
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
      · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        exact f.comm hn x
      · rw [dite_eq_left rfl, dite_eq_right (by omega)]
        exact hg x
    · rcases Nat.le_succ_iff.1 hn with hn | rfl
      · dsimp only
        rw [dite_eq_right (by omega)]
        exact hf n hn i
      · dsimp only
        rw [dite_eq_left rfl]
        simpa [g] using hw i

include hΦ in
/-- **Acyclic carriers, uniqueness**, for the difference `e` of two carried maps: there are maps `h`
of degree one with `∂ h + h ∂ = e` in degrees up to `N`. -/
theorem exists_homotopy (N : ℕ) (e : ∀ n, C.X n →ₗ[R] D.X n) (he₀ : ∀ x, εD (e 0 x) = 0)
    (he : ∀ n < N, ∀ x, D.boundary n (e (n + 1) x) = e n (C.boundary n x))
    (hmem : ∀ n ≤ N, ∀ i, e n (b n i) ∈ Φ n i n)
    (h : ∀ n ≤ N, ∀ i : I n, IsAcyclicAt εD (Φ n i) n) :
    ∃ s : ∀ n, C.X n →ₗ[R] D.X (n + 1), (∀ n ≤ N, ∀ i, s n (b n i) ∈ Φ n i (n + 1)) ∧
      (∀ x, D.boundary 0 (s 0 x) = e 0 x) ∧
      ∀ n < N, ∀ x, D.boundary (n + 1) (s (n + 1) x) = e (n + 1) x - s n (C.boundary n x) := by
  induction N with
  | zero =>
    choose w hw hw' using fun i ↦ h 0 le_rfl i _ (hmem 0 le_rfl i) (he₀ _)
    refine ⟨fun n ↦ match n with
      | 0 => (b 0).constr ℕ w
      | _ + 1 => 0, fun n hn i ↦ ?_, fun x ↦ ?_, fun n hn ↦ (Nat.not_lt_zero _ hn).elim⟩
    · obtain rfl := Nat.le_zero.1 hn
      simpa using hw i
    · have : D.boundary 0 ∘ₗ (b 0).constr ℕ w = e 0 := (b 0).ext fun i ↦ by simp [hw']
      exact LinearMap.congr_fun this x
  | succ N ih =>
    obtain ⟨s, hs, hs₀, hs₁⟩ := ih (fun n hn ↦ he n (hn.trans N.lt_succ_self))
      (fun n hn ↦ hmem n (hn.trans N.le_succ)) fun n hn ↦ h n (hn.trans N.le_succ)
    have key : ∀ i : I (N + 1), ∃ w ∈ Φ (N + 1) i (N + 2),
        D.boundary (N + 1) w = e (N + 1) (b (N + 1) i) - s N (C.boundary N (b (N + 1) i)) :=
      fun i ↦ by
      refine h (N + 1) le_rfl i _
        (sub_mem (hmem _ le_rfl i) (hΦ.apply_boundary_mem (hs N le_rfl) i)) ?_
      change D.boundary N _ = 0
      rw [map_sub, he N N.lt_succ_self, sub_eq_zero]
      cases N with
      | zero => exact (hs₀ _).symm
      | succ N => rw [hs₁ N N.lt_succ_self, C.boundary_boundary, map_zero, sub_zero]
    choose w hw hw' using key
    let g : C.X (N + 1) →ₗ[R] D.X (N + 2) := (b (N + 1)).constr ℕ w
    have hg : ∀ x, D.boundary (N + 1) (g x) = e (N + 1) x - s N (C.boundary N x) := fun x ↦ by
      have : D.boundary (N + 1) ∘ₗ g = e (N + 1) - s N ∘ₗ C.boundary N :=
        (b (N + 1)).ext fun i ↦ by simp [g, hw']
      exact LinearMap.congr_fun this x
    refine ⟨fun n ↦ if e : n = N + 1 then e ▸ g else s n, fun n hn i ↦ ?_, fun x ↦ ?_,
      fun n hn x ↦ ?_⟩
    · rcases Nat.le_succ_iff.1 hn with hn | rfl
      · beta_reduce
        rw [dite_eq_right (by omega)]
        exact hs n hn i
      · beta_reduce
        rw [dite_eq_left rfl]
        simpa [g] using hw i
    · beta_reduce
      rw [dite_eq_right (by omega)]
      exact hs₀ x
    · beta_reduce
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
      · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        exact hs₁ n hn x
      · rw [dite_eq_left rfl, dite_eq_right (by omega)]
        exact hg x

include hΦ in
/-- Two carried maps agree on homology: on a cycle, they differ by a boundary. -/
theorem sub_mem_range_d {N : ℕ} (e : ∀ n, C.X n →ₗ[R] D.X n) (he₀ : ∀ x, εD (e 0 x) = 0)
    (he : ∀ n < N, ∀ x, D.boundary n (e (n + 1) x) = e n (C.boundary n x))
    (hmem : ∀ n ≤ N, ∀ i, e n (b n i) ∈ Φ n i n)
    (h : ∀ n ≤ N, ∀ i : I n, IsAcyclicAt εD (Φ n i) n) {n : ℕ} (hn : n ≤ N) {z : C.X n}
    (hz : z ∈ C.cycleSubmodule n) : ∃ w, D.boundary n w = e n z := by
  obtain ⟨s, -, hs₀, hs⟩ := hΦ.exists_homotopy N e he₀ he hmem h
  cases n with
  | zero => exact ⟨s 0 z, hs₀ z⟩
  | succ n =>
    refine ⟨s (n + 1) z, (hs n hn z).trans ?_⟩
    rw [show C.boundary n z = 0 from mem_cycleSubmodule_succ.1 hz, map_zero, sub_zero]

/-- Two maps carried by the same acyclic carrier send a cycle to homologous cycles. -/
theorem exists_boundary_eq_sub {n : ℕ} {f g : ∀ n, C.X n →ₗ[R] D.X n}
    (hf₀ : ∀ x, εD (f 0 x) = εC x) (hg₀ : ∀ x, εD (g 0 x) = εC x)
    (hf : ∀ k < n, ∀ x, D.boundary k (f (k + 1) x) = f k (C.boundary k x))
    (hg : ∀ k < n, ∀ x, D.boundary k (g (k + 1) x) = g k (C.boundary k x))
    (hfm : ∀ k ≤ n, ∀ i, f k (b k i) ∈ Φ k i k) (hgm : ∀ k ≤ n, ∀ i, g k (b k i) ∈ Φ k i k)
    (hΦ : IsCarrier b Φ) (h : ∀ k ≤ n, ∀ i : I k, IsAcyclicAt εD (Φ k i) k) {z : C.X n}
    (hz : z ∈ C.cycleSubmodule n) : ∃ w, D.boundary n w = f n z - g n z :=
  hΦ.sub_mem_range_d (fun k ↦ f k - g k)
    (fun x ↦ (map_sub εD _ _).trans (by rw [hf₀, hg₀, sub_self]))
    (fun k hk x ↦ (map_sub (D.boundary k) _ _).trans (by rw [hf k hk, hg k hk]; rfl))
    (fun k hk i ↦ sub_mem (hfm k hk i) (hgm k hk i)) h le_rfl hz

end IsCarrier

end ChainComplex
