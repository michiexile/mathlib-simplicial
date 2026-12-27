/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The class of a cycle

For a chain complex `C` of modules, Mathlib defines `C.homology n` through universal properties. For
computations we want elements: every homology class is the class of a cycle, and a cycle has class
`0` if and only if it is a boundary. This file provides that description.

## Main declarations

* `ChainComplex.cycleSubmodule C n`: the submodule of cycles in `C.X n`. In degree `0` every chain
  is a cycle.
* `ChainComplex.cycleClass C n`: the linear map sending a cycle to its homology class.
* `ChainComplex.cycleClass_surjective`, `ChainComplex.cycleClass_eq_zero_iff`,
  `ChainComplex.homologyMap_cycleClass`.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace ChainComplex

variable {R : Type u} [Ring R] (C C' : ChainComplex (ModuleCat.{v} R) ℕ) (n : ℕ)

/-- The cycles of degree `n`: the chains whose boundary is zero. Mathlib writes the degree after `n`
as `(ComplexShape.down ℕ).next n`, which is `n - 1` for `n ≥ 1`; for `n = 0` the differential is `0`
and every chain is a cycle. -/
noncomputable def cycleSubmodule : Submodule R (C.X n) :=
  LinearMap.ker (C.d n ((ComplexShape.down ℕ).next n)).hom

variable {C n} in
theorem mem_cycleSubmodule_succ {z : C.X (n + 1)} :
    z ∈ C.cycleSubmodule (n + 1) ↔ C.d (n + 1) n z = 0 := by
  rw [cycleSubmodule, ChainComplex.next_nat_succ]
  rfl

variable {C} in
theorem mem_cycleSubmodule_zero (z : C.X 0) : z ∈ C.cycleSubmodule 0 := by
  rw [cycleSubmodule, C.shape _ _ (by simp)]
  exact LinearMap.mem_ker.2 rfl

/-- The cycles, as a morphism into Mathlib's abstract object of cycles. -/
noncomputable def toAbstractCycles : ModuleCat.of R (C.cycleSubmodule n) ⟶ C.cycles n :=
  C.liftCycles (ModuleCat.ofHom (C.cycleSubmodule n).subtype) _ rfl
    (by ext z; exact z.property)

theorem iCycles_toAbstractCycles (z : C.cycleSubmodule n) :
    C.iCycles n (C.toAbstractCycles n z) = z.val :=
  ConcreteCategory.congr_hom (C.liftCycles_i
    (ModuleCat.ofHom (C.cycleSubmodule n).subtype) _ rfl _) z

theorem iCycles_injective : Function.Injective (C.iCycles n) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- The homology class of a cycle. -/
noncomputable def cycleClass : C.cycleSubmodule n →ₗ[R] C.homology n :=
  (C.toAbstractCycles n ≫ C.homologyπ n).hom

/-- Every homology class is the class of a cycle. -/
theorem cycleClass_surjective : Function.Surjective (C.cycleClass n) := by
  intro x
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ n)).1 inferInstance x
  have hz : C.iCycles n z ∈ C.cycleSubmodule n :=
    ConcreteCategory.congr_hom (C.iCycles_d n ((ComplexShape.down ℕ).next n)) z
  exact ⟨⟨_, hz⟩, congrArg (C.homologyπ n)
    (C.iCycles_injective n (C.iCycles_toAbstractCycles n ⟨_, hz⟩))⟩

variable {C n} in
/-- The class of a cycle is zero if and only if the cycle is a boundary. -/
theorem cycleClass_eq_zero_iff {z : C.cycleSubmodule n} :
    C.cycleClass n z = 0 ↔ ∃ c, C.d (n + 1) n c = z.val := by
  have hprev : (ComplexShape.down ℕ).prev n = n + 1 := ChainComplex.prev ℕ n
  constructor
  · intro h
    have hex : (ShortComplex.mk _ _ (C.toCycles_comp_homologyπ (n + 1) n)).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ (C.homologyIsCokernel _ n hprev)
    obtain ⟨c, hc⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex (C.toAbstractCycles n z) h
    refine ⟨c, ?_⟩
    rw [← iCycles_toAbstractCycles C n z]
    exact (ConcreteCategory.congr_hom (C.toCycles_i (n + 1) n) c).symm.trans
      (congrArg (C.iCycles n) hc)
  · rintro ⟨c, hc⟩
    have e : C.toAbstractCycles n z = C.toCycles (n + 1) n c :=
      C.iCycles_injective n ((C.iCycles_toAbstractCycles n z).trans (hc.symm.trans
        (ConcreteCategory.congr_hom (C.toCycles_i (n + 1) n) c).symm))
    exact (congrArg (C.homologyπ n) e).trans
      (ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ (n + 1) n) c)

variable {C C'} in
theorem map_mem_cycleSubmodule (f : C ⟶ C') {z : C.X n} (hz : z ∈ C.cycleSubmodule n) :
    f.f n z ∈ C'.cycleSubmodule n :=
  (ConcreteCategory.congr_hom (f.comm n ((ComplexShape.down ℕ).next n)) z).trans
    ((congrArg (f.f _) hz).trans (map_zero (f.f _).hom))

variable {C C'} in
/-- The map induced by a chain map sends the class of `z` to the class of the image of `z`. -/
theorem homologyMap_cycleClass (f : C ⟶ C') (z : C.cycleSubmodule n) :
    HomologicalComplex.homologyMap f n (C.cycleClass n z) =
      C'.cycleClass n ⟨f.f n z.val, map_mem_cycleSubmodule n f z.property⟩ := by
  have e : HomologicalComplex.cyclesMap f n (C.toAbstractCycles n z) =
      C'.toAbstractCycles n ⟨f.f n z.val, map_mem_cycleSubmodule n f z.property⟩ := by
    apply C'.iCycles_injective n
    rw [iCycles_toAbstractCycles]
    exact (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f n) _).trans
      (congrArg (f.f n) (C.iCycles_toAbstractCycles n z))
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f n) _).trans
    (congrArg (C'.homologyπ n) e)

end ChainComplex
