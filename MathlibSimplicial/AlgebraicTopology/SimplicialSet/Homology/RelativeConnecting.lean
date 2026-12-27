/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# The connecting map of a pair of simplicial sets

Mathlib's `SSetPair.homologyδ` is the connecting map `Hₙ(Y, X) → Hₘ(X)` (`m + 1 = n`) of a pair
`i : X ⟶ Y` of simplicial sets, and the long exact sequence
`Hₙ(Y) → Hₙ(Y, X) → Hₘ(X) → Hₘ(Y)` is `SSetPair.homology_exact₁`, `₂`, `₃`. This file adds:

* **Naturality of the connecting map** (`SSetPair.homologyδ_naturality`) for morphisms of
  pairs. Mathlib proves naturality of connecting maps for any morphism of short exact sequences
  of complexes (`HomologicalComplex.HomologySequence.δ_naturality`); a morphism of pairs induces
  such a morphism of the sequences `0 → C(X) → C(Y) → C(Y, X) → 0`
  (`SSetPair.chainComplexShortComplexMap`).
* **The connecting map identifies a cokernel with a kernel**
  (`SSetPair.cokernelHomologyπIsoKernelHomologyMap`): exactness at `Hₙ(Y, X)` and at `Hₘ(X)`
  says exactly that `δ` induces
  `coker (Hₙ(Y) → Hₙ(Y, X)) ≅ ker (Hₘ(X) → Hₘ(Y))`. In an abelian category a map that is both
  mono and epi is an isomorphism (`isIso_of_mono_of_epi`), and Mathlib's
  `ShortComplex.Exact.mono_cokernelDesc` and `ShortComplex.Exact.epi_kernelLift` supply the two
  halves.

This is the pointwise content of the absolute/relative correspondence in persistence; see
`MathlibSimplicial.TDA.AbsoluteRelative`.

## Main declarations

* `SSetPair.chainComplexShortComplexMap`, `SSetPair.homologyπ_naturality`,
  `SSetPair.homologyδ_naturality`.
* `SSetPair.cokernelHomologyπIsoKernelHomologyMap`, with `π ≫ hom ≫ ι = δ`
  (`SSetPair.π_cokernelHomologyπIsoKernelHomologyMap_hom_ι`).
-/

@[expose] public section

open CategoryTheory Limits

universe w

namespace SSetPair

variable {A : Type*} [Category* A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- A morphism of pairs induces a morphism of the short exact sequences
`0 → C(X) → C(Y) → C(Y, X) → 0` of chain complexes. -/
noncomputable def chainComplexShortComplexMap {P P' : SSetPair.{w}} (f : P ⟶ P') :
    P.chainComplexShortComplex R ⟶ P'.chainComplexShortComplex R where
  τ₁ := SSet.chainComplexMap f.left R
  τ₂ := SSet.chainComplexMap f.right R
  τ₃ := chainComplexMap f R
  comm₁₂ := by
    simp only [chainComplexShortComplex, ← Functor.map_comp]
    exact congrArg (((SSet.chainComplexFunctor A).obj R).map) (Arrow.w f.hom)
  comm₂₃ := ((chainComplexFunctorπ A).app R).naturality f

/-- The map `Hₙ(Y) → Hₙ(Y, X)` is natural in the pair. -/
@[reassoc]
theorem homologyπ_naturality {P P' : SSetPair.{w}} (f : P ⟶ P') (n : ℕ) :
    P.homologyπ R n ≫ SSetPair.homologyMap f R n =
      SSet.homologyMap f.right R n ≫ P'.homologyπ R n := by
  simp only [homologyπ, SSetPair.homologyMap, SSet.homologyMap,
    ← HomologicalComplex.homologyMap_comp]
  congr 1
  exact (chainComplexShortComplexMap R f).comm₂₃.symm

/-- The connecting map `Hₙ(Y, X) → Hₘ(X)` is natural in the pair. -/
@[reassoc]
theorem homologyδ_naturality {P P' : SSetPair.{w}} (f : P ⟶ P') (n m : ℕ)
    (h : m + 1 = n := by lia) :
    P.homologyδ R n m h ≫ SSet.homologyMap f.left R m =
      SSetPair.homologyMap f R n ≫ P'.homologyδ R n m h :=
  HomologicalComplex.HomologySequence.δ_naturality (chainComplexShortComplexMap R f)
    (P.shortExact_chainComplexShortComplex R) (P'.shortExact_chainComplexShortComplex R) n m
    (by simpa using h)

variable (P : SSetPair.{w})

/-- The map `coker (Hₙ(Y) → Hₙ(Y, X)) → Hₘ(X)` induced by the connecting map. -/
noncomputable abbrev cokernelDescHomologyδ (n m : ℕ) (h : m + 1 = n := by lia) :
    cokernel (P.homologyπ R n) ⟶ P.left.homology R m :=
  cokernel.desc _ (P.homologyδ R n m h) (P.comp_homologyδ R n m h)

/-- The map `coker (Hₙ(Y) → Hₙ(Y, X)) → ker (Hₘ(X) → Hₘ(Y))` induced by the connecting map. -/
noncomputable def cokernelToKernelHomologyδ (n m : ℕ) (h : m + 1 = n := by lia) :
    cokernel (P.homologyπ R n) ⟶ kernel (SSet.homologyMap P.hom R m) :=
  kernel.lift _ (P.cokernelDescHomologyδ R n m h) (by
    ext
    simp)

@[reassoc (attr := simp)]
theorem π_cokernelToKernelHomologyδ_ι (n m : ℕ) (h : m + 1 = n := by lia) :
    cokernel.π _ ≫ P.cokernelToKernelHomologyδ R n m h ≫ kernel.ι _ = P.homologyδ R n m h := by
  simp [cokernelToKernelHomologyδ]

instance (n m : ℕ) (h : m + 1 = n) : IsIso (P.cokernelToKernelHomologyδ R n m h) := by
  have hmono : Mono (P.cokernelDescHomologyδ R n m h) :=
    (P.homology_exact₃ R n m h).mono_cokernelDesc
  have hepi : Epi (kernel.lift _ (P.homologyδ R n m h) (P.homologyδ_comp R n m h)) :=
    (P.homology_exact₁ R n m h).epi_kernelLift
  have : Mono (P.cokernelToKernelHomologyδ R n m h) := mono_of_mono_fac
    (show P.cokernelToKernelHomologyδ R n m h ≫ kernel.ι _ = P.cokernelDescHomologyδ R n m h by
      simp [cokernelToKernelHomologyδ])
  have : Epi (P.cokernelToKernelHomologyδ R n m h) := epi_of_epi_fac
    (show cokernel.π _ ≫ P.cokernelToKernelHomologyδ R n m h =
      kernel.lift _ (P.homologyδ R n m h) (P.homologyδ_comp R n m h) by
      ext
      simp)
  exact isIso_of_mono_of_epi _

/-- **The connecting map identifies a cokernel with a kernel**: for a pair `i : X ⟶ Y` and
`m + 1 = n`, `δ` induces `coker (Hₙ(Y) → Hₙ(Y, X)) ≅ ker (Hₘ(X) → Hₘ(Y))`. -/
noncomputable def cokernelHomologyπIsoKernelHomologyMap (n m : ℕ) (h : m + 1 = n := by lia) :
    cokernel (P.homologyπ R n) ≅ kernel (SSet.homologyMap P.hom R m) :=
  asIso (P.cokernelToKernelHomologyδ R n m h)

@[reassoc (attr := simp)]
theorem π_cokernelHomologyπIsoKernelHomologyMap_hom_ι (n m : ℕ) (h : m + 1 = n := by lia) :
    cokernel.π _ ≫ (P.cokernelHomologyπIsoKernelHomologyMap R n m h).hom ≫ kernel.ι _ =
      P.homologyδ R n m h :=
  P.π_cokernelToKernelHomologyδ_ι R n m h

end SSetPair
