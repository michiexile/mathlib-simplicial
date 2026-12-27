/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.MorseComplex
public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.Cochains

/-!
# The discrete Morse cochain complex

Let `V` be a gradient vector field on a finite complex `K`, `R` a ring and `M` an `R`-module. The
**Morse cochain complex** is `Hom_R(Morse complex, M)`: in degree `n` it is the group of
`R`-linear maps from the free module on the critical `n`-faces to `M`, which is the same as an
`M`-valued function on the critical `n`-faces. It computes the simplicial cohomology of `K`
(`DiscreteVectorField.cohomologyIsoMorse`).

The proof is formal. The simplicial chains of `K.toSSet` are chain homotopy equivalent to the
normalized chains (Mathlib), which are isomorphic to the oriented chains, which are chain homotopy
equivalent to the Morse complex (`Homology/MorseComplex.lean`). Applying `Hom(-, M)` to a chain
homotopy equivalence gives a cochain homotopy equivalence (`HomotopyEquiv.op` followed by
`Functor.mapHomotopyEquiv`), and the cochain complex of `K` is by definition `Hom(-, M)` applied
to its chains.

## Main declarations

* `HomotopyEquiv.op`: the opposite of a homotopy equivalence of complexes.
* `DiscreteVectorField.chainComplexHomotopyEquivMorse`: simplicial chains `≃ₕ` Morse complex.
* `DiscreteVectorField.morseCochainComplex`: `Hom(Morse complex, M)`.
* `DiscreteVectorField.cochainComplexHomotopyEquivMorse` and
  `DiscreteVectorField.cohomologyIsoMorse`: `Hⁿ(K; M) ≅ Hⁿ(Morse cochain complex)`.
* `DiscreteVectorField.isZero_cohomology_of_isEmpty`: no critical `n`-faces implies `Hⁿ = 0`.

## Implementation notes

The Morse cochain complex is defined exactly as the cochains of a simplicial set are
(`SSet.cochainComplexFunctor`): reverse the arrows with `HomologicalComplex.opFunctor`, then apply
`preadditiveYoneda.obj M = Hom(-, M)` degreewise. So the comparison is a homotopy equivalence of
complexes of abelian groups, matching `PreAbstractSimplicialComplex.cohomology`.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u

namespace HomotopyEquiv

variable {ι : Type*} {V : Type*} [Category V] [Preadditive V] {c : ComplexShape ι}
  {C D : HomologicalComplex V c}

/-- The opposite of a homotopy equivalence `C ≃ₕ D` is a homotopy equivalence between the
opposite complexes, in the other direction. -/
def op (e : HomotopyEquiv C D) :
    HomotopyEquiv ((HomologicalComplex.opFunctor V c).obj (op D))
      ((HomologicalComplex.opFunctor V c).obj (op C)) where
  hom := (HomologicalComplex.opFunctor V c).map e.hom.op
  inv := (HomologicalComplex.opFunctor V c).map e.inv.op
  homotopyHomInvId := (Homotopy.ofEq (by rw [← Functor.map_comp, ← op_comp])).trans
    (e.homotopyInvHomId.op.trans (Homotopy.ofEq (by simp)))
  homotopyInvHomId := (Homotopy.ofEq (by rw [← Functor.map_comp, ← op_comp])).trans
    (e.homotopyHomInvId.op.trans (Homotopy.ofEq (by simp)))

end HomotopyEquiv

namespace PreAbstractSimplicialComplex.DiscreteVectorField

variable {ι : Type u} [LinearOrder ι] [Finite ι] {K : PreAbstractSimplicialComplex ι}
  {V : K.DiscreteVectorField} (R : Type u) [Ring R] (hV : V.IsGradient)

/-- The simplicial chains of `K` (the chains of `K.toSSet`) are chain homotopy equivalent to the
Morse complex of a gradient. -/
noncomputable def chainComplexHomotopyEquivMorse :
    HomotopyEquiv (K.chainComplex (ModuleCat.of R R)) (morseComplex R hV) :=
  (K.toSSet.homotopyEquivNormalizedChainComplex (ModuleCat.of R R)).trans
    ((HomotopyEquiv.ofIso (K.orientedIso R)).trans (morseHomotopyEquiv R hV))

variable (M : ModuleCat.{u} R)

/-- The **Morse cochain complex** `Hom_R(Morse complex, M)`, built like the simplicial cochain
complex: in degree `n`, `R`-linear maps from the free module on critical `n`-faces to `M`. -/
noncomputable def morseCochainComplex :
    HomologicalComplex AddCommGrpCat.{u} (ComplexShape.down ℕ).symm :=
  ((preadditiveYoneda.obj M).mapHomologicalComplex _).obj
    ((HomologicalComplex.opFunctor _ _).obj (op (morseComplex R hV)))

/-- The simplicial cochain complex of `K` is cochain homotopy equivalent to the Morse cochain
complex. -/
noncomputable def cochainComplexHomotopyEquivMorse :
    HomotopyEquiv (K.cochainComplex (ModuleCat.of R R) M) (morseCochainComplex R hV M) :=
  ((preadditiveYoneda.obj M).mapHomotopyEquiv (chainComplexHomotopyEquivMorse R hV).op).symm

/-- **Discrete Morse theory for cohomology**: `Hⁿ(K; M) ≅ Hⁿ(Hom(Morse complex, M))`. -/
noncomputable def cohomologyIsoMorse (n : ℕ) :
    K.cohomology (ModuleCat.of R R) M n ≅ (morseCochainComplex R hV M).homology n :=
  (cochainComplexHomotopyEquivMorse R hV M).toHomologyIso n

include hV in
/-- If a gradient has no critical `n`-faces, then `Hⁿ(K; M) = 0`. -/
theorem isZero_cohomology_of_isEmpty (n : ℕ) [IsEmpty (V.CritFace n)] :
    IsZero (K.cohomology (ModuleCat.of R R) M n) := by
  refine IsZero.of_iso ?_ (cohomologyIsoMorse R hV M n)
  have hX : IsZero ((morseComplex R hV).X n) := by
    have : Subsingleton (V.CritFace n →₀ R) := inferInstance
    exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R (V.CritFace n →₀ R))
  have hY : IsZero ((morseCochainComplex R hV M).X n) :=
    (preadditiveYoneda.obj M).map_isZero hX.op
  exact ShortComplex.isZero_homology_of_isZero_X₂ ((morseCochainComplex R hV M).sc n) hY

end PreAbstractSimplicialComplex.DiscreteVectorField
