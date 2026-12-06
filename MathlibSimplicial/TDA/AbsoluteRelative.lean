/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialSet.Homology.RelativeConnecting
public import MathlibSimplicial.TDA.Persistence

/-!
# Absolute and relative persistent homology

Let `F` be a filtration of complexes inside a fixed complex `A` (`F t ≤ A` for all `t`). Besides
persistent homology `t ↦ Hₘ(F t)` there is **relative** persistent homology
`t ↦ Hₙ(A, F t)` (`PreAbstractSimplicialComplex.relativePersistentHomology`); both are
covariant in `t`.

de Silva–Morozov–Vejdemo-Johansson, *Dualities in persistent (co)homology* (2011, Prop. 2.4),
show that the bounded bars of `Hₘ(F)` are the bounded bars of `Hₘ₊₁(A, F)`, by decomposing the
filtered chain complex. Bauer–Schmahl, *Lifespan functors and natural dualities in persistent
homology* (Thm. 6.2), give a natural version: they split a persistence module into "lifespan
parts" and show that the **mortal part** of `Hₘ(F)` is isomorphic to the **nascent part** of
`Hₘ₊₁(A, F)`, using only the long exact sequence of the pair. That is the statement formalized
here:

* the mortal part `t ↦ ker (Hₘ(F t) → Hₘ(A))` (`mortalHomology`) holds the classes that die by
  the time the filtration reaches `A`; these are the bounded bars;
* the nascent part `t ↦ coker (Hₙ(A) → Hₙ(A, F t))` (`nascentRelativeHomology`) holds the
  relative classes not coming from `A`;
* for `m + 1 = n` they are isomorphic as persistence modules
  (`nascentRelativeHomologyIsoMortalHomology`), via the connecting maps.

Bauer–Schmahl define the mortal part as the kernel of the map to the colimit; we use `Hₘ(A)`
directly, which is the colimit whenever the filtration reaches `A` (e.g. a finite filtration with
last term `A`). Turning this isomorphism into the barcode statement needs the lifespan
bookkeeping (which bars a kernel or cokernel keeps) and is not done here.

The proof is pointwise exactness (`SSetPair.cokernelHomologyπIsoKernelHomologyMap`) plus
naturality of the connecting map (`SSetPair.homologyδ_naturality`): no bases or decompositions
are chosen, which is why the statement is about persistence modules and not only about barcodes.

## Main declarations

* `PreAbstractSimplicialComplex.pair`, `PreAbstractSimplicialComplex.filtrationPair`.
* `PreAbstractSimplicialComplex.relativePersistentHomology`.
* `PreAbstractSimplicialComplex.mortalHomology`,
  `PreAbstractSimplicialComplex.nascentRelativeHomology`.
* `PreAbstractSimplicialComplex.nascentRelativeHomologyIsoMortalHomology`.
-/

@[expose] public section

open CategoryTheory Limits

universe v u w

namespace PreAbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι] {T : Type*} [Preorder T]

/-- The pair of simplicial sets `(L, K)` for complexes `K ≤ L`. -/
noncomputable abbrev pair {K L : PreAbstractSimplicialComplex ι} (h : K ≤ L) : SSetPair.{u} :=
  SSetPair.of (toSSetMap h)

variable (A : PreAbstractSimplicialComplex ι) (F : T →o PreAbstractSimplicialComplex ι)
  (hF : ∀ t, F t ≤ A)

/-- The pairs `(A, F t)` of a filtration `F` inside `A`, as a functor of `t`. -/
noncomputable def filtrationPair : T ⥤ SSetPair.{u} where
  obj t := pair (hF t)
  map h := SSetPair.homMk (toSSetMap (F.monotone (leOfHom h))) (𝟙 _)
    (by erw [Category.comp_id]; rfl)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C] (R : C)

/-- Relative persistent homology `t ↦ Hₙ(A, F t)` of a filtration `F` inside `A`. -/
noncomputable def relativePersistentHomology (n : ℕ) : T ⥤ C :=
  filtrationPair A F hF ⋙ SSetPair.homologyFunctor R n

/-- The mortal part of persistent homology: `t ↦ ker (Hₘ(F t) → Hₘ(A))`, the classes that die
by the time the filtration reaches `A`. -/
noncomputable def mortalHomology (m : ℕ) : T ⥤ C where
  obj t := kernel (PreAbstractSimplicialComplex.homologyMap R (hF t) m)
  map {s t} h := kernel.map _ _
    (PreAbstractSimplicialComplex.homologyMap R (F.monotone (leOfHom h)) m) (𝟙 _)
    (by rw [Category.comp_id, ← homologyMap_comp])
  map_id _ := by
    ext
    simp
  map_comp _ _ := by
    ext
    simp only [kernel.map, Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc]
    exact congrArg (fun g ↦ kernel.ι (PreAbstractSimplicialComplex.homologyMap R (hF _) m) ≫ g)
      (homologyMap_comp R _ _ m)

/-- The nascent part of relative persistent homology: `t ↦ coker (Hₙ(A) → Hₙ(A, F t))`, the
relative classes that do not come from `A`. -/
noncomputable def nascentRelativeHomology (n : ℕ) : T ⥤ C where
  obj t := cokernel (((filtrationPair A F hF).obj t).homologyπ R n)
  map {s t} h := cokernel.map _ _ (𝟙 _) (SSetPair.homologyMap ((filtrationPair A F hF).map h) R n)
    ((SSetPair.homologyπ_naturality R ((filtrationPair A F hF).map h) n).trans
      (congrArg (· ≫ _) (SSet.homologyMap_id _ R n)))
  map_id _ := by
    ext
    simp [cokernel.map]
  map_comp _ _ := by
    ext
    simp [cokernel.map, SSetPair.homologyMap_comp_assoc]

/-- **Absolute/relative correspondence** (Bauer–Schmahl, Thm. 6.2; cf. de Silva–Morozov–
Vejdemo-Johansson 2011, Prop. 2.4). For a filtration `F` inside `A` and `m + 1 = n`, the
connecting maps give an isomorphism of persistence modules between the nascent part of
`Hₙ(A, F)` and the mortal part of `Hₘ(F)`. -/
noncomputable def nascentRelativeHomologyIsoMortalHomology (n m : ℕ) (h : m + 1 = n) :
    nascentRelativeHomology A F hF R n ≅ mortalHomology A F hF R m :=
  NatIso.ofComponents
    (fun t ↦ ((filtrationPair A F hF).obj t).cokernelHomologyπIsoKernelHomologyMap R n m h)
    (fun {s t} f ↦ by
      apply coequalizer.hom_ext
      apply equalizer.hom_ext
      simp only [nascentRelativeHomology, mortalHomology, cokernel.π_desc_assoc,
        Category.assoc, kernel.lift_ι, cokernel.map]
      erw [SSetPair.π_cokernelHomologyπIsoKernelHomologyMap_hom_ι R _ n m h,
        SSetPair.π_cokernelHomologyπIsoKernelHomologyMap_hom_ι_assoc R _ n m h]
      exact (SSetPair.homologyδ_naturality R ((filtrationPair A F hF).map f) n m h).symm)

end PreAbstractSimplicialComplex
