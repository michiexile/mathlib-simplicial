/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.AcyclicSubcomplex
public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.SimplicialMap

/-!
# Homology is functorial for simplicial maps, and contiguous maps agree

`Homology/Basic.lean` gives the maps `Hₙ(K) → Hₙ(L)` induced by *inclusions* `K ≤ L`. This file
extends them to arbitrary simplicial maps `f : K →ˢ L`, between complexes that may live on
different vertex types.

## Why this needs an argument

Homology is defined here through a simplicial set that uses a linear order on the vertices, and a
simplicial map need not respect the orders. So `f` does not directly give a map of simplicial
sets. Instead we use the acyclic carrier theorem. The carrier of `f` sends a face `s` to the full
simplex on its image `f(s)`, which is acyclic. The theorem then provides a chain map supported on
these simplices, unique up to chain homotopy, hence a well-defined map in homology.

The same uniqueness proves everything else in the file, by exhibiting one carrier that works for
both sides of the desired equation:

* the map induced by an inclusion is the one from `Homology/Basic.lean` (`homologyMap_ofLE`);
* composites go to composites (`homologyMap_comp`);
* **contiguous maps agree in homology** (`Contiguous.homologyMap_eq`). Two simplicial maps `f`
  and `g` are contiguous when `f(s) ∪ g(s)` is a face of `L` for every face `s` of `K`. This is
  the combinatorial counterpart of "homotopic by a straight-line homotopy".

Coefficients are a ring `R`, as in the acyclic carrier theorem.

## Main declarations

* `PreAbstractSimplicialComplex.SimplicialMap.homologyMap`.
* `PreAbstractSimplicialComplex.SimplicialMap.homologyMap_ofLE`,
  `PreAbstractSimplicialComplex.SimplicialMap.homologyMap_id`,
  `PreAbstractSimplicialComplex.SimplicialMap.homologyMap_comp`.
* `PreAbstractSimplicialComplex.SimplicialMap.Contiguous`,
  `PreAbstractSimplicialComplex.SimplicialMap.Contiguous.homologyMap_eq`.

## References

* J. R. Munkres, *Elements of Algebraic Topology*, §12–13.
-/

@[expose] public section

open CategoryTheory Finset

universe u

namespace PreAbstractSimplicialComplex.SimplicialMap

variable {ι κ μ : Type u} [LinearOrder ι] [LinearOrder κ] [LinearOrder μ]
  {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
  {M : PreAbstractSimplicialComplex μ}

/-- Two simplicial maps are contiguous if the images of each face of `K` together span a face of
`L`. -/
def Contiguous (f g : K →ˢ L) : Prop := ∀ s ∈ K, s.image f ∪ s.image g ∈ L

variable (R : Type u) [Ring R]

/-- The acyclic carrier of a simplicial map: the face `s` is carried by the full simplex on its
image. -/
def imageCarrier (f : K →ˢ L) : AcyclicCarrier R K L where
  toFun s := simplex (s.image f)
  mono' _ _ _ _ hst := simplex_mono (image_subset_image hst)
  isAcyclicIn' _ hs := isAcyclicIn_simplex R (f.image_mem hs)

/-- The acyclic carrier of a pair of contiguous maps: the face `s` is carried by the full simplex
on the union of its two images. -/
def Contiguous.carrier {f g : K →ˢ L} (h : Contiguous f g) : AcyclicCarrier R K L where
  toFun s := simplex (s.image f ∪ s.image g)
  mono' _ _ _ _ hst :=
    simplex_mono (union_subset_union (image_subset_image hst) (image_subset_image hst))
  isAcyclicIn' _ hs := isAcyclicIn_simplex R (h _ hs)

/-- The map in homology induced by a simplicial map. -/
protected noncomputable def homologyMap (f : K →ˢ L) (n : ℕ) :
    K.homology (ModuleCat.of R R) n ⟶ L.homology (ModuleCat.of R R) n :=
  (K.homologyIsoOriented R n).hom ≫
    HomologicalComplex.homologyMap (f.imageCarrier R).chainMap n ≫
      (L.homologyIsoOriented R n).inv

/-- Contiguous simplicial maps induce chain homotopic chain maps. -/
noncomputable def Contiguous.homotopy {f g : K →ˢ L} (h : Contiguous f g) :
    Homotopy (f.imageCarrier R).chainMap (g.imageCarrier R).chainMap :=
  (h.carrier R).homotopy
    (fun n ↦ ((f.imageCarrier R).carries_chainMap n).mono fun _ ↦ simplex_mono subset_union_left)
    (fun n ↦ ((g.imageCarrier R).carries_chainMap n).mono fun _ ↦ simplex_mono subset_union_right)
    (f.imageCarrier R).augmentation_comp_chainMap (g.imageCarrier R).augmentation_comp_chainMap

/-- **Contiguous simplicial maps induce the same map in homology.** -/
theorem Contiguous.homologyMap_eq {f g : K →ˢ L} (h : Contiguous f g) (n : ℕ) :
    f.homologyMap R n = g.homologyMap R n := by
  simp only [SimplicialMap.homologyMap, (h.homotopy R).homologyMap_eq n]

/-- For an inclusion of complexes on the same vertex type, the chain map of the simplicial map is
chain homotopic to the inclusion of chains. -/
noncomputable def homotopyOfLE {K L : PreAbstractSimplicialComplex ι} (h : K ≤ L) :
    Homotopy ((ofLE h).imageCarrier R).chainMap (orientedInclusion R h) :=
  ((ofLE h).imageCarrier R).homotopy (AcyclicCarrier.carries_chainMap _)
    (fun n s ↦ by
      change inclChains R h n (Finsupp.single s 1) ∈ _
      rw [inclChains_single]
      refine single_mem_chainsIn R (t := Set.inclusion (facesOfDim_mono h n) s)
        (mem_simplex.2 ⟨K.nonempty_of_mem s.property.1, ?_⟩) 1
      simp)
    (AcyclicCarrier.augmentation_comp_chainMap _) (augmentation_comp_inclChains R h)

/-- For an inclusion of complexes on the same vertex type, the map induced by the simplicial map
is the map `PreAbstractSimplicialComplex.homologyMap` of `Homology/Basic.lean`. -/
theorem homologyMap_ofLE {K L : PreAbstractSimplicialComplex ι} (h : K ≤ L) (n : ℕ) :
    (ofLE h).homologyMap R n =
      PreAbstractSimplicialComplex.homologyMap (ModuleCat.of R R) h n := by
  rw [SimplicialMap.homologyMap, (homotopyOfLE R h).homologyMap_eq n, ← Category.assoc,
    Iso.comp_inv_eq, homologyMap_comp_homologyIsoOriented_hom]

@[simp]
theorem homologyMap_id (n : ℕ) : (SimplicialMap.id K).homologyMap R n = 𝟙 _ :=
  (homologyMap_ofLE R (le_refl K) n).trans (homologyMap_refl _ n)

/-- The chain map of a composite is chain homotopic to the composite of the chain maps. -/
noncomputable def homotopyComp (g : L →ˢ M) (f : K →ˢ L) :
    Homotopy ((g.comp f).imageCarrier R).chainMap
      ((f.imageCarrier R).chainMap ≫ (g.imageCarrier R).chainMap) :=
  ((g.comp f).imageCarrier R).homotopy (AcyclicCarrier.carries_chainMap _)
    (fun n ↦ ((f.imageCarrier R).carries_chainMap n).comp ((g.imageCarrier R).carries_chainMap n)
      fun s _ t _ hts ↦ simplex_mono (by
        rw [coe_comp, ← image_image]
        exact image_subset_image (mem_simplex.1 hts).2))
    (AcyclicCarrier.augmentation_comp_chainMap _)
    (by
      change M.augmentation R ∘ₗ (orientedComponent (g.imageCarrier R).chainMap 0 ∘ₗ
        orientedComponent (f.imageCarrier R).chainMap 0) = _
      rw [← LinearMap.comp_assoc, AcyclicCarrier.augmentation_comp_chainMap,
        AcyclicCarrier.augmentation_comp_chainMap])

/-- Homology is functorial for simplicial maps. -/
theorem homologyMap_comp (g : L →ˢ M) (f : K →ˢ L) (n : ℕ) :
    (g.comp f).homologyMap R n = f.homologyMap R n ≫ g.homologyMap R n := by
  simp only [SimplicialMap.homologyMap, (homotopyComp R g f).homologyMap_eq n,
    HomologicalComplex.homologyMap_comp, Category.assoc, Iso.inv_hom_id_assoc]

end PreAbstractSimplicialComplex.SimplicialMap
