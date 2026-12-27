/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.Functoriality
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Homology does not depend on the vertex order

`K.homology` is defined with the help of a linear order on the vertices, which Lean finds by type
class inference. This file shows that the order does not matter:

* two linear orders on the vertices give canonically isomorphic homology groups
  (`homologyIsoOfLinearOrder`), and these isomorphisms are natural in all simplicial maps
  (`homologyIsoOfLinearOrder_naturality`);
* isomorphic complexes have isomorphic homology (`SimplicialMap.homologyIso`);
* homology is a functor on the category of all abstract simplicial complexes and all
  simplicial maps (`SimplicialComplexCat.homologyFunctor`). No order appears in the statement: one
  is chosen for each complex, and by the first point the choice is harmless.

## A note on Lean

Normally a statement such as `K.homology R n` uses *the* order on `ι` that Lean finds. To compare
two orders `o₁` and `o₂` on the same type we have to pass them by hand. The syntax `@f a b c` turns
all implicit and instance arguments of `f` into ordinary ones, and `(_ : LinearOrder ι)` is then
one of them. To keep this readable the definition `homologyWith o K R n` packages it once.

The proof is short because `SimplicialMap.homologyMap f` allows the source and target of `f` to
carry unrelated orders. So the *identity* map on vertices induces a map from the homology computed
with `o₁` to the homology computed with `o₂`, and functoriality shows that it is invertible.

## Main declarations

* `PreAbstractSimplicialComplex.SimplicialMap.homologyIso`.
* `PreAbstractSimplicialComplex.homologyWith`,
  `PreAbstractSimplicialComplex.homologyIsoOfLinearOrder`,
  `PreAbstractSimplicialComplex.homologyIsoOfLinearOrder_naturality`.
* `SimplicialComplexCat.homologyFunctor`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace PreAbstractSimplicialComplex

variable {ι κ : Type u} (R : Type u) [Ring R]

/-- Mutually inverse simplicial maps induce an isomorphism in homology. -/
@[simps]
noncomputable def SimplicialMap.homologyIso [LinearOrder ι] [LinearOrder κ]
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ} (f : K →ˢ L)
    (g : L →ˢ K) (hgf : g.comp f = SimplicialMap.id K) (hfg : f.comp g = SimplicialMap.id L)
    (n : ℕ) : K.homology (ModuleCat.of R R) n ≅ L.homology (ModuleCat.of R R) n where
  hom := f.homologyMap R n
  inv := g.homologyMap R n
  hom_inv_id := by rw [← homologyMap_comp, hgf, homologyMap_id]
  inv_hom_id := by rw [← homologyMap_comp, hfg, homologyMap_id]

/-- The homology of `K` computed with the linear order `o` on the vertices. -/
noncomputable abbrev homologyWith (o : LinearOrder ι) (K : PreAbstractSimplicialComplex ι)
    (n : ℕ) : ModuleCat.{u} R :=
  K.homology (ModuleCat.of R R) n

/-- The map in homology induced by `f`, with explicit vertex orders. -/
noncomputable abbrev SimplicialMap.homologyMapWith (o : LinearOrder ι) (o' : LinearOrder κ)
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ} (f : K →ˢ L)
    (n : ℕ) : homologyWith R o K n ⟶ homologyWith R o' L n :=
  f.homologyMap R n

theorem SimplicialMap.homologyMapWith_id (o : LinearOrder ι) (K : PreAbstractSimplicialComplex ι)
    (n : ℕ) : (SimplicialMap.id K).homologyMapWith R o o n = 𝟙 _ :=
  homologyMap_id R n

theorem SimplicialMap.homologyMapWith_comp {μ : Type u} (o : LinearOrder ι) (o' : LinearOrder κ)
    (o'' : LinearOrder μ) {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
    {M : PreAbstractSimplicialComplex μ} (g : L →ˢ M) (f : K →ˢ L) (n : ℕ) :
    (g.comp f).homologyMapWith R o o'' n =
      f.homologyMapWith R o o' n ≫ g.homologyMapWith R o' o'' n :=
  @homologyMap_comp ι κ μ o o' o'' K L M R _ g f n

/-- **Homology does not depend on the vertex order.** -/
@[simps]
noncomputable def homologyIsoOfLinearOrder (o₁ o₂ : LinearOrder ι)
    (K : PreAbstractSimplicialComplex ι) (n : ℕ) :
    homologyWith R o₁ K n ≅ homologyWith R o₂ K n where
  hom := (SimplicialMap.id K).homologyMapWith R o₁ o₂ n
  inv := (SimplicialMap.id K).homologyMapWith R o₂ o₁ n
  hom_inv_id := by
    rw [← SimplicialMap.homologyMapWith_comp, SimplicialMap.comp_id,
      SimplicialMap.homologyMapWith_id]
  inv_hom_id := by
    rw [← SimplicialMap.homologyMapWith_comp, SimplicialMap.comp_id,
      SimplicialMap.homologyMapWith_id]

/-- The comparison isomorphisms are natural in all simplicial maps. -/
theorem homologyIsoOfLinearOrder_naturality (o₁ o₂ : LinearOrder ι) (o₁' o₂' : LinearOrder κ)
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ} (f : K →ˢ L)
    (n : ℕ) :
    f.homologyMapWith R o₁ o₁' n ≫ (homologyIsoOfLinearOrder R o₁' o₂' L n).hom =
      (homologyIsoOfLinearOrder R o₁ o₂ K n).hom ≫ f.homologyMapWith R o₂ o₂' n := by
  simp only [homologyIsoOfLinearOrder_hom]
  rw [← SimplicialMap.homologyMapWith_comp, ← SimplicialMap.homologyMapWith_comp,
    SimplicialMap.comp_id, SimplicialMap.id_comp]

end PreAbstractSimplicialComplex

namespace SimplicialComplexCat

open PreAbstractSimplicialComplex

open scoped Classical in
/-- A linear order on the vertices of `X`, chosen by the axiom of choice (well-ordering). -/
@[instance_reducible]
noncomputable def linearOrderV (X : SimplicialComplexCat.{u}) : LinearOrder X.V :=
  linearOrderOfSTO WellOrderingRel

/-- **Homology as a functor** on the category of abstract simplicial complexes and simplicial
maps. -/
noncomputable def homologyFunctor (R : Type u) [Ring R] (n : ℕ) :
    SimplicialComplexCat.{u} ⥤ ModuleCat.{u} R where
  obj X := homologyWith R X.linearOrderV X.K.toPreAbstractSimplicialComplex n
  map {X Y} f := SimplicialMap.homologyMapWith R X.linearOrderV Y.linearOrderV f n
  map_id _ := SimplicialMap.homologyMapWith_id R _ _ n
  map_comp f g := SimplicialMap.homologyMapWith_comp R _ _ _ g f n

/-- The value of `homologyFunctor` can be computed with any order on the vertices. -/
noncomputable def homologyFunctorObjIso (R : Type u) [Ring R] (n : ℕ) (X : SimplicialComplexCat.{u})
    [o : LinearOrder X.V] : (homologyFunctor R n).obj X ≅
      X.K.toPreAbstractSimplicialComplex.homology (ModuleCat.of R R) n :=
  homologyIsoOfLinearOrder R X.linearOrderV o _ n

end SimplicialComplexCat
