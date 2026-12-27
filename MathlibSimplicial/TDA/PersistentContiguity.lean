/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.Functoriality
public import MathlibSimplicial.TDA.Persistence

/-!
# Interleavings from maps of vertices

`Interleaving.ofLE` in `Persistence.lean` compares two filtrations on the *same* vertex type
by inclusions. Here the filtrations `F` and `G` live on different vertex types `ι` and `κ`, and
are compared by functions `f : ι → κ` and `g : κ → ι` that are simplicial after shifting the
filtration value:

* `f` sends faces of `F t` to faces of `G (α t)`, and `g` sends faces of `G t` to faces of
  `F (β t)`;
* the round trips `g ∘ f` and `f ∘ g` are contiguous to the identity: for a face `s` of `F t`,
  the set `s ∪ g(f(s))` is a face of `F (β (α t))`, and similarly on the other side.

Contiguous maps agree in homology, so the induced maps form an interleaving
(`Interleaving.ofContiguous`). With no shift at all they are inverse isomorphisms of persistence
modules (`persistentHomologyIsoOfContiguous`).

## Main declarations

* `PreAbstractSimplicialComplex.Interleaving.ofContiguous`.
* `PreAbstractSimplicialComplex.persistentHomologyIsoOfContiguous`.
-/

@[expose] public section

open CategoryTheory Finset

universe u

namespace PreAbstractSimplicialComplex

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ] {T : Type*} [Preorder T]
  (R : Type u) [Ring R]

/-- Maps in homology induced by one vertex function, at two stages of a filtration, commute with
the maps induced by the inclusions. -/
theorem SimplicialMap.homologyMap_naturality {K K' : PreAbstractSimplicialComplex ι}
    {L L' : PreAbstractSimplicialComplex κ} (f : K →ˢ L) (f' : K' →ˢ L') (h : ⇑f = ⇑f')
    (hK : K ≤ K') (hL : L ≤ L') (n : ℕ) :
    PreAbstractSimplicialComplex.homologyMap (ModuleCat.of R R) hK n ≫ f'.homologyMap R n =
      f.homologyMap R n ≫ PreAbstractSimplicialComplex.homologyMap (ModuleCat.of R R) hL n := by
  have hff' : f'.comp (ofLE hK) = (ofLE hL).comp f := SimplicialMap.ext fun v ↦ by
    simp [h]
  rw [← homologyMap_ofLE, ← homologyMap_ofLE, ← homologyMap_comp, ← homologyMap_comp, hff']

/-- If a round trip `g ∘ f` is contiguous to an inclusion, it induces the same map in homology as
that inclusion. -/
theorem SimplicialMap.homologyMap_comp_eq_of_contiguous {K K' : PreAbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex κ} (f : K →ˢ L) (g : L →ˢ K') (hK : K ≤ K')
    (h : ∀ s ∈ K, s ∪ (s.image f).image g ∈ K') (n : ℕ) :
    f.homologyMap R n ≫ g.homologyMap R n =
      PreAbstractSimplicialComplex.homologyMap (ModuleCat.of R R) hK n := by
  rw [← homologyMap_comp, ← homologyMap_ofLE]
  refine (Contiguous.homologyMap_eq R (fun s hs ↦ ?_) n).symm
  simpa [image_image] using h s hs

variable {F : T →o PreAbstractSimplicialComplex ι} {G : T →o PreAbstractSimplicialComplex κ}
  (f : ι → κ) (g : κ → ι)

/-- Vertex functions that are simplicial up to a shift of the filtration value, and whose round
trips are contiguous to the identity, interleave persistent homology. -/
noncomputable def Interleaving.ofContiguous {α β : T →o T} {hα : ∀ t, t ≤ α t}
    {hβ : ∀ t, t ≤ β t} (hf : ∀ t, ∀ s ∈ F t, s.image f ∈ G (α t))
    (hg : ∀ t, ∀ s ∈ G t, s.image g ∈ F (β t))
    (hgf : ∀ t, ∀ s ∈ F t, s ∪ (s.image f).image g ∈ F (β (α t)))
    (hfg : ∀ t, ∀ s ∈ G t, s ∪ (s.image g).image f ∈ G (α (β t))) (n : ℕ) :
    Interleaving (persistentHomology (ModuleCat.of R R) F n)
      (persistentHomology (ModuleCat.of R R) G n) α β hα hβ where
  φ t := (SimplicialMap.mk' f (hf t)).homologyMap R n
  ψ t := (SimplicialMap.mk' g (hg t)).homologyMap R n
  φ_naturality s t h := by
    exact SimplicialMap.homologyMap_naturality R (SimplicialMap.mk' f (hf s))
      (SimplicialMap.mk' f (hf t)) rfl (F.monotone h) (G.monotone (α.monotone h)) n
  ψ_naturality s t h := by
    exact SimplicialMap.homologyMap_naturality R (SimplicialMap.mk' g (hg s))
      (SimplicialMap.mk' g (hg t)) rfl (G.monotone h) (F.monotone (β.monotone h)) n
  φ_ψ t := by
    exact SimplicialMap.homologyMap_comp_eq_of_contiguous R (SimplicialMap.mk' f (hf t))
      (SimplicialMap.mk' g (hg (α t))) (F.monotone ((hα t).trans (hβ _))) (hgf t) n
  ψ_φ t := by
    exact SimplicialMap.homologyMap_comp_eq_of_contiguous R (SimplicialMap.mk' g (hg t))
      (SimplicialMap.mk' f (hf (β t))) (G.monotone ((hβ t).trans (hα _))) (hfg t) n

/-- Vertex functions that are simplicial at every filtration value, and whose round trips are
contiguous to the identity, give isomorphic persistent homology. -/
noncomputable def persistentHomologyIsoOfContiguous (hf : ∀ t, ∀ s ∈ F t, s.image f ∈ G t)
    (hg : ∀ t, ∀ s ∈ G t, s.image g ∈ F t)
    (hgf : ∀ t, ∀ s ∈ F t, s ∪ (s.image f).image g ∈ F t)
    (hfg : ∀ t, ∀ s ∈ G t, s ∪ (s.image g).image f ∈ G t) (n : ℕ) :
    persistentHomology (ModuleCat.of R R) F n ≅ persistentHomology (ModuleCat.of R R) G n :=
  let I : Interleaving (persistentHomology (ModuleCat.of R R) F n)
      (persistentHomology (ModuleCat.of R R) G n) OrderHom.id OrderHom.id le_refl le_refl :=
    .ofContiguous R f g hf hg hgf hfg n
  NatIso.ofComponents
    (fun t ↦ ⟨I.φ t, I.ψ t, (I.φ_ψ t).trans (CategoryTheory.Functor.map_id _ t),
      (I.ψ_φ t).trans (CategoryTheory.Functor.map_id _ t)⟩)
    fun e ↦ I.φ_naturality (leOfHom e)

end PreAbstractSimplicialComplex
