/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.Cochains
public import MathlibSimplicial.AlgebraicTopology.SimplicialSet.CohomologyRing

/-!
# The cohomology ring of a simplicial complex

For a complex `K` on a linearly ordered vertex type and a commutative ring `R`, the cohomology
`Hⁿ(K; R)` with its cup product is that of the simplicial set `K.toSSet`
(`SSet.Cohomology`, `SSet.Cohomology.cup`). An `n`-simplex of `K.toSSet` is a list
`v₀ ≤ v₁ ≤ ⋯ ≤ vₙ` of vertices spanning a face of `K`, so the cup product is the textbook
Alexander–Whitney formula for ordered simplicial complexes:

  `(f ⌣ g)[v₀, …, vₚ₊q] = f[v₀, …, vₚ] · g[vₚ, …, vₚ₊q]`.

An inclusion `L ≤ K` restricts cohomology classes from `K` to `L`, and restriction preserves cup
products and the unit (`PreAbstractSimplicialComplex.Cohomology.restrict_cup`). This is what makes
persistent cohomology of a filtration a persistence module of rings (`TDA/PersistentCohomology`).

## Main declarations

* `PreAbstractSimplicialComplex.Cohomology K R n`: `Hⁿ(K; R)` as an `R`-module.
* `PreAbstractSimplicialComplex.Cohomology.restrict`: restriction along `L ≤ K`, with
  `restrict_refl`, `restrict_comp`, `restrict_cup`, `restrict_one`.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace PreAbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι] (K : PreAbstractSimplicialComplex ι) (R : Type v)
  [CommRing R]

/-- The `n`-th cohomology `Hⁿ(K; R)` of a complex, as an `R`-module: the concrete cohomology of
`K.toSSet` (cocycles modulo coboundaries). -/
abbrev Cohomology (n : ℕ) : Type (max u v) := K.toSSet.Cohomology R n

namespace Cohomology

variable {K} {L M : PreAbstractSimplicialComplex ι}

/-- Restriction of cohomology classes along an inclusion `L ≤ K`. -/
noncomputable abbrev restrict (h : L ≤ K) (n : ℕ) : K.Cohomology R n →ₗ[R] L.Cohomology R n :=
  SSet.Cohomology.map R (toSSetMap h) n

variable {R}

@[simp]
theorem restrict_refl (n : ℕ) : restrict R (le_refl K) n = LinearMap.id :=
  SSet.Cohomology.map_id n

theorem restrict_comp (h : L ≤ K) (h' : K ≤ M) (n : ℕ) :
    restrict R (h.trans h') n = restrict R h n ∘ₗ restrict R h' n :=
  SSet.Cohomology.map_comp (toSSetMap h) (toSSetMap h') n

/-- Restriction preserves the cup product. -/
theorem restrict_cup (h : L ≤ K) {p q n : ℕ} (hn : p + q = n) (a : K.Cohomology R p)
    (b : K.Cohomology R q) :
    restrict R h n (SSet.Cohomology.cup hn a b) =
      SSet.Cohomology.cup hn (restrict R h p a) (restrict R h q b) :=
  SSet.Cohomology.map_cup _ hn a b

/-- Restriction preserves the unit. -/
@[simp]
theorem restrict_one (h : L ≤ K) :
    restrict R h 0 (SSet.Cohomology.one K.toSSet R) = SSet.Cohomology.one L.toSSet R :=
  SSet.Cohomology.map_one _

end Cohomology

end PreAbstractSimplicialComplex
