# mathlib-simplicial

Simplicial homology and cohomology of abstract simplicial complexes in Lean 4, built on
[Mathlib](https://github.com/leanprover-community/mathlib4), with an eye to applied and
combinatorial topology (topological data analysis in particular).

Mathlib already has homology of *simplicial sets* (`Mathlib/AlgebraicTopology/SimplicialSet/Homology/`)
and a bare definition of abstract simplicial complexes
(`Mathlib/AlgebraicTopology/SimplicialComplex/Basic.lean`), with nothing connecting the two.
This project builds the complex-level API, a bridge to simplicial sets for both chains and
cochains, and the TDA constructions that sit on top. Everything is written in Mathlib style so that
pieces can be upstreamed later.

Design decisions are logged in [`docs/decision-log.md`](docs/decision-log.md). The background
survey and the decisions behind this plan are in the
[survey document](https://claude.ai/artifact/4zmE4hL3nF7RpERR28uKK4).

## Building

You need [elan](https://github.com/leanprover/elan), the Lean version manager. Then:

```sh
git clone https://github.com/michiexile/mathlib-simplicial
cd mathlib-simplicial
lake exe cache get   # download prebuilt Mathlib (a few minutes; skipping this means compiling Mathlib for hours)
lake build           # compile this library
```

`elan` reads `lean-toolchain` and installs the matching Lean version automatically. `lake` is
Lean's build tool; it reads `lakefile.toml` (which pins Mathlib to a release tag) and
`lake-manifest.json` (which pins the exact commit of every dependency).

To work interactively, open the folder in VS Code with the `lean4` extension. Each `.lean` file
then shows the proof state beside the cursor.

To move to a newer Mathlib, change `rev` in `lakefile.toml` and the version in `lean-toolchain`
to the same new tag, then run `lake update` and `lake exe cache get`.

## Reading the code

New to Lean? [`docs/lean-intro.md`](docs/lean-intro.md) is an introduction to Lean 4 and Mathlib
aimed at reading this repository, using its own definitions and proofs as examples.

## Layout

Files mirror Mathlib's directory structure, so a file here at
`MathlibSimplicial/AlgebraicTopology/SimplicialComplex/X.lean` would become
`Mathlib/AlgebraicTopology/SimplicialComplex/X.lean` upstream. Declarations live in Mathlib's
namespaces (`PreAbstractSimplicialComplex`, `SimpleGraph`, …) for the same reason.

```
MathlibSimplicial.lean                     root file; imports everything
MathlibSimplicial/
  Algebra/Homology/      general homological algebra: Morse reductions, classes of cycles, …
  AlgebraicTopology/SingularHomology/
    AffineChains.lean    affine chains, their barycentric subdivision, and how fast simplices shrink
    Subdivision.lean     the small simplices theorem for open covers
    Acyclic.lean         spaces with vanishing reduced homology up to a degree
    Nerve.lean           nerve lemma for open covers of topological spaces, with naturality
  AlgebraicTopology/SimplicialSet/Homology/
    ChainBasis.lean          the simplices as a basis of the chains
    RelativeConnecting.lean  naturality of the connecting map of a pair; coker ≅ ker via δ
    MayerVietoris.lean       Mayer–Vietoris sequence and excision for simplicial sets
  AlgebraicTopology/SimplicialSet/
    CupProduct.lean      cup product of cochains, Leibniz rule
    CupOne.lean          Steenrod's cup-1 product
    CohomologyRing.lean  cup product on cohomology, graded commutativity
    UniversalCoefficient.lean  cohomology is the dual of homology over a field
    CohomologyComparison.lean  the definitions of cohomology agree
  AlgebraicTopology/SimplicialComplex/
    Faces.lean           vertices, facets, faces by dimension, f-vector, Euler characteristic
    Simplex.lean         full simplex, boundary, skeleta
    Dimension.lean       dimension, valued in WithBot ℕ∞
    Cone.lean            cones
    Link.lean            closed stars and links
    Join.lean            joins
    SimplicialMap.lean   simplicial maps and the category of complexes
    Clique.lean          clique (flag) complex of a graph
    OrderComplex.lean    order complex of a poset, face poset
    ToSSet.lean          the bridge K ↦ K.toSSet
    DiscreteMorse.lean   discrete vector fields, gradients, critical faces
    DiscreteMorseFunction.lean  Forman's discrete Morse functions and their gradients
    Collapse.lean        elementary collapses, collapsibility, and gradients
    Homology/
      Basic.lean         homology of K via K.toSSet
      Cochains.lean      cochains, cohomology, and their bridge to K.toSSet
      Computations.lean  H₀, acyclicity of simplices, spheres
      Chains.lean        the oriented chain complex and its comparison with K.toSSet
      Functoriality.lean maps induced by simplicial maps; contiguous maps agree
      Pushforward.lean   the chain formula [v₀,…,vₙ] ↦ [f v₀,…,f vₙ] for induced maps
      VertexOrder.lean   homology is independent of the vertex order; the homology functor
      Reduced.lean       reduced homology and criteria for acyclicity
      MayerVietoris.lean Mayer–Vietoris sequence and excision for complexes
      CohomologyMaps.lean  maps, vertex order and subdivision for cohomology
      CupProduct.lean    the cup product on the cohomology of a complex
      EulerPoincare.lean Euler–Poincaré formula
      MorseInequalities.lean  weak and strong discrete Morse inequalities
      MorseComplex.lean  the discrete Morse complex is chain homotopy equivalent to chains
      MorseCochains.lean the Morse cochain complex computes cohomology
      Collapse.lean      collapses are chain homotopy equivalences
      LabelledNerve.lean nerve lemma for chain complexes whose basis is labelled by a cover
      AmbientChains.lean homology described by explicit cycles and boundaries
  TDA/
    VietorisRips.lean    Vietoris–Rips and Čech complexes
    Persistence.lean     filtrations, persistence modules, persistent homology
    NerveLemma.lean      nerve lemma and its naturality
    NerveLemmaCohomology.lean  nerve lemma for cohomology, with naturality
    PersistentNerveLemma.lean  persistent nerve lemma for filtered covers
    NerveLemmaConnected.lean  nerve lemma when intersections are acyclic only up to a degree
    UnionOfBalls.lean    persistent homology of unions of balls is Čech persistence
    Barcode.lean         barcode decompositions of persistence modules: existence, uniqueness
    CrawleyBoevey.lean   infinite barcodes: existence and uniqueness (Crawley-Boevey)
    PersistenceBarcode.lean  barcodes of persistent homology of finite filtrations
    InducedMatching.lean the induced matching theorem (Bauer–Lesnick)
    Stability.lean       interleaving and bottleneck distances, algebraic stability
    Isometry.lean        the isometry theorem d_I = d_B
    Distances.lean       triangle inequalities, endpoint matchings, distance zero
    FunctionStability.lean   stability of lower-star persistence
    RipsStability.lean   face filtrations; stability of Vietoris–Rips persistence
    PersistentContiguity.lean  interleavings from vertex maps between different vertex types
    GromovHausdorff.lean Rips stability for correspondences and Gromov–Hausdorff distance
    CechStability.lean   stability of Čech persistence, for the Hausdorff distance
    CechRips.lean        Čech versus Rips persistence, with the constant from Jung's theorem
    PersistentMorse.lean persistent homology from the critical faces of a filtration
    PersistencePairing.lean  the barcode of a filtration from a reduced basis
    Computation.lean     the persistence algorithm, evaluated and checked inside Lean
    PersistentCohomology.lean  persistent cohomology and its barcode
    AbsoluteRelative.lean  mortal part of Hₘ(F) ≅ nascent part of Hₘ₊₁(A, F)
    Lifespan.lean        bars of kernels, images and quotients of persistence modules
    RelativeBarcode.lean  the barcode of relative homology from that of absolute homology
    RelativeCohomology.lean  relative persistent cohomology and its barcode
    GlobalDuality.lean   maps from the filtered chains into k[t] compute relative cohomology
    GlobalDualityExt.lean  Hom and Ext¹ of a single bar into k[t]
    CohomologyStability.lean  stability of persistent cohomology and of relative persistence
  Analysis/InnerProductSpace/
    Jung.lean            Jung's theorem on the radius of a set of given diameter
  Combinatorics/
    SortedMatching.lean  rank-preserving matchings of finite families
  Examples/
    Computation.lean     torus, projective plane, and the Rips barcode of a square, by evaluation
```

Files marked "Status: planned" in their header are placeholders that fix where material will go.

## Roadmap

1. **Basic API** (done). Faces by dimension, f-vector, vertices, facets (`Faces.lean`); full
   simplex, boundary, skeleta (`Simplex.lean`); dimension (`Dimension.lean`); simplicial maps
   and the category of complexes (`SimplicialMap.lean`); cones (`Cone.lean`); closed stars and
   links (`Link.lean`); joins (`Join.lean`).
2. **Clique and order complexes** (done). Clique complexes, 1-skeleton graphs and flag complexes
   (`Clique.lean`); order complexes, comparability graphs, face posets and barycentric
   subdivision (`OrderComplex.lean`).
3. **Bridge to simplicial sets** (done). `K.toSSet` as a subcomplex of the nerve of the vertex
   order, with nondegenerate simplices matching faces (`ToSSet.lean`). Homology of `K` is
   Mathlib's homology of `K.toSSet`, functorial on the poset of complexes (`Homology/Basic.lean`).
   Cochains and cohomology are defined for every simplicial set as `Hom(C•(X; R), M)` and pulled
   back to complexes, with cohomology contravariant (`Homology/Cochains.lean`).
4. **First computations** (done). Cones and simplices are acyclic, via an extra degeneracy
   (`Homology/Acyclic.lean`). `H₀` is free on the connected components of the 1-skeleton,
   homology vanishes above the dimension, and the boundary of a simplex has the homology of a
   sphere (`Homology/Computations.lean`, using the normalized chains of `Homology/Chains.lean`).
5. **Concrete chains and Euler–Poincaré** (done). The normalized chains of `K.toSSet` are the
   textbook oriented chains, one summand per face, with the alternating-sum boundary formula
   (`Homology/Chains.lean`). `χ(K) = ∑ (-1)ⁿ fₙ = ∑ (-1)ⁿ βₙ` over any field
   (`Homology/EulerPoincare.lean`, from a general Euler–Poincaré formula for chain complexes of
   vector spaces in `Algebra/Homology/EulerPoincare.lean`).
6. **First TDA layer** (in progress). Vietoris–Rips and Čech complexes with
   `VR(r) ⊆ Čech(r) ⊆ VR(2r)` (`TDA/VietorisRips.lean`); filtrations, sublevel filtrations,
   persistent homology as a persistence module `T ⥤ C`, persistent Betti numbers, and
   interleavings, including the Čech–Rips interleaving (`TDA/Persistence.lean`). Oriented
   chains as finitely supported functions (`Homology/Oriented.lean`) and the acyclic carrier
   theorem (`Homology/AcyclicCarrier.lean`), giving acyclicity of cones with any apex
   (`Homology/AcyclicSubcomplex.lean`). Barycentric subdivision preserves homology
   (`Homology/Subdivision.lean`), and the **nerve lemma** for finite covers by subcomplexes with
   acyclic intersections (`TDA/NerveLemma.lean`), together with the **persistent nerve lemma**
   for filtered covers (`TDA/PersistentNerveLemma.lean`). The **barcode structure theorem**:
   persistence modules over a finite linear order, and anything pulled back from one, split
   into bars, and the barcode is determined by the rank invariant (`TDA/Barcode.lean`); in
   particular persistent homology of any finite filtration has a unique barcode, which counts
   persistent Betti numbers (`TDA/PersistenceBarcode.lean`). **Discrete Morse theory**:
   discrete vector fields and gradients, `χ(K) = ∑ (-1)ⁿ mₙ` (`DiscreteMorse.lean`), and the
   weak and strong Morse inequalities (`Homology/MorseInequalities.lean`), and the **Morse
   complex** on critical faces, chain homotopy equivalent to the simplicial chains over any ring
   (`Homology/MorseComplex.lean`, built on the abstract `Algebra/Homology/MorseReduction.lean`),
   with Forman's gradient-path formula for its differential, and the dual Morse cochain complex
   computing cohomology (`Homology/MorseCochains.lean`). **Stability**: the
   induced matching theorem for morphisms with small kernel and cokernel
   (`TDA/InducedMatching.lean`), the interleaving and bottleneck distances and the algebraic
   stability theorem `d_B ≤ d_I` over `ℝ` (`TDA/Stability.lean`), and stability of lower-star
   persistence under perturbation of the vertex function (`TDA/FunctionStability.lean`), the
   isometry theorem `d_I = d_B` (`TDA/Isometry.lean`), and Rips stability: point clouds whose
   pairwise distances differ by at most `δ` have Rips barcodes within `δ`
   (`TDA/RipsStability.lean`). For clouds with unrelated index sets,
   the **Gromov–Hausdorff stability theorem** `d_B(Rips X, Rips Y) ≤ 2 d_GH(X, Y)`
   (`TDA/GromovHausdorff.lean`), from homology of arbitrary simplicial maps and its invariance
   under contiguity (`Homology/Functoriality.lean`). **Cohomology**: the cup product with graded
   commutativity, universal coefficients over a field, and persistent cohomology, which has the
   same barcode as persistent homology (`TDA/PersistentCohomology.lean`).
7. **Filling the gaps** (in progress). A review of the statements proved so far found ten places
   where they stop short of what one would expect. They are being filled in this order:
   1. *Homology basics* (done). The Mayer–Vietoris sequence and excision
      (`Homology/MayerVietoris.lean`); reduced homology, with practical criteria for acyclicity
      (`Homology/Reduced.lean`); independence of the vertex order and homology as a functor
      (`Homology/VertexOrder.lean`); the chain formula for induced maps
      (`Homology/Pushforward.lean`).
   2. *Distances* (done). The interleaving and bottleneck distances satisfy the triangle
      inequality; the bottleneck distance in terms of endpoints; barcodes at distance `0` are equal
      and the barcode is a complete invariant (`TDA/Distances.lean`).
   3. *Duality* (done). The absolute and the relative barcode determine each other
      (`TDA/RelativeBarcode.lean`); relative persistent cohomology (`TDA/RelativeCohomology.lean`);
      the global duality over `k[t]`, with its description by `Hom` and `Ext¹`
      (`TDA/GlobalDuality.lean`, `TDA/GlobalDualityExt.lean`).
   4. *One cohomology theory* (done). The definitions agree
      (`SimplicialSet/CohomologyComparison.lean`); induced maps, contiguity, vertex order and
      subdivision for cohomology (`Homology/CohomologyMaps.lean`); the nerve lemma for cohomology
      over any commutative ring (`TDA/NerveLemmaCohomology.lean`).
   5. *Stability for all interval types* (done). The stability and isometry theorems hold for
      finite barcodes with bars of any kind: open, closed or unbounded at either end
      (`TDA/Stability.lean`, `TDA/Isometry.lean`).
   6. *Čech and cohomology stability* (done). Stability of Čech persistence for the Hausdorff
      distance (`TDA/CechStability.lean`); **Jung's theorem**
      (`Analysis/InnerProductSpace/Jung.lean`) and the comparison of Čech and Rips barcodes in
      metric, inner product and `d`-dimensional Euclidean spaces (`TDA/CechRips.lean`); stability
      of persistent cohomology and relative persistence (`TDA/CohomologyStability.lean`).
   7. *Morse theory* (done). Collapses, and their correspondence with gradients
      (`SimplicialComplex/Collapse.lean`); collapses preserve homology and cohomology
      (`Homology/Collapse.lean`); Forman's discrete Morse functions, which exist for every
      gradient (`DiscreteMorseFunction.lean`); **persistent homology from critical faces**
      (`TDA/PersistentMorse.lean`).
   8. *Computation* (done). Homology described by explicit cycles (`Homology/AmbientChains.lean`);
      the barcode read off a reduced basis (`TDA/PersistencePairing.lean`); an implementation of
      the persistence algorithm with a proof that its checked results are correct
      (`TDA/Computation.lean`); the torus, the projective plane over two fields and the
      Vietoris–Rips barcode of a square (`Examples/Computation.lean`).
   9. *Crawley-Boevey's theorem* (done). Every pointwise finite-dimensional persistence module over
      a linear order has a barcode, possibly infinite, and it is unique (`TDA/CrawleyBoevey.lean`).
   10. *More nerve lemmas* (done). The small simplices theorem for singular homology
      (`SingularHomology/Subdivision.lean`), and from it the nerve lemma for open covers, natural
      in the cover (`SingularHomology/Nerve.lean`). The persistent homology of the union of balls
      around a point cloud in a normed space is that of the Čech filtration
      (`TDA/UnionOfBalls.lean`). Versions for intersections that are acyclic only up to a degree
      (`TDA/NerveLemmaConnected.lean`).

Topological combinatorics (Sperner, Tucker, Kneser) is on hold for now.

## Relation to the Cunningham–Zach–Friedl library

[not-gary/pachner](https://github.com/not-gary/pachner) (Cunningham, Zach, Friedl,
*Formalizing Abstract Simplicial Complexes & Stellar Subdivisions in Lean*, ITP 2026) has about
14,000 lines of complex-level API: links, stars, cones, joins, simplicial maps, stellar
subdivisions. We build on it, but by porting rather than as a Lake dependency, because:

* it is pinned to Lean 4.21 and a mid-2025 Mathlib, which predates Mathlib's simplicial-set
  homology that step 3 needs; and
* it defines its own top-level `AbstractSimplicialComplex`, which clashes with the one Mathlib
  has since added.

Its definition (nonempty faces, downward closed, vertex set a subset of the vertex type) is the
same as Mathlib's `PreAbstractSimplicialComplex`, so results port across with modest changes.
Ported files keep the original copyright notice (Apache 2.0) and say where they came from.

## License

Apache 2.0, see `LICENSE`: the same license as Mathlib, so files can be upstreamed unchanged.
Code ported from not-gary/pachner is also Apache 2.0 and keeps its original copyright notice.
