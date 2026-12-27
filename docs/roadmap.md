# Roadmap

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
