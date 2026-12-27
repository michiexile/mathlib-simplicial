# Contents of the library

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
    RealFiltrations.lean  Rips and Čech barcodes over ℝ≥0 and over ℝ agree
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
