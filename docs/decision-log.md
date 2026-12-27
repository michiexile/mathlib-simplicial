# Decision log

Major decisions and steps, newest last. Each entry: what was decided, the alternatives, and why.
"Mikael" marks decisions he made; "Claude" marks decisions made while working autonomously, for
review after the fact. To reverse one, say so and it will be redone.

## 2026-11-26

### Scope and plan (Mikael)
- Follow the survey's six-step roadmap in order (see `README.md`). Chains *and* cochains are both
  first-class, each with a bridge to Mathlib's `SSet` side. The nerve lemma plans include the
  persistent nerve lemma. Topological combinatorics (Sperner, Tucker, Kneser) is on hold.
- Build in this repo first, in Mathlib style, and upstream later.

### Build on Cunningham–Zach–Friedl by porting, not as a dependency (Claude)
- **Alternatives:** a Lake dependency on `not-gary/pachner`; vendoring its files unchanged.
- **Why:** it pins Lean 4.21 and a mid-2025 Mathlib, older than the simplicial-set homology that
  step 3 needs, and it defines a top-level `AbstractSimplicialComplex` that clashes with Mathlib's.
  Its definition is the same as Mathlib's `PreAbstractSimplicialComplex`, so results carry over.

### Toolchain: Lean and Mathlib `v4.36.0`, Mathlib layout, module system, `--wfail` CI (Claude)
- Files mirror Mathlib paths and declarations use Mathlib namespaces, so upstreaming is mostly
  copying. CI fails on any warning, which keeps `sorry` off `main`.

### Build the API on `PreAbstractSimplicialComplex` (Mikael, from Claude's recommendation)
- **Alternatives:** `AbstractSimplicialComplex` (every element of `ι` is a vertex); both in parallel.
- **Why:** subcomplexes, links, stars and lower-star filtrations change the vertex set, which
  only the Pre version allows without changing the vertex type.

### Relicense from MIT to Apache 2.0 (Mikael)
- **Why:** Mathlib only accepts Apache 2.0 code. CZF is Apache 2.0 too, so their code can be
  ported with their notices kept.

### Restate CZF definitions with new proofs instead of copying code (Claude)
- **Alternative:** copy CZF files and patch them for current Mathlib.
- **Why:** CZF proofs are long step-by-step tactic scripts; against current Mathlib most become
  one to twenty lines (e.g. `link_link`, CZF's Lemma 3.5, went from about 60 lines to about 20).
  Restated files carry our header and cite the CZF source file in their docstring.

### Simplicial maps: face condition without `DecidableEq` (Claude)
- The field is `∃ t ∈ L, ↑t = f '' s` instead of `s.image f ∈ L`, so no decidability instance
  lives in the structure or the category. `image_mem` and `mk'` give the `Finset.image` form.

### The category of complexes uses `AbstractSimplicialComplex` (Claude)
- **Alternative:** a category on `PreAbstractSimplicialComplex`.
- **Why:** maps are total functions on the vertex type, so on a Pre complex with non-vertex
  elements, maps agreeing on all vertices would still be distinct morphisms (wrong hom-sets).

### Cone on `Option ι`; join on `ι ⊕ κ` (Claude)
- **Alternative:** CZF's approach of embedding both complexes in one product type `E × 𝕜` with
  0/1 tags, and defining the cone as a join with a point.
- **Why:** the sum and option types keep the vertex sets apart by construction, so no disjointness
  bookkeeping is needed. Associativity and commutativity of the join should become statements
  about the equivalences `(ι ⊕ κ) ⊕ μ ≃ ι ⊕ (κ ⊕ μ)` and `ι ⊕ κ ≃ κ ⊕ ι` (not proved yet;
  needs simplicial isomorphisms). The cone is not yet identified with the join with a point.

### Dimension valued in `WithBot ℕ∞` (Claude)
- **Alternative:** CZF's `ℤ`-valued dimension, defined only for finite complexes.
- **Why:** `⊥` covers the empty complex (dimension −1) and `⊤` the infinite-dimensional case, so
  `dim` needs no finiteness assumption.

### `closedStar` rather than `star` (Claude)
- **Why:** `star` is already Mathlib's `Star` typeclass operation.

## 2026-11-27

### Work autonomously and keep this log (Mikael)
- Keep moving through the roadmap without waiting for each PR to be reviewed; open separate
  branches only for work that belongs in its own PR (stacked on unmerged work when needed).
  Record major decisions here instead of asking.

### Step 2: clique and order complexes (Claude)
- Branch `claude/step2-clique-order`, stacked on PR #3.
- `SimpleGraph.cliqueComplex` is a `PreAbstractSimplicialComplex` (its vertex set is all of `V`
  anyway). The 1-skeleton `K.graph` is built with Mathlib's `SimpleGraph.fromRel`.
- `IsFlag K` quantifies only over finsets of *vertices*, so that subcomplexes with fewer vertices
  can still be flag; `IsFlag.eq_cliqueComplex` needs the extra hypothesis `K.vertices = univ`.
- `orderComplex α` needs only `[LE α]`; chains use Mathlib's `IsChain (· ≤ ·)`. It is proved equal
  to the clique complex of a new `SimpleGraph.comparability α` rather than defined that way, so
  the chain description is the definitional one.
- The barycentric subdivision is defined as the order complex of the face poset
  `{s // s ∈ K}` (an `abbrev`, so it inherits the subset order). Proving that it is homeomorphic
  to, or has the same homology as, `K` is deferred until homology exists (step 3 onwards).
- Not done: comparing the order complex with the nondegenerate simplices of `nerve α`. That is
  part of the step 3 bridge.

### Step 3: bridge to simplicial sets (Claude)
- Branch `claude/step3-sset-bridge`, stacked on step 2.
- **Model:** for a linear order on `ι`, `K.toSSet` is the subcomplex of Mathlib's `nerve ι` made of
  the monotone maps `Fin (n + 1) → ι` whose image is a face. Its nondegenerate `n`-simplices are
  the strictly monotone ones, and they correspond to the `n`-dimensional faces
  (`nonDegenerateEquiv`).
  - **Alternative:** the *ordered* simplicial set (all maps `Fin (n + 1) → ι` whose image is a
    face, with no order needed). It is functorial in every simplicial map, but it has many more
    nondegenerate simplices, and its homology agrees with the usual one only after a theorem.
  - **Why:** the nerve model reuses Mathlib's nerve API and matches the textbook complex. It is
    functorial in inclusions, which is all that filtrations and persistence need. Functoriality
    in arbitrary simplicial maps is postponed; the plan is to get it through the ordered model or
    through the concrete chain complex of step 5.
- **Homology** of `K` is defined as `K.toSSet.homology R n`, with no new chain complex. It is a
  functor from the poset `PreAbstractSimplicialComplex ι` to `C`.
- **Cochains:** Mathlib has no cohomology of simplicial sets, so this repo adds
  `SSet.cochainComplex X R M`. It is the chain complex, passed to `Cᵒᵖ`, with
  `preadditiveYoneda.obj M = Hom(-, M)` applied in each degree. The result lives in
  `AddCommGrpCat` with shape `(ComplexShape.down ℕ).symm`. Cohomology of `K` is that of
  `K.toSSet`, as a functor `(PreAbstractSimplicialComplex ι)ᵒᵖ ⥤ AddCommGrpCat`.
  - **Alternatives:** a `k`-linear version using `linearYoneda`, which needs a `Linear` instance;
    or cochains defined directly as functions on faces.
  - **Why:** it works for any preadditive coefficient category and is functorial for free. The
    concrete "functions on faces" description belongs with the step 5 comparison.

### Step 4: first computations (Claude)
- Branch `claude/step4-computations`, stacked on step 3.
- **Acyclicity through extra degeneracies.** Mathlib proves that an augmented simplicial object
  with an extra degeneracy has a contractible alternating face map complex. A new file,
  `SimplicialSet/Homology/ExtraDegeneracy.lean`, turns that into `C•(X; R) ≃ₕ R[0]` for any
  simplicial set with an extra degeneracy. For a cone, the extra degeneracy puts the apex in
  front of each simplex.
  - **Alternatives:** a chain homotopy written by hand on the concrete chain complex (step 5); or
    a homotopy `Δ[1] ⊗ K.toSSet → K.toSSet` with Mathlib's homotopy invariance.
  - **Why:** the extra degeneracy is a few one-line simplicial identities, and Mathlib already
    supplies the chain homotopy.
- **Limitation: the apex must come first in the order on `ι`.** Putting `v` in front of a
  monotone list only gives a monotone list when `v` is minimal. This covers simplices
  (apex `s.min'`) and `L.cone`, with `Option ι` ordered as `WithBot ι`. It does not cover a
  cone point in the middle of the order. Removing the restriction needs `K.toSSet` to be
  independent of the order up to homology. That is planned together with simplicial-map
  functoriality (see the step 3 entry).
- **`H₀`** is identified with `⨁ R` over the connected components of `K.vertexGraph`, the
  1-skeleton graph induced on `K.vertices`. Using the induced graph, not `K.graph` on all of `ι`,
  keeps non-vertices of a `PreAbstractSimplicialComplex` from showing up as extra components.
- **Vanishing above the dimension** comes from Mathlib's `HasDimensionLT` and the normalized
  chain complex. It is stated both with a bound on the number of vertices per face and with
  `dim`.
- **Deferred within step 4:** `H(∂Δⁿ) ≅ H(Sⁿ⁻¹)`. It needs the long exact sequence of the pair
  `(Δⁿ, ∂Δⁿ)` and the relative homology of that pair. Mathlib has relative chain complexes for
  simplicial-set pairs; the plan is to do this next, as a separate PR.

### Step 4, continued: spheres via normalized chains (Claude)
- Branch `claude/step4-spheres`, stacked on step 4.
- **Route:** the normalized chain complex of `K.toSSet` is the textbook complex
  `Nₙ = ⨁_{n-faces} R` (`normalizedChainComplexXIso`). Two complexes with the same faces up to
  `k + 2` vertices have the same `Hₖ` (`isIso_homologyMap_of_faces`). So `∂Δ` agrees with the
  acyclic `Δ` below the top degree. In the top degree, `Hₙ₊₁(∂Δ)` = cycles of `Δ` = image of the
  top face, which is `R`.
  - **Alternative:** the long exact sequence of the pair `(Δ, ∂Δ)` with Mathlib's relative
    homology `SSetPair.homology`.
  - **Why:** that route needs the relative homology of `(Δ, ∂Δ)`, and Mathlib has no normalized
    relative complex to compute it. The truncation argument uses only existing API. The
    skeleton comparison lemma it produces is also useful in its own right, e.g. for cellular
    arguments and Euler–Poincaré.
- The top-degree isomorphism assumes `[Balanced C]` (true in any abelian category, such as
  `ModuleCat k`). It needs "mono and epi implies iso" to identify cycles with the image of the
  top face.
- The `0`-sphere (`s` with two elements) is not a separate theorem. `homology₀Iso` covers it,
  with two components.
- The explicit boundary formula on faces (the rest of step 5's "concrete chains") is still to do.

### Step 5: concrete chains and Euler–Poincaré (Claude)
- Branch `claude/step5-euler-poincare`, stacked on the step 4 spheres branch.
- **The "oriented chain complex" is the normalized complex of `K.toSSet`**, not a new
  definition. Each face gets a summand `faceChain t`, and `faceChain_d` gives the textbook
  boundary formula, with vertices in increasing order.
  - **Alternative:** a separate complex built from `Finsupp` on faces, with its own boundary map
    and a comparison isomorphism.
  - **Why:** a second definition would need a comparison theorem and would duplicate
    functoriality. The normalized complex already has both, and it is a coproduct over faces,
    so it is concrete enough. A `Finsupp`/matrix presentation for computation can be added later
    if decidable computations need it.
- **Euler–Poincaré for chain complexes** (`Algebra/Homology/EulerPoincare.lean`) is proved here
  in finite-sum form for `ℕ`-graded complexes of vector spaces, by rank–nullity and a
  telescoping sum. Mathlib defines `eulerChar` and `homologyEulerChar` but, at the pinned version,
  has not proved that they agree (Mathlib PR #29713 was expected to). Ours is a candidate to
  upstream or to replace with Mathlib's once it lands.
- `betti K k n := finrank k (Hₙ(K; ModuleCat.of k k))`. `k` must live in the same universe as
  the vertex type, since `ModuleCat.{u} k` needs `u`-small coproducts.

### Step 6a: Vietoris–Rips, Čech, filtrations and persistence (Claude)
- Branch `claude/step6-rips-persistence`, stacked on step 5.
- **Point clouds are families `p : ι → M` in a pseudometric space**, not subsets of `M`.
  - **Alternative:** complexes on a `Finset M` or `Set M`.
  - **Why:** indexing by `ι` allows repeated points and lets `ι` carry the vertex order that
    homology needs (`LinearOrder ι`), independently of `M`.
- **Closed balls (`≤ r`)** throughout. Open-ball conventions differ only at bar endpoints.
- **Rips is the clique complex of the `r`-graph**, so flagness comes for free from step 2.
- `VR(r) ⊆ Čech(r)` needs `0 ≤ r` (for `r < 0` Rips still has vertices, Čech is empty), so the
  filtrations are indexed by `ℝ≥0`.
- **Filtrations are `T →o PreAbstractSimplicialComplex ι`** for any preorder `T`; persistent
  homology is `F.monotone.functor ⋙ homologyFunctor ι R n`, a functor `T ⥤ C`.
  - **Alternative:** a bespoke `PersistenceModule` structure (vector spaces plus maps).
  - **Why:** a functor from the poset is the standard categorical definition, it comes with
    functoriality for free, and it works for any coefficient category.
- **Interleavings** are along two monotone maps `α β : T →o T` with `t ≤ α t`, `t ≤ β t`, not
  only shifts by `ε`. This covers the multiplicative Čech–Rips interleaving (`r ↦ 2r`), which an
  additive `ε`-interleaving cannot express on `ℝ≥0`. Interleaved filtrations give interleaved
  persistent homology (`Interleaving.ofLE`).
- **Upstreaming note:** `Interleaving` and `doubling` live in the `PreAbstractSimplicialComplex`
  namespace for now, although interleavings make sense for any persistence modules. They should
  move to a general namespace when upstreamed, once Mathlib has persistence modules.
- Not done here: the interleaving distance and stability; the barcode decomposition.

### Step 6b: oriented chains and the acyclic carrier theorem (Claude)
- Branch `claude/step6-acyclic-carriers`, stacked on step 6a.
- **Why this detour before the nerve lemma:** Mathlib has no spectral sequences or Mayer–Vietoris
  machinery for simplicial complexes that would give the nerve lemma directly. The classical
  elementary proof uses acyclic carriers (and barycentric subdivision). The same tool also
  removes two limitations recorded earlier: cone acyclicity needed a minimal apex, and
  functoriality was only for inclusions/monotone maps. So it is the best next investment.
- **Oriented chains as `Finsupp`** (`K.facesOfDim n →₀ R`, over a ring `R`, in
  `ModuleCat R`), defined by transporting the normalized complex along degreewise isomorphisms.
  - **Alternative:** work categorically with the normalized complex (coproducts in a general
    category `C`) and phrase "carried by" as factoring through subcomplex inclusions, lifting
    via projectivity of `R`.
  - **Why:** carriers are about supports of individual chains, which `Finsupp.supported` models
    directly with a large existing API. The general-`C` route needs projectivity and much more
    degree bookkeeping. The `Finsupp` complex is also the natural basis for later explicit
    computations. Results are stated over `ModuleCat R` for a ring `R`, which covers fields
    (TDA) and `ℤ`.
- **Acyclicity is concrete** (`IsAcyclicIn R L M`: a vertex exists, and every reduced cycle of
  `L` supported on `M` bounds a chain supported on `M`), relative to an ambient `L` so that
  carriers never have to move chains between different complexes. For `M ≤ L` it agrees with
  vanishing reduced homology of `M`; both directions are proved.
- **The inductive constructions** carry their invariants in subtypes
  (`{f // IsGood n f}`), defined by structural recursion. Mathlib's `ChainComplex.mkHom` and
  `Homotopy.mkInductive` don't allow extra invariants in the recursion, so they could not be
  used. The homotopy is assembled with `Homotopy.nullHomotopy'`.
- **Cones with any apex are acyclic**, via the carrier `s ↦ Δ(s ∪ {v})`, which carries both the
  identity and the collapse to the apex. Only full simplices use the older, order-dependent
  extra-degeneracy result. This supersedes the "apex must be minimal" limitation for
  coefficients in `ModuleCat R`.

### Step 6c: barycentric subdivision and the nerve lemma (Claude)
- Branch `claude/step6-nerve-lemma`, stacked on step 6b.
- **Proof route: acyclic carriers between barycentric subdivisions** (Björner's proof).
  - **Alternatives:** Mayer–Vietoris induction on the number of cover elements (needs a natural
    comparison map with the nerve, which does not exist at chain level without subdivision); a
    double complex / spectral sequence argument (no usable infrastructure in Mathlib).
  - **Why:** `s ↦ {i | s ∈ U i}` reverses inclusions but preserves chains, so it becomes
    carrier-compatible after subdividing. Everything reduces to the acyclic carrier theorem,
    already in place.
- **Vertex type of `sd K` is `Colex (Finset ι)`**, not the face poset. Homology needs a linear
  order on vertices; colex is a linear order extending inclusion, so "largest/smallest element
  of a chain" can be taken with `max'`/`min'`. The existing order-theoretic `subdivision`
  (order complex of the face poset) is kept; relating the two is routine if ever needed.
- A `DecidableEq` instance diamond on `Colex (Finset ι)` (from `LinearOrder` vs. found by
  instance search, not reducibly equal) broke `Finset.mem_insert`. Worked around with
  `Finset.mem_insert_of_decidableEq`, which takes the instance by unification. Worth reporting
  upstream if it persists.
- **Carrier monotonicity now quantifies only over faces** (`s ∈ K → t ∈ K → s ⊆ t → …`).
  Previously any `s ⊆ t` was allowed, which failed for carriers that are only sensible on
  nonempty sets (like `S ↦ sd(⋂_{i : ⋃S ∈ U i} U i)`).
- **Hypotheses of the nerve lemma:** finite index type (`Fintype I`, so that
  `{i | s ∈ U i}` is a `Finset`), linear orders on `ι` and `I`, coefficients in a ring, and
  concrete acyclicity `IsAcyclicIn R (⋂_J U) (⋂_J U)` of nonempty intersections. A version
  with homological hypotheses is a thin wrapper (positive degrees via
  `exists_boundary_of_isZero_homology`, degree 0 via connectivity) and can be added when needed.
- The conclusion is an isomorphism of homology for each degree. The chain-level statement (a
  chain homotopy equivalence) is also available through `AcyclicCarrier.homotopyEquiv`.

### Step 6d: the persistent nerve lemma (Claude)
- Branch `claude/step6-persistent-nerve`, stacked on step 6c.
- **Route: naturality of each piece, then `NatIso.ofComponents`.** Proved, in order:
  naturality of the oriented-chain comparison for inclusions; naturality of the acyclic
  carrier isomorphism (`AcyclicCarrier.homologyIso_naturality`: if a carrier `Θ : K → L'`
  carries both `Φ` followed by `L ≤ L'` and `K ≤ K'` followed by `Φ'`, the square commutes,
  because both composites are chain maps carried by `Θ` and hence homotopic); naturality of
  subdivision invariance; `nerveLemma_naturality`; finally `persistentNerveLemma` in
  `TDA/PersistentNerveLemma.lean`.
  - **Alternative:** build the nerve isomorphism as a functor from a category of covered
    complexes. More general, but heavier and not needed for persistence.
- **Comparison carrier** for nested covers: `S ↦ (N(U')).barycentricSubdivisionAbove
  {i | ⋃S ∈ U i}`. It is a cone (acyclic), and contains both the image chain built from `U`
  and the one built from `U'`, since `{i | s ∈ U i} ⊆ {i | s ∈ U' i}`.
- **Filtered covers** are `U : T →o (I → PreAbstractSimplicialComplex ι)` (monotone in the
  pointwise order) with `U t i ≤ F t`, covering at each `t`, and acyclic intersections at each
  `t`. The index type `I` is fixed across the filtration; covers that grow new elements can be
  modelled by empty subcomplexes, which do not appear in the nerve.


## 2026-11-28

### Barcode structure theorem before discrete Morse theory (Mikael)
- Of the remaining step 6 options, do the barcode decomposition first, then discrete Morse theory.

### Barcodes stated with compatible bases (Claude)
- Branch `claude/project-thread-t5qbdo`, stacked on step 6d (persistent nerve lemma).
- **Statement:** `BarcodeDecomposition ι V` for `V : T ⥤ ModuleCat k` is a family of nonempty bars
  `bar i : Set T` plus, for each `t`, a basis of `V t` indexed by `{i // t ∈ bar i}`, such that
  structure maps send the basis vector of bar `i` to that of bar `i` if it is still alive and to `0`
  otherwise. Bars being intervals is a theorem (`ordConnected_bar`), not a field.
  - **Alternative:** an isomorphism `V ≅ ⨁ᵢ k[bar i]` in the functor category, with interval modules
    defined as functors.
  - **Why:** the basis form is the same data in coordinates, avoids biproducts of functors and the
    dependent `if` needed to define interval modules, and is what computations use. The categorical
    form can be derived later if needed.
- **Existence route: finite index, then discretization.** Over a finite linear order with
  finite-dimensional `V t`, by induction on total dimension: split off the bar `[b, d]` generated
  by a nonzero vector at the first nonzero index `b`, using the retraction `g ∘ (V t → V d)` for a
  functional `g` with `g(x_d) = 1`. Any `V` pulled back from such a module along a monotone
  `T → S` then decomposes (bars = preimages of closed intervals). Persistent homology of a finite
  filtration over any linear order factors through the finite chain `Set.range F`.
  - **Alternatives:** the graded `k[t]`-module / PID route (Zomorodian–Carlsson; Mathlib's PID
    structure theorem is ungraded, so the bars would be lost); Crawley-Boevey's theorem for all
    pointwise finite-dimensional modules over a linear order (much harder; bars can be any interval).
  - **Why:** short, elementary, and covers every finite filtration, including Rips and Čech over
    `ℝ≥0` and lower-star filtrations over `ℝ`. Crawley-Boevey can be added later for infinite inputs.
- **Uniqueness via the rank invariant**, over any linear order: the rank of `V s → V t` counts bars
  containing `s` and `t`; for finitely many intervals this determines the count of bars containing
  any nonempty `J`, and the multiplicities follow by Möbius inversion over the finite poset of bars.
  No Krull–Schmidt or endomorphism-ring argument is needed.
- `persistenceBarcode k F n` picks a decomposition by choice; `barcode_eq_persistenceBarcode`
  shows it does not matter which. The universe of the index type is `Type`.

### Discrete Morse theory: gradients as well-founded relations, inequalities by rank (Claude)
- Same branch, after the barcode work (this thread may only push to one branch, so both land in
  one PR, as separate commits).
- **Vector fields** are a `Finset` of pairs `(σ, τ)` with `σ ⊆ τ`, `|τ| = |σ| + 1`, and two pairs
  sharing any face equal. This keeps finite examples decidable.
- **Gradient = well-founded `V`-path step relation** (`IsGradient`), restricted to pairs of the
  same dimension. On a finite complex this is equivalent to "no closed `V`-path"
  (`isGradient_iff`).
  - **Alternative:** define gradients as vector fields of a discrete Morse function `f`.
  - **Why:** the acyclicity form is what proofs use (it gives a pair that no other pair steps to,
    i.e. a triangular order); Morse functions can be added later with the equivalence.
- **Morse inequalities via ranks**, not collapses. With `rₙ₊₁ = rank ∂ₙ₊₁` and `pₙ` pairs in
  dimension `n`: `βₙ = fₙ - rₙ - rₙ₊₁` and `fₙ = mₙ + pₙ₋₁ + pₙ`, so weak and strong inequalities
  both reduce to `pₙ ≤ rₙ₊₁`, which holds because the matrix of `∂` from tops to bottoms of the
  pairs is triangular with `±1` diagonal in a `V`-path order.
  - **Alternatives:** Forman's collapse theorem (needs homotopy/CW structure we don't have), or
    the algebraic Morse complex with a chain homotopy equivalence (longer).
  - **Why:** a page of linear algebra on top of the existing oriented chains. The Morse complex
    is the natural next step and would give `H(K) ≅ H(Morse complex)`.

## 2026-12-06

### The Morse complex via an abstract Morse reduction (Claude)
- Branch `claude/project-thread-yxzfen`, stacked on the discrete Morse branch (PR 14).
- **Two layers.** `Algebra/Homology/MorseReduction.lean` is pure homological algebra, for any
  preadditive category and any complex shape: a "critical part" with `incl`/`proj`
  (`incl ≫ proj = 𝟙`) and a partial inverse `h` of the differential (`h d h = h`, `h h = 0`,
  vanishing on and away from the critical part). Then `e = 𝟙 - (dh + hd)` is an idempotent chain
  map homotopic to `𝟙`, and if `e (𝟙 - incl proj) e = 0` the complex is homotopy equivalent to
  the "Morse complex" on the critical parts with differential `proj ∘ d ∘ e ∘ incl`
  (`fromMorse ≫ toMorse = 𝟙` on the nose). `Homology/MorseComplex.lean` builds this data from a
  gradient vector field on oriented chains.
  - **Alternatives:** (a) Forman's discrete flow `Φ = 𝟙 + ∂V + V∂` and its stabilization `Φ^∞`;
    (b) cancelling one pair at a time by induction on the number of pairs; (c) defining the
    boundary directly as a sum over gradient paths and proving `∂² = 0` and the equivalence by
    path combinatorics.
  - **Why:** the partial-inverse form needs no limits, no induction that changes the complex, and
    no path enumeration; all the gradient-specific content is one lemma (the matching matrix is
    invertible). The abstract layer is reusable (algebraic Morse theory on any based complex,
    cochains, cellular chains) and is a plausible Mathlib contribution on its own.
- **`h` is defined through the inverse of the matching matrix** `A` (boundary block from tops to
  bottoms of the pairs in one dimension). `A` is injective by the existing "minimal pair" argument
  and surjective by well-founded induction along forward `V`-paths (on a finite complex both
  directions of `V`-paths are well-founded); both work over any ring since the diagonal entries
  are `±1`. So results hold over `ℤ`, and torsion is preserved, not only over fields.
- **Morse differential**: first as `∂ - ∂ ∘ h ∘ ∂` between critical faces (`morseComplex_d_eq`),
  then in Forman's gradient-path form `∂ᴹ = proj ∘ (𝟙 + ∂V)^M ∘ ∂` for `M ≥ #pairs`
  (`morseComplex_d_eq_pathStep_pow`), with `V` Forman's vector field operator. Proof: `h ∂ V = V`
  gives `∂h = 𝟙 - (𝟙 + ∂V)^M + ∂h (𝟙 + ∂V)^M`, and the last term vanishes because `𝟙 + ∂V` acts
  on bottom coefficients by a matrix supported on `V`-path steps, nilpotent by acyclicity
  (a height function: the number of pairs reachable by a `V`-path strictly drops along a step).
  - **Alternative:** an explicit `Finset` sum over gradient paths (lists of pairs) with products
    of coefficients.
  - **Why:** the power form is the same sum, packaged; it is what one evaluates in practice, and
    `pathStep_single_bottomFace` / `pathStep_single_of_forall_ne` say exactly what one step does.
    An enumerated path-sum adds list bookkeeping without new content; can be added if needed.
- **Generalized `orientedBoundary_single_apply_eq_zero` from fields to rings** (in
  `MorseInequalities.lean`) and added `isUnit_orientedBoundary_single_apply`. Callers unchanged.
- **Consequences included:** `homologyIsoMorse` (`Hₙ(K; R) ≅ Hₙ(Morse)`),
  `isZero_homology_of_isEmpty` (no critical `n`-faces ⇒ `Hₙ = 0`), and `nat_card_critFace`
  (the Morse complex has rank `mₙ`).
- **Morse cochains by dualizing the homotopy equivalence** (`Homology/MorseCochains.lean`):
  simplicial chains `≃ₕ` normalized chains (Mathlib) `≅` oriented chains `≃ₕ` Morse complex, then
  `Hom(-, M)` via `HomotopyEquiv.op` and `Functor.mapHomotopyEquiv`. The Morse cochain complex is
  built exactly like `SSet.cochainComplexFunctor`, so `cohomologyIsoMorse` is stated against the
  existing `PreAbstractSimplicialComplex.cohomology` with no translation.
  - **Alternative:** a second `MorseReduction` directly on cochains (transpose of `h`).
  - **Why:** dualizing is a few lines and reuses everything; the transpose would duplicate the
    linear algebra.
  - **Not stacked on the cup product PR (#18)**, although the coordinator suggested it: this needs
    only `Cochains.lean`, which is already in the base, and this thread can only push to its own
    branch. Keeping PR 16 independent of #18 avoids coupling their merges. Compatibility with the
    cup product (e.g. a Morse-theoretic cup product) is future work.

### Stability theorem via Bauer–Lesnick induced matchings, over finite orders first (Claude)
- Branch `claude/project-thread-l5rz3h`, stacked on PR #14 (barcodes).
- **Proof route:** induced matchings (Bauer–Lesnick 2015). A morphism `f : M ⟶ N` factors as
  `M ↠ im f ↪ N`; bars are matched by death time across the injection and by birth time across
  the surjection, longest first within each group. Small kernel and cokernel bound how far the
  matched bars move.
  - **Alternatives:** the original interpolation proof (Chazal et al.), which needs a continuous
    family of modules between `M` and `N` and decompositions of all of them; a Hall's-theorem
    argument, whose Hall condition is hard to check from dimensions.
  - **Why:** the induced matching proof only needs dimension counts and a sorted matching, and
    it reuses the basis-style barcode decompositions of PR #14.
- **The core theorem is over a finite linear order** with an abstract shift `γ : T →o T`
  (`t ≤ γ t`). There every bar is `Icc b d`, every module decomposes (so `im f` does too, with no
  extra hypotheses), and births/deaths are honest minima/maxima.
- **Counting by subspaces:** bars containing `t` and ending at `d` are counted by
  `range(V t → V d) ⊓ ⋂_{u > d} ker(V d → V u)`; bars starting at `b` and alive at `t` by
  `dim range(V b → V t) - dim ⨆_{s < b} range(V s → V t)`. Both are computed once in the
  coordinates of a decomposition (`repr_map`), so the four inequalities needed are statements
  about subspaces, independent of decompositions.
- **Over `ℝ`, by discretization.** Restrict to a finite set `S` of endpoints (those of `N`
  shifted by `-ε`), with `γ s = max {c ∈ S | c ≤ s + 2ε}`. No endpoint lies in `(γ s, s + 2ε]`,
  so structure maps there are isomorphisms, which transfers kernel and cokernel triviality.
- **Bars of the form `[b, d)` are a hypothesis** of the `ℝ` theorem (`Set.IsIco`).
  - **Alternative:** arbitrary intervals with decorated endpoints, as in Bauer–Lesnick.
  - **Why:** all bars of persistent homology of finite filtrations by closed sublevel sets
    (lower-star, Rips, Čech) are of this form, and `isIco_bar_of_bijective` proves it from
    "changes only at finitely many values, right-continuously, and vanishes below them". The
    general case needs a finer discretization (cells and their endpoints), which can be added.
- **Bottleneck distance via erosions.** Bars `I`, `J` are `ε`-close when each one's
  `ε`-erosion `{t | t ± ε ∈ I}` lies in the other; a bar is short when its erosion is empty. For
  `[b, d)` bars this is the usual `|b - b'|, |d - d'| ≤ ε` and length `≤ 2ε`, but it needs no
  endpoints. Matchings are bi-unique relations (`Relator.BiUnique`) between index types; both
  distances are `ℝ≥0∞`-valued infima over `ε : ℝ≥0`.
- **Corollary done:** lower-star function stability (`bottleneckDist_lowerStar_le`). Not done:
  the isometry direction `d_I ≤ d_B`, and Rips stability under Gromov–Hausdorff perturbation
  (needs correspondences, and the Rips filtration is indexed by `ℝ≥0`, not `ℝ`).

### Isometry theorem `d_I = d_B` by explicit interleavings in barcode bases (Claude)
- `TDA/Isometry.lean`. Given an `ε`-matching, the interleaving `M t → N (t + ε)` sends the basis
  vector of a bar to that of its partner when the partner is alive at `t + ε`, else to `0`
  (`matchingMap`, via `Module.Basis.constr`).
  - **Alternative:** build interval modules and interleavings between single bars, then take
    direct sums. **Why not:** our modules are not literally direct sums of interval modules;
    a decomposition is a family of bases, so working in those bases avoids constructing the
    isomorphism to a direct sum.
- `interleavingOfRel` works over any preorder with shifts `α`, `β` and isolates four
  combinatorial conditions on the relation; the `ℝ` case only checks them for `[b, d)` bars.
- Pairs of matched bars that are both short are dropped from the relation: for them the
  endpoint estimates fail, and short bars may map to zero anyway.
- With `bottleneckDist_le_interleavingDist` this gives `interleavingDist_eq_bottleneckDist` for
  finitely many `[b, d)` bars.

### Rips stability via face filtrations and correspondences on a common index set (Claude)
- `TDA/RipsStability.lean`. Generalized the lower-star argument to **face filtrations**: a
  monotone `F : Finset ι → ℝ` filters `K` by `{s ∈ K | F s ≤ t}`. Interleaving, `[b, d)` bars and
  bottleneck stability are proved once for these. Lower-star (`F s = max f`) is an instance; the
  existing lower-star file was left as it is rather than refactored.
- **New `ℝ`-indexed `vietorisRipsFiltration p`**, the face filtration of `⊤` by
  `Metric.diam (p '' s)`. It is empty below `0` (no `if r < 0` case split needed, since a
  singleton has diameter `0`) and equals `vietorisRips p r` for `r ≥ 0`.
  - **Alternative:** reuse the `ℝ≥0`-indexed `ripsFiltration`. **Why not:** the stability
    theorem is over `ℝ`, and extending by `⊥` would need a case split everywhere.
- **Statement:** for `p : ι → X`, `q : ι → Y` (different spaces allowed) with
  `|d(p i, p j) - d(q i, q j)| ≤ δ`, `d_B ≤ δ`. Corollary: perturbing points by `≤ ε` gives
  `d_B ≤ 2ε`. This is Rips stability for a correspondence used as the index set, with the
  diameter convention (`VR(r)` = diameter `≤ r`), where the classical bound is `2 d_GH`.
- **Not done: the full Gromov–Hausdorff statement.** For finite `X`, `Y` and a correspondence
  `C ⊆ X × Y`, the Rips filtration of `C` (via the projection) has repeated points; one still
  needs that duplicating points does not change Rips persistent homology (the projection is a
  homotopy equivalence at every scale, by contiguity, naturally in `r`), and Mathlib's
  `GromovHausdorff.ghDist` is phrased via embeddings rather than correspondences.

### Cup product and persistent cohomology (Claude)
- Branch `claude/project-thread-z26sdv`, stacked on PR #14 (Mikael asked for roadmap items 1, 3
  and 4 of the post-#14 plan, with extra interest in the cochain side).
- **Cochains as functions on all simplices of a simplicial set.** The cup product, Leibniz rule,
  associativity, unit and naturality are proved for any `X : SSet` with cochains
  `X _⦋n⦌ → R`; complexes get them through `K.toSSet`.
  - **Alternatives:** functions on the faces of `K` (normalized cochains of a complex); defining
    the cup product on the existing categorical cochains `Hom(Cₙ(X; R), M)` of `Cochains.lean`.
  - **Why:** for a simplicial set the front and back faces are `X.map` of explicit maps in the
    simplex category, so every identity in the Leibniz rule is an equality of maps
    `Fin a → Fin b`, checked by `omega`. The face-level version would need bookkeeping of sorted
    vertex lists. The categorical cochains have no element-level description to multiply.
    The results are upstreamable to Mathlib, which has no cup product at all.
  - **Cost:** these are unnormalized cochains, so as modules they are much larger than face
    cochains (cohomology is the same). Normalized cochains can be added when computations need
    them.
- **Degrees in the cup product.** `SSet.cup (h : p + q = n) f g` takes the target degree with a
  proof, so the Leibniz rule and associativity are stated without casts between `X _⦋(p+1)+q⦌`
  and `X _⦋(p+q)+1⦌`.
- **`δ ∘ δ = 0` reused from Mathlib** via `alternatingCofaceMapComplex` of the cosimplicial module
  of cochains; this also provides `SSet.cochainCochainComplex` as a Mathlib cochain complex.
- **Cohomology as `cocycles ⧸ coboundaries` submodules** (`SSet.Cohomology`, capitalized to
  avoid the existing `SSet.cohomology` abelian group). The cup product descends by the Leibniz
  rule. Graded commutativity was added afterwards (next entry).
- **Universal coefficients over a field**, `Hⁿ(X; k) ≃ Hom_k(Hₙ(X; k), k)` naturally, against
  Mathlib's `SSet.homology`. The pairing is built categorically (`homologyι ≫ descOpcycles`) so
  that naturality is a short diagram chase; surjectivity extends functionals from cycles to
  chains, injectivity uses `range_dualMap_eq_dualAnnihilator_ker`.
- **Persistent cohomology is a persistence module over `Tᵒᵈ`** (not `Tᵒᵖ`), so the existing
  `BarcodeDecomposition` and its uniqueness theorem apply unchanged.
- **Same barcode, via pointwise duals.** `BarcodeDecomposition.dual` takes dual bases; combined
  with universal coefficients this proves persistent cohomology has the barcode of persistent
  homology. This is the pointwise `Hom_k(-, k)` duality of de Silva–Morozov–Vejdemo-Johansson; the
  global `Hom_{k[t]}(-, k[t])` duality is not formalized (the research question about the two
  dualities is being handled in a separate thread).

### Graded commutativity via the cup-1 product (Claude)
- Same branch and PR as the cup product (#18), since it completes the cohomology ring.
- **Steenrod's explicit cup-1 product** `SSet.cupOne`, with the coboundary formula
  `δ(f ⌣₁ g) = δf ⌣₁ g + (-1)ᵖ f ⌣₁ δg + (-1)^(p+q+1) (f ⌣ g - (-1)^(pq) g ⌣ f)`, which gives
  `SSet.Cohomology.cup_comm`.
  - **Alternatives:** acyclic models (needs a model-category style argument about natural chain
    maps on `C(X × X)` and Eilenberg–Zilber, none of which exists here); comparing `X` with its
    opposite simplicial set (needs a natural equivalence `H*(X) ≅ H*(Xᵒᵖ)`, itself a homotopy
    argument).
  - **Why:** a single explicit formula, proved by the same method as the Leibniz rule: every
    identity is an equality of maps in the simplex category checked by `omega`. It is also the
    start of the Steenrod squares if they are ever wanted.
- **Sign convention** `(-1)^((p - i)(q + 1))` for the `i`-th term, found and checked numerically
  (on random cochains of a simplex, all `p, q ≤ 3`) before the proof was written; with it the
  terms of `δf ⌣₁ g` match those of `δ(f ⌣₁ g)` without extra signs.
- **Natural-number indices.** The proof splits the faces of each term at bounds depending on the
  term (`k ≤ i`, `i < k ≤ i + q`, `k > i + q`). This is done with sums over `Finset.range` and
  face maps `SimplexCategory.δNat n k` indexed by `k : ℕ`, rather than `Fin` sums. The core
  identity is proved once for arbitrary functions on maps in the simplex category
  (`SSet.cupOne_core`), then specialised to cochains.

### Formalize the pointwise duality and the absolute/relative correspondence (Mikael)
- After the write-up on persistence dualities, Mikael asked for its formalization suggestions
  1–3 (cochains as the dual of chains; pointwise dual of persistence modules; the absolute/relative
  correspondence via the long exact sequence of the pair), and explicitly *not* to drift into
  homological algebra (Ext, global duals) or constructible sheaves.

### Items 1 and 2 left to the cup-product work (Claude)
- Cochains as the dual of chains, `Hⁿ ≅ Dual Hₙ` over a field, the pointwise dual of persistence
  modules and "persistent cohomology has the persistent-homology barcode" are all in PR 18
  (`SSet.chainsDualEquiv`, `SSet.cohomologyEquivDual`, `PersistenceModule.dual`,
  `BarcodeDecomposition.dual`, `barcode_persistentCohomology`). A parallel version written in this
  thread (a general `HomologicalComplex.dual` with `H(K.dual) ≅ Dual (H K)` via
  `Functor.PreservesHomology`) was dropped to avoid duplicate, clashing names.
  - **Alternative:** keep the general dual-complex lemma as a second proof of universal
    coefficients.
  - **Why:** same content, and Mikael asked not to drift into homological algebra.

### Absolute/relative as mortal ≅ nascent, with `H(A)` in place of the colimit (Claude)
- Following Bauer–Schmahl Thm. 6.2: `ker (Hₘ(F t) → Hₘ(A)) ≅ coker (Hₙ(A) → Hₙ(A, F t))` for
  `m + 1 = n`, natural in `t`, from exactness of the pair sequence and naturality of `δ`
  (proved from Mathlib's `HomologySequence.δ_naturality`).
  - **Alternative:** full lifespan functors (kernels/cokernels of unit and counit to constant
    (co)limits) and the barcode corollary.
  - **Why:** the module-level isomorphism is the actual theorem and needs no colimit API; the
    barcode bookkeeping (which bars a kernel keeps) is a separate, mechanical step left for later.

### Gromov–Hausdorff stability by a direct interleaving, not by duplicating points (Claude)
- This completes Rips stability in full Gromov–Hausdorff form. The plan recorded
  above was: list the points of a correspondence `C ⊆ X × Y`, apply the equal-index theorem, then
  remove the repeated points by a lemma that duplication does not change Rips persistence.
- **Done instead:** choose `f : ι → κ` and `g : κ → ι` inside the correspondence and show directly
  that they give a `δ`-interleaving (`vietorisRipsInterleavingOfBiTotal`).
  - **Why:** both routes need the same tool, that contiguous simplicial maps agree in homology.
    With it, the direct route is shorter and also covers infinite point clouds. The duplication
    lemma is the case `δ = 0`, so it is included too (`persistentHomologyVietorisRipsCompIso`).
- **Homology of arbitrary simplicial maps** (`SimplicialMap.homologyMap`) is defined by acyclic
  carriers on oriented chains.
  - **Alternative:** make `K ↦ K.toSSet` functorial. It uses the nerve of the vertex order, so
    only order-preserving maps act on it, and `f`, `g` above cannot be chosen monotone.
  - **Cost:** coefficients are a ring `R`, not an object of a general category, and the map is
    given by a choice, so it is used through its properties (`homologyMap_ofLE`,
    `homologyMap_comp`, `Contiguous.homologyMap_eq`) rather than by computing with it.
- **Correspondences are relations** `C : ι → κ → Prop` with Mathlib's `Relator.BiTotal`, on index
  types rather than on the spaces, so repeated points need no special treatment.
- **Mathlib's `ghDist` is attained**: `hausdorffDist_optimal` gives isometric copies realizing it,
  so the bound is exactly `2 * ghDist X Y`, with no `ε` left to remove. Mathlib has no
  characterization of `ghDist` by correspondences; only the direction needed here is proved
  (`GromovHausdorff.exists_biTotal_abs_dist_sub_dist_le`).
- **The factor 2** goes with the convention that `Rips(r)` has diameter `≤ r`.

## 2026-12-24

### Fill the gaps found in the review of the library (Mikael)
- After a walkthrough of the statements on `main`, Mikael chose to fill all ten gaps it lists, in
  the order now recorded in the README roadmap. Jung's theorem, Crawley-Boevey's theorem, singular
  homology as far as the nerve lemma for unions of balls needs it, and at least one more persistent
  nerve lemma are explicitly included.
- **The global duality over `k[t]` is now in scope**, reversing the earlier decision. `Ext` and
  constructible sheaves are welcome where they enrich the results and do not require building the
  whole theory first.

### Homology basics (Claude)
- **Mayer–Vietoris and excision are proved for pushout squares of simplicial sets**, then
  specialized to complexes.
  - **Alternative:** an elementary proof with oriented chains.
  - **Why:** `R ↦ ∐ R` preserves colimits, so the pushout of simplicial sets gives a pushout of
    chain complexes at once. This works for any abelian coefficient category, and the simplicial-set
    version can be reused for singular homology.
- **Vertex order.** The induced map of a simplicial map never used compatibility of the two orders,
  so the identity map compares two orders on the same vertices. Coefficients are therefore a ring,
  as in the carrier theorem.
- **Reduced homology is the homology of the augmented oriented complex** (Mathlib's
  `ChainComplex.augment`).
  - **Alternative:** the kernel of `Hₙ(K) → Hₙ(point)`.
  - **Why:** it gives the right answer for the empty complex and matches `IsReducedCycle`, which the
    carrier theorem uses.
- **The chain formula is stated for arbitrary tuples of vertices** (`orientedSimplex`), with sign
  given by `Tuple.sort`. The boundary formula for unsorted tuples is the only real computation.

### Metric properties of the distances (Claude)
- **Endpoints live in `EReal`** (`Set.leftEnd`, `Set.rightEnd`), and the comparison of erosion
  matchings with endpoint matchings is proved for all intervals, not only `[b, d)`.
  - **Why:** the general version is needed for stability with other interval types, and with extended
    reals infinite bars are not a special case.
- **The triangle inequality for `bottleneckDist` assumes that bars are intervals** (`OrdConnected`).
  It is false for arbitrary sets, because erosion does not add up for them. Barcode decompositions
  always satisfy it.
- **No `PseudoEMetricSpace` instance.** The objects are functors or families indexed by varying
  types, so an instance would need a bundled type of barcodes. The inequalities are what is used.

### Duality for barcodes, and `k[t]` (Claude)
- **The absolute/relative correspondence is stated with `t₀` and `t₁`, not with endpoints.** For a
  filtration with `F t₀ = ⊥` and `F t₁ = A`, bars that miss `t₁` move up one degree, and bars that
  contain `t₁` are replaced by their complements.
  - **Alternative:** "bounded" and "unbounded" bars, with births and deaths.
  - **Why:** it holds for every linear order and every type of interval, with no case distinctions.
- **It is proved from the long exact sequence and uniqueness of barcodes**, not by decomposing the
  filtered chain complex as in de Silva–Morozov–Vejdemo-Johansson. The general statements about
  exact sequences of persistence modules are in `Lifespan.lean`.
- **Relative cohomology is defined by `ChainComplex.HomCohomology`**, cohomology with coefficients
  in an object of any `R`-linear category. The same definition serves the `k[t]` side.
- **Persistence modules replace graded `k[t]`-modules.** `free k s` is `k[t]` with its generator in
  degree `s`, and `Hom_{k[t]}(V, k[t])` is the family `s ↦ Hom(V, free k s)`.
  - **Alternative:** Mathlib's graded modules over `Polynomial k`.
  - **Why:** it works for real parameters, reuses the functor category (which is already abelian and
    linear), and needs no translation between two notions of persistence module.
- **The dual of a filtration is relative cohomology of `F_{<s}`, with a strict inequality.** This is
  forced: a simplex born at `s` maps onto the generator of `free k s`. Half-open bars `[b, d)`
  become `(b, d]`.
- **`Ext` only for a single bar.** `Ext¹(k[b, d), free k s)` is computed with Mathlib's `Ext` and the
  long exact sequence. A full universal coefficient theorem over `k[t]` is not proved, because the
  barcode statement already follows from the duality theorem.

### One cohomology theory (Claude)
- **Both definitions stay, with a proved isomorphism.** `SSet.cohomology` (homology of a `Hom`
  complex, any coefficients) and `SSet.Cohomology` (functions on simplices, with cup product) are
  compared through `ChainComplex.HomCohomology`.
  - **Alternative:** remove one of them.
  - **Why:** each has uses the other does not: arbitrary coefficient categories and Mathlib's API
    on one side, explicit elements and products on the other.
- **Theorems for cohomology come from chain homotopy equivalences.** The homology proofs already
  construct chain maps and homotopies. These are now named definitions
  (`homotopyEquivBarycentricSubdivision`, `nerveHomotopyEquiv`, `Contiguous.homotopy`), and applying
  `Hom(-, R)` to them gives cohomology over every commutative ring.
  - **Alternative:** dualize the homology isomorphisms, which only works over a field.

### Stability for all kinds of bars (Claude)
- **The `[b, d)` assumption is dropped from the stability and isometry theorems**, rather than
  proved separately for other kinds of bars. Bars are intervals of any kind; the number of bars is
  still finite.
  - **Alternative 1:** replace every bar by the half-open bar with the same endpoints, at distance
    `0`, and use the triangle inequality. Shorter, but it only gives the statement for distances,
    not "an `ε`-interleaving gives an `ε`-matching", and needs special treatment of one-point bars.
  - **Alternative 2:** decorated endpoints (Chazal–de Silva–Glisse–Oudot). Our erosions already
    encode the decorations.
  - **Why:** the proof is no longer than before. The finite set over which the induced matching
    theorem is applied is now built from sample points in the cells cut out by the bars, and
    includes a witness for every condition that could fail. The isometry direction became shorter,
    since it never mentions endpoints.
- **`IsIco` stays**, for the theorems that say which filtrations have `[b, d)` bars and for
  "barcodes at distance `0` are equal", which is false without a convention on endpoints.

### Čech stability, Jung's theorem, cohomology stability (Claude)
- **Jung's theorem is proved by maximizing the variance** `∑ wᵢ ‖pᵢ - z‖²` over weights `w`, not by
  studying the smallest enclosing ball.
  - **Why:** the simplex of weights is compact, so the maximum exists in any inner product space,
    and the estimate needs only Cauchy–Schwarz. The usual proof needs existence of the smallest
    ball and a separation argument to show that its center is in the convex hull.
  - Helly's theorem (in Mathlib) reduces `d`-dimensional clouds to `d + 1` points.
  - The equality case (regular simplices) is not proved.
- **Čech and Rips barcodes are compared on a logarithmic scale**, with the error split evenly over
  the two inclusions, which gives `(log ϑ) / 2`.
  - **Alternative:** a notion of multiplicative interleaving distance. It would duplicate the
    additive theory; substituting `r = eᵗ` reuses it.
- **Persistent cohomology is compared after negating the parameter** (`PersistenceModule.negate`),
  so that both sides are modules over `ℝ`. The barcode statements also hold without negating.

### Collapses, discrete Morse functions, Morse theory for filtrations (Claude)
- **`K` collapses to `L` if and only if `K` has a gradient whose critical faces are exactly the
  faces of `L`.** Collapses are defined as sequences of elementary collapses, and this theorem is
  the bridge to gradients.
  - **Alternative:** define collapses by gradients. Shorter, but then the usual definition would be
    missing, and it is the one to use for constructing collapses by hand.
- **Discrete Morse functions take values in any linear order**, not only in `ℝ`, and are defined on
  all finite sets, with conditions only on faces.
- **The homology of a collapse comes from acyclic carriers, not from the Morse complex.** A free
  face and its coface have acyclic carriers, so the inclusion is a chain homotopy equivalence over
  every ring, which also covers cohomology.
- **The filtered Morse complex requires that the two faces of each pair appear at the same time**
  (`DiscreteVectorField.IsCompatible`). This is the hypothesis of Mischaikow and Nanda. Without it,
  bars between the two times would be lost.
  - Naturality is stated abstractly (`MorseReduction.Compat`): if the data of two reductions commute
    with a chain map, so do the Morse complexes and the homotopy equivalences.

### Verified computation (Claude)
- **The algorithm's output is checked, not trusted.** `FaceList.reduction` is the usual column
  reduction. The theorems hold for every output that satisfies a decidable condition
  (`FaceList.IsReduction`).
  - **Alternative:** prove that the algorithm always produces such an output. That would turn
    "if the check passes" into "always", but every concrete result needs an evaluation anyway. It
    remains open, and is stated as such in the docstring.
  - **Why:** the check also accepts results computed elsewhere, and the algorithm can be made faster
    without touching the proofs.
- **Evaluation by the kernel (`decide +kernel`), not by `native_decide`.** The latter would add an
  axiom that says that the compiler is correct. The seven-vertex torus (42 faces) takes a few
  seconds. Complexes with many hundreds of faces will need better data structures.
- **Chains live in one ambient module `Finset ι →₀ R`** for these proofs, instead of one module for
  each complex. A chain then does not change when the complex grows, and "the same cycle" makes sense
  along a filtration.
- **Examples are a part of the library** (`MathlibSimplicial/Examples/`), so CI checks them.

### Crawley-Boevey's theorem (Claude)
- **A direct proof: split off one bar, then use Zorn's lemma on pairs of a set of bars and a
  complement.**
  - **Alternative 1:** Crawley-Boevey's original proof by functorial filtrations. It needs a
    countability condition on the order for the inverse limits, and much counting of subquotients.
  - **Alternative 2:** Botnan and Crawley-Boevey: first decompose into indecomposables with local
    endomorphism rings, then classify these. More general (any small category), but it needs a theory
    of indecomposable modules.
  - **Why:** inverse limits of finite-dimensional spaces can be replaced by direct limits of the
    duals, for which extending functionals is elementary. No condition on the order is needed.
- **The existing definition of a barcode decomposition is used unchanged**: it already allowed
  infinitely many bars. Uniqueness for infinite barcodes is stated as a bijection between the index
  sets that preserves bars, since `BarcodeDecomposition.barcode` is a multiset only for finitely many
  bars.
- **Stability for infinite barcodes is not included.** It would need an infinite version of the
  matching argument.

### Singular homology and more nerve lemmas (Claude)
- **One nerve lemma for chain complexes with a basis whose elements are labelled by a cover**
  (`ChainComplex.NerveLabelling`), applied both to simplicial and to singular chains.
  - **Alternative 1:** the double complex of a cover and its two filtrations. That is the standard
    proof, but it needs spectral sequences or a hand-made comparison, and naturality is extra work.
  - **Alternative 2:** the topological nerve theorem (a homotopy equivalence), using homotopy
    colimits or partitions of unity. Much more topology than the homology statement needs.
  - **Why:** acyclic carriers were already the method for the first nerve lemma, and naturality,
    which persistence needs, comes out of the same argument.
- **Acyclic carriers are redone for complexes with a basis, with acyclicity only up to a degree**
  (`Algebra/Homology/CarriedMaps.lean`). The first version, for oriented chains, stays as it is,
  because it gives chain homotopy equivalences and not only maps on homology.
- **Intersections are required to be acyclic up to the same degree `n`, however many sets are
  intersected.** Björner's theorem only asks intersections of `t` sets to be `(n - t + 1)`-connected.
  The sharper form does not follow from this proof, since vertices of the subdivided nerve can be
  intersections of many sets. It is not proved here, and the docstrings say so.
- **The small simplices theorem is proved with affine chains as finitely supported functions on
  tuples of points**, not with Mathlib's simplicial set of affine simplices (`ConvexSpace.toSSet`),
  which is meant for the same purpose.
  - **Why:** the subdivision and its homotopy are then recursive definitions on modules with a basis,
    and no universe or category bookkeeping is needed. If Mathlib gets its own subdivision operator,
    `SingularHomology/Subdivision.lean` should be replaced by it.
- **Covers are point-finite, not finite.** The label of a simplex has to be a finite set.
- **Unions of balls are stated for open balls**, where the isomorphism with the open-ball Čech
  filtration is exact at every scale. For the closed balls of `cech` the persistence modules have
  distance `0`. An isomorphism for closed balls at each scale is not proved: the small simplices
  theorem needs open sets.
- **The ambient space is a normed space**, so that balls are convex. In a general metric space the
  statement is false.

## 2026-12-27

### Publish as a standalone library (Mikael, from Claude's recommendation)
- **Alternatives:** submit the library to Mathlib, or merge it into an AI-written library such as Tau
  Ceti.
- **Why:** Mathlib requires authors to understand and defend all AI-written code without AI help, and
  its pull requests are small; this library is about 23,000 lines. Small pieces can still go to
  Mathlib later, if Mikael writes them.

### Release v0.1.0 (Claude)
- **Mathlib `v4.37.1`**, the newest stable release; `v4.38.0` was a release candidate.
- **Subtype projections are written `.val` and `.property`** throughout, since Mathlib's new
  `numericProjections` linter rejects `.1` and `.2`. Switching the linter off was the alternative; we
  follow Mathlib style instead. Subtypes in the module docstrings and older entries here may still
  use the numeric form.
- **AI authorship is stated** in the README, the citation file and the `Authors:` line of every file.
  Claude is named as having written the code, not listed as an author, because an author has to be
  able to take responsibility for the work.
- **The README leads with results and with what is not proved.** The file list moved to
  `docs/contents.md` and the roadmap to `docs/roadmap.md`.
- **Version numbers are the library's own** (`v0.1.0`), not Mathlib's; `lean-toolchain` and the
  changelog give the matching Mathlib version.

### Barcodes over `ℝ≥0` and over `ℝ` (Claude)
- **Both versions of the Rips and Čech filtrations stay, with a theorem that their barcodes agree**
  (`TDA/RealFiltrations.lean`).
  - **Alternative:** remove the versions indexed by `ℝ≥0`.
  - **Why:** the `ℝ≥0` versions are the natural input for computations, and stability needs `ℝ`,
    where shifts go both ways. The proof only uses that the filtration is empty outside the range of
    a monotone map, so it is stated for any such map.
- **The square example now has a stability statement** (`square_barcode_one_stable`), which checks
  that the computation and the stability theorems fit together.
