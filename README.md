# mathlib-simplicial

Simplicial homology, cohomology and persistent homology of abstract simplicial complexes in Lean 4,
built on [Mathlib](https://github.com/leanprover-community/mathlib4). The focus is applied and
combinatorial topology, topological data analysis in particular.

> **This library was written with AI.** Nearly all of the Lean code and documentation was written by
> Claude, Anthropic's AI model, under the direction of Mikael Vejdemo-Johansson. See
> [How this was written](#how-this-was-written) for what has and has not been checked.

## Main results

Names are given without the namespace `PreAbstractSimplicialComplex` where it applies. Files are
under `MathlibSimplicial/`.

**Stability of persistence**

* **Algebraic stability and the isometry theorem.** For persistence modules over `ℝ` with finite
  barcodes, the interleaving distance equals the bottleneck distance, for bars of any kind (open,
  closed or unbounded at either end). The proof goes through Bauer and Lesnick's induced matchings.
  `BarcodeDecomposition.interleavingDist_eq_bottleneckDist` in `TDA/Isometry.lean`.
* **Gromov–Hausdorff stability.** The Vietoris–Rips barcodes of finite metric spaces `X` and `Y` are
  within bottleneck distance `2 * d_GH(X, Y)`.
  `bottleneckDist_vietorisRips_le_ghDist` in `TDA/GromovHausdorff.lean`.
* **Čech stability** for the Hausdorff distance (`TDA/CechStability.lean`), **lower-star stability**
  (`TDA/FunctionStability.lean`), and the comparison of Čech and Rips barcodes with the constant from
  Jung's theorem (`TDA/CechRips.lean`).

**Discrete Morse theory**

* **The Morse complex.** The simplicial chains of a finite complex are chain homotopy equivalent to
  the Morse complex of any gradient vector field, over any ring, with Forman's gradient path formula
  for the differential. `DiscreteVectorField.morseHomotopyEquiv` in
  `AlgebraicTopology/SimplicialComplex/Homology/MorseComplex.lean`.
* The weak and strong **Morse inequalities**, the correspondence between **collapses** and gradients,
  and **persistent homology computed from the critical faces** of a filtration
  (`TDA/PersistentMorse.lean`).

**Duality in persistence**

* **Persistent cohomology** has the same barcode as persistent homology
  (`TDA/PersistentCohomology.lean`).
* For a finite complex filtered from the empty complex, the **absolute and relative barcodes
  determine each other** (`TDA/RelativeBarcode.lean`), and relative cohomology is described by maps
  into `k[t]` (`TDA/GlobalDuality.lean`).

**Foundations of persistence**

* **Crawley-Boevey's theorem**: every pointwise finite-dimensional persistence module over a linear
  order has a barcode, possibly infinite, and it is unique (`TDA/CrawleyBoevey.lean`).
* **Nerve lemmas** for covers of complexes, for filtered covers, and for open covers of topological
  spaces. The persistent homology of a union of open balls in a normed space is that of the open
  Čech filtration (`TDA/NerveLemma.lean`, `TDA/UnionOfBalls.lean`).
* **Checked computation**: an implementation of the persistence algorithm whose output is verified
  inside Lean, with the torus, the projective plane over two fields, and the Rips barcode of a square
  as examples (`TDA/Computation.lean`, `Examples/Computation.lean`), and the stability
  theorems apply to the computed Rips barcodes (`TDA/RealFiltrations.lean`).

Underneath is the basic theory: links, joins, cones, clique and order complexes, the simplicial set
of a complex, Mayer–Vietoris, excision, reduced homology, barycentric subdivision, and the cup
product with graded commutativity. [`docs/contents.md`](docs/contents.md) lists every file.

## What is not proved

* **Stability needs finitely many bars.** The inequality `d_B ≤ d_I`, and so the isometry theorem, is
  proved for finite barcodes only. The barcodes from Crawley-Boevey's theorem can be infinite.
* **No comparison with geometric realization.** The homology of a complex `K` is the homology of its
  simplicial set. It is not proved to agree with the singular homology of the geometric realization
  of `K`.
* **The nerve lemmas are statements about homology**, not homotopy equivalences of spaces.
* **For closed balls**, the persistent homology of the union and the closed Čech filtration are shown
  to be at interleaving distance `0`, not to be isomorphic at each scale.
* **The persistence algorithm is checked, not verified in advance.** Each output is tested, and a
  theorem says that an output which passes is correct. That the algorithm always produces an output
  that passes is not proved.

## Using the library

You need [elan](https://github.com/leanprover/elan), the Lean version manager. To depend on this
library, add the following to your `lakefile.toml`, and use the same Lean version as this library
(see [`lean-toolchain`](lean-toolchain)):

```toml
[[require]]
name = "MathlibSimplicial"
git = "https://github.com/michiexile/mathlib-simplicial"
rev = "v0.1.0"
```

Then `import MathlibSimplicial`, or a single file such as `import MathlibSimplicial.TDA.Isometry`.

To build the library itself:

```sh
git clone https://github.com/michiexile/mathlib-simplicial
cd mathlib-simplicial
lake exe cache get   # download prebuilt Mathlib; without this, Mathlib is compiled from source
lake build
```

To move to a newer Mathlib, change `rev` in `lakefile.toml` and the version in `lean-toolchain`
to the same new tag, then run `lake update` and `lake exe cache get`.

New to Lean? [`docs/lean-intro.md`](docs/lean-intro.md) is an introduction to reading Lean 4 and
Mathlib that uses this library's own definitions and proofs as examples.

## How this was written

* **Who did what.** Mikael Vejdemo-Johansson set the goals, scope and priorities. Claude wrote nearly
  all of the Lean code, proofs and documentation, using Claude Code, and made most of the design
  decisions. [`docs/decision-log.md`](docs/decision-log.md) records the major decisions, with
  alternatives and reasons, and says who made each one.
* **What is checked.** Lean's kernel checks every proof. There is no `sorry`, and every declaration
  depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
* **What is not checked.** Lean cannot tell whether a definition or a theorem statement says what it
  is meant to say. The definitions and statements have not had a systematic review by a human
  expert. Read the statements you rely on, and please open an issue if one looks wrong.

## Contributing and background

[`docs/roadmap.md`](docs/roadmap.md) describes what has been done and in what order. The code follows
Mathlib's conventions, and its files mirror Mathlib's directory structure.

To cite the library, use the entry in [`CITATION.cff`](CITATION.cff) (GitHub shows it under "Cite
this repository"), with the version you used.

## Relation to the Cunningham–Zach–Friedl library

[not-gary/pachner](https://github.com/not-gary/pachner) (Cunningham, Zach, Friedl,
*Formalizing Abstract Simplicial Complexes & Stellar Subdivisions in Lean*, ITP 2026) has about
14,000 lines of complex-level API: links, stars, cones, joins, simplicial maps, stellar
subdivisions. We build on its ideas, but do not use it as a Lake dependency, because:

* it is pinned to Lean 4.21 and a mid-2025 Mathlib, which predates Mathlib's simplicial-set
  homology that this library needs; and
* it defines its own top-level `AbstractSimplicialComplex`, which clashes with the one Mathlib
  has since added.

Its definition (nonempty faces, downward closed, vertex set a subset of the vertex type) is the
same as Mathlib's `PreAbstractSimplicialComplex`, so results carry over with modest changes. So far
we have restated its definitions with new proofs, and the module docstrings cite the original files.

## License

Apache 2.0, see `LICENSE`: the same license as Mathlib, so files can be upstreamed unchanged.
