# Reading Lean: a guide to this repository

This is an introduction to Lean 4 and Mathlib for a mathematician who wants to read the code in
this repository. It assumes you know the mathematics (simplicial complexes, posets, lattices,
categories) and no Lean at all. Every example is taken from the repository, mostly from
`Faces.lean`, `Simplex.lean`, `SimplicialMap.lean` and `Cone.lean` under
`MathlibSimplicial/AlgebraicTopology/SimplicialComplex/`, and from the Mathlib file they build on.

The aim is reading fluency, not writing fluency. Section 10 points to the standard resources for
going further.

## 1. The one idea you need first

Lean is a typed functional programming language whose type system is strong enough to express
mathematical statements. The single idea that makes everything else readable is:

> **A statement is a type, and a proof of the statement is a term of that type.**

So `theorem foo : P := p` says "`p` is a proof of `P`", in exactly the same syntax as
`def two : ℕ := 2` says "`2` is a natural number". Lean checks a proof the same way it checks
that a program is well typed. There is no separate proof language underneath; tactic proofs
(Section 7) are scripts that *build* such a term for you.

Some consequences you will see everywhere:

| Mathematics | Lean | What the proof term is |
|---|---|---|
| `P ⟹ Q` | `P → Q` | a function turning proofs of `P` into proofs of `Q` |
| `∀ x ∈ A, P x` | `∀ x, x ∈ A → P x` | a function taking `x` and a proof of `x ∈ A` |
| `P ∧ Q` | `P ∧ Q` | a pair `⟨hp, hq⟩` |
| `P ∨ Q` | `P ∨ Q` | either `.inl hp` or `.inr hq` |
| `∃ x, P x` | `∃ x, P x` | a pair `⟨x, hx⟩` of a witness and a proof |
| `P ⟺ Q` | `P ↔ Q` | a pair of functions `⟨fun hp ↦ …, fun hq ↦ …⟩` |
| `¬P` | `¬P` | a function `P → False` |

Statements live in a special universe called `Prop`. Data (numbers, sets, complexes) lives in
`Type`. Mathlib uses classical logic freely, so excluded middle and choice are available whenever a
proof wants them.

By convention, names of hypotheses start with `h`: `hs : s ∈ K` is read "`hs` is a proof that `s`
is a face of `K`". When you see `K.nonempty_of_mem hs`, read it as "apply the lemma
`nonempty_of_mem` to the proof `hs`", which produces a proof that `s` is nonempty.

## 2. Anatomy of a file

Here is the top of `Faces.lean`, lightly abridged:

```lean
/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson
-/
module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Fintype.Powerset

/-!
# Faces, vertices, facets and the f-vector of an abstract simplicial complex
...
## Main declarations

* `PreAbstractSimplicialComplex.vertices K`: the `v` with `{v} ∈ K`.
...
-/

@[expose] public section

open Finset

variable {ι : Type*}

namespace PreAbstractSimplicialComplex
...
end PreAbstractSimplicialComplex
```

Line by line:

* `/- … -/` is a comment. `/-! … -/` is a *module docstring* (the prose description of the file)
  and `/-- … -/` just before a declaration is that declaration's docstring. Both are Markdown and
  show up in the generated documentation and on hover in the editor.
* `module` and `public import` belong to Lean's newer *module system*. A file only sees what it
  imports. `public import` re-exports the import to anyone who imports this file.
* `public section` makes the declarations that follow visible to other files. `@[expose]`
  additionally exports the *bodies* of definitions, not just their types. We need that because a
  proof like `by decide` (Section 7) has to unfold our definitions to compute with them. You can
  skip these lines when reading; they do not change the mathematics.
* `open Finset` lets us write `card_le_card` instead of `Finset.card_le_card`.
* `variable {ι : Type*}` declares a variable that is silently added as an argument to every
  declaration below that uses it. Read it as "throughout, let `ι` be a type". `Type*` means "a type
  in any universe" (Section 9).
* `namespace PreAbstractSimplicialComplex … end` prefixes every name declared inside, so `def
  vertices` really defines `PreAbstractSimplicialComplex.vertices`.

Mathlib files follow a fixed rhythm after this: a `def` with a docstring, then a `@[simp]` lemma
saying what membership in it means, then the API lemmas. Once you know the rhythm you can skim.

## 3. Types, sets and finsets

This is the main conceptual shift from set theory. In Lean, **every object has exactly one type**,
and "`x` has type `α`", written `x : α`, is not a proposition you can prove or negate. It is a
fact the checker knows, like the grammar of a sentence. Sets are a separate thing built on top:

* `ι : Type*` is a **type**: the ambient universe of possible vertices. Think of it as the
  "vertex alphabet". In examples it is `Fin 3 = {0, 1, 2}`, or `ℕ`, or the points of a data set.
* `Set ι` is the type of **subsets** of `ι`. A set is a predicate: `Set ι` is by definition
  `ι → Prop`, and `v ∈ S` means `S v` holds. Sets can be infinite and membership need not be
  computable.
* `Finset ι` is the type of **finite subsets** of `ι`, implemented as duplicate-free lists up to
  permutation. Finsets carry real data, so you can compute with them: `s.card`, `s.image f`,
  `s.filter p`, sums `∑ x ∈ s, f x`.

A face of a simplicial complex is a `Finset ι` and the collection of faces is a
`Set (Finset ι)`. A complex can have infinitely many faces, but each face is finite.

When a finset must be viewed as a set, Lean inserts a *coercion* `(s : Set ι)`, printed `↑s`. You
see this in `vertices_eq_iUnion`:

```lean
theorem vertices_eq_iUnion : K.vertices = ⋃ s ∈ K, (s : Set ι) := by
```

The opposite direction, turning a set `S : Set ι` into a type, also exists: the *subtype* `↥S`
whose elements are pairs of an `x : ι` and a proof `x ∈ S`. It appears less often here.

**Why `PreAbstractSimplicialComplex`?** A complex on `ι` need not use every element of `ι` as a
vertex. A subcomplex, a link, or one stage of a filtration lives on the same `ι` as the big complex
but has fewer vertices. Mathlib's `PreAbstractSimplicialComplex ι` allows this; its
`AbstractSimplicialComplex ι` insists that every `{v}` be a face. This repository builds on the
former, and `vertices K : Set ι` records which elements are actually used.

**Decidability.** Since Mathlib is classical, every proposition is true or false. But a
*computation* such as `s.filter p` (the elements of `s` satisfying `p`) needs an algorithm that
decides `p`. Such an algorithm is supplied by an instance (Section 5) of `Decidable p` or
`DecidablePred p`, and `DecidableEq ι` decides equality of vertices, which `Finset.image` needs to
remove duplicates. You will see these as extra arguments in square brackets:

```lean
variable [Fintype ι] [DecidablePred (· ∈ K)]
```

reads "assume `ι` is finite and membership in `K` is decidable". The `·` is a placeholder:
`(· ∈ K)` is the function `fun s ↦ s ∈ K`. In proofs where decidability only gets in the way, the
tactic `classical` provides it for everything (see `mapsTo_vertices` in `SimplicialMap.lean`).

## 4. Structures: how a complex is defined

Here is Mathlib's definition (`Mathlib/AlgebraicTopology/SimplicialComplex/Basic.lean`):

```lean
@[ext]
structure PreAbstractSimplicialComplex where
  /-- the faces of this simplicial complex: currently, given by their spanning vertices -/
  faces : Set (Finset ι)
  /-- Faces are nonempty and downward closed: a non-empty subset of its spanning vertices spans
  another face. -/
  isRelLowerSet_faces : IsRelLowerSet faces Finset.Nonempty
```

A `structure` is a record type with named fields. A complex is a pair: a family of finsets, and a
**proof** that the family is a lower set relative to "nonempty". Proofs are terms (Section 1), so
they can be stored in a record like any data. Unfolded, `IsRelLowerSet faces Finset.Nonempty`
says

```lean
∀ ⦃s⦄, s ∈ faces → s.Nonempty ∧ ∀ ⦃t⦄, t ≤ s → t.Nonempty → t ∈ faces
```

(for finsets, `t ≤ s` means `t ⊆ s`). So faces are nonempty, and nonempty subsets of faces are
faces: the usual definition, with the empty face excluded.

**Projections.** If `K : PreAbstractSimplicialComplex ι` then `K.faces` and `K.isRelLowerSet_faces`
are its fields. Applying the second to a proof `hs : s ∈ K` gives a conjunction, and `.1`, `.2`
take its two halves. That is exactly how `Faces.lean` begins its API:

```lean
/-- Every face is nonempty. -/
theorem nonempty_of_mem (hs : s ∈ K) : s.Nonempty :=
  (K.isRelLowerSet_faces hs).1

/-- Faces are downward closed: a nonempty subset of a face is a face. -/
theorem mem_of_subset (hs : s ∈ K) (hts : t ⊆ s) (ht : t.Nonempty) : t ∈ K :=
  (K.isRelLowerSet_faces hs).2 hts ht
```

These two lemmas exist so that nothing later has to mention `IsRelLowerSet` again. Wrapping a raw
definition in a few well-named lemmas like this is standard Mathlib practice.

**Building a structure.** To define a complex you give both fields, with `where`:

```lean
/-- The full simplex on a finset `s`: every nonempty subset of `s` is a face. -/
def simplex (s : Finset ι) : PreAbstractSimplicialComplex ι where
  faces := {t | t.Nonempty ∧ t ⊆ s}
  isRelLowerSet_faces := fun _ ht ↦ ⟨ht.1, fun _ hut hu ↦ ⟨hu, hut.trans ht.2⟩⟩
```

The second field is a proof written as a term. Read it against the unfolded statement above:
given a face `t` (the `_`, whose name we don't need) with `ht : t.Nonempty ∧ t ⊆ s`, we return the
pair consisting of `ht.1` (it is nonempty) and a function which, given `u` with `hut : u ⊆ t` and
`hu : u.Nonempty`, returns `⟨hu, hut.trans ht.2⟩`: `u` is nonempty, and `u ⊆ t ⊆ s` by
transitivity. Here `fun x ↦ e` is a lambda, `⟨a, b⟩` is the *anonymous constructor* (it builds
whatever structure the expected type calls for, here an `∧`), and `hut.trans ht.2` is
`Finset.Subset.trans hut ht.2` written with dot notation (Section 6).

**Extending a structure.** `AbstractSimplicialComplex` adds one field:

```lean
structure AbstractSimplicialComplex extends PreAbstractSimplicialComplex ι where
  /-- every singleton is a face -/
  singleton_mem : ∀ v : ι, {v} ∈ faces
```

`extends` creates the projection `K.toPreAbstractSimplicialComplex`, which is how this repository
transports its results to `AbstractSimplicialComplex`.

**Our own structure.** Simplicial maps are a structure too (`SimplicialMap.lean`):

```lean
structure SimplicialMap (K : PreAbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex κ)
    where
  /-- The underlying function on vertices. -/
  toFun : ι → κ
  /-- The image of every face is a face. -/
  map_mem' : ∀ ⦃s : Finset ι⦄, s ∈ K → ∃ t ∈ L, (t : Set κ) = toFun '' s

infixr:25 " →ˢ " => SimplicialMap
```

`f '' s` is the image of a set under a function. The last line declares notation, so
`K →ˢ L` means `SimplicialMap K L`. The prime in `map_mem'` is a Mathlib convention: the field is
stated in an awkward raw form, and the unprimed lemma `image_mem` restates it in the form people
actually use. The file's docstring explains why the raw form avoids `Finset.image` (it would need
`DecidableEq κ`).

## 5. Typeclasses: where `∈`, `≤`, `⊤` and function application come from

Nothing in the structure above says what `s ∈ K` or `K ≤ L` mean. Those come from **instances**
of **typeclasses**. A typeclass is a structure describing some kind of extra structure (an order,
a group law, a way to coerce), and an instance is a registered element of it, which Lean finds
automatically whenever it needs one. It plays the role of the phrase "equipped with its usual
structure" in a paper.

Mathlib's file declares, for instance,

```lean
instance : SetLike (PreAbstractSimplicialComplex ι) (Finset ι) where
  coe K := K.faces
  coe_injective K _ _ := by
    cases K
    congr
```

`SetLike A B` says "an element of `A` can be viewed as a set of `B`s, faithfully". From this one
instance you get the notation `s ∈ K` (meaning `s ∈ K.faces`), the coercion `(K : Set (Finset ι))`,
and a stock of general lemmas. That is why this repository writes `s ∈ K` and not `s ∈ K.faces`,
and why the first lemma in `Faces.lean` can be proved by `Iff.rfl`:

```lean
theorem mem_faces : s ∈ K.faces ↔ s ∈ K := Iff.rfl
```

`Iff.rfl` proves `P ↔ P`. Lean accepts it here because the two sides become *the same term* after
unfolding definitions, which is called *definitional equality*. You will see `Iff.rfl` and `rfl`
used throughout as proofs that something is true by definition.

The same file then supplies `LE`, `PartialOrder`, `Top`, `Bot`, `Min`, `Max`, and finally a
`CompleteLattice` instance. So `K ≤ L` means "every face of `K` is a face of `L`" (subcomplex),
`⊤` is the full simplex on all of `ι`, `⊥` is the empty complex, and every lemma Mathlib has ever
proved about complete lattices applies to complexes. Our `Faces.lean` adds one instance of its own:

```lean
instance decidableMemTop : DecidablePred (· ∈ (⊤ : PreAbstractSimplicialComplex ι)) :=
  fun s ↦ decidable_of_iff s.Nonempty mem_top.symm
```

It says membership in `⊤` is decidable because it is equivalent to nonemptiness, which is. With it,
the sanity checks at the end of the file can be evaluated:

```lean
example : (⊤ : PreAbstractSimplicialComplex (Fin 3)).eulerChar = 1 := by decide
```

`example` is an anonymous theorem, used for tests. `(⊤ : PreAbstractSimplicialComplex (Fin 3))`
is a *type ascription*: it tells Lean which `⊤` is meant.

For simplicial maps we provide a `FunLike` instance:

```lean
instance : FunLike (K →ˢ L) ι κ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr
```

This lets us write `f v` for a simplicial map `f` applied to a vertex `v`, and it makes two maps
equal when their functions are. Lean inserts the coercion automatically; when it is displayed it
appears as `⇑f`, as in `theorem coe_comp : ⇑(g.comp f) = g ∘ f`. Mathlib's group homomorphisms
`→*` and linear maps `→ₗ` are bundled the same way.

Finally, `SimplicialMap.lean` ends with a category:

```lean
instance : Category SimplicialComplexCat.{u} where
  Hom X Y := X.K.toPreAbstractSimplicialComplex →ˢ Y.K.toPreAbstractSimplicialComplex
  id X := SimplicialMap.id _
  comp f g := g.comp f
```

Note `comp f g := g.comp f`: Mathlib's categorical composition `f ≫ g` is in *diagrammatic*
order ("first `f`, then `g`"), while `g.comp f` is ordinary function order. The category axioms
were not written out because Mathlib's `Category` class fills them in with a default tactic
(`cat_disch`, which runs `aesop_cat`), and here they hold by definition.

## 6. Arguments, dot notation and names

**Four kinds of brackets.** In a signature such as

```lean
theorem image_mem [DecidableEq κ] (f : K →ˢ L) {s : Finset ι} (hs : s ∈ K) : s.image f ∈ L
```

* `(f : K →ˢ L)` is an **explicit** argument: you pass it.
* `{s : Finset ι}` is **implicit**: Lean infers it, here from the type of `hs`.
* `[DecidableEq κ]` is an **instance** argument: Lean finds it by typeclass search.
* `⦃s⦄` (seen in `map_mem'`) is **strict implicit**: inferred, but only once a later explicit
  argument is supplied. It keeps `hs.2` from eagerly committing to some `s` before you give it a
  proof that mentions `s`.

So a use looks like `f.image_mem hs`, with `κ`, `K`, `L`, `s` and the decidability instance all
filled in automatically. The project has `autoImplicit` turned off, which means every variable must
be declared, either in the signature or by a `variable` line. If you see a letter you don't
recognize, look up the file for a `variable` declaration.

**Dot notation.** If `K : PreAbstractSimplicialComplex ι`, then `K.vertices` means
`PreAbstractSimplicialComplex.vertices K`: Lean looks in the namespace named after the type of
`K`. The same goes for proofs: `hs : s.Nonempty` has type `Finset.Nonempty s`, so `hs.ne_empty`
means `Finset.Nonempty.ne_empty hs`. This is why Mathlib's namespaces matter, and why this project
puts its declarations in Mathlib's namespaces rather than its own. Dot notation also works with a
leading dot when the type is known from context: `.inl h` means `Or.inl h` where an `Or` is
expected.

**Reading names.** Mathlib names lemmas after their statements, so you can often guess a lemma's
statement from its name and vice versa
([naming conventions](https://leanprover-community.github.io/contribute/naming.html)):

| Name | Statement |
|---|---|
| `mem_vertices` | `v ∈ K.vertices ↔ {v} ∈ K` (characterizes membership in `vertices`) |
| `mem_vertices_of_mem` | `s ∈ K → v ∈ s → v ∈ K.vertices` (conclusion `_of_` hypotheses) |
| `simplex_le_iff` | `simplex s ≤ K ↔ s ∈ K` |
| `empty_notMem` | `∅ ∉ K` |
| `skeleton_mono` | `m ≤ n → K.skeleton m ≤ K.skeleton n` |
| `coe_comp` | `⇑(g.comp f) = g ∘ f` (what the coercion of a composite is) |
| `vertices_simplex` | `(simplex s).vertices = s` (the `vertices` of a `simplex`) |

Declarations named in `lowerCamelCase` (`facesOfDim`, `fVector`) are definitions; `snake_case`
names are theorems. `protected def id` means the name must always be written
`SimplicialMap.id`, so it does not shadow the ordinary identity function inside the namespace;
`_root_.id` refers to that ordinary one explicitly.

**Sections.** `section Fintype … end Fintype` in `Faces.lean` scopes the `variable [Fintype ι]
[DecidablePred (· ∈ K)]` line, so only the declarations inside it assume finiteness.

## 7. Proofs

A proof is either a term written directly (*term mode*) or a tactic script starting with `by`.
Short proofs tend to be terms, longer ones tactic scripts. When reading either, the most useful
habit is to read the **statement** carefully and skim the proof: Lean has already checked it.

### Term-mode proofs

You have seen most of the vocabulary already: `fun h ↦ …` to assume something, `⟨a, b⟩` to build a
pair or witness an `∃`, `.1` and `.2` to project, function application to use a lemma. Two more
examples:

```lean
/-- The empty set is never a face. -/
theorem empty_notMem : (∅ : Finset ι) ∉ K := fun h ↦
  (K.nonempty_of_mem h).ne_empty rfl
```

`∅ ∉ K` means `∅ ∈ K → False`, so the proof is a function. Given `h : ∅ ∈ K`, the face `∅` is
nonempty, hence `≠ ∅`, which is a function `∅ = ∅ → False`; feeding it `rfl : ∅ = ∅` gives
`False`.

```lean
theorem simplex_le_iff (hs : s.Nonempty) : simplex s ≤ K ↔ s ∈ K :=
  ⟨fun h ↦ h (self_mem_simplex hs), fun h _ ht ↦ K.mem_of_subset h ht.2 ht.1⟩
```

An `↔` is a pair of implications. Forward: `h : simplex s ≤ K` *is* (by definition of `≤`) a
function from faces of `simplex s` to faces of `K`, so apply it to the fact that `s` is a face of
its own simplex. Backward: given `h : s ∈ K` and a face `_` of the simplex with
`ht : _.Nonempty ∧ _ ⊆ s`, downward closure gives that it is a face of `K`.

A few other term-mode idioms in the repo: `absurd h h'` (from `P` and `¬P`, anything), `h.elim`
(from `False`, anything), `h ▸ e` (rewrite `e` along the equation `h`), and
`h.resolve_left h'` (from `P ∨ Q` and `¬P`, get `Q`).

### Tactic proofs

After `by`, Lean maintains a **goal**: a list of hypotheses and a target to prove. Each tactic
transforms the goal until none remain. In the editor (Section 9) you see the goal change as you
move the cursor line by line, which is by far the easiest way to read a tactic proof. On paper,
mentally track the goal. Here is a short example from `Faces.lean`:

```lean
theorem mem_facesOfDim_zero : s ∈ K.facesOfDim 0 ↔ ∃ v ∈ K.vertices, s = {v} := by
  simp only [mem_facesOfDim, zero_add, card_eq_one, mem_vertices]
  constructor
  · rintro ⟨hs, v, rfl⟩
    exact ⟨v, hs, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨hv, v, rfl⟩
```

1. `simp only [...]` rewrites with exactly the listed lemmas. The target becomes
   `(s ∈ K ∧ ∃ a, s = {a}) ↔ ∃ v, {v} ∈ K ∧ s = {v}`.
2. `constructor` splits the `↔` into two goals, one per direction. The `·` bullets handle them in
   turn.
3. `rintro ⟨hs, v, rfl⟩` introduces the hypothesis and destructures it in one go: `hs : s ∈ K`,
   the witness `v`, and an equation `s = {v}`. The pattern `rfl` *substitutes* that equation, so
   from then on `s` is literally `{v}`.
4. `exact ⟨v, hs, rfl⟩` closes the goal with a term.

The tactics you will meet in this repository, roughly by frequency:

| Tactic | What it does |
|---|---|
| `exact e` | close the goal with the term `e` |
| `intro x` / `rintro pat` | assume a hypothesis (or variable); `rintro` also destructures with a pattern like `⟨a, b⟩` or `h \| h` |
| `refine ⟨?_, e⟩` | like `exact`, but each `?_` becomes a new goal |
| `constructor` | split `∧` or `↔` into its parts |
| `obtain ⟨t, ht, hts⟩ := e` | destructure an existing proof `e` (e.g. of an `∃`) |
| `rcases e with h \| h` | case split on an `∨` |
| `cases o with \| none => … \| some a => …` | case split on how a value was built |
| `ext x` | prove two sets, finsets or structures equal by proving they have the same elements |
| `rw [h₁, h₂]` | rewrite the goal with equations or iffs, left to right |
| `simp` / `simp only [...]` | rewrite repeatedly with the `@[simp]` lemma set (or only the listed lemmas) until stuck |
| `simpa using e` | simplify both the goal and the type of `e`, then close the goal with `e` |
| `have h : P := …` | prove an intermediate fact and add it to the hypotheses |
| `subst h` | replace a variable by its value everywhere, using `h : x = e` |
| `convert e` | close the goal with `e` up to differences, leaving those differences as new goals |
| `omega` | decide linear arithmetic over `ℕ` and `ℤ` |
| `decide` | evaluate a decidable statement by computation |
| `classical` | make every proposition decidable for the rest of the proof |
| `congr` | reduce `f a = f b` to `a = b` |

`omega` is worth an example, since it does the numerical bookkeeping that would be "clearly" in a
paper:

```lean
theorem finsetFacesOfDim_eq_empty {n : ℕ} (hn : Fintype.card ι ≤ n) :
    K.finsetFacesOfDim n = ∅ := by
  ext s
  simp only [mem_finsetFacesOfDim, notMem_empty, iff_false, not_and]
  intro _ hs
  have := s.card_le_univ
  omega
```

After `ext` and `simp only` the goal is `s ∈ K → ¬s.card = n + 1`. We introduce
`hs : s.card = n + 1`, recall `s.card ≤ Fintype.card ι` (an unnamed `have` is called `this`), and
`omega` sees that `card ι ≤ n`, `s.card = n + 1` and `s.card ≤ card ι` are contradictory.

`decide` is what checks the f-vectors in the sanity examples. It works only when everything
involved is computable and the definitions are exposed, which is why the files carry `@[expose]`
and the decidability instances.

**About `simp`.** `simp` is a rewriting engine. A lemma tagged `@[simp]`, usually an equation or an
iff whose right side is "simpler", gets added to a global rewrite set. That is why so many
characterization lemmas in the repository are tagged:

```lean
@[simp]
theorem mem_simplex : t ∈ simplex s ↔ t.Nonempty ∧ t ⊆ s := Iff.rfl
```

After this, `simp` turns any `t ∈ simplex s` into the right side automatically, so later proofs
such as `vertices_simplex` are just `ext v; simp`. Mathlib style prefers `simp only [...]` in the
middle of a proof (it is robust to changes in the simp set) and a bare `simp` only to finish a
goal.

**Automation you will see in Mathlib.** `aesop` is a general proof search that combines `simp`
with case splits and introduction rules; `aesop_cat` is its variant for category theory and is
what discharges the category axioms above. `grind` is a newer tactic that combines congruence
closure with arithmetic and case analysis; Mathlib's `InfSet` instance for complexes is proved
with it. `exact?` searches the library for a single lemma that closes the goal, and `apply?`
suggests lemmas to apply; they are tools for writing, and you won't see them in finished code.

## 8. A worked example: the cone

`Cone.lean` shows several ideas at once. To build the cone on `K : PreAbstractSimplicialComplex ι`
we need one new vertex. Instead of picking a fresh element of `ι`, we use the type `Option ι`,
whose elements are `none` (the apex) and `some v` for each `v : ι`. This is the standard Lean way
to adjoin one point to a type.

```lean
def cone (K : PreAbstractSimplicialComplex ι) : PreAbstractSimplicialComplex (Option ι) where
  faces := {t | t.Nonempty ∧ (eraseNone t = ∅ ∨ eraseNone t ∈ K)}
  isRelLowerSet_faces := by
    rintro t ⟨htne, ht⟩
    refine ⟨htne, fun u hut hu ↦ ⟨hu, ?_⟩⟩
    have hsub : eraseNone u ⊆ eraseNone t := eraseNone.monotone hut
    rcases (eraseNone u).eq_empty_or_nonempty with h | h
    · exact .inl h
    · rcases ht with ht | ht
      · exact absurd (subset_empty.1 (ht ▸ hsub)) h.ne_empty
      · exact .inr (K.mem_of_subset ht hsub h)
```

`eraseNone t : Finset ι` is the set of old vertices in `t`. A face of the cone is a nonempty `t`
whose old part is empty (`t = {apex}`) or a face of `K`. The proof of downward closure, in words:

1. Take a face `t`, nonempty (`htne`) with old part empty-or-a-face (`ht`).
2. We must show `t` is nonempty (`htne`) and that any nonempty `u ⊆ t` is a face. That leaves one
   goal `?_`: the old part of `u` is empty or a face of `K`.
3. The old part of `u` lies inside the old part of `t` (`hsub`).
4. Case on whether the old part of `u` is empty. If so, take the left disjunct. If not, case on
   `ht`: if the old part of `t` were empty, so would be that of `u`, a contradiction; otherwise the
   old part of `u` is a nonempty subset of a face of `K`, hence a face.

Compare it with the term-mode proof of the same property for `simplex` in Section 4. Both say the
same kind of thing; the tactic version is easier to write when there are case splits.

## 9. Tools for reading

**The editor.** Install [VS Code](https://code.visualstudio.com/) and the `lean4` extension, clone
the repository and run `lake exe cache get` (see `README.md`). Then, in any `.lean` file:

* The **infoview** panel shows the goal at the cursor. Click through a tactic proof line by line.
* **Hover** over any name to see its type and docstring. **Ctrl-click** (or F12) jumps to its
  definition, including into Mathlib.
* Type `#check simplex_le_iff` on its own line to see a statement, `#print PreAbstractSimplicialComplex`
  to see a definition, and `#eval` to run computable code.

If you don't want to install anything yet, [live.lean-lang.org](https://live.lean-lang.org/) runs
Lean with Mathlib in the browser; paste a file in (dropping the `module` line and the imports of
this repository's own files).

**Universes.** You will occasionally see `Type u`, `universe u v w`, or `.{u}`. Lean avoids
Russell's paradox with a hierarchy `Type 0 : Type 1 : Type 2 …`. A structure that contains a
`Type u` as a field, like `SimplicialComplexCat`, lives in `Type (u + 1)`. For reading purposes,
treat universe annotations as noise: they are bookkeeping that makes "the category of all
complexes" well defined.

**Notation cheat sheet.**

| Symbol | Meaning |
|---|---|
| `x : α` | `x` has type `α` |
| `α → β` | functions from `α` to `β`; for propositions, implication |
| `fun x ↦ e` | the function `x ↦ e` (also written `fun x => e`) |
| `f '' s`, `s.image f` | image of a set, of a finset |
| `⋃ s ∈ K, f s` | indexed union |
| `∑ n ∈ range N, f n` | finite sum over `{0, …, N-1}` |
| `⊤`, `⊥`, `≤`, `⊓`, `⊔` | top, bottom, order, meet, join (from lattice instances) |
| `↑x`, `(x : T)` | coercion of `x` to type `T` |
| `⇑f` | coercion of a bundled map to a function |
| `⟨a, b⟩` | anonymous constructor (pair, `∃` witness, `∧` proof, structure) |
| `h.1`, `h.2` | first and second component |
| `·` | placeholder in `(· ∈ K)`, or a bullet in a tactic proof |
| `h ▸ e` | rewrite `e` using the equation `h` |
| `?_` | a hole left as a new goal |
| `(-1 : ℤ)` | type ascription: this `-1` is an integer |

## 10. Where to go next

Roughly in the order I would suggest for a working mathematician:

* **[Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/)** by Avigad
  and Massot. The standard introduction to doing mathematics with Mathlib. Chapters 1 to 4 (basics,
  logic, sets and functions) are enough to read everything in this repository; Chapter 6 covers
  structures and typeclasses in depth.
* **[Natural Number Game](https://adam.math.hhu.de/#/g/leanprover-community/nng4)**. Browser
  game teaching tactic proofs from Peano's axioms. Two or three hours, and the fastest way to make
  `rw`, `intro` and `exact` feel natural.
* **[Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/)**. The language
  itself: dependent types, propositions as types, inductive types, typeclasses, tactics. Read it
  when you want to know *why* something works.
* **[Functional Programming in Lean](https://lean-lang.org/functional_programming_in_lean/)**.
  For the programming side (instances, `do` notation, `#eval`).
* **[Mathlib documentation](https://leanprover-community.github.io/mathlib4_docs/)**. Every
  declaration with its docstring and source link. Search for `PreAbstractSimplicialComplex` to see
  the Mathlib file this repository builds on.
* **[Loogle](https://loogle.lean-lang.org/)**. Search Mathlib by the shape of a statement, e.g.
  `Finset.card, Finset.image` or `?s ⊆ ?t → ?t ⊆ ?u → ?s ⊆ ?u`.
* **[Lean Zulip](https://leanprover.zulipchat.com/)**, especially the `#new members` and
  `#mathlib4` streams, where Mathlib's developers answer questions.
* **[Mathlib naming conventions](https://leanprover-community.github.io/contribute/naming.html)**
  and the [Mathlib style guide](https://leanprover-community.github.io/contribute/style.html):
  what upstreaming will be checked against.
* **[Learning resources overview](https://leanprover-community.github.io/learn.html)**: the
  community's own list, including courses and videos.

A good first exercise: open `Simplex.lean` in the editor, read the statement of
`boundary_le_of_mem`, predict its proof, then click through `vertices_boundary` with the infoview
open and watch each tactic change the goal.
