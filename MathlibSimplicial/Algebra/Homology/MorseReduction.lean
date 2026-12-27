/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import Mathlib.Algebra.Homology.Homotopy

/-!
# Morse reductions of chain complexes

This file contains the homological algebra behind the discrete Morse complex, in a form that does
not mention simplicial complexes at all. It is a coordinate-free version of *algebraic Morse
theory* (Sköldberg, Kozlov, Jöllenbeck–Welker): Gaussian elimination of a whole family of
invertible blocks of the differential at once.

The input, a `HomologicalComplex.MorseReduction` of a complex `K`, consists of

* a "critical part" `crit i` in each degree, with maps `incl i : crit i ⟶ K.X i` and
  `proj i : K.X i ⟶ crit i` such that `incl i ≫ proj i = 𝟙`;
* a family `hom i j : K.X i ⟶ K.X j` of maps going against the differential (the same shape of
  data as a chain homotopy), which is a *partial inverse* of the differential:
  `hom ≫ d ≫ hom = hom` and `hom ≫ hom = 0`;

subject to compatibility conditions (`hom` vanishes on the critical part and has no critical
component, and `retract`, explained below).

Write `N = d ∘ hom + hom ∘ d` for the null-homotopic map built from `hom`, and `e = 𝟙 - N`. The
partial inverse conditions make `N`, hence `e`, an idempotent chain map (`idem_comp_idem`), and
`e` is homotopic to the identity by construction (`homotopyIdem`). The condition `retract` says
that `e` only sees the critical part: `e ∘ (𝟙 - incl ∘ proj) ∘ e = 0`. Then the **Morse complex**
`M.morseComplex` has the critical parts as chain objects and differential `proj ∘ d ∘ e ∘ incl`,
and the chain maps `toMorse = proj ∘ e` and `fromMorse = e ∘ incl` form a homotopy equivalence
(`homotopyEquiv`): `fromMorse ≫ toMorse = 𝟙` on the nose, and `toMorse ≫ fromMorse = e` is
homotopic to `𝟙`. In particular the two complexes have isomorphic homology (`homologyIso`).

Explicitly, the Morse differential is `d - d ∘ hom ∘ d` restricted to the critical part and
projected back to it (`morseComplex_d_eq`). For a discrete gradient vector field on a simplicial
complex, `hom` inverts the block of the differential from the top faces of the pairs to the bottom
faces, and this formula is the usual sum over gradient paths
(`Homology/MorseComplex.lean`).

## Main declarations

* `HomologicalComplex.MorseReduction`: the data above.
* `HomologicalComplex.MorseReduction.idem`: the idempotent chain map `e`, and `homotopyIdem`.
* `HomologicalComplex.MorseReduction.morseComplex`: the Morse complex.
* `HomologicalComplex.MorseReduction.homotopyEquiv`: `K` is homotopy equivalent to its Morse
  complex; `homologyIso` is the induced isomorphism in homology.
* `HomologicalComplex.MorseReduction.Compat`: compatibility of Morse reductions with a chain map,
  which makes Morse complexes and the homotopy equivalences natural.

## Implementation notes

A strong deformation retract would usually be stated with the critical part as a subobject. Here
the critical part is given abstractly together with `incl` and `proj`, which is what the
simplicial application provides (free modules on critical faces, with the inclusion and the
restriction of coefficients), and which avoids talking about images in a general preadditive
category. In the Lean code, compositions are written in diagrammatic order: `f ≫ g` is "first `f`,
then `g`", so `incl i ≫ proj i = 𝟙` says that `proj ∘ incl = id`.
-/

@[expose] public section

open CategoryTheory Category Limits Preadditive

universe v u

namespace HomologicalComplex

variable {ι : Type*} {V : Type u} [Category.{v} V] [Preadditive V] {c : ComplexShape ι}

/-- A Morse reduction of a complex `K`: a critical part `crit` that `K` retracts onto, together
with a partial inverse `hom` of the differential that eliminates everything else. See the module
docstring for the meaning of the axioms. -/
structure MorseReduction (K : HomologicalComplex V c) where
  /-- The critical part in degree `i`. -/
  crit : ι → V
  /-- The inclusion of the critical part. -/
  incl : ∀ i, crit i ⟶ K.X i
  /-- The projection onto the critical part. -/
  proj : ∀ i, K.X i ⟶ crit i
  /-- The partial inverse of the differential, a family of maps `K.X i ⟶ K.X j` that is zero
  unless `c.Rel j i` (so it goes against the differential, like a chain homotopy). -/
  hom : ∀ i j, K.X i ⟶ K.X j
  zero : ∀ i j, ¬ c.Rel j i → hom i j = 0
  incl_proj : ∀ i, incl i ≫ proj i = 𝟙 _
  incl_hom : ∀ i j, incl i ≫ hom i j = 0
  hom_proj : ∀ i j, hom i j ≫ proj j = 0
  hom_hom : ∀ i j k, hom i j ≫ hom j k = 0
  hom_d_hom : ∀ i j, hom i j ≫ K.d j i ≫ hom i j = hom i j
  /-- The idempotent `e = 𝟙 - (dNext + prevD)` built from `hom` kills the non-critical part:
  `e ≫ (𝟙 - proj ≫ incl) ≫ e = 0`. -/
  retract : ∀ i, (𝟙 _ - (dNext i hom + prevD i hom)) ≫ (𝟙 _ - proj i ≫ incl i) ≫
    (𝟙 _ - (dNext i hom + prevD i hom)) = 0

namespace MorseReduction

attribute [reassoc (attr := simp)] incl_proj incl_hom hom_proj hom_hom hom_d_hom

variable {K : HomologicalComplex V c} (M : K.MorseReduction)

/-- The idempotent chain map `e = 𝟙 - N`, where `N` is the null-homotopic map built from the
partial inverse `M.hom`. -/
noncomputable def idem : K ⟶ K := 𝟙 K - Homotopy.nullHomotopicMap M.hom

theorem idem_f (i : ι) : M.idem.f i = 𝟙 _ - (dNext i M.hom + prevD i M.hom) := rfl

/-- The null-homotopic part `N = dNext + prevD` is idempotent. -/
theorem null_comp_null (i : ι) :
    (dNext i M.hom + prevD i M.hom) ≫ (dNext i M.hom + prevD i M.hom) =
      dNext i M.hom + prevD i M.hom := by
  simp only [dNext, prevD, AddMonoidHom.mk'_apply, add_comp, comp_add, assoc, hom_d_hom,
    hom_hom_assoc, d_comp_d_assoc, zero_comp, comp_zero, add_zero, zero_add, hom_d_hom_assoc]

@[reassoc (attr := simp)]
theorem idem_f_comp_idem_f (i : ι) : M.idem.f i ≫ M.idem.f i = M.idem.f i := by
  rw [idem_f, sub_comp, comp_sub, comp_sub, null_comp_null, id_comp, comp_id, id_comp]
  abel

@[reassoc (attr := simp)]
theorem idem_comp_idem : M.idem ≫ M.idem = M.idem := by
  ext i
  simp

/-- `e ≫ proj ≫ incl ≫ e = e`: the retraction condition, rearranged. -/
@[reassoc (attr := simp)]
theorem idem_f_proj_incl_idem_f (i : ι) :
    M.idem.f i ≫ M.proj i ≫ M.incl i ≫ M.idem.f i = M.idem.f i := by
  have h := M.retract i
  rw [← idem_f, sub_comp, comp_sub, id_comp, idem_f_comp_idem_f, sub_eq_zero] at h
  simpa using h.symm

@[reassoc (attr := simp)]
theorem incl_idem_f_proj (i : ι) : M.incl i ≫ M.idem.f i ≫ M.proj i = 𝟙 _ := by
  simp [idem_f, dNext, prevD]

@[reassoc]
theorem idem_f_comm (i j : ι) : M.idem.f i ≫ K.d i j = K.d i j ≫ M.idem.f j :=
  M.idem.comm i j

/-- `e` is homotopic to the identity, with homotopy `-hom`. -/
noncomputable def homotopyIdem : Homotopy M.idem (𝟙 K) :=
  Homotopy.equivSubZero.symm <| (Homotopy.ofEq (by
    ext i
    change (𝟙 _ - (dNext i M.hom + prevD i M.hom)) - 𝟙 _ = dNext i (-M.hom) + prevD i (-M.hom)
    rw [map_neg, map_neg]
    abel)).trans
    (Homotopy.nullHomotopy (-M.hom) fun i j h ↦ by rw [Pi.neg_apply, Pi.neg_apply, M.zero i j h,
      neg_zero])

/-- The Morse complex: the critical parts, with differential `incl ≫ e ≫ d ≫ proj`. -/
noncomputable abbrev morseComplex : HomologicalComplex V c where
  X := M.crit
  d i j := M.incl i ≫ M.idem.f i ≫ K.d i j ≫ M.proj j
  shape i j h := by rw [K.shape i j h, zero_comp, comp_zero, comp_zero]
  d_comp_d' i j k _ _ := by
    simp only [assoc]
    rw [idem_f_comm_assoc, idem_f_proj_incl_idem_f_assoc, idem_f_comm_assoc, d_comp_d_assoc,
      zero_comp, comp_zero]

theorem morseComplex_X (i : ι) : M.morseComplex.X i = M.crit i := rfl

theorem morseComplex_d (i j : ι) :
    M.morseComplex.d i j = M.incl i ≫ M.idem.f i ≫ K.d i j ≫ M.proj j := rfl

/-- The projection `K ⟶ M.morseComplex`, `e ≫ proj`. -/
@[simps]
noncomputable def toMorse : K ⟶ M.morseComplex where
  f i := M.idem.f i ≫ M.proj i
  comm' i j _ := by
    change (M.idem.f i ≫ M.proj i) ≫ M.incl i ≫ M.idem.f i ≫ K.d i j ≫ M.proj j = _
    simp only [assoc, idem_f_proj_incl_idem_f_assoc]
    rw [idem_f_comm_assoc]

/-- The inclusion `M.morseComplex ⟶ K`, `incl ≫ e`. -/
@[simps]
noncomputable def fromMorse : M.morseComplex ⟶ K where
  f i := M.incl i ≫ M.idem.f i
  comm' i j _ := by
    change (M.incl i ≫ M.idem.f i) ≫ K.d i j =
      (M.incl i ≫ M.idem.f i ≫ K.d i j ≫ M.proj j) ≫ M.incl j ≫ M.idem.f j
    simp only [assoc]
    rw [idem_f_comm_assoc, idem_f_proj_incl_idem_f, idem_f_comm]

@[reassoc (attr := simp)]
theorem fromMorse_toMorse : M.fromMorse ≫ M.toMorse = 𝟙 _ := by
  ext i
  change (M.incl i ≫ M.idem.f i) ≫ M.idem.f i ≫ M.proj i = 𝟙 (M.crit i)
  simp

@[reassoc (attr := simp)]
theorem toMorse_fromMorse : M.toMorse ≫ M.fromMorse = M.idem := by
  ext i
  change (M.idem.f i ≫ M.proj i) ≫ M.incl i ≫ M.idem.f i = M.idem.f i
  simp

/-- **The Morse reduction theorem**: a complex is homotopy equivalent to its Morse complex. -/
noncomputable def homotopyEquiv : HomotopyEquiv K M.morseComplex where
  hom := M.toMorse
  inv := M.fromMorse
  homotopyHomInvId := (Homotopy.ofEq M.toMorse_fromMorse).trans M.homotopyIdem
  homotopyInvHomId := Homotopy.ofEq M.fromMorse_toMorse

/-- The Morse differential is `d - d ≫ hom ≫ d`, restricted to the critical part. -/
theorem morseComplex_d_eq {i j : ι} (hij : c.Rel i j) :
    M.morseComplex.d i j = M.incl i ≫ K.d i j ≫ M.proj j -
      M.incl i ≫ K.d i j ≫ M.hom j i ≫ K.d i j ≫ M.proj j := by
  rw [morseComplex_d, idem_f, dNext_eq _ hij]
  simp [prevD]

/-- A complex and its Morse complex have isomorphic homology. -/
noncomputable def homologyIso [CategoryWithHomology V] (i : ι) :
    K.homology i ≅ M.morseComplex.homology i :=
  M.homotopyEquiv.toHomologyIso i

/-! ### Naturality -/

/-- Compatibility of two Morse reductions `M` of `K` and `M'` of `K'` with a chain map
`φ : K ⟶ K'`: there are maps `crit i` between the critical parts that commute, together with `φ`,
with the inclusions, the projections and the partial inverses. -/
structure Compat {K' : HomologicalComplex V c} (M : K.MorseReduction) (M' : K'.MorseReduction)
    (φ : K ⟶ K') where
  /-- The map between critical parts. -/
  crit : ∀ i, M.crit i ⟶ M'.crit i
  incl_comm : ∀ i, M.incl i ≫ φ.f i = crit i ≫ M'.incl i
  proj_comm : ∀ i, M.proj i ≫ crit i = φ.f i ≫ M'.proj i
  hom_comm : ∀ i j, M.hom i j ≫ φ.f j = φ.f i ≫ M'.hom i j

namespace Compat

variable {M} {K' : HomologicalComplex V c} {M' : K'.MorseReduction} {φ : K ⟶ K'}
  (h : Compat M M' φ)

include h in
@[reassoc]
theorem idem_f_comm (i : ι) : M.idem.f i ≫ φ.f i = φ.f i ≫ M'.idem.f i := by
  have h₁ := h.hom_comm (c.next i) i
  have h₂ := h.hom_comm i (c.prev i)
  rw [idem_f, idem_f, sub_comp, comp_sub, id_comp, comp_id]
  simp only [dNext, prevD, AddMonoidHom.mk'_apply, add_comp, comp_add, assoc, h₁, ← φ.comm,
    reassoc_of% h₂, φ.comm_assoc]

/-- The chain map between Morse complexes given by the maps between critical parts. -/
@[simps]
noncomputable def morseMap : M.morseComplex ⟶ M'.morseComplex where
  f := h.crit
  comm' i j _ := by
    change h.crit i ≫ M'.incl i ≫ M'.idem.f i ≫ K'.d i j ≫ M'.proj j =
      (M.incl i ≫ M.idem.f i ≫ K.d i j ≫ M.proj j) ≫ h.crit j
    simp only [assoc, h.proj_comm, ← φ.comm_assoc]
    rw [h.idem_f_comm_assoc, reassoc_of% h.incl_comm]

/-- The projections to the Morse complexes are natural. -/
@[reassoc]
theorem toMorse_morseMap : M.toMorse ≫ h.morseMap = φ ≫ M'.toMorse := by
  ext i
  change (M.idem.f i ≫ M.proj i) ≫ h.crit i = φ.f i ≫ M'.idem.f i ≫ M'.proj i
  rw [assoc, h.proj_comm, h.idem_f_comm_assoc]

/-- The inclusions of the Morse complexes are natural. -/
@[reassoc]
theorem fromMorse_comp : M.fromMorse ≫ φ = h.morseMap ≫ M'.fromMorse := by
  ext i
  change (M.incl i ≫ M.idem.f i) ≫ φ.f i = h.crit i ≫ M'.incl i ≫ M'.idem.f i
  rw [assoc, h.idem_f_comm, reassoc_of% h.incl_comm]

end Compat

end MorseReduction

end HomologicalComplex
