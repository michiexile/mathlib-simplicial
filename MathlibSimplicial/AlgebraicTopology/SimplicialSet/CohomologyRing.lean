/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialSet.CupOne
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The cohomology ring of a simplicial set

The `n`-th cohomology of `X` with coefficients in a commutative ring `R` is

  `Hⁿ(X; R) = Zⁿ / Bⁿ`,

where `Zⁿ = ker δ` are the **cocycles** and `Bⁿ = im δ` the **coboundaries** (`B⁰ = 0`). Here
these are submodules of the module of functions `X _⦋n⦌ → R` of `CupProduct.lean`, and
`SSet.Cohomology X R n` is the quotient module. This element-level description is what makes the
cup product easy to define: by the Leibniz rule,

* the cup product of two cocycles is a cocycle, and
* the cup product of a cocycle with a coboundary (either way round) is a coboundary,

so the cup product descends to a bilinear map `Hᵖ × H^q → Hᵖ⁺q` (`SSet.Cohomology.cup`). It is
associative and unital, with unit the class of the constant function `1`, and maps of simplicial
sets induce maps on cohomology that preserve it. So `H*(X; R)` is a graded ring, contravariantly
functorial in `X`.

## Relation to `SSet.cohomology`

`MathlibSimplicial/.../Homology/Cochains.lean` defines `SSet.cohomology X R M n` as an abelian
group, the homology of `Hom(C_*(X; R), M)` in any preadditive category. The present `R`-module
`SSet.Cohomology X R n` is the concrete version for `C = ModuleCat R` and `R = M`, since
`Hom_R(⨁_{X_n} R, R) = (X_n → R)`. The isomorphism is `SSet.Cohomology.addEquivCohomology` in
`CohomologyComparison.lean`. Over a field, `UniversalCoefficient.lean` identifies it with
the dual of Mathlib's homology `SSet.homology`.

## Main declarations

* `SSet.cocycles`, `SSet.coboundaries`, `SSet.Cohomology`, `SSet.Cohomology.mk`.
* `SSet.cup_mem_cocycles`, `SSet.cup_mem_coboundaries_of_right`,
  `SSet.cup_mem_coboundaries_of_left`.
* `SSet.Cohomology.cup`: the cup product on cohomology, with `SSet.Cohomology.cup_assoc`,
  `SSet.Cohomology.one_cup`, `SSet.Cohomology.cup_one`, and graded commutativity
  `SSet.Cohomology.cup_comm`.
* `SSet.Cohomology.map`: the map induced by `φ : X ⟶ Y`, with `SSet.Cohomology.map_cup`,
  `SSet.Cohomology.map_one`, `SSet.Cohomology.map_id`, `SSet.Cohomology.map_comp`.

## Graded commutativity

`a ⌣ b = (-1)ᵖ𐞥 b ⌣ a` on cohomology (`SSet.Cohomology.cup_comm`). It fails on cochains; the
proof uses Steenrod's cup-1 product from `CupOne.lean`, whose coboundary is the graded commutator
`f ⌣ g - (-1)ᵖ𐞥 g ⌣ f` when `f` and `g` are cocycles.
-/

@[expose] public section

open CategoryTheory Simplicial Opposite SimplexCategory

universe u v

namespace SSet

variable (X : SSet.{u}) (R : Type v) [CommRing R]

/-- The `n`-cocycles: cochains with zero coboundary. -/
def cocycles (n : ℕ) : Submodule R (X _⦋n⦌ → R) :=
  LinearMap.ker (X.coboundary R n)

/-- The `n`-coboundaries: the image of `δ` from `(n-1)`-cochains, and `0` in degree `0`. -/
def coboundaries : (n : ℕ) → Submodule R (X _⦋n⦌ → R)
  | 0 => ⊥
  | n + 1 => LinearMap.range (X.coboundary R n)

variable {X R}

theorem mem_cocycles {n : ℕ} {f : X _⦋n⦌ → R} : f ∈ X.cocycles R n ↔ X.coboundary R n f = 0 :=
  Iff.rfl

@[simp]
theorem coboundaries_zero : X.coboundaries R 0 = ⊥ := rfl

theorem coboundaries_succ (n : ℕ) :
    X.coboundaries R (n + 1) = LinearMap.range (X.coboundary R n) := rfl

theorem coboundary_mem_coboundaries {n : ℕ} (f : X _⦋n⦌ → R) :
    X.coboundary R n f ∈ X.coboundaries R (n + 1) := ⟨f, rfl⟩

variable (X R) in
theorem coboundaries_le_cocycles (n : ℕ) : X.coboundaries R n ≤ X.cocycles R n := by
  cases n with
  | zero => exact bot_le
  | succ n => rintro _ ⟨f, rfl⟩; exact coboundary_coboundary f

/-- The constant cochain `1` is a cocycle. -/
theorem one_mem_cocycles : (1 : X _⦋0⦌ → R) ∈ X.cocycles R 0 := by
  ext x
  simp [coboundary_apply, Fin.sum_univ_two]

/-- The cup product of two cocycles is a cocycle. -/
theorem cup_mem_cocycles {p q n : ℕ} (h : p + q = n) {f : X _⦋p⦌ → R} {g : X _⦋q⦌ → R}
    (hf : f ∈ X.cocycles R p) (hg : g ∈ X.cocycles R q) : cup h f g ∈ X.cocycles R n := by
  rw [mem_cocycles, coboundary_cup, mem_cocycles.1 hf, mem_cocycles.1 hg, zero_cup, cup_zero,
    smul_zero, add_zero]

/-- The cup product of a cocycle and a coboundary is a coboundary. -/
theorem cup_mem_coboundaries_of_right {p q n : ℕ} (h : p + q = n) {f : X _⦋p⦌ → R}
    {g : X _⦋q⦌ → R} (hf : f ∈ X.cocycles R p) (hg : g ∈ X.coboundaries R q) :
    cup h f g ∈ X.coboundaries R n := by
  cases q with
  | zero =>
    rw [coboundaries_zero, Submodule.mem_bot] at hg
    subst hg
    rw [cup_zero]
    exact zero_mem _
  | succ q =>
    obtain ⟨b, rfl⟩ := hg
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q, by omega⟩
    refine ⟨(-1 : R) ^ p • cup (show p + q = m by omega) f b, ?_⟩
    rw [map_smul, coboundary_cup, mem_cocycles.1 hf, zero_cup, zero_add, smul_smul, ← pow_add,
      ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- The cup product of a coboundary and a cocycle is a coboundary. -/
theorem cup_mem_coboundaries_of_left {p q n : ℕ} (h : p + q = n) {f : X _⦋p⦌ → R}
    {g : X _⦋q⦌ → R} (hf : f ∈ X.coboundaries R p) (hg : g ∈ X.cocycles R q) :
    cup h f g ∈ X.coboundaries R n := by
  cases p with
  | zero =>
    rw [coboundaries_zero, Submodule.mem_bot] at hf
    subst hf
    rw [zero_cup]
    exact zero_mem _
  | succ p =>
    obtain ⟨b, rfl⟩ := hf
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q, by omega⟩
    refine ⟨cup (show p + q = m by omega) b g, ?_⟩
    rw [coboundary_cup, mem_cocycles.1 hg, cup_zero, smul_zero, add_zero]

/-! ### Cohomology -/

variable (X R) in
/-- The `n`-th cohomology `Hⁿ(X; R) = Zⁿ / Bⁿ`, as an `R`-module. -/
abbrev Cohomology (n : ℕ) : Type (max u v) :=
  X.cocycles R n ⧸ (X.coboundaries R n).comap (X.cocycles R n).subtype

namespace Cohomology

variable (X R) in
/-- The class of a cocycle in cohomology. -/
abbrev mk (n : ℕ) : X.cocycles R n →ₗ[R] X.Cohomology R n := Submodule.mkQ _

theorem mk_surjective (n : ℕ) : Function.Surjective (mk X R n) := Submodule.mkQ_surjective _

theorem mk_eq_zero_iff {n : ℕ} (z : X.cocycles R n) :
    mk X R n z = 0 ↔ (z : X _⦋n⦌ → R) ∈ X.coboundaries R n :=
  Submodule.Quotient.mk_eq_zero _

theorem mk_eq_mk_iff {n : ℕ} (z w : X.cocycles R n) :
    mk X R n z = mk X R n w ↔ (z - w : X _⦋n⦌ → R) ∈ X.coboundaries R n :=
  Submodule.Quotient.eq _

@[ext]
theorem hom_ext {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}
    {f g : X.Cohomology R n →ₗ[R] M} (h : ∀ z, f (mk X R n z) = g (mk X R n z)) : f = g :=
  Submodule.linearMap_qext _ (LinearMap.ext h)

/-- The cup product on cocycles, as a bilinear map. -/
def cocyclesCup {p q n : ℕ} (h : p + q = n) :
    X.cocycles R p →ₗ[R] X.cocycles R q →ₗ[R] X.cocycles R n :=
  LinearMap.mk₂ R (fun f g ↦ ⟨SSet.cup h f g, cup_mem_cocycles h f.property g.property⟩)
    (fun _ _ _ ↦ Subtype.ext (add_cup h _ _ _))
    (fun _ _ _ ↦ Subtype.ext (smul_cup h _ _ _))
    (fun _ _ _ ↦ Subtype.ext (cup_add h _ _ _))
    (fun _ _ _ ↦ Subtype.ext (cup_smul h _ _ _))

@[simp]
theorem coe_cocyclesCup {p q n : ℕ} (h : p + q = n) (f : X.cocycles R p) (g : X.cocycles R q) :
    (cocyclesCup h f g : X _⦋n⦌ → R) = SSet.cup h f g := rfl

variable (X R) in
/-- The cup product on cohomology as a bilinear map: `[f] ⌣ [g] = [f ⌣ g]`. It is well defined
because the cup product of a cocycle and a coboundary is a coboundary. -/
def cupBilin {p q n : ℕ} (h : p + q = n) :
    X.Cohomology R p →ₗ[R] X.Cohomology R q →ₗ[R] X.Cohomology R n :=
  -- First descend in the second variable, then in the first.
  let F := (cocyclesCup (X := X) (R := R) h).flip.compr₂ (mk X R n)
  let F' := Submodule.liftQ _ F fun g hg ↦ by
    refine LinearMap.ext fun f ↦ ?_
    rw [LinearMap.zero_apply]
    exact (mk_eq_zero_iff _).2 (cup_mem_coboundaries_of_right h f.property hg)
  Submodule.liftQ _ F'.flip fun f hf ↦ by
    refine hom_ext fun g ↦ ?_
    rw [LinearMap.zero_apply]
    exact (mk_eq_zero_iff _).2 (cup_mem_coboundaries_of_left h hf g.property)

/-- The **cup product** `Hᵖ(X; R) × H^q(X; R) → Hⁿ(X; R)` for `p + q = n`:
`[f] ⌣ [g] = [f ⌣ g]`. It is bilinear (`SSet.Cohomology.cupBilin`). -/
def cup {p q n : ℕ} (h : p + q = n) (a : X.Cohomology R p) (b : X.Cohomology R q) :
    X.Cohomology R n :=
  cupBilin X R h a b

@[simp]
theorem cupBilin_apply {p q n : ℕ} (h : p + q = n) (a : X.Cohomology R p)
    (b : X.Cohomology R q) : cupBilin X R h a b = cup h a b := rfl

@[simp]
theorem cup_mk_mk {p q n : ℕ} (h : p + q = n) (f : X.cocycles R p) (g : X.cocycles R q) :
    cup h (mk X R p f) (mk X R q g) = mk X R n (cocyclesCup h f g) := rfl

theorem cup_add {p q n : ℕ} (h : p + q = n) (a : X.Cohomology R p) (b b' : X.Cohomology R q) :
    cup h a (b + b') = cup h a b + cup h a b' := (cupBilin X R h a).map_add b b'

theorem add_cup {p q n : ℕ} (h : p + q = n) (a a' : X.Cohomology R p) (b : X.Cohomology R q) :
    cup h (a + a') b = cup h a b + cup h a' b := by
  simp only [← cupBilin_apply, map_add, LinearMap.add_apply]

theorem cup_smul {p q n : ℕ} (h : p + q = n) (c : R) (a : X.Cohomology R p)
    (b : X.Cohomology R q) : cup h a (c • b) = c • cup h a b := (cupBilin X R h a).map_smul c b

theorem smul_cup {p q n : ℕ} (h : p + q = n) (c : R) (a : X.Cohomology R p)
    (b : X.Cohomology R q) : cup h (c • a) b = c • cup h a b := by
  simp only [← cupBilin_apply, map_smul, LinearMap.smul_apply]

variable (X R) in
/-- The unit of the cohomology ring: the class of the constant `0`-cochain `1`. -/
def one : X.Cohomology R 0 := mk X R 0 ⟨1, one_mem_cocycles⟩

/-- The cup product on cohomology is associative. -/
theorem cup_assoc {p q r m m' n : ℕ} (h₁ : p + q = m) (h₂ : m + r = n) (h₃ : q + r = m')
    (h₄ : p + m' = n) (a : X.Cohomology R p) (b : X.Cohomology R q) (c : X.Cohomology R r) :
    cup h₂ (cup h₁ a b) c = cup h₄ a (cup h₃ b c) := by
  obtain ⟨a, rfl⟩ := mk_surjective p a
  obtain ⟨b, rfl⟩ := mk_surjective q b
  obtain ⟨c, rfl⟩ := mk_surjective r c
  exact congrArg (mk X R n) (Subtype.ext (SSet.cup_assoc h₁ h₂ h₃ h₄ _ _ _))

@[simp]
theorem one_cup {q : ℕ} (b : X.Cohomology R q) : cup (zero_add q) (one X R) b = b := by
  obtain ⟨b, rfl⟩ := mk_surjective q b
  exact congrArg (mk X R q) (Subtype.ext (SSet.one_cup _))

@[simp]
theorem cup_one {p : ℕ} (a : X.Cohomology R p) : cup (add_zero p) a (one X R) = a := by
  obtain ⟨a, rfl⟩ := mk_surjective p a
  exact congrArg (mk X R p) (Subtype.ext (SSet.cup_one _))

/-- **Graded commutativity** of the cup product on cohomology: `a ⌣ b = (-1)^(pq) b ⌣ a`. On
cochains the two sides differ by the coboundary of a cup-1 product
(`SSet.cup_sub_cup_eq_coboundary`). -/
theorem cup_comm {p q n : ℕ} (h : p + q = n) (h' : q + p = n) (a : X.Cohomology R p)
    (b : X.Cohomology R q) : cup h a b = (-1 : R) ^ (p * q) • cup h' b a := by
  obtain ⟨f, rfl⟩ := mk_surjective p a
  obtain ⟨g, rfl⟩ := mk_surjective q b
  rw [cup_mk_mk, cup_mk_mk, ← map_smul, mk_eq_mk_iff, Submodule.coe_smul, coe_cocyclesCup,
    coe_cocyclesCup]
  cases n with
  | zero =>
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    rw [coboundaries_zero, Submodule.mem_bot]
    ext x
    simp [cup_apply, mul_comm]
  | succ n =>
    rw [cup_sub_cup_eq_coboundary h h' (mem_cocycles.1 f.property) (mem_cocycles.1 g.property)]
    exact coboundary_mem_coboundaries _

/-! ### Functoriality -/

variable {Y Z : SSet.{u}}

/-- Pulling back along `φ : X ⟶ Y` maps cocycles to cocycles. -/
theorem cochainMap_mem_cocycles (φ : X ⟶ Y) {n : ℕ} {f : Y _⦋n⦌ → R}
    (hf : f ∈ Y.cocycles R n) : cochainMap R φ n f ∈ X.cocycles R n := by
  rw [mem_cocycles, ← cochainMap_coboundary, mem_cocycles.1 hf, map_zero]

/-- Pulling back along `φ : X ⟶ Y` maps coboundaries to coboundaries. -/
theorem cochainMap_mem_coboundaries (φ : X ⟶ Y) {n : ℕ} {f : Y _⦋n⦌ → R}
    (hf : f ∈ Y.coboundaries R n) : cochainMap R φ n f ∈ X.coboundaries R n := by
  cases n with
  | zero =>
    rw [coboundaries_zero, Submodule.mem_bot] at hf
    rw [hf, map_zero]
    exact zero_mem _
  | succ n =>
    obtain ⟨b, rfl⟩ := hf
    exact ⟨cochainMap R φ n b, (cochainMap_coboundary φ b).symm⟩

variable (R) in
/-- The map on cohomology induced by a map of simplicial sets `φ : X ⟶ Y`, pulling back
cocycles. Cohomology is contravariant: it goes from `Y` to `X`. -/
def map (φ : X ⟶ Y) (n : ℕ) : Y.Cohomology R n →ₗ[R] X.Cohomology R n :=
  Submodule.mapQ _ _
    ((cochainMap R φ n).restrict fun _ hf ↦ cochainMap_mem_cocycles φ hf)
    fun _ hf ↦ cochainMap_mem_coboundaries φ hf

@[simp]
theorem map_mk (φ : X ⟶ Y) {n : ℕ} (f : Y.cocycles R n) :
    map R φ n (mk Y R n f) = mk X R n ⟨cochainMap R φ n f, cochainMap_mem_cocycles φ f.property⟩ :=
  rfl

@[simp]
theorem map_id (n : ℕ) : map R (𝟙 X) n = LinearMap.id := by
  ext; rfl

theorem map_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) (n : ℕ) :
    map R (φ ≫ ψ) n = map R φ n ∘ₗ map R ψ n := by
  ext; rfl

/-- Maps of simplicial sets preserve the cup product on cohomology. -/
theorem map_cup (φ : X ⟶ Y) {p q n : ℕ} (h : p + q = n) (a : Y.Cohomology R p)
    (b : Y.Cohomology R q) : map R φ n (cup h a b) = cup h (map R φ p a) (map R φ q b) := by
  obtain ⟨a, rfl⟩ := mk_surjective p a
  obtain ⟨b, rfl⟩ := mk_surjective q b
  exact congrArg (mk X R n) (Subtype.ext (cochainMap_cup φ h _ _))

@[simp]
theorem map_one (φ : X ⟶ Y) : map R φ 0 (one Y R) = one X R := rfl

end Cohomology

end SSet
