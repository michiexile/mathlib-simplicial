/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

/-!
# Cochains of a simplicial set and the cup product

For a simplicial set `X` and a commutative ring `R`, an `n`-**cochain** is a function
`X _⦋n⦌ → R` on the `n`-simplices. The **coboundary** of an `n`-cochain `f` is the
`(n+1)`-cochain

  `(δ f)(x) = ∑ᵢ (-1)ⁱ f(dᵢ x)`,

where `dᵢ x = X.δ i x` is the `i`-th face of `x`. The **cup product** of a `p`-cochain `f` and a
`q`-cochain `g` is the `(p+q)`-cochain given by the Alexander–Whitney formula

  `(f ⌣ g)(x) = f(front face of x) · g(back face of x)`.

For a simplex `x = [v₀, …, vₚ₊q]` (in a simplicial complex: its vertices in increasing order),
the front face is `[v₀, …, vₚ]` and the back face is `[vₚ, …, vₚ₊q]`. For a general simplicial
set these are `X.map` applied to the morphisms `SimplexCategory.front : ⦋p⦌ ⟶ ⦋p+q⦌` and
`SimplexCategory.back : ⦋q⦌ ⟶ ⦋p+q⦌`, the inclusions of the first `p+1` and the last `q+1`
vertices.

## Main results

* `SSet.coboundary_comp_coboundary`: `δ ∘ δ = 0`.
* `SSet.coboundary_cup`: the **Leibniz rule** `δ(f ⌣ g) = δf ⌣ g + (-1)ᵖ f ⌣ δg`.
* `SSet.cup_assoc`, `SSet.one_cup`, `SSet.cup_one`: the cup product is associative and unital,
  with unit the constant `0`-cochain `1`.
* `SSet.cochainMap`: a map of simplicial sets `φ : X ⟶ Y` pulls cochains back. Pullback commutes
  with `δ` (`SSet.cochainMap_coboundary`) and with `⌣` (`SSet.cochainMap_cup`).

So the cochains form a differential graded algebra, contravariantly functorial in `X`. Unlike the
product of functions, the cup product is *not* graded-commutative on cochains; it only becomes so
on cohomology.

## Implementation notes

* **Degrees in the cup product.** `SSet.cup h f g` takes a proof `h : p + q = n` and produces an
  `n`-cochain. Lean distinguishes the types `X _⦋(p + 1) + q⦌` and `X _⦋(p + q) + 1⦌` because
  `(p + 1) + q` and `(p + q) + 1` are equal only by a proof, not by computation. Letting the
  target degree be any `n` with a proof of `p + q = n` lets us state the Leibniz rule and
  associativity without type casts. `f ⌣ g` (notation) is `SSet.cup rfl f g`.
* **Reusing Mathlib for `δ ∘ δ = 0`.** The cochains form a cosimplicial `R`-module
  (`SSet.cochainCosimplicialObject`), and Mathlib's `alternatingCofaceMapComplex` turns it into a
  cochain complex whose differential is our `δ`. Mathlib proves `δ ∘ δ = 0` for that complex
  from the simplicial identities, so we get it for free. The cochain complex
  `SSet.cochainCochainComplex` is the bridge to Mathlib's homological algebra.
* **Unnormalized cochains.** The cochains here are functions on *all* simplices, including
  degenerate ones. Their cohomology is the same as that of the normalized cochains (functions
  vanishing on degenerate simplices). For a simplicial complex `K`, the normalized cochains are
  functions on the faces of `K`, the textbook simplicial cochains.
-/

@[expose] public section

open CategoryTheory Simplicial Opposite

universe u v

namespace SimplexCategory

/-- The inclusion `⦋p⦌ ⟶ ⦋n⦌` of the first `p + 1` vertices, `j ↦ j`. -/
def front {p n : ℕ} (h : p ≤ n) : ⦋p⦌ ⟶ ⦋n⦌ :=
  mkHom ⟨fun j ↦ ⟨j, by omega⟩, fun _ _ hab ↦ Fin.mk_le_mk.2 (Fin.le_def.1 hab)⟩

/-- The inclusion `⦋q⦌ ⟶ ⦋n⦌` of the last `q + 1` vertices, `j ↦ n - q + j`. -/
def back {q n : ℕ} (h : q ≤ n) : ⦋q⦌ ⟶ ⦋n⦌ :=
  mkHom ⟨fun j ↦ ⟨n - q + j, by omega⟩, fun _ _ hab ↦ Fin.mk_le_mk.2
    (by have := Fin.le_def.1 hab; omega)⟩

@[simp]
theorem front_toOrderHom_apply {p n : ℕ} (h : p ≤ n) (j : Fin (⦋p⦌.len + 1)) :
    (front h).toOrderHom j = (⟨j, by simp only [len_mk] at j ⊢; omega⟩ : Fin (⦋n⦌.len + 1)) :=
  rfl

@[simp]
theorem back_toOrderHom_apply {q n : ℕ} (h : q ≤ n) (j : Fin (⦋q⦌.len + 1)) :
    (back h).toOrderHom j =
      (⟨n - q + j, by simp only [len_mk] at j ⊢; omega⟩ : Fin (⦋n⦌.len + 1)) :=
  rfl

@[simp]
theorem δ_toOrderHom_apply {n : ℕ} (i : Fin (n + 2)) (j : Fin (⦋n⦌.len + 1)) :
    (δ i).toOrderHom j = i.succAbove j := rfl

/-- Two maps in the simplex category are equal if their values agree as natural numbers. -/
theorem hom_ext_val {a b : ℕ} {f g : ⦋a⦌ ⟶ ⦋b⦌}
    (h : ∀ j : Fin (a + 1), (f.toOrderHom j : ℕ) = g.toOrderHom j) : f = g := by
  apply Hom.ext
  apply OrderHom.ext
  funext j
  exact Fin.ext (h j)

@[simp]
theorem front_refl (n : ℕ) : front (le_refl n) = 𝟙 ⦋n⦌ :=
  hom_ext_val fun j ↦ by simp

@[simp]
theorem back_refl (n : ℕ) : back (le_refl n) = 𝟙 ⦋n⦌ :=
  hom_ext_val fun j ↦ by simp

theorem front_comp_front {p m n : ℕ} (h₁ : p ≤ m) (h₂ : m ≤ n) :
    front h₁ ≫ front h₂ = front (h₁.trans h₂) :=
  hom_ext_val fun j ↦ by simp

theorem back_comp_back {r m n : ℕ} (h₁ : r ≤ m) (h₂ : m ≤ n) :
    back h₁ ≫ back h₂ = back (h₁.trans h₂) :=
  hom_ext_val fun j ↦ by simp; omega

theorem back_comp_front {p q r m m' n : ℕ} (h₁ : p + q = m) (h₂ : m + r = n) (h₃ : q + r = m')
    (_h₄ : p + m' = n) :
    back (show q ≤ m by omega) ≫ front (show m ≤ n by omega) =
      front (show q ≤ m' by omega) ≫ back (show m' ≤ n by omega) :=
  hom_ext_val fun j ↦ by simp; omega

/-- Prove an equality of maps `⦋a⦌ ⟶ ⦋b⦌` built from `front`, `back` and face maps by computing
their values, splitting the cases of `Fin.succAbove`, and using `omega`. -/
local macro "simplex_ext" : tactic => `(tactic| (
  refine hom_ext_val fun j ↦ ?_
  simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, front_toOrderHom_apply,
    back_toOrderHom_apply, δ_toOrderHom_apply, Fin.succAbove, Fin.lt_def, apply_ite Fin.val,
    Fin.val_castSucc, Fin.val_succ, Fin.val_mk, Fin.val_last, Fin.val_zero] <;>
  (try split_ifs) <;> omega))

/-! The identities between face maps and front and back faces used in the Leibniz rule. Here
`p + q = n`, and we compose with the face maps `δ i : ⦋n⦌ ⟶ ⦋n + 1⦌`. -/

theorem front_comp_δ_of_le {p n : ℕ} (h : p ≤ n) (i : Fin (n + 2)) (hi : (i : ℕ) ≤ p) :
    front h ≫ δ i = δ ⟨i, by omega⟩ ≫ front (show p + 1 ≤ n + 1 by omega) :=
  by simplex_ext

theorem back_comp_δ_of_le {p q n : ℕ} (h : p + q = n) (i : Fin (n + 2)) (hi : (i : ℕ) ≤ p) :
    back (show q ≤ n by omega) ≫ δ i = back (show q ≤ n + 1 by omega) :=
  by simplex_ext

theorem front_comp_δ_of_lt {p n : ℕ} (h : p ≤ n) (i : Fin (n + 2)) (hi : p < (i : ℕ)) :
    front h ≫ δ i = front (show p ≤ n + 1 by omega) :=
  by simplex_ext

theorem back_comp_δ_of_lt {p q n : ℕ} (h : p + q = n) (i : Fin (n + 2)) (hi : p < (i : ℕ)) :
    back (show q ≤ n by omega) ≫ δ i =
      δ ⟨i - p, by omega⟩ ≫ back (show q + 1 ≤ n + 1 by omega) :=
  by simplex_ext

theorem δ_last_comp_front {p n : ℕ} (h : p + 1 ≤ n) :
    δ (Fin.last (p + 1)) ≫ front h = front (show p ≤ n by omega) :=
  by simplex_ext

theorem δ_zero_comp_back {q n : ℕ} (h : q + 1 ≤ n) :
    δ 0 ≫ back h = back (show q ≤ n by omega) :=
  by simplex_ext

end SimplexCategory

namespace SSet

open SimplexCategory

variable (X : SSet.{u}) (R : Type v) [CommRing R]

/-- The cochains of `X` with coefficients in `R`, as a cosimplicial `R`-module: in degree `n`
the functions `X _⦋n⦌ → R`, and a map `⦋m⦌ ⟶ ⦋n⦌` acts by precomposition with
`X _⦋n⦌ → X _⦋m⦌`. -/
@[simps]
def cochainCosimplicialObject : CosimplicialObject (ModuleCat.{max u v} R) where
  obj n := ModuleCat.of R (X.obj (op n) → R)
  map f := ModuleCat.ofHom (LinearMap.funLeft R R (X.map f.op))
  map_id n := by ext; simp
  map_comp f g := by ext; simp

/-- The cochain complex of `X` with coefficients in `R`: Mathlib's alternating coface map complex
of `SSet.cochainCosimplicialObject`. In degree `n` it is `X _⦋n⦌ → R`, and its differential is
`SSet.coboundary` (`SSet.cochainCochainComplex_d`). -/
noncomputable abbrev cochainCochainComplex : CochainComplex (ModuleCat.{max u v} R) ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).obj (X.cochainCosimplicialObject R)

/-- The coboundary of an `n`-cochain: `(δ f)(x) = ∑ᵢ (-1)ⁱ f(dᵢ x)`. -/
def coboundary (n : ℕ) : (X _⦋n⦌ → R) →ₗ[R] (X _⦋n + 1⦌ → R) where
  toFun f x := ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) * f (X.δ i x)
  map_add' f g := by ext x; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by ext x; simp [Finset.mul_sum, mul_left_comm]

variable {X R}

theorem coboundary_apply {n : ℕ} (f : X _⦋n⦌ → R) (x : X _⦋n + 1⦌) :
    X.coboundary R n f x = ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) * f (X.δ i x) := rfl

variable (X R) in
theorem objD_cochainCosimplicialObject (n : ℕ) :
    (AlgebraicTopology.AlternatingCofaceMapComplex.objD (X.cochainCosimplicialObject R) n).hom =
      X.coboundary R n := by
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  simp only [AlgebraicTopology.AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum,
    ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
  erw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  erw [Pi.smul_apply]
  rw [zsmul_eq_mul]
  push_cast
  rfl

variable (X R) in
theorem cochainCochainComplex_d (n : ℕ) :
    ((X.cochainCochainComplex R).d n (n + 1)).hom = X.coboundary R n :=
  (congrArg ModuleCat.Hom.hom (CochainComplex.of_d _
    (AlgebraicTopology.AlternatingCofaceMapComplex.objD (X.cochainCosimplicialObject R)) n)).trans
    (objD_cochainCosimplicialObject X R n)

/-- `δ ∘ δ = 0`, from Mathlib's alternating coface map complex. -/
@[simp]
theorem coboundary_coboundary {n : ℕ} (f : X _⦋n⦌ → R) :
    X.coboundary R (n + 1) (X.coboundary R n f) = 0 := by
  have := congrArg (fun φ ↦ φ.hom f)
    ((X.cochainCochainComplex R).d_comp_d n (n + 1) (n + 1 + 1))
  simp only [ModuleCat.hom_comp, cochainCochainComplex_d, ModuleCat.hom_zero] at this
  exact this

theorem coboundary_comp_coboundary (n : ℕ) :
    X.coboundary R (n + 1) ∘ₗ X.coboundary R n = 0 :=
  LinearMap.ext coboundary_coboundary

/-! ### The cup product -/

/-- The **cup product** of a `p`-cochain and a `q`-cochain, as an `n`-cochain for `p + q = n`
(Alexander–Whitney): `(f ⌣ g)(x) = f(front face of x) * g(back face of x)`. -/
def cup {p q n : ℕ} (h : p + q = n) (f : X _⦋p⦌ → R) (g : X _⦋q⦌ → R) : X _⦋n⦌ → R :=
  fun x ↦ f (X.map (front (show p ≤ n by omega)).op x) * g (X.map (back (show q ≤ n by omega)).op x)

/-- The cup product of cochains, with the target degree the sum of the degrees. -/
scoped infixl:70 " ⌣ " => cup rfl

theorem cup_apply {p q n : ℕ} (h : p + q = n) (f : X _⦋p⦌ → R) (g : X _⦋q⦌ → R) (x : X _⦋n⦌) :
    cup h f g x =
      f (X.map (front (show p ≤ n by omega)).op x) * g (X.map (back (show q ≤ n by omega)).op x) :=
  rfl

/-- The cup product with fixed degrees is bilinear. -/
def cupBilin {p q n : ℕ} (h : p + q = n) :
    (X _⦋p⦌ → R) →ₗ[R] (X _⦋q⦌ → R) →ₗ[R] (X _⦋n⦌ → R) :=
  LinearMap.mk₂ R (cup h)
    (fun _ _ _ ↦ by ext; simp [cup_apply, add_mul])
    (fun _ _ _ ↦ by ext; simp [cup_apply, mul_assoc])
    (fun _ _ _ ↦ by ext; simp [cup_apply, mul_add])
    (fun _ _ _ ↦ by ext; simp [cup_apply, mul_left_comm])

@[simp]
theorem cupBilin_apply {p q n : ℕ} (h : p + q = n) (f : X _⦋p⦌ → R) (g : X _⦋q⦌ → R) :
    cupBilin h f g = cup h f g := rfl

theorem cup_add {p q n : ℕ} (h : p + q = n) (f : X _⦋p⦌ → R) (g g' : X _⦋q⦌ → R) :
    cup h f (g + g') = cup h f g + cup h f g' := (cupBilin h f).map_add g g'

theorem add_cup {p q n : ℕ} (h : p + q = n) (f f' : X _⦋p⦌ → R) (g : X _⦋q⦌ → R) :
    cup h (f + f') g = cup h f g + cup h f' g := by
  simp only [← cupBilin_apply, map_add, LinearMap.add_apply]

theorem cup_smul {p q n : ℕ} (h : p + q = n) (c : R) (f : X _⦋p⦌ → R) (g : X _⦋q⦌ → R) :
    cup h f (c • g) = c • cup h f g := (cupBilin h f).map_smul c g

theorem smul_cup {p q n : ℕ} (h : p + q = n) (c : R) (f : X _⦋p⦌ → R) (g : X _⦋q⦌ → R) :
    cup h (c • f) g = c • cup h f g := by
  simp only [← cupBilin_apply, map_smul, LinearMap.smul_apply]

@[simp]
theorem cup_zero {p q n : ℕ} (h : p + q = n) (f : X _⦋p⦌ → R) :
    cup h f (0 : X _⦋q⦌ → R) = 0 := (cupBilin h f).map_zero

@[simp]
theorem zero_cup {p q n : ℕ} (h : p + q = n) (g : X _⦋q⦌ → R) :
    cup h (0 : X _⦋p⦌ → R) g = 0 := by
  simp only [← cupBilin_apply, map_zero, LinearMap.zero_apply]

/-- The constant `0`-cochain `1` is a left unit for the cup product. -/
@[simp]
theorem one_cup {q : ℕ} (g : X _⦋q⦌ → R) : cup (zero_add q) (1 : X _⦋0⦌ → R) g = g := by
  ext x
  simp [cup_apply]

/-- The constant `0`-cochain `1` is a right unit for the cup product. -/
@[simp]
theorem cup_one {p : ℕ} (f : X _⦋p⦌ → R) : cup (add_zero p) f (1 : X _⦋0⦌ → R) = f := by
  ext x
  simp [cup_apply]

/-- The cup product is **associative**. -/
theorem cup_assoc {p q r m m' n : ℕ} (h₁ : p + q = m) (h₂ : m + r = n) (h₃ : q + r = m')
    (h₄ : p + m' = n) (f : X _⦋p⦌ → R) (g : X _⦋q⦌ → R) (k : X _⦋r⦌ → R) :
    cup h₂ (cup h₁ f g) k = cup h₄ f (cup h₃ g k) := by
  ext x
  simp only [cup_apply, ← Functor.map_comp_apply, ← op_comp, front_comp_front, back_comp_back,
    back_comp_front h₁ h₂ h₃ h₄, mul_assoc]

/-! ### The Leibniz rule -/

private theorem map_δ {n : ℕ} (x : X _⦋n + 1⦌) {m : ℕ} (i : Fin (n + 2)) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    X.map f.op (X.δ i x) = X.map (f ≫ δ i).op x := by
  rw [op_comp, Functor.map_comp_apply]
  rfl

private theorem δ_map {n : ℕ} (x : X _⦋n⦌) {m : ℕ} (i : Fin (m + 2)) (f : ⦋m + 1⦌ ⟶ ⦋n⦌) :
    X.δ i (X.map f.op x) = X.map (δ i ≫ f).op x := by
  rw [op_comp, Functor.map_comp_apply]
  rfl

/-- The **Leibniz rule**: `δ(f ⌣ g) = δf ⌣ g + (-1)ᵖ f ⌣ δg`. -/
theorem coboundary_cup {p q n : ℕ} (h : p + q = n) (f : X _⦋p⦌ → R) (g : X _⦋q⦌ → R) :
    X.coboundary R n (cup h f g) =
      cup (show p + 1 + q = n + 1 by omega) (X.coboundary R p f) g +
        (-1 : R) ^ p • cup (show p + (q + 1) = n + 1 by omega) f (X.coboundary R q g) := by
  ext x
  -- Split the sum over the faces of `x` into the faces `i ≤ p` and `i > p`.
  rw [coboundary_apply, ← Fin.sum_congr' _ (show p + 1 + (q + 1) = n + 2 by omega),
    Fin.sum_univ_add]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cup_apply, coboundary_apply,
    Fin.sum_univ_castSucc (n := p + 1), Fin.sum_univ_succ (n := q + 1), map_δ, δ_map]
  have e₁ : ∀ i : Fin (p + 1), front (show p ≤ n by omega) ≫
      δ (Fin.cast (show p + 1 + (q + 1) = n + 2 by omega) (Fin.castAdd (q + 1) i)) =
      δ i.castSucc ≫ front (show p + 1 ≤ n + 1 by omega) := fun i ↦
    front_comp_δ_of_le _ _ (by simp; omega)
  have e₂ : ∀ i : Fin (p + 1), back (show q ≤ n by omega) ≫
      δ (Fin.cast (show p + 1 + (q + 1) = n + 2 by omega) (Fin.castAdd (q + 1) i)) =
      back (show q ≤ n + 1 by omega) := fun i ↦ back_comp_δ_of_le h _ (by simp; omega)
  have e₃ : ∀ j : Fin (q + 1), front (show p ≤ n by omega) ≫
      δ (Fin.cast (show p + 1 + (q + 1) = n + 2 by omega) (Fin.natAdd (p + 1) j)) =
      front (show p ≤ n + 1 by omega) := fun j ↦ front_comp_δ_of_lt _ _ (by simp; omega)
  have e₄ : ∀ j : Fin (q + 1), back (show q ≤ n by omega) ≫
      δ (Fin.cast (show p + 1 + (q + 1) = n + 2 by omega) (Fin.natAdd (p + 1) j)) =
      δ j.succ ≫ back (show q + 1 ≤ n + 1 by omega) := by
    intro j
    rw [back_comp_δ_of_lt h _ (by simp; omega)]
    congr 2
    ext
    simp; omega
  simp only [e₁, e₂, e₃, e₄, δ_last_comp_front, δ_zero_comp_back, Fin.val_cast, Fin.val_castAdd,
    Fin.val_natAdd, Fin.val_castSucc, Fin.val_succ, Fin.val_last, Fin.val_zero, Finset.mul_sum,
    Finset.sum_mul, add_mul, mul_add]
  have hA : ∀ a b c : R, (-1 : R) ^ (p + 1) * a * b + ((-1) ^ p * (a * ((-1) ^ 0 * b)) + c) = c :=
    fun _ _ _ ↦ by ring
  rw [add_assoc, hA]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Naturality -/

variable {Y : SSet.{u}}

variable (R) in
/-- A map of simplicial sets `φ : X ⟶ Y` pulls back `n`-cochains on `Y` to `n`-cochains on `X`. -/
def cochainMap (φ : X ⟶ Y) (n : ℕ) : (Y _⦋n⦌ → R) →ₗ[R] (X _⦋n⦌ → R) :=
  LinearMap.funLeft R R (φ.app (op ⦋n⦌))

@[simp]
theorem cochainMap_apply (φ : X ⟶ Y) {n : ℕ} (f : Y _⦋n⦌ → R) (x : X _⦋n⦌) :
    cochainMap R φ n f x = f (φ.app _ x) := rfl

@[simp]
theorem cochainMap_id (n : ℕ) : cochainMap R (𝟙 X) n = LinearMap.id := rfl

theorem cochainMap_comp {Z : SSet.{u}} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (n : ℕ) :
    cochainMap R (φ ≫ ψ) n = cochainMap R φ n ∘ₗ cochainMap R ψ n := rfl

/-- Pulling back commutes with the coboundary. -/
theorem cochainMap_coboundary (φ : X ⟶ Y) {n : ℕ} (f : Y _⦋n⦌ → R) :
    cochainMap R φ (n + 1) (Y.coboundary R n f) = X.coboundary R n (cochainMap R φ n f) := by
  ext x
  simp only [cochainMap_apply, coboundary_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  exact (NatTrans.naturality_apply φ _ x).symm

/-- Pulling back commutes with the cup product. -/
theorem cochainMap_cup (φ : X ⟶ Y) {p q n : ℕ} (h : p + q = n) (f : Y _⦋p⦌ → R)
    (g : Y _⦋q⦌ → R) :
    cochainMap R φ n (cup h f g) = cup h (cochainMap R φ p f) (cochainMap R φ q g) := by
  ext x
  simp only [cochainMap_apply, cup_apply, NatTrans.naturality_apply]

@[simp]
theorem cochainMap_one (φ : X ⟶ Y) : cochainMap R φ 0 (1 : Y _⦋0⦌ → R) = 1 := rfl

end SSet
