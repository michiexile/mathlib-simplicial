/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.Algebra.Homology.MorseReduction
public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.MorseInequalities

/-!
# The discrete Morse complex

Let `V` be a gradient vector field on a finite complex `K`, and `R` any ring. The **Morse complex**
of `V` has the free `R`-module on the critical `n`-faces in degree `n`, and it is chain homotopy
equivalent to the oriented chain complex of `K` (`DiscreteVectorField.morseHomotopyEquiv`). In
particular it computes the simplicial homology of `K` with coefficients in `R`
(`DiscreteVectorField.homologyIsoMorse`), integrally as well as over fields, so torsion is
preserved. This is Forman's theorem, in the algebraic form of Sköldberg, Kozlov and
Jöllenbeck–Welker.

## How it works

Every face is critical, the bottom `σ` of a pair `(σ, τ)`, or the top `τ` of a pair. For pairs
with bottom of dimension `n` (indexed by `V.pairsOfDim n`), consider the block of the boundary
map from the tops to the bottoms,

  `A = (bottom coefficients) ∘ ∂ ∘ (top faces) : R[pairs] → R[pairs]`
  (`DiscreteVectorField.matchingMatrix`).

The coefficient of `σ'` in `∂τ` is `±1` if `σ' ⊆ τ` and `0` otherwise
(`isUnit_orientedBoundary_single_apply`). So the diagonal of `A` consists of units, and an
off-diagonal entry `(σ', τ)` is nonzero only if `(σ, τ) → (σ', τ')` is a step of a `V`-path.
Since `V` is a gradient, `V`-paths have no cycles, and `A` is triangular with unit diagonal in a
`V`-path order: it is invertible over any ring (`matchingMatrix_bijective`).

Let `h : Cₙ → Cₙ₊₁` read off the bottom coefficients, apply `A⁻¹` and return the corresponding
combination of tops. Then `h` is a partial inverse of `∂` (`h ∘ ∂ ∘ h = h`, `h ∘ h = 0`) that
vanishes on critical faces and never produces them, and `𝟙 - (∂h + h∂)` kills the noncritical
part. This is exactly a `HomologicalComplex.MorseReduction`, so the abstract theorem in
`Algebra/Homology/MorseReduction.lean` produces the Morse complex and the homotopy equivalence.

The Morse differential is `∂ᴹ = ∂ - ∂ ∘ h ∘ ∂` between critical faces
(`morseComplex_d_eq`).

## Gradient paths

Forman's vector field operator `V : Cₙ → Cₙ₊₁` sends the bottom `σ` of a pair `(σ, τ)` to
`-⟨∂τ, σ⟩⁻¹ τ` and other faces to `0` (`vectorFieldMap`). The endomorphism `𝟙 + ∂V` of `Cₙ`
(`pathStep`) is one step along gradient paths: it replaces `σ` by the signed sum of the other
faces of `τ`. On bottom coefficients it acts by a matrix supported on `V`-path steps, which is
nilpotent because `V`-paths have no cycles (`pairStep_pow_eq_zero`). From `h ∂ V = V` one gets
`∂ ∘ h = 𝟙 - (𝟙 + ∂V)^M` for `M` at least the number of pairs (`boundary_partialInverse`), and
hence **Forman's formula**

  `∂ᴹ = proj ∘ (𝟙 + ∂V)^M ∘ ∂` (`morseComplex_d_eq_pathStep_pow`).

Expanding the power, the coefficient of a critical `σ` in `∂ᴹ τ` is the sum over gradient paths
`τ ⊃ σ₀ ↗ τ₀ ⊃ σ₁ ↗ τ₁ ⊃ ⋯ ⊃ σ` of the products of the boundary coefficients along the path, each
upward step `σᵢ ↗ τᵢ` contributing `-⟨∂τᵢ, σᵢ⟩⁻¹`.

## Main declarations

* `DiscreteVectorField.CritFace`: the critical `n`-faces, as a type.
* `DiscreteVectorField.matchingMatrix`, `DiscreteVectorField.matchingMatrix_bijective`.
* `DiscreteVectorField.morseReduction`: the Morse reduction of the oriented chain complex.
* `DiscreteVectorField.morseComplex`: the Morse complex, with `morseComplex_d_eq`.
* `DiscreteVectorField.vectorFieldMap`, `DiscreteVectorField.pathStep`: Forman's `V` and `𝟙 + ∂V`.
* `DiscreteVectorField.morseComplex_d_eq_pathStep_pow`: the Morse differential along gradient
  paths.
* `DiscreteVectorField.morseHomotopyEquiv`: oriented chains ≃ Morse complex (chain homotopy).
* `DiscreteVectorField.homologyIsoMorse`: `Hₙ(K; R) ≅ Hₙ(Morse complex)`.
* `DiscreteVectorField.isZero_homology_of_isEmpty`: no critical `n`-faces implies `Hₙ(K; R) = 0`.
* `DiscreteVectorField.nat_card_critFace`: the Morse complex has rank `mₙ` in degree `n`.

## References

* R. Forman, *Morse theory for cell complexes*, Adv. Math. 134 (1998).
* E. Sköldberg, *Morse theory from an algebraic viewpoint*, Trans. AMS 358 (2006).
* D. Kozlov, *Combinatorial Algebraic Topology*, Springer 2008, Chapter 11.
-/

@[expose] public section

open CategoryTheory Finset

universe u

namespace PreAbstractSimplicialComplex

variable {ι : Type u} {K : PreAbstractSimplicialComplex ι}

namespace DiscreteVectorField

variable (V : K.DiscreteVectorField)

/-! ### Faces of pairs -/

theorem bottomFace_injective (n : ℕ) : Function.Injective (V.bottomFace (n := n)) :=
  fun p q h ↦ Subtype.ext (V.eq_of_share _ (mem_filter.1 p.property).1 _ (mem_filter.1 q.property).1
    (.inl (congrArg Subtype.val h)))

theorem topFace_injective (n : ℕ) : Function.Injective (V.topFace (n := n)) :=
  fun p q h ↦ Subtype.ext (V.eq_of_share _ (mem_filter.1 p.property).1 _ (mem_filter.1 q.property).1
    (.inr (.inr (.inr (congrArg Subtype.val h)))))

theorem topFace_ne_bottomFace {n : ℕ} (p : V.pairsOfDim n) (q : V.pairsOfDim (n + 1)) :
    V.topFace p ≠ V.bottomFace q := fun h ↦
  V.fst_ne_snd_of_mem (mem_filter.1 q.property).1 (mem_filter.1 p.property).1
    (congrArg Subtype.val h).symm

theorem bottomFace_subset_topFace {n : ℕ} (p : V.pairsOfDim n) :
    (V.bottomFace p).val ⊆ (V.topFace p).val :=
  V.fst_subset_snd _ (mem_filter.1 p.property).1

/-- A matched vertex is the bottom of a pair. -/
theorem exists_bottomFace_of_isMatched_zero (s : K.facesOfDim 0) (h : V.IsMatched s.val) :
    ∃ q, V.bottomFace q = s := by
  obtain ⟨p, hp, h | h⟩ := h
  · exact ⟨⟨p, mem_filter.2 ⟨hp, by rw [h]; exact s.property.2⟩⟩, Subtype.ext h⟩
  · have h1 := V.card_snd p hp
    have h2 := (K.nonempty_of_mem (V.fst_mem p hp)).card_pos
    have h3 := s.property.2
    rw [← h] at h3
    omega

/-- A matched `(m+1)`-face is the bottom of a pair in dimension `m + 1` or the top of a pair in
dimension `m`. -/
theorem exists_of_isMatched_succ {m : ℕ} (s : K.facesOfDim (m + 1)) (h : V.IsMatched s.val) :
    (∃ q, V.bottomFace q = s) ∨ ∃ q : V.pairsOfDim m, V.topFace q = s := by
  obtain ⟨p, hp, h | h⟩ := h
  · exact .inl ⟨⟨p, mem_filter.2 ⟨hp, by rw [h]; exact s.property.2⟩⟩, Subtype.ext h⟩
  · refine .inr ⟨⟨p, mem_filter.2 ⟨hp, ?_⟩⟩, Subtype.ext h⟩
    have h1 := V.card_snd p hp
    have h3 := s.property.2
    rw [← h] at h3
    omega

/-- The critical `n`-faces of `V`, as a type. -/
abbrev CritFace (n : ℕ) : Type u := {s : K.facesOfDim n // V.IsCritical s.val}

theorem not_isCritical_bottomFace {n : ℕ} (q : V.pairsOfDim n) :
    ¬ V.IsCritical (V.bottomFace q).val :=
  fun h ↦ h.2 ⟨q.val, (mem_filter.1 q.property).1, .inl rfl⟩

theorem not_isCritical_topFace {n : ℕ} (q : V.pairsOfDim n) : ¬ V.IsCritical (V.topFace q).val :=
  fun h ↦ h.2 ⟨q.val, (mem_filter.1 q.property).1, .inr rfl⟩

/-- On a finite complex, `V`-paths of a gradient can also not be followed forwards forever. -/
theorem IsGradient.wellFounded_flip [Finite ι] {V : K.DiscreteVectorField} (hV : V.IsGradient) :
    WellFounded (flip V.PathRel) := by
  have h := V.isGradient_iff.1 hV
  have : Finite V.pairs := inferInstance
  have : IsTrans V.pairs (Relation.TransGen (flip V.PathRel)) := ⟨fun _ _ _ ↦ .trans⟩
  have : Std.Irrefl (Relation.TransGen (flip V.PathRel)) :=
    ⟨fun p hp ↦ h p (Relation.transGen_swap.1 hp)⟩
  exact Subrelation.wf (fun h ↦ .single h)
    (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen (flip V.PathRel)))

/-! ### The matching matrix -/

variable (R : Type u) [Ring R]

/-- The coefficients of a chain on the bottom faces of the pairs in dimension `n`. -/
noncomputable def bottomCoeffs (n : ℕ) : (K.facesOfDim n →₀ R) →ₗ[R] (V.pairsOfDim n →₀ R) :=
  Finsupp.lcomapDomain _ (V.bottomFace_injective n)

/-- The chain `∑ c_p τ_p` on the top faces of the pairs in dimension `n`. -/
noncomputable def topChain (n : ℕ) : (V.pairsOfDim n →₀ R) →ₗ[R] (K.facesOfDim (n + 1) →₀ R) :=
  Finsupp.lmapDomain R R V.topFace

/-- The inclusion of chains on critical faces. -/
noncomputable def critIncl (n : ℕ) : (V.CritFace n →₀ R) →ₗ[R] (K.facesOfDim n →₀ R) :=
  Finsupp.lmapDomain R R Subtype.val

/-- The restriction of a chain to the critical faces. -/
noncomputable def critProj (n : ℕ) : (K.facesOfDim n →₀ R) →ₗ[R] (V.CritFace n →₀ R) :=
  Finsupp.lcomapDomain _ Subtype.val_injective

variable {R}

@[simp]
theorem bottomCoeffs_apply {n : ℕ} (x : K.facesOfDim n →₀ R) (q : V.pairsOfDim n) :
    V.bottomCoeffs R n x q = x (V.bottomFace q) := by
  simp [bottomCoeffs]

@[simp]
theorem topChain_single {n : ℕ} (p : V.pairsOfDim n) (r : R) :
    V.topChain R n (Finsupp.single p r) = Finsupp.single (V.topFace p) r := by
  simp [topChain]

@[simp]
theorem critIncl_single {n : ℕ} (s : V.CritFace n) (r : R) :
    V.critIncl R n (Finsupp.single s r) = Finsupp.single s.val r := by
  simp [critIncl]

@[simp]
theorem critProj_apply {n : ℕ} (x : K.facesOfDim n →₀ R) (s : V.CritFace n) :
    V.critProj R n x s = x s.val := by
  simp [critProj]

variable (R)

open scoped Classical in
theorem critIncl_critProj_single {n : ℕ} (s : K.facesOfDim n) (r : R) :
    V.critIncl R n (V.critProj R n (Finsupp.single s r)) =
      if V.IsCritical s.val then Finsupp.single s r else 0 := by
  classical
  split_ifs with h
  · have : V.critProj R n (Finsupp.single s r) = Finsupp.single ⟨s, h⟩ r := by
      ext a
      simp only [critProj_apply, Finsupp.single_apply, Subtype.ext_iff]
    rw [this, critIncl_single]
  · have : V.critProj R n (Finsupp.single s r) = 0 := by
      ext a
      rw [critProj_apply, Finsupp.single_eq_of_ne' (fun e : s = a.val ↦ h (e ▸ a.property)),
        FunLike.coe_zero, Pi.zero_apply]
    rw [this, map_zero]

theorem critProj_critIncl (n : ℕ) : V.critProj R n ∘ₗ V.critIncl R n = LinearMap.id := by
  refine LinearMap.ext fun x ↦ Finsupp.ext fun a ↦ ?_
  rw [LinearMap.comp_apply, critProj_apply, critIncl, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_apply_of_injective Subtype.val_injective, LinearMap.id_apply]

theorem bottomCoeffs_critIncl (n : ℕ) : V.bottomCoeffs R n ∘ₗ V.critIncl R n = 0 := by
  classical
  ext s q
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, critIncl_single, bottomCoeffs_apply,
    LinearMap.zero_apply, FunLike.coe_zero, Pi.zero_apply, Finsupp.single_apply]
  exact ite_eq_right fun e : V.bottomFace q = s.val ↦
    V.not_isCritical_bottomFace q (e.symm ▸ s.property)

theorem critProj_topChain (n : ℕ) : V.critProj R (n + 1) ∘ₗ V.topChain R n = 0 := by
  classical
  ext p s
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, topChain_single, critProj_apply,
    LinearMap.zero_apply, FunLike.coe_zero, Pi.zero_apply, Finsupp.single_apply]
  exact ite_eq_right fun e : s.val = V.topFace p ↦ V.not_isCritical_topFace p (e.symm ▸ s.property)

theorem bottomCoeffs_topChain (n : ℕ) : V.bottomCoeffs R (n + 1) ∘ₗ V.topChain R n = 0 := by
  classical
  ext p q
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, topChain_single, bottomCoeffs_apply,
    LinearMap.zero_apply, FunLike.coe_zero, Pi.zero_apply, Finsupp.single_apply]
  exact ite_eq_right (V.topFace_ne_bottomFace p q).symm

variable [LinearOrder ι]


/-- If the `n`-face `s` is contained in the `(n+1)`-face `t`, it appears in `∂t` with a unit
coefficient (namely `±1`), over any ring. -/
theorem _root_.PreAbstractSimplicialComplex.isUnit_orientedBoundary_single_apply {n : ℕ}
    (t : K.facesOfDim (n + 1)) (s : K.facesOfDim n) (h : s.val ⊆ t.val) :
    IsUnit (K.orientedBoundary R n (Finsupp.single t 1) s) := by
  obtain ⟨i₀, hi₀⟩ := exists_faceErase_eq t s h
  rw [orientedBoundary_single, sum_apply, sum_eq_single i₀]
  · rw [smul_apply, Finsupp.single_apply, ite_eq_left hi₀.symm, zsmul_eq_mul, mul_one]
    push_cast
    exact isUnit_one.neg.pow _
  · intro i _ hi
    rw [smul_apply, Finsupp.single_apply,
      ite_eq_right fun e ↦ hi (faceErase_injective t (e.symm.trans hi₀.symm)), smul_zero]
  · intro h; exact absurd (mem_univ _) h

/-- The block of the boundary from the top faces to the bottom faces of the pairs in dimension
`n`. -/
noncomputable def matchingMatrix (n : ℕ) : (V.pairsOfDim n →₀ R) →ₗ[R] (V.pairsOfDim n →₀ R) :=
  V.bottomCoeffs R n ∘ₗ K.orientedBoundary R n ∘ₗ V.topChain R n

theorem matchingMatrix_single_apply {n : ℕ} (p q : V.pairsOfDim n) (r : R) :
    V.matchingMatrix R n (Finsupp.single p r) q =
      r * K.orientedBoundary R n (Finsupp.single (V.topFace p) 1) (V.bottomFace q) := by
  rw [matchingMatrix, LinearMap.comp_apply, LinearMap.comp_apply, topChain_single,
    bottomCoeffs_apply, ← Finsupp.smul_single_one, map_smul, smul_apply, smul_eq_mul]

theorem isUnit_matchingMatrix_single_apply_self {n : ℕ} (p : V.pairsOfDim n) :
    IsUnit (V.matchingMatrix R n (Finsupp.single p 1) p) := by
  rw [matchingMatrix_single_apply, one_mul]
  exact isUnit_orientedBoundary_single_apply R _ _ (V.bottomFace_subset_topFace p)

/-- The pairs in dimension `n`, as pairs of `V`. -/
def pairsOfDimIncl {n : ℕ} (p : V.pairsOfDim n) : V.pairs := ⟨p.val, (mem_filter.1 p.property).1⟩

/-- An off-diagonal entry of the matching matrix is zero unless it is a `V`-path step. -/
theorem pathRel_of_matchingMatrix_single_apply_ne_zero {n : ℕ} {p q : V.pairsOfDim n} (hpq : p ≠ q)
    {r : R} (h : V.matchingMatrix R n (Finsupp.single p r) q ≠ 0) :
    V.PathRel (V.pairsOfDimIncl p) (V.pairsOfDimIncl q) := by
  refine ⟨fun e ↦ hpq (Subtype.ext (by simpa [pairsOfDimIncl] using congrArg Subtype.val e)),
    ?_, ?_⟩
  · by_contra hsub
    rw [matchingMatrix_single_apply, orientedBoundary_single_apply_eq_zero R _ _ hsub,
      mul_zero] at h
    exact h rfl
  · change q.val.1.card = p.val.1.card
    rw [(mem_filter.1 q.property).2, (mem_filter.1 p.property).2]

theorem matchingMatrix_injective [Finite ι] {V : K.DiscreteVectorField} (hV : V.IsGradient)
    (n : ℕ) : Function.Injective (V.matchingMatrix R n) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  by_contra hne
  have hwf : WellFounded (fun p q : V.pairsOfDim n ↦ V.PathRel (V.pairsOfDimIncl p)
      (V.pairsOfDimIncl q)) := InvImage.wf _ hV
  obtain ⟨m, hm, hmin⟩ := hwf.has_min {p | x p ≠ 0}
    (by by_contra h; exact hne (Finsupp.ext fun p ↦ by by_contra hp; exact h ⟨p, hp⟩))
  have h := congrArg (fun c ↦ c m) hx
  simp only [FunLike.coe_zero, Pi.zero_apply] at h
  conv at h => lhs; rw [← Finsupp.sum_single x, map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
  rw [sum_eq_single m] at h
  · rw [← Finsupp.smul_single_one, map_smul, smul_apply, smul_eq_mul] at h
    exact hm ((V.isUnit_matchingMatrix_single_apply_self R m).mul_left_eq_zero.1 h)
  · intro p _ hpm
    by_contra hp
    exact hmin p (fun e ↦ hp (by rw [e, Finsupp.single_zero, map_zero, FunLike.coe_zero,
      Pi.zero_apply])) (V.pathRel_of_matchingMatrix_single_apply_ne_zero R hpm hp)
  · intro hms
    exact absurd (Finsupp.notMem_support_iff.1 hms) hm

theorem matchingMatrix_surjective [Finite ι] {V : K.DiscreteVectorField} (hV : V.IsGradient)
    (n : ℕ) : Function.Surjective (V.matchingMatrix R n) := by
  classical
  rw [← LinearMap.range_eq_top]
  set S := LinearMap.range (V.matchingMatrix R n)
  have hwf : WellFounded (fun q p : V.pairsOfDim n ↦ V.PathRel (V.pairsOfDimIncl p)
      (V.pairsOfDimIncl q)) := InvImage.wf _ hV.wellFounded_flip
  have key : ∀ p, Finsupp.single p (1 : R) ∈ S := fun p ↦ hwf.induction p fun p ih ↦ by
    set y := V.matchingMatrix R n (Finsupp.single p 1)
    have hy : y ∈ S := LinearMap.mem_range_self _ _
    have herase : y.erase p ∈ S := by
      have : (y.erase p).sum Finsupp.single ∈ S := by
        refine AddSubmonoidClass.finsuppSum_mem _ _ _ fun q hq ↦ ?_
        have hqp : q ≠ p := fun e ↦ hq (by rw [e, Finsupp.erase_same])
        rw [Finsupp.erase_ne hqp] at hq ⊢
        rw [← Finsupp.smul_single_one]
        exact S.smul_mem _ (ih q (V.pathRel_of_matchingMatrix_single_apply_ne_zero R
          (Ne.symm hqp) hq))
      rwa [Finsupp.sum_single] at this
    have hp : Finsupp.single p (y p) ∈ S := by
      rw [eq_sub_of_add_eq (Finsupp.single_add_erase p y)]
      exact S.sub_mem hy herase
    obtain ⟨u, hu⟩ := V.isUnit_matchingMatrix_single_apply_self R p
    have : Finsupp.single p (1 : R) = (↑u⁻¹ : R) • Finsupp.single p (y p) := by
      rw [Finsupp.smul_single, ← hu, smul_eq_mul, Units.inv_mul]
    rw [this]
    exact S.smul_mem _ hp
  rw [eq_top_iff]
  rintro x -
  induction x using Finsupp.induction_linear with
  | zero => exact S.zero_mem
  | add x y hx hy => exact S.add_mem hx hy
  | single p r => rw [← Finsupp.smul_single_one]; exact S.smul_mem _ (key p)

/-- **The matching matrix is invertible** over any ring, for a gradient on a finite complex. -/
theorem matchingMatrix_bijective [Finite ι] {V : K.DiscreteVectorField} (hV : V.IsGradient)
    (n : ℕ) : Function.Bijective (V.matchingMatrix R n) :=
  ⟨matchingMatrix_injective R hV n, matchingMatrix_surjective R hV n⟩

/-! ### Forman's vector field operator and gradient steps -/

/-- The inverse of the diagonal entry `⟨∂τ, σ⟩ = ±1` of the matching matrix at a pair `(σ, τ)`. -/
noncomputable def diagCoeffInv {n : ℕ} (p : V.pairsOfDim n) : R :=
  ↑(V.isUnit_matchingMatrix_single_apply_self R p).unit⁻¹

theorem diagCoeffInv_mul {n : ℕ} (p : V.pairsOfDim n) :
    V.diagCoeffInv R p * V.matchingMatrix R n (Finsupp.single p 1) p = 1 :=
  (V.isUnit_matchingMatrix_single_apply_self R p).val_inv_mul

/-- Multiply the coefficient of each pair `(σ, τ)` by `⟨∂τ, σ⟩⁻¹`. -/
noncomputable def diagInv (n : ℕ) : (V.pairsOfDim n →₀ R) →ₗ[R] (V.pairsOfDim n →₀ R) :=
  Finsupp.linearCombination R fun p ↦ Finsupp.single p (V.diagCoeffInv R p)

theorem diagInv_single {n : ℕ} (p : V.pairsOfDim n) (r : R) :
    V.diagInv R n (Finsupp.single p r) = Finsupp.single p (r * V.diagCoeffInv R p) := by
  rw [diagInv, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]

theorem matchingMatrix_diagInv_single_self {n : ℕ} (p : V.pairsOfDim n) (r : R) :
    V.matchingMatrix R n (V.diagInv R n (Finsupp.single p r)) p = r := by
  have hc : V.matchingMatrix R n (Finsupp.single p 1) p =
      K.orientedBoundary R n (Finsupp.single (V.topFace p) 1) (V.bottomFace p) := by
    rw [matchingMatrix_single_apply, one_mul]
  rw [diagInv_single, matchingMatrix_single_apply, mul_assoc, ← hc, diagCoeffInv_mul, mul_one]

omit [LinearOrder ι] in
theorem bottomCoeffs_single_bottomFace {n : ℕ} (p : V.pairsOfDim n) (r : R) :
    V.bottomCoeffs R n (Finsupp.single (V.bottomFace p) r) = Finsupp.single p r := by
  ext q
  rw [bottomCoeffs_apply]
  rcases eq_or_ne p q with rfl | h
  · simp only [Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne' ((V.bottomFace_injective n).ne h), Finsupp.single_eq_of_ne' h]

omit [LinearOrder ι] in
theorem bottomCoeffs_single_of_forall_ne {n : ℕ} {s : K.facesOfDim n}
    (hs : ∀ q, V.bottomFace q ≠ s) (r : R) : V.bottomCoeffs R n (Finsupp.single s r) = 0 := by
  ext q
  rw [bottomCoeffs_apply, Finsupp.single_eq_of_ne' (hs q).symm, FunLike.coe_zero, Pi.zero_apply]

/-- **Forman's vector field operator** `V : Cₙ → Cₙ₊₁`. It sends the bottom `σ` of a pair
`(σ, τ)` to `-⟨∂τ, σ⟩⁻¹ τ` (`vectorFieldMap_single_bottomFace`), and every other `n`-face to `0`
(`vectorFieldMap_single_of_forall_ne`). The sign makes `σ` cancel in `σ + ∂(Vσ)`. -/
noncomputable def vectorFieldMap (n : ℕ) :
    (K.facesOfDim n →₀ R) →ₗ[R] (K.facesOfDim (n + 1) →₀ R) :=
  -(V.topChain R n ∘ₗ V.diagInv R n ∘ₗ V.bottomCoeffs R n)

theorem vectorFieldMap_single_bottomFace {n : ℕ} (p : V.pairsOfDim n) (r : R) :
    V.vectorFieldMap R n (Finsupp.single (V.bottomFace p) r) =
      -Finsupp.single (V.topFace p) (r * V.diagCoeffInv R p) := by
  simp only [vectorFieldMap, LinearMap.neg_apply, LinearMap.comp_apply,
    bottomCoeffs_single_bottomFace, diagInv_single, topChain_single]

theorem vectorFieldMap_single_of_forall_ne {n : ℕ} {s : K.facesOfDim n}
    (hs : ∀ q, V.bottomFace q ≠ s) (r : R) : V.vectorFieldMap R n (Finsupp.single s r) = 0 := by
  simp only [vectorFieldMap, LinearMap.neg_apply, LinearMap.comp_apply,
    V.bottomCoeffs_single_of_forall_ne R hs, map_zero, neg_zero]

/-- **One step along gradient paths**, the endomorphism `𝟙 + ∂V` of `n`-chains. The bottom `σ`
of a pair `(σ, τ)` is replaced by `σ - ⟨∂τ, σ⟩⁻¹ ∂τ`, which no longer contains `σ`: it is the
signed sum of the other `n`-faces of `τ` (`pathStep_single_bottomFace`,
`pathStep_single_bottomFace_apply_self`). Every other face is fixed
(`pathStep_single_of_forall_ne`). Iterating follows all gradient paths
`σ ↗ τ ⊃ σ' ↗ τ' ⊃ ⋯` at once, accumulating the products of the coefficients along them. -/
noncomputable def pathStep (n : ℕ) : Module.End R (K.facesOfDim n →₀ R) :=
  LinearMap.id + K.orientedBoundary R n ∘ₗ V.vectorFieldMap R n

theorem pathStep_single_bottomFace {n : ℕ} (p : V.pairsOfDim n) (r : R) :
    V.pathStep R n (Finsupp.single (V.bottomFace p) r) = Finsupp.single (V.bottomFace p) r -
      K.orientedBoundary R n (Finsupp.single (V.topFace p) (r * V.diagCoeffInv R p)) := by
  rw [pathStep, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
    vectorFieldMap_single_bottomFace, map_neg, sub_eq_add_neg]

theorem pathStep_single_bottomFace_apply_self {n : ℕ} (p : V.pairsOfDim n) (r : R) :
    V.pathStep R n (Finsupp.single (V.bottomFace p) r) (V.bottomFace p) = 0 := by
  have h := V.matchingMatrix_diagInv_single_self R p r
  rw [diagInv_single, matchingMatrix_single_apply] at h
  rw [pathStep_single_bottomFace, sub_apply, Finsupp.single_eq_same,
    ← Finsupp.smul_single_one, map_smul, smul_apply, smul_eq_mul, h, sub_self]

theorem pathStep_single_of_forall_ne {n : ℕ} {s : K.facesOfDim n}
    (hs : ∀ q, V.bottomFace q ≠ s) (r : R) :
    V.pathStep R n (Finsupp.single s r) = Finsupp.single s r := by
  rw [pathStep, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
    V.vectorFieldMap_single_of_forall_ne R hs, map_zero, add_zero]

/-- The gradient step seen on the bottom coefficients: `𝟙 - A ∘ diag⁻¹` on chains of pairs,
where `A` is the matching matrix (`bottomCoeffs_pathStep`). Its entries are supported on
`V`-path steps, so it is nilpotent for a gradient (`pairStep_pow_eq_zero`). -/
noncomputable def pairStep (n : ℕ) : Module.End R (V.pairsOfDim n →₀ R) :=
  LinearMap.id - V.matchingMatrix R n ∘ₗ V.diagInv R n

theorem bottomCoeffs_pathStep {n : ℕ} (x : K.facesOfDim n →₀ R) :
    V.bottomCoeffs R n (V.pathStep R n x) = V.pairStep R n (V.bottomCoeffs R n x) := by
  change V.bottomCoeffs R n (x + K.orientedBoundary R n
      (-(V.topChain R n (V.diagInv R n (V.bottomCoeffs R n x))))) =
    V.bottomCoeffs R n x - V.matchingMatrix R n (V.diagInv R n (V.bottomCoeffs R n x))
  rw [map_neg, map_add, map_neg, sub_eq_add_neg]
  rfl

theorem bottomCoeffs_pathStep_pow {n : ℕ} (M : ℕ) (x : K.facesOfDim n →₀ R) :
    V.bottomCoeffs R n ((V.pathStep R n ^ M) x) = (V.pairStep R n ^ M) (V.bottomCoeffs R n x) := by
  induction M generalizing x with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ M ih => rw [pow_succ, mul_apply_eq_comp, ih, bottomCoeffs_pathStep, pow_succ,
      mul_apply_eq_comp]

/-- An entry of the gradient step on pairs is zero unless it is a `V`-path step. -/
theorem pathRel_of_pairStep_single_apply_ne_zero {n : ℕ} {p q : V.pairsOfDim n} {r : R}
    (h : V.pairStep R n (Finsupp.single p r) q ≠ 0) :
    V.PathRel (V.pairsOfDimIncl p) (V.pairsOfDimIncl q) := by
  rw [pairStep, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    sub_apply] at h
  rcases eq_or_ne p q with rfl | hpq
  · rw [Finsupp.single_eq_same, matchingMatrix_diagInv_single_self, sub_self] at h
    exact absurd rfl h
  · rw [Finsupp.single_eq_of_ne' hpq, zero_sub, neg_ne_zero, diagInv_single] at h
    exact V.pathRel_of_matchingMatrix_single_apply_ne_zero R hpq h

theorem exists_of_pairStep_apply_ne_zero {n : ℕ} {y : V.pairsOfDim n →₀ R} {q : V.pairsOfDim n}
    (h : V.pairStep R n y q ≠ 0) :
    ∃ p, y p ≠ 0 ∧ V.PathRel (V.pairsOfDimIncl p) (V.pairsOfDimIncl q) := by
  classical
  rw [← Finsupp.sum_single y, map_finsuppSum, Finsupp.sum_apply, Finsupp.sum] at h
  obtain ⟨p, hp, hpq⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨p, Finsupp.mem_support_iff.1 hp, V.pathRel_of_pairStep_single_apply_ne_zero R hpq⟩

/-! ### The partial inverse of the boundary -/

variable [Finite ι] {V} (hV : V.IsGradient)

/-- The matching matrix as a linear equivalence. -/
noncomputable def matchingEquiv (n : ℕ) : (V.pairsOfDim n →₀ R) ≃ₗ[R] (V.pairsOfDim n →₀ R) :=
  LinearEquiv.ofBijective _ (matchingMatrix_bijective R hV n)

/-- The partial inverse `h : Cₙ → Cₙ₊₁` of the boundary: read off the bottom coefficients,
invert the matching matrix, and return the corresponding chain on top faces. -/
noncomputable def partialInverse (n : ℕ) :
    (K.facesOfDim n →₀ R) →ₗ[R] (K.facesOfDim (n + 1) →₀ R) :=
  V.topChain R n ∘ₗ (matchingEquiv R hV n).symm.toLinearMap ∘ₗ V.bottomCoeffs R n

theorem bottomCoeffs_boundary_partialInverse (n : ℕ) :
    V.bottomCoeffs R n ∘ₗ K.orientedBoundary R n ∘ₗ V.partialInverse R hV n =
      V.bottomCoeffs R n := by
  refine LinearMap.ext fun x ↦ ?_
  exact (matchingEquiv R hV n).apply_symm_apply (V.bottomCoeffs R n x)

theorem partialInverse_boundary_topChain (n : ℕ) :
    V.partialInverse R hV n ∘ₗ K.orientedBoundary R n ∘ₗ V.topChain R n = V.topChain R n := by
  refine LinearMap.ext fun x ↦ ?_
  exact congrArg (V.topChain R n) ((matchingEquiv R hV n).symm_apply_apply x)

theorem partialInverse_topChain (n : ℕ) :
    V.partialInverse R hV (n + 1) ∘ₗ V.topChain R n = 0 := by
  rw [partialInverse, LinearMap.comp_assoc, LinearMap.comp_assoc, bottomCoeffs_topChain,
    LinearMap.comp_zero, LinearMap.comp_zero]

theorem bottomCoeffs_partialInverse (n : ℕ) :
    V.bottomCoeffs R (n + 1) ∘ₗ V.partialInverse R hV n = 0 := by
  rw [partialInverse, ← LinearMap.comp_assoc, bottomCoeffs_topChain, LinearMap.zero_comp]

theorem partialInverse_critIncl (n : ℕ) : V.partialInverse R hV n ∘ₗ V.critIncl R n = 0 := by
  rw [partialInverse, LinearMap.comp_assoc, LinearMap.comp_assoc, bottomCoeffs_critIncl,
    LinearMap.comp_zero, LinearMap.comp_zero]

theorem critProj_partialInverse (n : ℕ) : V.critProj R (n + 1) ∘ₗ V.partialInverse R hV n = 0 := by
  rw [partialInverse, ← LinearMap.comp_assoc, critProj_topChain, LinearMap.zero_comp]

/-! ### The Morse reduction -/

/-- The partial inverse as a family of morphisms of the oriented chain complex, zero except from
degree `i` to degree `i + 1`. -/
noncomputable def morseHom (i j : ℕ) :
    (K.orientedChainComplex R).X i ⟶ (K.orientedChainComplex R).X j :=
  if h : i + 1 = j then
    ModuleCat.ofHom (V.partialInverse R hV i) ≫ ((K.orientedChainComplex R).XIsoOfEq h).hom
  else 0

theorem morseHom_succ (i : ℕ) :
    morseHom R hV i (i + 1) = ModuleCat.ofHom (V.partialInverse R hV i) := by
  simp only [morseHom, ↓reduceDIte, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
  exact Category.comp_id _

theorem morseHom_eq_zero {i j : ℕ} (h : i + 1 ≠ j) : morseHom R hV i j = 0 := by
  simp [morseHom, h]

/-- The null-homotopic endomorphism `∂h + h∂` of `Cᵢ` built from the partial inverse, as a
linear map. -/
noncomputable def nullMap (i : ℕ) : (K.facesOfDim i →₀ R) →ₗ[R] (K.facesOfDim i →₀ R) :=
  (dNext i (morseHom R hV) + prevD i (morseHom R hV)).hom

theorem nullMap_succ_apply (m : ℕ) (x : K.facesOfDim (m + 1) →₀ R) :
    nullMap R hV (m + 1) x = V.partialInverse R hV m (K.orientedBoundary R m x) +
        K.orientedBoundary R (m + 1) (V.partialInverse R hV (m + 1) x) := by
  rw [nullMap, dNext_eq _ (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel (m + 1 + 1) (m + 1) from rfl), morseHom_succ,
    morseHom_succ]
  rfl

theorem nullMap_zero_apply (x : K.facesOfDim 0 →₀ R) :
    nullMap R hV 0 x = K.orientedBoundary R 0 (V.partialInverse R hV 0 x) := by
  rw [nullMap, dNext_eq_zero _ _ (by simp),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel (0 + 1) 0 from rfl), morseHom_succ, zero_add]
  rfl

/-- `e = 𝟙 - (∂h + h∂)` has no bottom coefficients. -/
theorem bottomCoeffs_sub_nullMap (i : ℕ) (x : K.facesOfDim i →₀ R) :
    V.bottomCoeffs R i (x - nullMap R hV i x) = 0 := by
  have h2 := LinearMap.congr_fun (V.bottomCoeffs_boundary_partialInverse R hV i) x
  simp only [LinearMap.comp_apply] at h2
  cases i with
  | zero => rw [nullMap_zero_apply, map_sub, h2, sub_self]
  | succ m =>
    have h1 := LinearMap.congr_fun (V.bottomCoeffs_partialInverse R hV m)
      (K.orientedBoundary R m x)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1
    rw [nullMap_succ_apply, map_sub, map_add, h1, h2, zero_add, sub_self]

/-- `e = 𝟙 - (∂h + h∂)` kills the top faces. -/
theorem topChain_sub_nullMap (m : ℕ) (z : V.pairsOfDim m →₀ R) :
    V.topChain R m z - nullMap R hV (m + 1) (V.topChain R m z) = 0 := by
  have h1 := LinearMap.congr_fun (V.partialInverse_boundary_topChain R hV m) z
  have h2 := LinearMap.congr_fun (V.partialInverse_topChain R hV m) z
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2
  rw [nullMap_succ_apply, h1, h2, map_zero, add_zero, sub_self]

/-- `e = 𝟙 - (∂h + h∂)` kills every matched face that is not the bottom of a pair. -/
theorem single_sub_nullMap_of_isMatched (i : ℕ) (s : K.facesOfDim i) (hm : V.IsMatched s.val)
    (hnb : ∀ q, V.bottomFace q ≠ s) (r : R) :
    Finsupp.single s r - nullMap R hV i (Finsupp.single s r) = 0 := by
  cases i with
  | zero =>
    obtain ⟨q, hq⟩ := V.exists_bottomFace_of_isMatched_zero s hm
    exact absurd hq (hnb q)
  | succ m =>
    rcases V.exists_of_isMatched_succ s hm with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact absurd hq (hnb q)
    · rw [← hq, ← topChain_single]
      exact topChain_sub_nullMap R hV m _

/-- If a chain `w` has no bottom coefficients, then `e` kills its noncritical part
`w - incl (proj w)`. -/
theorem sub_nullMap_noncritical (i : ℕ) (w : K.facesOfDim i →₀ R)
    (hw : V.bottomCoeffs R i w = 0) :
    (w - V.critIncl R i (V.critProj R i w)) -
      nullMap R hV i (w - V.critIncl R i (V.critProj R i w)) = 0 := by
  classical
  let L : (K.facesOfDim i →₀ R) →ₗ[R] (K.facesOfDim i →₀ R) :=
    (LinearMap.id - nullMap R hV i) ∘ₗ (LinearMap.id - V.critIncl R i ∘ₗ V.critProj R i)
  have key : ∀ s ∈ w.support, L (Finsupp.single s (w s)) = 0 := by
    intro s hs
    simp only [L, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      critIncl_critProj_single]
    split_ifs with hc
    · rw [sub_self, map_zero, sub_zero]
    · have hm : V.IsMatched s.val := by
        by_contra h
        exact hc ⟨s.property.1, h⟩
      have hnb : ∀ q, V.bottomFace q ≠ s := fun q e ↦ Finsupp.mem_support_iff.1 hs (by
        rw [← e, ← V.bottomCoeffs_apply, hw, FunLike.coe_zero, Pi.zero_apply])
      rw [sub_zero]
      exact single_sub_nullMap_of_isMatched R hV i s hm hnb _
  change L w = 0
  rw [← Finsupp.sum_single w, map_finsuppSum]
  exact sum_eq_zero key

theorem retract (i : ℕ) :
    (𝟙 _ - (dNext i (morseHom R hV) + prevD i (morseHom R hV))) ≫
      (𝟙 _ - ModuleCat.ofHom (V.critProj R i) ≫ ModuleCat.ofHom (V.critIncl R i)) ≫
      (𝟙 _ - (dNext i (morseHom R hV) + prevD i (morseHom R hV))) = 0 := by
  have h : ModuleCat.ofHom (LinearMap.id - nullMap R hV i) ≫
      ModuleCat.ofHom (LinearMap.id - V.critIncl R i ∘ₗ V.critProj R i) ≫
      ModuleCat.ofHom (LinearMap.id - nullMap R hV i) = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
    exact sub_nullMap_noncritical R hV i _ (bottomCoeffs_sub_nullMap R hV i x)
  exact h

/-- The Morse reduction of the oriented chain complex of `K` along a gradient vector field. -/
noncomputable def morseReduction : (K.orientedChainComplex R).MorseReduction where
  crit n := ModuleCat.of R (V.CritFace n →₀ R)
  incl n := ModuleCat.ofHom (V.critIncl R n)
  proj n := ModuleCat.ofHom (V.critProj R n)
  hom := morseHom R hV
  zero i j h := morseHom_eq_zero R hV h
  incl_proj n := by
    ext : 1
    exact V.critProj_critIncl R n
  incl_hom i j := by
    by_cases h : i + 1 = j
    · subst h
      ext : 1
      rw [morseHom_succ]
      exact V.partialInverse_critIncl R hV i
    · rw [morseHom_eq_zero R hV h]; exact Limits.comp_zero
  hom_proj i j := by
    by_cases h : i + 1 = j
    · subst h
      ext : 1
      rw [morseHom_succ]
      exact V.critProj_partialInverse R hV i
    · rw [morseHom_eq_zero R hV h]; exact Limits.zero_comp
  hom_hom i j k := by
    by_cases h : i + 1 = j
    · subst h
      by_cases h' : i + 1 + 1 = k
      · subst h'
        ext : 1
        rw [morseHom_succ, morseHom_succ]
        exact LinearMap.ext fun x ↦ LinearMap.congr_fun (V.partialInverse_topChain R hV i) _
      · rw [morseHom_eq_zero R hV h']; exact Limits.comp_zero
    · rw [morseHom_eq_zero R hV h]; exact Limits.zero_comp
  hom_d_hom i j := by
    by_cases h : i + 1 = j
    · subst h
      ext : 1
      rw [morseHom_succ]
      change (V.partialInverse R hV i ∘ₗ K.orientedBoundary R i ∘ₗ V.topChain R i) ∘ₗ
        _ = V.partialInverse R hV i
      rw [partialInverse_boundary_topChain]
      rfl
    · rw [morseHom_eq_zero R hV h]; exact Limits.zero_comp
  retract := retract R hV

/-- The **Morse complex** of a gradient vector field `V`: in degree `n`, the free `R`-module on
the critical `n`-faces. -/
noncomputable def morseComplex : ChainComplex (ModuleCat.{u} R) ℕ :=
  (morseReduction R hV).morseComplex

theorem morseComplex_X (n : ℕ) :
    (morseComplex R hV).X n = ModuleCat.of R (V.CritFace n →₀ R) := rfl

/-- The Morse differential is `∂ - ∂ ∘ h ∘ ∂` between critical faces, where `h` is the partial
inverse of the boundary. Expanding `h` along gradient paths gives Forman's formula. -/
theorem morseComplex_d_eq (n : ℕ) :
    ((morseComplex R hV).d (n + 1) n).hom =
      V.critProj R n ∘ₗ K.orientedBoundary R n ∘ₗ V.critIncl R (n + 1) -
        V.critProj R n ∘ₗ K.orientedBoundary R n ∘ₗ V.partialInverse R hV n ∘ₗ
          K.orientedBoundary R n ∘ₗ V.critIncl R (n + 1) := by
  have h := (morseReduction R hV).morseComplex_d_eq
    (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)
  have hh : (morseReduction R hV).hom n (n + 1) = ModuleCat.ofHom (V.partialInverse R hV n) :=
    morseHom_succ R hV n
  rw [hh] at h
  change ((morseReduction R hV).morseComplex.d (n + 1) n).hom = _
  rw [h]
  rfl

/-- **Forman's theorem**: the oriented chain complex of `K` is chain homotopy equivalent to the
Morse complex of any gradient vector field. -/
noncomputable def morseHomotopyEquiv :
    HomotopyEquiv (K.orientedChainComplex R) (morseComplex R hV) :=
  (morseReduction R hV).homotopyEquiv

/-- The simplicial homology of `K` is the homology of the Morse complex. -/
noncomputable def homologyIsoMorse (n : ℕ) :
    K.homology (ModuleCat.of R R) n ≅ (morseComplex R hV).homology n :=
  K.homologyIsoOriented R n ≪≫ (morseHomotopyEquiv R hV).toHomologyIso n

/-! ### Gradient paths -/

include hV in
/-- For a gradient, the gradient step on pairs is nilpotent: `V`-paths have no cycles, so after
as many steps as there are pairs, every path has ended. -/
theorem pairStep_pow_eq_zero (n : ℕ) {M : ℕ} (hM : Fintype.card (V.pairsOfDim n) ≤ M) :
    V.pairStep R n ^ M = 0 := by
  classical
  -- `T p q`: `q` can be reached from `p` by a nonempty `V`-path; `ht p` counts such `q`.
  let T : V.pairsOfDim n → V.pairsOfDim n → Prop :=
    Relation.TransGen fun p q ↦ V.PathRel (V.pairsOfDimIncl p) (V.pairsOfDimIncl q)
  have hacyc : ∀ p, ¬ T p p := fun p hp ↦
    V.isGradient_iff.1 hV _ (Relation.TransGen.lift V.pairsOfDimIncl (fun _ _ h ↦ h) _ _ hp)
  let ht : V.pairsOfDim n → ℕ := fun p ↦ (univ.filter (T p)).card
  have ht_lt : ∀ p q, V.PathRel (V.pairsOfDimIncl p) (V.pairsOfDimIncl q) → ht q < ht p := by
    intro p q h
    refine card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact .head h hx
    · have hq : q ∈ univ.filter (T p) := by
        simp only [mem_filter, mem_univ, true_and]
        exact .single h
      have := hsub hq
      simp only [mem_filter, mem_univ, true_and] at this
      exact hacyc q this
  have ht_card : ∀ p, ht p < Fintype.card (V.pairsOfDim n) := fun p ↦ by
    rw [← card_univ]
    refine card_lt_card ⟨filter_subset _ _, fun hsub ↦ hacyc p ?_⟩
    have := hsub (mem_univ p)
    simp only [mem_filter, mem_univ, true_and] at this
    exact this
  -- After `k` steps, only pairs at least `k` steps down a path from the support survive.
  have hsupp : ∀ k (x : V.pairsOfDim n →₀ R) q, (V.pairStep R n ^ k) x q ≠ 0 →
      ∃ p, x p ≠ 0 ∧ ht q + k ≤ ht p := by
    intro k
    induction k with
    | zero =>
      intro x q h
      exact ⟨q, by simpa only [pow_zero, one_apply_eq_self] using h, le_refl _⟩
    | succ k ih =>
      intro x q h
      rw [pow_succ', mul_apply_eq_comp] at h
      obtain ⟨p', hp', hrel⟩ := V.exists_of_pairStep_apply_ne_zero R h
      obtain ⟨p, hp, hle⟩ := ih x p' hp'
      have := ht_lt p' q hrel
      exact ⟨p, hp, by omega⟩
  refine LinearMap.ext fun x ↦ Finsupp.ext fun q ↦ ?_
  rw [LinearMap.zero_apply, FunLike.coe_zero, Pi.zero_apply]
  by_contra h
  obtain ⟨p, -, hle⟩ := hsupp M x q h
  have := ht_card p
  omega

/-- After enough gradient steps, the partial inverse sees nothing: `h ∘ (𝟙 + ∂V)^M = 0`. -/
theorem partialInverse_pathStep_pow {n : ℕ} {M : ℕ} (hM : Fintype.card (V.pairsOfDim n) ≤ M)
    (x : K.facesOfDim n →₀ R) : V.partialInverse R hV n ((V.pathStep R n ^ M) x) = 0 := by
  change V.topChain R n ((matchingEquiv R hV n).symm
    (V.bottomCoeffs R n ((V.pathStep R n ^ M) x))) = 0
  rw [bottomCoeffs_pathStep_pow, pairStep_pow_eq_zero R hV n hM, LinearMap.zero_apply, map_zero,
    map_zero]

theorem partialInverse_boundary_vectorFieldMap {n : ℕ} (x : K.facesOfDim n →₀ R) :
    V.partialInverse R hV n (K.orientedBoundary R n (V.vectorFieldMap R n x)) =
      V.vectorFieldMap R n x := by
  have h := LinearMap.congr_fun (V.partialInverse_boundary_topChain R hV n)
    (V.diagInv R n (V.bottomCoeffs R n x))
  simp only [LinearMap.comp_apply] at h
  simp only [vectorFieldMap, LinearMap.neg_apply, LinearMap.comp_apply, map_neg, h]

/-- `∂ ∘ h = 𝟙 - (𝟙 + ∂V)^M` on `n`-chains once `M` is at least the number of pairs. In other
words `h = -∑_{k < M} V (𝟙 + ∂V)^k` up to its kernel: the partial inverse of the boundary is
Forman's vector field summed along gradient paths. -/
theorem boundary_partialInverse {n : ℕ} {M : ℕ} (hM : Fintype.card (V.pairsOfDim n) ≤ M)
    (x : K.facesOfDim n →₀ R) :
    K.orientedBoundary R n (V.partialInverse R hV n x) = x - (V.pathStep R n ^ M) x := by
  -- `h = h ∘ (𝟙 + ∂V) - V`, hence `∂h = ∂h ∘ (𝟙 + ∂V) - ((𝟙 + ∂V) - 𝟙)`.
  have step : ∀ y, K.orientedBoundary R n (V.partialInverse R hV n y) =
      K.orientedBoundary R n (V.partialInverse R hV n (V.pathStep R n y)) -
        V.pathStep R n y + y := by
    intro y
    have h1 : V.pathStep R n y = y + K.orientedBoundary R n (V.vectorFieldMap R n y) := rfl
    rw [h1, map_add, partialInverse_boundary_vectorFieldMap, map_add]
    abel
  have key : ∀ m y, K.orientedBoundary R n (V.partialInverse R hV n y) =
      K.orientedBoundary R n (V.partialInverse R hV n ((V.pathStep R n ^ m) y)) -
        (V.pathStep R n ^ m) y + y := by
    intro m
    induction m with
    | zero => intro y; simp only [pow_zero, one_apply_eq_self, sub_add_cancel]
    | succ m ih =>
      intro y
      rw [ih y, step ((V.pathStep R n ^ m) y), pow_succ', mul_apply_eq_comp]
      abel
  rw [key M x, partialInverse_pathStep_pow R hV hM, map_zero, zero_sub, neg_add_eq_sub]

/-- **The Morse differential along gradient paths** (Forman's formula): for `M` at least the
number of pairs in dimension `n`,
`∂ᴹ = proj ∘ (𝟙 + ∂V)^M ∘ ∂` from critical `(n+1)`-faces to critical `n`-faces. Expanding
`(𝟙 + ∂V)^M ∂τ`, the coefficient of a critical `σ` is the sum over gradient paths
`τ ⊃ σ₀ ↗ τ₀ ⊃ σ₁ ↗ ⋯ ↗ τₖ ⊃ σ` of the product of `⟨∂τ, σ₀⟩`, `-⟨∂τᵢ, σᵢ⟩⁻¹ ⟨∂τᵢ, σᵢ₊₁⟩` and
`⟨∂τₖ, σ⟩`. -/
theorem morseComplex_d_eq_pathStep_pow (n : ℕ) {M : ℕ}
    (hM : Fintype.card (V.pairsOfDim n) ≤ M) :
    ((morseComplex R hV).d (n + 1) n).hom =
      V.critProj R n ∘ₗ (V.pathStep R n ^ M) ∘ₗ K.orientedBoundary R n ∘ₗ V.critIncl R (n + 1) := by
  rw [morseComplex_d_eq]
  refine LinearMap.ext fun c ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply]
  rw [boundary_partialInverse R hV hM, ← map_sub, sub_sub_cancel]

/-! ### Consequences -/

include hV in
/-- If a gradient has no critical `n`-faces, then `Hₙ(K; R) = 0`. For example, a collapsible
complex has a gradient whose only critical face is one vertex, so it is acyclic. -/
theorem isZero_homology_of_isEmpty (n : ℕ) [IsEmpty (V.CritFace n)] :
    Limits.IsZero (K.homology (ModuleCat.of R R) n) := by
  refine Limits.IsZero.of_iso ?_ (homologyIsoMorse R hV n)
  have : Subsingleton ((morseComplex R hV).sc n).X₂ :=
    inferInstanceAs (Subsingleton (V.CritFace n →₀ R))
  exact ShortComplex.isZero_homology_of_isZero_X₂ ((morseComplex R hV).sc n)
    (ModuleCat.isZero_of_subsingleton _)

omit [LinearOrder ι] [Finite ι] in
/-- The Morse complex has rank `mₙ` (the number of critical `n`-faces) in degree `n`. -/
theorem nat_card_critFace [Fintype ι] [DecidableEq ι] [DecidablePred (· ∈ K)] (n : ℕ) :
    Nat.card (V.CritFace n) = V.criticalCount n := by
  rw [criticalCount, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun := fun s ↦ ⟨s.val.val, V.mem_criticalFaces.2 ⟨s.property, s.val.property.2⟩⟩
      invFun := fun s ↦ ⟨⟨s.val, (V.mem_criticalFaces.1 s.property).1.1,
          (V.mem_criticalFaces.1 s.property).2⟩,
        (V.mem_criticalFaces.1 s.property).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end DiscreteVectorField

end PreAbstractSimplicialComplex
