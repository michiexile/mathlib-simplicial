/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.AlgebraicTopology.SimplicialComplex.Homology.Functoriality
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# The chain formula for the map induced by a simplicial map

`Homology/Functoriality.lean` defines `f_* : Hₙ(K) → Hₙ(L)` through the acyclic carrier theorem,
which only says that a suitable chain map exists. This file gives the textbook chain map

  `f_# [v₀, …, vₙ] = [f v₀, …, f vₙ]`

and shows that it induces the same map in homology (`SimplicialMap.homologyMap_eq_pushforward`).

## Oriented simplices

The symbol `[w₀, …, wₙ]` on the right has to make sense when the `wᵢ` are not listed in increasing
order, or repeat. The convention is

* `[w₀, …, wₙ] = 0` if two of the `wᵢ` coincide;
* `[w_σ(0), …, w_σ(n)] = sign(σ) [w₀, …, wₙ]` for a permutation `σ`.

This is `orientedSimplex L w`, for a tuple `w : Fin (n + 1) → κ`. It is computed by sorting: `σ` is
Mathlib's `Tuple.sort w`, the permutation which lists the entries of `w` in increasing order.

The main point is that the boundary formula holds for *all* tuples
(`orientedBoundary_orientedSimplex`), not only for increasing ones:

  `∂[w₀, …, wₙ₊₁] = ∑ᵢ (-1)ⁱ [w₀, …, ŵᵢ, …, wₙ₊₁]`.

In Lean the tuple with its `i`-th entry left out is `w ∘ i.succAbove`, where
`i.succAbove : Fin n → Fin (n + 1)` is the increasing map which skips `i`. The sign bookkeeping is
isolated in `Fin.exists_perm_comp_succAbove`: leaving out one entry of a permuted tuple is the same
as permuting the tuple with one entry left out.

## Main declarations

* `Fin.exists_perm_comp_succAbove`.
* `PreAbstractSimplicialComplex.orientedSimplex` and
  `PreAbstractSimplicialComplex.orientedBoundary_orientedSimplex`.
* `PreAbstractSimplicialComplex.SimplicialMap.pushforward`: the chain map `f_#`, with
  `PreAbstractSimplicialComplex.SimplicialMap.pushforward_f_single`.
* `PreAbstractSimplicialComplex.SimplicialMap.homologyMap_eq_pushforward`.

## References

* J. R. Munkres, *Elements of Algebraic Topology*, §12.
-/

@[expose] public section

open CategoryTheory Finset Function

universe u

/-- Deleting the `i`-th entry after permuting by `σ` is the same as deleting the `σ i`-th entry and
then permuting by some `τ`, whose sign is `(-1)^(i + σ i) * sign σ`. -/
theorem Fin.exists_perm_comp_succAbove {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    ∃ τ : Equiv.Perm (Fin n), (∀ j, σ (i.succAbove j) = (σ i).succAbove (τ j)) ∧
      Equiv.Perm.sign τ * (-1) ^ (σ i : ℕ) = (-1) ^ (i : ℕ) * Equiv.Perm.sign σ := by
  let π : Equiv.Perm (Fin (n + 1)) := (σ i).cycleRange * σ * i.cycleRange⁻¹
  have h0 : π 0 = 0 := by simp [π, Equiv.Perm.inv_def]
  obtain ⟨⟨p, τ⟩, hπ⟩ := Equiv.Perm.decomposeFin.symm.surjective π
  have hp : p = 0 := by
    rw [← h0, ← hπ]
    simp
  subst hp
  have hsucc (j : Fin n) : π j.succ = (τ j).succ := by
    rw [← hπ]
    simp
  refine ⟨τ, fun j ↦ (σ i).cycleRange.injective ?_, ?_⟩
  · rw [Fin.cycleRange_succAbove, ← hsucc]
    simp [π, Equiv.Perm.inv_def]
  · have hs : Equiv.Perm.sign π = Equiv.Perm.sign τ := by
      rw [← hπ, Equiv.Perm.decomposeFin.symm_sign]
      simp
    rw [← hs]
    simp only [π, map_mul, Equiv.Perm.sign_inv, Fin.sign_cycleRange]
    have h1 : ((-1 : ℤˣ) ^ (σ i : ℕ)) * (-1) ^ (σ i : ℕ) = 1 := by
      rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
    calc _ = ((-1 : ℤˣ) ^ (σ i : ℕ) * (-1) ^ (σ i : ℕ)) *
          ((-1) ^ (i : ℕ) * Equiv.Perm.sign σ) := by
            simp only [mul_assoc, mul_comm, mul_left_comm]
      _ = _ := by rw [h1, one_mul]

namespace PreAbstractSimplicialComplex

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ] (R : Type u) [Ring R]
variable (L : PreAbstractSimplicialComplex κ)

open scoped Classical in
/-- The oriented simplex `[w₀, …, wₙ]` of a tuple of vertices: `0` if the `wᵢ` are not distinct,
and otherwise the face `{w₀, …, wₙ}` with the sign of the permutation which sorts the tuple. (It is
also `0` if `{w₀, …, wₙ}` is not a face of `L`.) -/
noncomputable def orientedSimplex {n : ℕ} (w : Fin (n + 1) → κ) : L.facesOfDim n →₀ R :=
  if h : Function.Injective w ∧ univ.image w ∈ L then
    (Equiv.Perm.sign (Tuple.sort w) : ℤ) •
      Finsupp.single ⟨univ.image w, h.2, by
        rw [card_image_of_injective _ h.1, card_univ, Fintype.card_fin]⟩ 1
  else 0

variable {R L}

theorem orientedSimplex_of_not_injective {n : ℕ} {w : Fin (n + 1) → κ}
    (hw : ¬ Function.Injective w) :
    L.orientedSimplex R w = 0 :=
  dite_eq_right fun h ↦ hw h.1

/-- For vertices listed in increasing order, `[w₀, …, wₙ]` is the face itself. -/
theorem orientedSimplex_of_strictMono {n : ℕ} {w : Fin (n + 1) → κ} (hw : StrictMono w)
    (hL : univ.image w ∈ L) :
    L.orientedSimplex R w = Finsupp.single ⟨univ.image w, hL, by
      rw [card_image_of_injective _ hw.injective, card_univ, Fintype.card_fin]⟩ 1 := by
  rw [orientedSimplex, dite_eq_left ⟨hw.injective, hL⟩,
    Tuple.sort_eq_refl_iff_monotone.2 hw.monotone]
  simp

/-- Permuting the entries multiplies an oriented simplex by the sign of the permutation. -/
theorem orientedSimplex_comp_perm {n : ℕ} (w : Fin (n + 1) → κ) (σ : Equiv.Perm (Fin (n + 1))) :
    L.orientedSimplex R (w ∘ σ) = (Equiv.Perm.sign σ : ℤ) • L.orientedSimplex R w := by
  have him : univ.image (w ∘ σ) = univ.image w := by
    ext x
    simp only [mem_image, mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨a, h⟩ ↦ ⟨σ a, h⟩, fun ⟨a, h⟩ ↦ ⟨σ.symm a, by simpa using h⟩⟩
  by_cases h : Function.Injective w ∧ univ.image w ∈ L
  · have h' : Function.Injective (w ∘ σ) ∧ univ.image (w ∘ σ) ∈ L :=
      ⟨h.1.comp σ.injective, him ▸ h.2⟩
    have hsort : σ * Tuple.sort (w ∘ σ) = Tuple.sort w := by
      ext j
      have := congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := w) (σ := σ)) j
      exact congrArg _ (h.1 this)
    have hsign : (Equiv.Perm.sign (Tuple.sort (w ∘ σ)) : ℤ) =
        Equiv.Perm.sign σ * Equiv.Perm.sign (Tuple.sort w) := by
      rw [← hsort, map_mul, Units.val_mul, ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, one_mul]
    rw [orientedSimplex, dite_eq_left h', orientedSimplex, dite_eq_left h, hsign, mul_smul]
    simp only [him]
  · have h' : ¬ (Function.Injective (w ∘ σ) ∧ univ.image (w ∘ σ) ∈ L) := fun h' ↦
      h ⟨fun a b hab ↦ by simpa using @h'.1 (σ.symm a) (σ.symm b) (by simpa using hab), him ▸ h'.2⟩
    rw [orientedSimplex, dite_eq_right h', orientedSimplex, dite_eq_right h, smul_zero]

theorem image_comp_succAbove_mem {n : ℕ} {w : Fin (n + 2) → κ} (hL : univ.image w ∈ L)
    (i : Fin (n + 2)) : univ.image (w ∘ i.succAbove) ∈ L :=
  L.mem_of_subset hL (by
    rw [← image_image]
    exact image_subset_image (subset_univ _)) (univ_nonempty.image _)

/-- **The boundary formula for arbitrary tuples**:
`∂[w₀, …, wₙ₊₁] = ∑ᵢ (-1)ⁱ [w₀, …, ŵᵢ, …, wₙ₊₁]`. -/
theorem orientedBoundary_orientedSimplex {n : ℕ} {w : Fin (n + 2) → κ} (hL : univ.image w ∈ L) :
    L.orientedBoundary R n (L.orientedSimplex R w) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • L.orientedSimplex R (w ∘ i.succAbove) := by
  by_cases hw : Function.Injective w
  · -- sort the tuple
    have hmono : StrictMono (w ∘ Tuple.sort w) :=
      (Tuple.monotone_sort w).strictMono_of_injective (hw.comp (Tuple.sort w).injective)
    obtain ⟨v, σ, hv, rfl⟩ : ∃ (v : Fin (n + 2) → κ) (σ : Equiv.Perm (Fin (n + 2))),
        StrictMono v ∧ w = v ∘ σ :=
      ⟨w ∘ Tuple.sort w, (Tuple.sort w)⁻¹, hmono, by
        ext j
        simp⟩
    have him : univ.image (v ∘ σ) = univ.image v := by
      rw [← image_image, image_univ_equiv]
    have hvL : univ.image v ∈ L := him ▸ hL
    -- the sorted case is the boundary formula for faces
    have hsorted : L.orientedBoundary R n (L.orientedSimplex R v) =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • L.orientedSimplex R (v ∘ i.succAbove) := by
      rw [orientedSimplex_of_strictMono hv hvL, orientedBoundary_single]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [orientedSimplex_of_strictMono (hv.comp (Fin.strictMono_succAbove i))
        (image_comp_succAbove_mem hvL i)]
      congr 2
      apply Subtype.ext
      have he : ∀ h : (univ.image v).card = n + 2, ⇑((univ.image v).orderEmbOfFin h) = v := fun h ↦
        (orderEmbOfFin_unique h (fun x ↦ mem_image_of_mem _ (mem_univ x)) hv).symm
      simp only [faceErase, he]
      ext x
      simp only [mem_erase, mem_image, mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨hx, a, rfl⟩
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (x := a) (y := i) fun h ↦ hx (by rw [h])
        exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨fun h ↦ Fin.succAbove_ne i j (hv.injective h), _, rfl⟩
    rw [orientedSimplex_comp_perm, map_zsmul, hsorted, smul_sum]
    refine (Fintype.sum_equiv σ _ _ fun i ↦ ?_).symm
    obtain ⟨τ, hτ, hsgn⟩ := Fin.exists_perm_comp_succAbove σ i
    have hcomp : (v ∘ σ) ∘ i.succAbove = (v ∘ (σ i).succAbove) ∘ τ := by
      ext j
      simp [hτ]
    rw [hcomp, orientedSimplex_comp_perm, smul_smul, smul_smul]
    congr 1
    have h2 : ((-1 : ℤˣ) ^ (i : ℕ)) * Equiv.Perm.sign τ =
        Equiv.Perm.sign σ * (-1) ^ (σ i : ℕ) := by
      have h1 : ((-1 : ℤˣ) ^ (σ i : ℕ)) * (-1) ^ (σ i : ℕ) = 1 := Int.units_mul_self _
      have h3 : ((-1 : ℤˣ) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := Int.units_mul_self _
      calc _ = (-1 : ℤˣ) ^ (i : ℕ) * (Equiv.Perm.sign τ * (-1) ^ (σ i : ℕ)) *
            (-1) ^ (σ i : ℕ) := by rw [mul_assoc, mul_assoc, h1, mul_one]
        _ = _ := by rw [hsgn, ← mul_assoc, h3, one_mul]
    have h5 := congrArg Units.val h2
    push_cast at h5
    exact h5
  · -- two entries agree: their two terms cancel and all others vanish
    rw [orientedSimplex_of_not_injective hw, map_zero]
    obtain ⟨a, b, hab, hne⟩ : ∃ a b, w a = w b ∧ a ≠ b := by
      simpa [Function.Injective] using hw
    have hzero : ∀ i, i ≠ a → i ≠ b → L.orientedSimplex R (w ∘ i.succAbove) = 0 := by
      intro i hia hib
      apply orientedSimplex_of_not_injective
      intro hinj
      obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hia.symm
      obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hib.symm
      exact hne (congrArg _ (hinj hab))
    rw [← sum_subset (subset_univ {a, b}) fun i _ hi ↦ by
      simp only [mem_insert, mem_singleton, not_or] at hi
      rw [hzero i hi.1 hi.2, smul_zero], sum_pair hne]
    have hswap : w ∘ Equiv.swap a b = w := by
      ext j
      by_cases hja : j = a
      · simp [hja, hab]
      by_cases hjb : j = b
      · simp [hjb, hab]
      simp [Equiv.swap_apply_of_ne_of_ne hja hjb]
    obtain ⟨τ, hτ, hsgn⟩ := Fin.exists_perm_comp_succAbove (Equiv.swap a b) a
    rw [Equiv.swap_apply_left] at hτ hsgn
    have hcomp : w ∘ a.succAbove = (w ∘ b.succAbove) ∘ τ := by
      ext j
      conv_lhs => rw [← hswap]
      simp only [Function.comp_apply, hτ]
    rw [hcomp, orientedSimplex_comp_perm, smul_smul, ← add_smul]
    have h3 : ((-1 : ℤˣ) ^ (a : ℕ)) * Equiv.Perm.sign τ = - (-1) ^ (b : ℕ) := by
      have h1 : ((-1 : ℤˣ) ^ (b : ℕ)) * (-1) ^ (b : ℕ) = 1 := Int.units_mul_self _
      have h2 : ((-1 : ℤˣ) ^ (a : ℕ)) * (-1) ^ (a : ℕ) = 1 := Int.units_mul_self _
      rw [Equiv.Perm.sign_swap hne] at hsgn
      calc _ = (-1 : ℤˣ) ^ (a : ℕ) * (Equiv.Perm.sign τ * (-1) ^ (b : ℕ)) *
            (-1) ^ (b : ℕ) := by rw [mul_assoc, mul_assoc, h1, mul_one]
        _ = _ := by rw [hsgn, ← mul_assoc, h2, one_mul, neg_one_mul]
    have h4 : ((-1 : ℤ) ^ (a : ℕ)) * (Equiv.Perm.sign τ : ℤ) + (-1) ^ (b : ℕ) = 0 := by
      have := congrArg (Units.val) h3
      push_cast at this
      rw [this, neg_add_cancel]
    rw [h4, zero_smul]

/-- An oriented simplex on vertices of a subcomplex `M` is a chain supported on `M`. -/
theorem orientedSimplex_mem_chainsIn {M : PreAbstractSimplicialComplex κ} {n : ℕ}
    {w : Fin (n + 1) → κ} (hM : univ.image w ∈ M) :
    L.orientedSimplex R w ∈ chainsIn R L M n := by
  unfold orientedSimplex
  split_ifs with h
  · exact Submodule.smul_of_tower_mem _ _ (single_mem_chainsIn R hM 1)
  · exact zero_mem _

/-- The oriented simplex of a single vertex is that vertex. -/
theorem augmentation_orientedSimplex {w : Fin 1 → κ} (hL : univ.image w ∈ L) :
    L.augmentation R (L.orientedSimplex R w) = 1 := by
  rw [orientedSimplex_of_strictMono (Subsingleton.strictMono w) hL, augmentation_single]

namespace SimplicialMap

variable (R) {K : PreAbstractSimplicialComplex ι} (f : K →ˢ L)

/-- The vertices of the face `t`, in increasing order, followed by `f`: the tuple
`(f v₀, …, f vₙ)`. -/
noncomputable def faceTuple {n : ℕ} (t : K.facesOfDim n) : Fin (n + 1) → κ :=
  f ∘ t.val.orderEmbOfFin t.property.2

theorem image_faceTuple {n : ℕ} (t : K.facesOfDim n) :
    univ.image (f.faceTuple t) = t.val.image f := by
  rw [faceTuple, ← image_image, image_orderEmbOfFin_univ]

omit [LinearOrder κ] in
theorem faceTuple_faceErase {n : ℕ} (t : K.facesOfDim (n + 1)) (i : Fin (n + 2)) :
    f.faceTuple (faceErase t i) = f.faceTuple t ∘ i.succAbove := by
  have h : t.val.orderEmbOfFin t.property.2 ∘ i.succAbove =
      (faceErase t i).val.orderEmbOfFin (faceErase t i).property.2 :=
    orderEmbOfFin_unique (faceErase t i).property.2
      (fun j ↦ mem_erase.2
        ⟨fun h ↦ Fin.succAbove_ne i j ((t.val.orderEmbOfFin t.property.2).injective h),
        orderEmbOfFin_mem _ _ _⟩)
      ((t.val.orderEmbOfFin t.property.2).strictMono.comp (Fin.strictMono_succAbove i))
  rw [faceTuple, ← h]
  rfl

/-- `f_#` in degree `n`, as a linear map: `[v₀, …, vₙ] ↦ [f v₀, …, f vₙ]`. -/
noncomputable def pushforwardLinear (n : ℕ) :
    (K.facesOfDim n →₀ R) →ₗ[R] (L.facesOfDim n →₀ R) :=
  Finsupp.linearCombination R fun t ↦ L.orientedSimplex R (f.faceTuple t)

@[simp]
theorem pushforwardLinear_single {n : ℕ} (t : K.facesOfDim n) (r : R) :
    f.pushforwardLinear R n (Finsupp.single t r) = r • L.orientedSimplex R (f.faceTuple t) :=
  Finsupp.linearCombination_single ..

theorem orientedBoundary_comp_pushforwardLinear (n : ℕ) :
    L.orientedBoundary R n ∘ₗ f.pushforwardLinear R (n + 1) =
      f.pushforwardLinear R n ∘ₗ K.orientedBoundary R n :=
  Finsupp.lhom_ext' fun t ↦ LinearMap.ext_ring (by
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, pushforwardLinear_single, one_smul,
      orientedBoundary_single, map_sum, map_zsmul, faceTuple_faceErase]
    exact orientedBoundary_orientedSimplex (f.image_faceTuple t ▸ f.image_mem t.property.1))

/-- **The chain map of a simplicial map**, `f_# [v₀, …, vₙ] = [f v₀, …, f vₙ]`. -/
noncomputable def pushforward : K.orientedChainComplex R ⟶ L.orientedChainComplex R where
  f n := ModuleCat.ofHom (f.pushforwardLinear R n)
  comm' := by
    rintro _ n rfl
    exact ModuleCat.hom_ext (f.orientedBoundary_comp_pushforwardLinear R n)

theorem pushforward_f_single {n : ℕ} (t : K.facesOfDim n) :
    (f.pushforward R).f n (Finsupp.single t 1) = L.orientedSimplex R (f.faceTuple t) :=
  (f.pushforwardLinear_single R t 1).trans (one_smul _ _)

/-- **The induced map in homology is given by the textbook chain formula.** -/
theorem homologyMap_eq_pushforward (n : ℕ) :
    f.homologyMap R n = (K.homologyIsoOriented R n).hom ≫
      HomologicalComplex.homologyMap (f.pushforward R) n ≫ (L.homologyIsoOriented R n).inv := by
  have H : Homotopy (f.imageCarrier R).chainMap (f.pushforward R) :=
    (f.imageCarrier R).homotopy (AcyclicCarrier.carries_chainMap _)
      (fun n t ↦ by
        change f.pushforwardLinear R n (Finsupp.single t 1) ∈ _
        rw [pushforwardLinear_single, one_smul]
        exact orientedSimplex_mem_chainsIn
          (f.image_faceTuple t ▸ self_mem_simplex ((K.nonempty_of_mem t.property.1).image f)))
      (AcyclicCarrier.augmentation_comp_chainMap _)
      (Finsupp.lhom_ext' fun t ↦ LinearMap.ext_ring (by
        change L.augmentation R (f.pushforwardLinear R 0 (Finsupp.single t 1)) =
          K.augmentation R (Finsupp.single t 1)
        rw [pushforwardLinear_single, one_smul, augmentation_single]
        exact augmentation_orientedSimplex (f.image_faceTuple t ▸ f.image_mem t.property.1)))
  rw [SimplicialMap.homologyMap, H.homologyMap_eq n]

end SimplicialMap

end PreAbstractSimplicialComplex
