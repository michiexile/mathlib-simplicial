/-
Copyright (c) 2026 Mikael Vejdemo-Johansson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mikael Vejdemo-Johansson (code written by Claude, Anthropic)
-/
module

public import MathlibSimplicial.TDA.PersistencePairing
public import Mathlib.Data.List.GetD

/-!
# Verified computation of Betti numbers and barcodes

This file contains an implementation of the standard algorithm for persistent homology and a proof
that its results are correct. The implementation is an ordinary functional program on lists. It can
be run with `#eval`, and it can also be evaluated by the kernel of Lean inside a proof, so that
statements such as "the first Betti number of this complex over `ZMod 2` is `1`" become theorems.
Examples are in `MathlibSimplicial/Examples/Computation.lean`.

## The algorithm

The input is a list `S` of faces (`FaceList`), in the order in which they enter a filtration. The
boundary matrix `D` has one sparse column for every face (`FaceList.boundaryMatrix`). The algorithm
goes through the columns from left to right and adds multiples of earlier columns until the leading
entry of the column is in a row where no earlier column has its leading entry, or the column is zero
(`FaceList.reduceColumn`). It records the same operations on the identity matrix. The output
`S.reduction k` is a list with a chain `vⱼ` for every face, and the index `i` with `∂ vⱼ = vᵢ`, if
there is one.

## Correctness by checking

We do not prove in advance that the algorithm always succeeds. Instead there is a decidable
condition `S.IsReduction R` which says that `R` has the required properties, and the theorems hold
for every `R` that satisfies it. This has two advantages. The proof does not depend on how `R` was
found, so the algorithm can be changed, or `R` can be computed by an external program. And the check
is much simpler than the algorithm: it only multiplies matrices.

To use the theorems, prove `S.IsValid` and `S.IsReduction (S.reduction k)` with `by decide +kernel`.
The option `+kernel` lets the kernel evaluate the decision procedure directly, which is much faster
than the default. Unlike `native_decide`, it does not rely on the compiler and adds no axioms.

## Main declarations

* `FaceList`, `FaceList.IsValid`, `FaceList.ofFacets`, `FaceList.toComplex`
* `FaceList.reduction`: the algorithm; `FaceList.IsReduction`: the check.
* `FaceList.bars`: the bars as pairs of indices.
* `FaceList.persistenceBarcode_eq`: the computed bars are the barcode.
* `FaceList.betti_eq`: the number of infinite bars is the Betti number.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

universe u

/-! ### Sparse chains -/

/-- A chain written as a list of pairs `(i, a)`, meaning `a` times the face number `i`. The
functions below keep the indices decreasing and the coefficients nonzero, so that the first entry is
the leading term and equal chains are equal lists. -/
abbrev SparseChain (k : Type*) := List (ℕ × k)

namespace SparseChain

variable {k : Type u} [Field k] [DecidableEq k] {M : Type*} [AddCommGroup M] [Module k M]

/-- Add the term `a • (face i)` to a chain, keeping the indices decreasing. -/
def insertTerm (i : ℕ) (a : k) : SparseChain k → SparseChain k
  | [] => if a = 0 then [] else [(i, a)]
  | (j, b) :: l =>
    if j < i then (if a = 0 then (j, b) :: l else (i, a) :: (j, b) :: l)
    else if i = j then (if a + b = 0 then l else (i, a + b) :: l)
    else (j, b) :: insertTerm i a l

/-- `axpy r x y = r • x + y`. -/
def axpy (r : k) (x y : SparseChain k) : SparseChain k :=
  x.foldr (fun p ↦ insertTerm p.1 (r * p.2)) y

omit [DecidableEq k] in
/-- The element of a module represented by a sparse chain, given the element represented by each
index. -/
def eval (e : ℕ → M) (x : SparseChain k) : M :=
  (x.map fun p ↦ p.2 • e p.1).sum

theorem eval_insertTerm (e : ℕ → M) (i : ℕ) (a : k) (x : SparseChain k) :
    eval e (insertTerm i a x) = a • e i + eval e x := by
  induction x with
  | nil => by_cases h : a = 0 <;> simp [insertTerm, eval, h]
  | cons p l ih =>
    obtain ⟨j, b⟩ := p
    simp only [insertTerm]
    split_ifs with h₁ h₂ h₂ h₃
    · simp [h₂]
    · simp [eval]
    · subst h₂
      simp only [eval, List.map_cons, List.sum_cons]
      rw [← add_assoc, ← add_smul, h₃, zero_smul, zero_add]
    · subst h₂
      simp only [eval, List.map_cons, List.sum_cons]
      rw [← add_assoc, ← add_smul]
    · simp only [eval, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, add_left_comm]

theorem eval_axpy (e : ℕ → M) (r : k) (x y : SparseChain k) :
    eval e (axpy r x y) = r • eval e x + eval e y := by
  induction x with
  | nil => simp [axpy, eval]
  | cons p l ih =>
    change eval e (insertTerm p.1 (r * p.2) (axpy r l y)) = _
    rw [eval_insertTerm, ih]
    simp only [eval, List.map_cons, List.sum_cons, smul_add, mul_smul]
    rw [add_assoc]

/-- Apply the linear map sending face `i` to the chain `D i`. -/
def bind (D : List (SparseChain k)) (x : SparseChain k) : SparseChain k :=
  x.foldr (fun p ↦ axpy p.2 (D.getD p.1 [])) []

theorem eval_bind (e : ℕ → M) (D : List (SparseChain k)) (x : SparseChain k) :
    eval e (bind D x) = eval (fun i ↦ eval e (D.getD i [])) x := by
  induction x with
  | nil => rfl
  | cons p l ih =>
    change eval e (axpy p.2 (D.getD p.1 []) (bind D l)) = _
    rw [eval_axpy, ih]
    rfl

end SparseChain

/-! ### Lists of faces -/

/-- A list of faces, each written as the list of its vertices in increasing order. -/
abbrev FaceList (ι : Type*) := List (List ι)

namespace FaceList

open SparseChain

variable {ι : Type u} [LinearOrder ι] (S : FaceList ι)

/-- A valid list: every face is a nonempty increasing list of vertices, there are no repetitions,
and the facets of a face come before the face. -/
def IsValid : Prop :=
  (∀ s ∈ S, s ≠ [] ∧ s.Pairwise (· < ·)) ∧ S.Nodup ∧
    ∀ j < S.length, 2 ≤ (S.getD j []).length → ∀ i < (S.getD j []).length,
      (S.getD j []).eraseIdx i ∈ S.take j

instance : Decidable S.IsValid := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

omit [LinearOrder ι] in
/-- The list of all nonempty subsets of the given facets, ordered by dimension. The vertices of each
facet must be in increasing order. -/
def ofFacets [DecidableEq ι] (facets : List (List ι)) : FaceList ι :=
  let L := (facets.flatMap List.sublists).dedup
  (List.range (facets.map List.length).sum).flatMap fun n ↦ L.filter fun s ↦ s.length = n + 1

variable (k : Type u) [Field k] [DecidableEq k]

/-- The boundary of a face, as a sparse chain. -/
def faceBoundary (s : List ι) : SparseChain k :=
  if s.length ≤ 1 then [] else
    ((List.range s.length).map fun i ↦ (S.idxOf (s.eraseIdx i), (-1) ^ i)).foldr
      (fun p ↦ insertTerm p.1 p.2) []

/-- The boundary matrix, as a list of sparse columns. -/
def boundaryMatrix : List (SparseChain k) :=
  S.map (S.faceBoundary k)

variable {k} in
/-- Reduce the column `c` by the reduced columns in `P`, performing the same operations on `v`. An
entry `(p, w, u)` of `P` is a reduced column `w = ∂ u` with leading index `p`. The first argument
bounds the number of steps. -/
def reduceColumn (P : List (ℕ × SparseChain k × SparseChain k)) :
    ℕ → SparseChain k → SparseChain k → SparseChain k × SparseChain k
  | 0, c, v => (c, v)
  | _ + 1, [], v => ([], v)
  | n + 1, (p, a) :: c, v =>
    match P.find? fun q ↦ q.1 == p with
    | some (_, (_, b) :: w, u) =>
      reduceColumn P n (axpy (-(a / b)) ((p, b) :: w) ((p, a) :: c)) (axpy (-(a / b)) u v)
    | _ => ((p, a) :: c, v)

variable {k} in
/-- Reduce the columns `D` one after the other, starting with column number `j`. -/
def reduceColumns : ℕ → List (ℕ × SparseChain k × SparseChain k) → List (SparseChain k) →
    List (SparseChain k × SparseChain k)
  | _, _, [] => []
  | j, P, c :: D =>
    let r := reduceColumn P (j + 1) c [(j, 1)]
    r :: reduceColumns (j + 1) (match r.1 with | [] => P | (p, _) :: _ => (p, r.1, r.2) :: P) D

/-- **The persistence algorithm**: for every face `j` the chain `vⱼ` and the index `i` with
`∂ vⱼ = vᵢ`, if there is one. -/
def reduction : List (SparseChain k × Option ℕ) :=
  let R := reduceColumns 0 [] (S.boundaryMatrix k)
  let p := R.map fun r ↦ r.1.head?.map Prod.fst
  R.zipIdx.map fun r ↦
    (match R.find? fun q ↦ q.1.head?.map Prod.fst == some r.2 with
      | some q => q.1
      | none => r.1.2, p.getD r.2 none)

variable {k}

/-- The chain number `j` of a reduction. -/
def chain (R : List (SparseChain k × Option ℕ)) (j : ℕ) : SparseChain k := (R.getD j ([], none)).1

/-- The partner of `j` in a reduction: the index `i` with `∂ vⱼ = vᵢ`, if there is one. -/
def partner (R : List (SparseChain k × Option ℕ)) (j : ℕ) : Option ℕ := (R.getD j ([], none)).2

/-- The first condition on a reduction: the leading term of `vⱼ` is the face `j`. -/
def HasLeadingTerm (x : SparseChain k) (j : ℕ) : Prop :=
  match x with
  | [] => False
  | (i, a) :: l => i = j ∧ a ≠ 0 ∧ ∀ p ∈ l, p.1 < j ∧ (S.getD p.1 []).length = (S.getD j []).length

instance (x : SparseChain k) (j : ℕ) : Decidable (S.HasLeadingTerm x j) := by
  unfold HasLeadingTerm
  split <;> infer_instance

/-- The second condition on a reduction: the boundary of `vⱼ` is `0` or the chain of the partner. -/
def HasBoundary (R : List (SparseChain k × Option ℕ)) (j : ℕ) : Prop :=
  match partner R j with
  | none => SparseChain.bind (S.boundaryMatrix k) (chain R j) = []
  | some i => i < S.length ∧ SparseChain.bind (S.boundaryMatrix k) (chain R j) = chain R i ∧
      partner R i = none ∧ (S.getD j []).length = (S.getD i []).length + 1

instance (R : List (SparseChain k × Option ℕ)) (j : ℕ) : Decidable (S.HasBoundary R j) := by
  unfold HasBoundary
  split <;> infer_instance

/-- The conditions under which `R` is a reduced basis. They can be checked by evaluation. -/
def IsReduction (R : List (SparseChain k × Option ℕ)) : Prop :=
  (∀ j < S.length, S.HasLeadingTerm (chain R j) j ∧ S.HasBoundary R j) ∧
    ∀ i < S.length, ∀ j < S.length, partner R i = partner R j → partner R i = none ∨ i = j

instance (R : List (SparseChain k × Option ℕ)) : Decidable (S.IsReduction R) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-! ### Correctness -/

/-- The faces, as finite sets. -/
def face (j : Fin S.length) : Finset ι := (S.getD j []).toFinset

variable (k) in
/-- The chain consisting of the face number `i`, in the module of formal combinations of finite
sets. -/
noncomputable def term (i : ℕ) : Finset ι →₀ k := Finsupp.single (S.getD i []).toFinset 1

variable {S}

theorem IsValid.pairwise (h : S.IsValid) (j : ℕ) : (S.getD j []).Pairwise (· < ·) := by
  by_cases hj : j < S.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact (h.1 _ (List.getElem_mem hj)).2
  · rw [List.getD_eq_default _ _ (not_lt.1 hj)]
    exact .nil

theorem IsValid.card_toFinset (h : S.IsValid) (j : ℕ) :
    (S.getD j []).toFinset.card = (S.getD j []).length :=
  List.toFinset_card_of_nodup ((h.pairwise j).imp ne_of_lt)

theorem IsValid.injective_face (h : S.IsValid) : Function.Injective S.face := by
  intro i j hij
  have e : S.getD i [] = S.getD j [] := by
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h₁ h₂ ↦ (lt_asymm h₁ h₂).elim)
      (h.pairwise i) (h.pairwise j) ?_
    exact List.perm_of_nodup_nodup_toFinset_eq ((h.pairwise i).imp ne_of_lt)
      ((h.pairwise j).imp ne_of_lt) hij
  rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt] at e
  exact Fin.ext ((h.2.1.getElem_inj_iff).1 e)

/-- The computed boundary of a face is its boundary. -/
theorem IsValid.eval_faceBoundary (h : S.IsValid) (j : ℕ) :
    SparseChain.eval (S.term k) (S.faceBoundary k (S.getD j [])) =
      ambientBoundary k (S.term k j) := by
  have hp := h.pairwise j
  have hn : (S.getD j []).Nodup := hp.imp ne_of_lt
  have hc := h.card_toFinset j
  rw [term, faceBoundary]
  split_ifs with hl
  · rw [ambientBoundary_single_of_card_le k (hc.trans_le hl)]
    rfl
  have hj : j < S.length := by
    by_contra hj
    rw [List.getD_eq_default _ _ (not_lt.1 hj)] at hl
    exact hl (Nat.zero_le _)
  -- both sides are sums over the positions in the face
  have h₁ : ∀ L : List (ℕ × k), SparseChain.eval (S.term k) (L.foldr
      (fun p ↦ insertTerm p.1 p.2) []) = (L.map fun p ↦ p.2 • S.term k p.1).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons p L ih => rw [List.foldr_cons, eval_insertTerm, ih, List.map_cons, List.sum_cons]
  rw [h₁, ambientBoundary_single k hc (by omega), List.map_map, ← List.sum_ofFn,
    ← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  have hi := i.isLt
  have hmem : (S.getD j []).eraseIdx i ∈ S :=
    List.mem_of_mem_take (h.2.2 j hj (by omega) i i.isLt)
  have h₂ : (S.getD j []).toFinset.orderEmbOfFin hc i = (S.getD j [])[i] := by
    have := orderEmbOfFin_unique hc (f := fun i ↦ (S.getD j [])[i])
      (fun i ↦ List.mem_toFinset.2 (List.getElem_mem i.isLt))
      (fun a b hab ↦ List.pairwise_iff_getElem.1 hp a b a.isLt b.isLt hab)
    exact (congrFun this i).symm
  have h₃ : ((S.getD j []).eraseIdx i).toFinset =
      (S.getD j []).toFinset.erase ((S.getD j [])[i]) := by
    ext v
    rw [← hn.erase_getElem _ i.isLt, List.mem_toFinset, hn.mem_erase_iff, mem_erase,
      List.mem_toFinset]
    rfl
  have h₄ : S.getD (S.idxOf ((S.getD j []).eraseIdx i)) [] = (S.getD j []).eraseIdx i := by
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hmem), List.getElem_idxOf]
  simp only [Function.comp_apply, term]
  rw [h₄, h₃, h₂, Finsupp.smul_single, Finsupp.smul_single, zsmul_eq_mul, smul_eq_mul]
  push_cast
  rfl

theorem IsValid.eval_bind (h : S.IsValid) (x : SparseChain k) :
    SparseChain.eval (S.term k) (SparseChain.bind (S.boundaryMatrix k) x) =
      ambientBoundary k (SparseChain.eval (S.term k) x) := by
  rw [SparseChain.eval_bind]
  have e : ∀ i, SparseChain.eval (S.term k) ((S.boundaryMatrix k).getD i []) =
      ambientBoundary k (S.term k i) := fun i ↦ by
    rw [← h.eval_faceBoundary i]
    congr 1
    simp only [boundaryMatrix, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases S[i]? <;> simp [faceBoundary]
  rw [funext e]
  simp only [SparseChain.eval, map_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun p _ ↦ (map_smul _ _ _).symm

omit [LinearOrder ι] [Field k] [DecidableEq k] in
theorem partner_eq_some {R : List (SparseChain k × Option ℕ)} {i j : Fin S.length}
    (h : ((partner R j).bind fun i ↦ if hi : i < S.length then some (⟨i, hi⟩ : Fin S.length)
      else none) = some i) : partner R j = some i.val := by
  obtain ⟨a, ha, hi⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at hi
  rw [ha, ← Option.some.inj hi]

theorem partner_eq_none {R : List (SparseChain k × Option ℕ)} {j : Fin S.length}
    (hR : S.HasBoundary R j)
    (h : ((partner R j).bind fun i ↦ if hi : i < S.length then some (⟨i, hi⟩ : Fin S.length)
      else none) = none) : partner R j = none := by
  unfold HasBoundary at hR
  split at hR
  · assumption
  · rename_i i hi
    simp [hi, hR.1] at h

/-- A successful check produces a reduced basis. -/
noncomputable def IsReduction.reducedBasis {R : List (SparseChain k × Option ℕ)}
    (h : S.IsReduction R) (hS : S.IsValid) : ReducedBasis k S.face where
  v j := SparseChain.eval (S.term k) (chain R j)
  partner j := (partner R j).bind fun i ↦ if hi : i < S.length then some ⟨i, hi⟩ else none
  leading j := by
    have h₁ := (h.1 j j.isLt).1
    match hc : chain R j with
    | [] => rw [hc] at h₁; exact h₁.elim
    | (i, a) :: l =>
      rw [hc] at h₁
      obtain ⟨rfl, ha, hl⟩ := h₁
      refine ⟨a, ha, SparseChain.eval (S.term k) l, ?_, ?_⟩
      · refine list_sum_mem fun y hy ↦ ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
        obtain ⟨h₂, h₃⟩ := hl p hp
        refine Submodule.smul_mem _ _ (Finsupp.single_mem_supported k 1
          ⟨⟨p.1, h₂.trans j.isLt⟩, ⟨h₂, ?_⟩, rfl⟩)
        exact (hS.card_toFinset _).trans (h₃.trans (hS.card_toFinset _).symm)
      · simp [SparseChain.eval, term, face]
  boundary_none {j} hj := by
    have hR := (h.1 j j.isLt).2
    have hj' := partner_eq_none hR hj
    unfold HasBoundary at hR
    rw [hj'] at hR
    rw [← hS.eval_bind, hR]
    rfl
  boundary_some {i j} hj := by
    have hR := (h.1 j j.isLt).2
    unfold HasBoundary at hR
    rw [partner_eq_some hj] at hR
    rw [← hS.eval_bind, hR.2.1]
  partner_partner {i j} hj := by
    have hR := (h.1 j j.isLt).2
    unfold HasBoundary at hR
    rw [partner_eq_some hj] at hR
    rw [hR.2.2.1]
    rfl
  card_partner {i j} hj := by
    have hR := (h.1 j j.isLt).2
    unfold HasBoundary at hR
    rw [partner_eq_some hj] at hR
    exact (hS.card_toFinset j).trans (hR.2.2.2.trans (congrArg (· + 1) (hS.card_toFinset i).symm))
  partner_injective {i j j'} hj hj' := by
    have e := partner_eq_some hj
    rcases h.2 j j.isLt j' j'.isLt (e.trans (partner_eq_some hj').symm) with h₁ | h₁
    · rw [e] at h₁
      exact (Option.some_ne_none _ h₁).elim
    · exact Fin.ext h₁

/-! ### Reading off barcodes and Betti numbers -/

variable (S)

/-- The bars in degree `n`, as pairs of indices of faces: the birth, and the death if there is
one. -/
def bars (R : List (SparseChain k × Option ℕ)) (n : ℕ) : List (ℕ × Option ℕ) :=
  ((List.range S.length).filter fun i ↦ partner R i = none ∧ (S.getD i []).length = n + 1).map
    fun i ↦ (i, (List.range S.length).find? fun j ↦ partner R j = some i)

/-- The interval of a pair of indices, when the face number `i` enters at time `τ i`. -/
def interval {T : Type*} [Preorder T] (τ : ℕ → T) : ℕ × Option ℕ → Set T
  | (i, some j) => Set.Ico (τ i) (τ j)
  | (i, none) => Set.Ici (τ i)

variable {S} {T : Type*} [LinearOrder T]

theorem IsReduction.reducedBasis_partner {R : List (SparseChain k × Option ℕ)}
    (h : S.IsReduction R) (hS : S.IsValid) (i j : Fin S.length) :
    (h.reducedBasis hS).partner j = some i ↔ partner R j = some i.val := by
  refine ⟨partner_eq_some, fun e ↦ ?_⟩
  simp [reducedBasis, e]

theorem IsReduction.reducedBasis_partner_none {R : List (SparseChain k × Option ℕ)}
    (h : S.IsReduction R) (hS : S.IsValid) (j : Fin S.length) :
    (h.reducedBasis hS).partner j = none ↔ partner R j = none := by
  refine ⟨partner_eq_none (h.1 j j.isLt).2, fun e ↦ ?_⟩
  simp [reducedBasis, e]

theorem IsReduction.bar_eq {R : List (SparseChain k × Option ℕ)}
    (h : S.IsReduction R) (hS : S.IsValid) (τ : ℕ → T) (i : Fin S.length) :
    (h.reducedBasis hS).bar (fun j ↦ τ j) i =
      interval τ (i, (List.range S.length).find? fun j ↦ partner R j = some i.val) := by
  cases e : (List.range S.length).find? fun j ↦ partner R j = some i.val with
  | none =>
    refine (h.reducedBasis hS).bar_eq_Ici fun j hj ↦ ?_
    have := List.find?_eq_none.1 e j (List.mem_range.2 j.isLt)
    simp [(h.reducedBasis_partner hS i j).1 hj] at this
  | some j =>
    have hj := List.mem_range.1 (List.mem_of_find?_eq_some e)
    have h₁ : partner R j = some i.val := by simpa using List.find?_some e
    exact (h.reducedBasis hS).bar_eq_Ico (j := ⟨j, hj⟩) ((h.reducedBasis_partner hS i _).2 h₁)

/-- **Correctness of the computation of barcodes.** Suppose the filtration `F` adds the faces in the
list `S` one after the other, face `i` at time `τ i`. If `S` is valid and the output `R` of the
persistence algorithm passes the check, the barcode of `F` consists of the nonempty intervals among
those computed from `R`. -/
theorem persistenceBarcode_eq [Finite ι] {R : List (SparseChain k × Option ℕ)} (hS : S.IsValid)
    (h : S.IsReduction R) {F : T →o PreAbstractSimplicialComplex ι} {τ : ℕ → T}
    (hF : ReducedBasis.Enumerates F S.face fun j ↦ τ j) (n : ℕ)
    [DecidablePred (Set.Nonempty (α := T))] :
    persistenceBarcode k F n =
      (((S.bars R n).map (interval τ) : List (Set T)) : Multiset (Set T)).filter Set.Nonempty := by
  rw [(h.reducedBasis hS).persistenceBarcode_eq hF n]
  congr 1
  have e : (univ.filter fun i : Fin S.length ↦ (h.reducedBasis hS).partner i = none ∧
      (S.face i).card = n + 1).val = (((List.finRange S.length).filter fun i : Fin S.length ↦
        partner R i = none ∧ (S.getD i []).length = n + 1 : List (Fin S.length)) :
          Multiset (Fin S.length)) := by
    rw [Finset.filter_val, Fin.univ_def, Multiset.filter_coe]
    congr 1
    refine List.filter_congr fun i _ ↦ decide_eq_decide.2 ?_
    rw [h.reducedBasis_partner_none hS, face, hS.card_toFinset]
  rw [e, bars, Multiset.map_coe]
  conv_rhs => rw [← List.map_coe_finRange_eq_range (n := S.length), List.filter_map]
  rw [List.map_map, List.map_map, List.map_coe_finRange_eq_range]
  congr 1
  exact List.map_congr_left fun i _ ↦ h.bar_eq hS τ i

/-- The faces in a valid list are closed under passing to nonempty subsets. -/
theorem IsValid.exists_face_eq (hS : S.IsValid) (j : Fin S.length) {t : Finset ι}
    (ht : t ⊆ S.face j) (htne : t.Nonempty) : ∃ i, S.face i = t := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases e : t = S.face j
    · exact ⟨j, e.symm⟩
    obtain ⟨v, hv, hvt⟩ := exists_of_ssubset (ht.ssubset_of_ne e)
    have hn : (S.getD j []).Nodup := (hS.pairwise j).imp ne_of_lt
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hv)
    have hlen : 2 ≤ (S.getD j []).length := by
      rw [← hS.card_toFinset]
      have := card_lt_card (ht.ssubset_of_ne e)
      have := htne.card_pos
      change 2 ≤ (S.face j).card
      omega
    obtain ⟨a, ha, ha'⟩ := List.mem_take_iff_getElem.1 (hS.2.2 j j.isLt hlen i hi)
    rw [lt_min_iff] at ha
    refine ih ⟨a, ha.2⟩ ha.1 fun w hw ↦ ?_
    change w ∈ (S.getD a []).toFinset
    rw [List.getD_eq_getElem _ _ ha.2, ha', ← hn.erase_getElem _ hi, List.mem_toFinset,
      hn.mem_erase_iff]
    exact ⟨fun hwv ↦ hvt (hwv ▸ hw), List.mem_toFinset.1 (ht hw)⟩

/-- The complex consisting of the faces in a valid list. -/
def toComplex (hS : S.IsValid) : PreAbstractSimplicialComplex ι where
  faces := {s | ∃ j : Fin S.length, S.face j = s}
  isRelLowerSet_faces := by
    rintro _ ⟨j, rfl⟩
    refine ⟨?_, fun t ht htne ↦ hS.exists_face_eq j ht htne⟩
    have := (hS.1 _ (List.getElem_mem j.isLt)).1
    rw [face, List.getD_eq_getElem _ _ j.isLt]
    exact List.toFinset_nonempty_iff _ |>.2 this

theorem mem_toComplex (hS : S.IsValid) {s : Finset ι} :
    s ∈ toComplex hS ↔ ∃ j, S.face j = s := Iff.rfl

/-- **Correctness of the computation of Betti numbers.** -/
theorem betti_eq [Finite ι] {R : List (SparseChain k × Option ℕ)} (hS : S.IsValid)
    (h : S.IsReduction R) {K : PreAbstractSimplicialComplex ι} (hK : ∀ s, s ∈ K ↔ ∃ j, S.face j = s)
    (n : ℕ) : K.betti k n = ((S.bars R n).filter fun b ↦ b.2 = none).length := by
  let F : Unit →o PreAbstractSimplicialComplex ι := ⟨fun _ ↦ K, fun _ _ _ ↦ le_rfl⟩
  have hF : ReducedBasis.Enumerates F S.face fun _ ↦ () :=
    ⟨hS.injective_face, fun _ _ _ ↦ le_rfl, fun {_ s} ↦ (hK s).trans (by simp)⟩
  let B := h.reducedBasis hS
  have h₁ : K.betti k n = _ :=
    Module.finrank_eq_nat_card_basis ((B.barcodeDecomposition hF n).basis ())
  let P (i : ℕ) : Prop := (List.range S.length).find? (fun j ↦ partner R j = some i) = none ∧
    partner R i = none ∧ (S.getD i []).length = n + 1
  have hbar : ∀ i : Fin S.length, () ∈ B.bar (fun _ ↦ ()) i ↔
      (List.range S.length).find? (fun j ↦ partner R j = some i.val) = none := fun i ↦ by
    have := h.bar_eq hS (fun _ ↦ ()) i
    rw [this]
    cases (List.range S.length).find? (fun j ↦ partner R j = some i.val) <;> simp [interval]
  have h₂ : {i : {i : B.BarIndex n // (B.bar (fun _ ↦ ()) i.val).Nonempty} //
      () ∈ B.bar (fun _ ↦ ()) i.val.val} ≃ {i : Fin S.length // P i} :=
    { toFun i := ⟨i.val.val.val, (hbar _).1 i.property,
        (h.reducedBasis_partner_none hS _).1 i.val.val.property.1,
        (hS.card_toFinset _).symm.trans i.val.val.property.2⟩
      invFun i := ⟨⟨⟨i.val, (h.reducedBasis_partner_none hS _).2 i.property.2.1,
        (hS.card_toFinset _).trans i.property.2.2⟩, (),
          (hbar _).2 i.property.1⟩, (hbar _).2 i.property.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [h₁]
  refine (Nat.card_congr h₂).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_def, Finset.filter_val,
    Fin.univ_def, Multiset.filter_coe, Multiset.coe_card, bars, List.filter_map, List.length_map,
    List.filter_filter]
  conv_rhs => rw [← List.map_coe_finRange_eq_range (n := S.length), List.filter_map,
    List.length_map]
  congr 1
  refine List.filter_congr fun i _ ↦ ?_
  simp [P]

end FaceList
