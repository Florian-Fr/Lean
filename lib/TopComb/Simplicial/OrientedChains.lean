module

public import TopComb.Simplicial.Homology.Bridge
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.InsertIdx
public import Mathlib.RingTheory.FiniteType

@[expose] public section

/-!
# Oriented simplices and simplicial chain maps

Set-indexed chains (`TopComb.SetChain`) orient a face by the increasing order of its vertices.
This file defines the oriented simplex `[v₀, …, vₘ]` of an arbitrary list of vertices, the chain
maps of arbitrary vertex maps with their orientation signs, cochain pairings and the reduced
simplicial homology of a complex as a quotient module.

* `SetChain.oriented R l`: the oriented simplex of a vertex list `l`, defined by
  `[] = ∅` and `[v, w₀, …, wₘ] = v * [w₀, …, wₘ]` (`SetChain.cone`). It is `±` the face
  `l.toFinset`, `0` if `l` has a repeated vertex (`oriented_of_not_nodup`), and the face itself if
  `l` is increasing (`oriented_of_pairwise`). Exchanging two adjacent vertices changes the sign
  (`oriented_swap`); moving a vertex to the front over `j` vertices multiplies by `(-1)^j`
  (`oriented_append_cons`); permuting pairs of vertices does not change it
  (`oriented_flatten_perm`).
* `SetChain.bd_oriented`: `∂[v₀, …, vₘ] = ∑ⱼ (-1)^j [v₀, …, v̂ⱼ, …, vₘ]` for every list without
  repetitions, in any order.
* `SetChain.chainMap R f`: the chain map of a vertex map `f`, sending the face `s` to the
  oriented simplex `[f v₀, …, f vₘ]` of its increasing enumeration; `chainMap_oriented`:
  `f [v₀, …, vₘ] = [f v₀, …, f vₘ]` for every list; `bd_chainMap`: it commutes with the
  boundary when `f` is injective (TauCeti's naturality covers only maps increasing on simplices,
  and rotations and reflections of a cyclically ordered vertex set need the signs).
* `SetChain.RedHom R S d`: the reduced simplicial homology `H̃_d(S; R)`, cycles on faces of `S`
  with `d + 1` vertices modulo boundaries; `RedHom.map`, `RedHom.pairing`: induced maps and the
  Kronecker pairing with a cocycle.
* `SetChain.orderedHomologyLinearEquiv`: for an abstract simplicial complex `K` and `d ≥ 1`,
  `H̃_d(cxFaces K; R)` is the homology of TauCeti's ordered chain complex, and
  `SetChain.redHomSingularLinearEquiv` the singular homology of the realization. This refines the
  vanishing statement `SetChain.isZero_homology_iff_hZero` of `Simplicial/Homology/Bridge.lean`;
  `Connectivity/AugChains.lean` has a third model of augmented chains (`augChains`, with integer
  coefficients, as a chain complex) with its own comparison with singular homology.
* `TopComb.linearIndependent_of_dual`, `TopComb.span_eq_top_of_dual`: a family `v` with
  functionals `φ` such that `φᵢ (vⱼ) = δᵢⱼ` is linearly independent, and spans a module
  isomorphic to `R^m`.
-/

noncomputable section

open Finset Finsupp

namespace TopComb.SetChain

section General

variable {α : Type*} [LinearOrder α] (R : Type*) [CommRing R]

/-! ### Oriented simplices -/

/-- The join `v * s` of a vertex with a face, as an oriented face: zero if `v ∈ s`, otherwise the
face `insert v s` with the sign of moving `v` to its place in the increasing order. -/
def coneFace (v : α) (t : Finset α) : Finset α →₀ R :=
  if v ∈ t then 0 else sgn R (insert v t) v • single (insert v t) 1

/-- The join with a vertex placed in front, `v * [w₀, …, wₘ] = [v, w₀, …, wₘ]`, on chains. -/
def cone (v : α) : (Finset α →₀ R) →ₗ[R] (Finset α →₀ R) := linearCombination R (coneFace R v)

/-- The oriented simplex `[v₀, …, vₘ]` of a list of vertices: `[] = ∅` (the empty face) and
`[v, w₀, …, wₘ] = v * [w₀, …, wₘ]`. -/
def oriented : List α → (Finset α →₀ R)
  | [] => single ∅ 1
  | v :: l => cone R v (oriented l)

@[simp] theorem oriented_nil : oriented R ([] : List α) = single ∅ 1 := rfl

@[simp] theorem oriented_cons (v : α) (l : List α) :
    oriented R (v :: l) = cone R v (oriented R l) := rfl

theorem cone_single (v : α) (t : Finset α) (r : R) :
    cone R v (single t r) = r • coneFace R v t := by
  simp [cone]

theorem coneFace_of_mem {v : α} {t : Finset α} (h : v ∈ t) : coneFace R v t = 0 := by
  simp [coneFace, h]

theorem coneFace_of_notMem {v : α} {t : Finset α} (h : v ∉ t) :
    coneFace R v t = sgn R (insert v t) v • single (insert v t) 1 := by
  simp [coneFace, h]

/-- The oriented simplex of `l` is a multiple of the face `l.toFinset`. -/
theorem oriented_eq_smul (l : List α) :
    oriented R l = oriented R l l.toFinset • single l.toFinset 1 := by
  classical
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [oriented_cons, ih, map_smul, cone_single, smul_smul]
    by_cases hv : v ∈ l.toFinset
    · simp [coneFace_of_mem R hv]
    · rw [coneFace_of_notMem R hv, smul_smul, List.toFinset_cons]
      simp

theorem oriented_apply_of_ne {l : List α} {t : Finset α} (h : t ≠ l.toFinset) :
    oriented R l t = 0 := by
  classical
  rw [oriented_eq_smul R l, Finsupp.smul_apply]
  simp [Ne.symm h]

/-- An oriented simplex with a repeated vertex is zero. -/
theorem oriented_of_not_nodup {l : List α} (h : ¬ l.Nodup) : oriented R l = 0 := by
  classical
  induction l with
  | nil => exact absurd List.nodup_nil h
  | cons v l ih =>
    rw [oriented_cons]
    by_cases hv : v ∈ l
    · rw [oriented_eq_smul R l, map_smul, cone_single, one_smul,
        coneFace_of_mem R (List.mem_toFinset.2 hv), smul_zero]
    · rw [ih (fun hl => h (List.nodup_cons.2 ⟨hv, hl⟩)), map_zero]

/-- The oriented simplex of an increasing list is its face. -/
theorem oriented_of_pairwise {l : List α} (h : l.Pairwise (· < ·)) :
    oriented R l = single l.toFinset 1 := by
  classical
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.pairwise_cons] at h
    have hv : v ∉ l.toFinset := fun hv => lt_irrefl v (h.1 v (List.mem_toFinset.1 hv))
    rw [oriented_cons, ih h.2, cone_single, one_smul, coneFace_of_notMem R hv, sgn, pos,
      List.toFinset_cons]
    have : (insert v l.toFinset).filter (· < v) = ∅ := by
      ext w
      simp only [mem_filter, mem_insert, List.mem_toFinset, notMem_empty, iff_false, not_and,
        not_lt]
      rintro (rfl | hw)
      · exact le_rfl
      · exact (h.1 w hw).le
    rw [this, card_empty, pow_zero, one_smul]

/-- The oriented simplex of the increasing enumeration of a face is the face. -/
@[simp] theorem oriented_sort (s : Finset α) : oriented R (s.sort (· ≤ ·)) = single s 1 := by
  classical
  rw [oriented_of_pairwise R (List.sortedLT_iff_pairwise.1 (sortedLT_sort s)), sort_toFinset]

theorem coneFace_coneFace (a b : α) (t : Finset α) :
    cone R a (coneFace R b t) = -cone R b (coneFace R a t) := by
  classical
  by_cases hab : a = b
  · subst hab
    by_cases ht : a ∈ t
    · simp [coneFace_of_mem R ht]
    · rw [coneFace_of_notMem R ht, map_smul, cone_single,
        coneFace_of_mem R (mem_insert_self a t)]
      simp
  by_cases hb : b ∈ t
  · rw [coneFace_of_mem R hb, map_zero]
    by_cases ha : a ∈ t
    · simp [coneFace_of_mem R ha]
    · rw [coneFace_of_notMem R ha, map_smul, cone_single,
        coneFace_of_mem R (mem_insert_of_mem hb)]
      simp
  by_cases ha : a ∈ t
  · rw [coneFace_of_mem R ha, map_zero, coneFace_of_notMem R hb, map_smul, cone_single,
      coneFace_of_mem R (mem_insert_of_mem ha)]
    simp
  rw [coneFace_of_notMem R hb, coneFace_of_notMem R ha, map_smul, map_smul, cone_single,
    cone_single, coneFace_of_notMem R (by simp [hab, ha]),
    coneFace_of_notMem R (by simp [Ne.symm hab, hb])]
  simp only [smul_smul, one_mul]
  rw [insert_comm a b t, ← neg_smul]
  congr 1
  have hs : insert a (insert b t) = insert b (insert a t) := insert_comm a b t
  have key := sgn_mul_sgn_erase R (s := insert a (insert b t)) (mem_insert_self a _)
    (mem_insert_of_mem (mem_insert_self b t)) hab
  rw [erase_insert (by simp [hab, ha]), hs, erase_insert (by simp [Ne.symm hab, hb])] at key
  linear_combination key

/-- `a * (b * c) = -(b * (a * c))`. -/
theorem cone_cone (a b : α) (c : Finset α →₀ R) :
    cone R a (cone R b c) = -cone R b (cone R a c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd, neg_add]
  | single t r =>
    rw [cone_single, cone_single, map_smul, map_smul, coneFace_coneFace, smul_neg]

/-- Exchanging two adjacent vertices changes the sign of an oriented simplex. -/
theorem oriented_swap (l₁ : List α) (a b : α) (l₂ : List α) :
    oriented R (l₁ ++ a :: b :: l₂) = -oriented R (l₁ ++ b :: a :: l₂) := by
  induction l₁ with
  | nil => exact cone_cone R a b _
  | cons v l ih => simp only [List.cons_append, oriented_cons, ih, map_neg]

/-- Moving a vertex to the front over `j` vertices multiplies an oriented simplex by `(-1)^j`. -/
theorem oriented_append_cons (l₁ : List α) (v : α) (l₂ : List α) :
    oriented R (l₁ ++ v :: l₂) = (-1 : R) ^ l₁.length • oriented R (v :: (l₁ ++ l₂)) := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, oriented_cons, List.length_cons] at ih ⊢
    rw [ih, map_smul, cone_cone, pow_succ, mul_neg_one, neg_smul, smul_neg]

/-- Moving a pair of vertices does not change an oriented simplex. -/
theorem oriented_append_pair (l₁ : List α) (a b : α) (l₂ : List α) :
    oriented R (l₁ ++ a :: b :: l₂) = oriented R (a :: b :: (l₁ ++ l₂)) := by
  rw [oriented_append_cons, oriented_cons, oriented_append_cons, map_smul, ← oriented_cons,
    smul_smul, ← pow_add, ← two_mul, pow_mul]
  simp

/-- Lists of vertex pairs in permuted order give the same oriented simplex. -/
theorem oriented_flatten_perm {ps qs : List (α × α)} (h : ps.Perm qs) :
    oriented R (ps.flatMap fun p => [p.1, p.2]) = oriented R (qs.flatMap fun p => [p.1, p.2]) := by
  induction h with
  | nil => rfl
  | cons p _ ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      oriented_cons, ih]
  | swap p p' l =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    rw [show p.1 :: p.2 :: p'.1 :: p'.2 :: l.flatMap (fun p => [p.1, p.2]) =
      [p.1, p.2] ++ p'.1 :: p'.2 :: l.flatMap (fun p => [p.1, p.2]) by simp,
      oriented_append_pair]
    rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Exchanging the two vertices of each of `m` pairs multiplies by `(-1)^m`. -/
theorem oriented_flatten_swap (ps : List (α × α)) :
    oriented R (ps.flatMap fun p => [p.2, p.1]) =
      (-1 : R) ^ ps.length • oriented R (ps.flatMap fun p => [p.1, p.2]) := by
  induction ps with
  | nil => simp
  | cons p l ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons]
    rw [show p.2 :: p.1 :: l.flatMap (fun p => [p.2, p.1]) =
      [] ++ p.2 :: p.1 :: l.flatMap (fun p => [p.2, p.1]) by simp, oriented_swap]
    simp only [List.nil_append, oriented_cons, ih, map_smul, pow_succ, mul_comm _ (-1 : R),
      ← smul_smul, neg_one_smul]

/-! ### The boundary of an oriented simplex -/

/-- A chain `c` avoids the vertex `v` if no face in its support contains `v`. -/
def Avoids (v : α) (c : Finset α →₀ R) : Prop := ∀ t, c t ≠ 0 → v ∉ t

theorem avoids_oriented {v : α} {l : List α} (h : v ∉ l) : Avoids R v (oriented R l) := by
  classical
  intro t ht hv
  by_cases htl : t = l.toFinset
  · exact h (List.mem_toFinset.1 (htl ▸ hv))
  · exact ht (oriented_apply_of_ne R htl)

theorem avoids_bd {v : α} {c : Finset α →₀ R} (h : Avoids R v c) : Avoids R v (bd R c) := by
  classical
  intro t ht hv
  rw [bd, linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply] at ht
  obtain ⟨s, hs, hst⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  rw [Finsupp.smul_apply, bdFace_apply] at hst
  obtain ⟨w, hw, hwt⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul hst)
  have hwt' : s.erase w = t := by by_contra hc; simp [hc] at hwt
  rw [← hwt'] at hv
  exact h s (Finsupp.mem_support_iff.1 hs) (Finset.mem_of_mem_erase hv)

theorem bd_coneFace {v : α} {t : Finset α} (hv : v ∉ t) :
    bd R (coneFace R v t) = single t 1 - cone R v (bd R (single t 1)) := by
  classical
  rw [coneFace_of_notMem R hv, map_smul, bd_single_one, bdFace, sum_insert hv, erase_insert hv,
    smul_add, smul_smul, sgn_sq, one_smul, bd_single_one, bdFace, map_sum, sub_eq_add_neg,
    ← sum_neg_distrib, Finset.smul_sum]
  congr 1
  refine sum_congr rfl fun w hw => ?_
  have hvw : v ≠ w := fun h => hv (h ▸ hw)
  rw [map_smul, cone_single, one_smul, coneFace_of_notMem R (fun h => hv (mem_of_mem_erase h)),
    smul_smul, smul_smul, ← neg_smul, Finset.erase_insert_of_ne hvw]
  congr 1
  have key := sgn_mul_sgn_erase R (s := insert v t) (mem_insert_self v t) (mem_insert_of_mem hw)
    hvw
  rw [erase_insert hv, Finset.erase_insert_of_ne hvw] at key
  have h1 := sgn_sq R t w
  have h2 := sgn_sq R (insert v t) w
  linear_combination (sgn R (insert v t) w * sgn R t w) * key -
    sgn R (insert v t) v * sgn R (insert v t) w * h1 -
    sgn R t w * sgn R (insert v (t.erase w)) v * h2

theorem bd_cone_single {v : α} {t : Finset α} (hv : v ∉ t) (r : R) :
    bd R (cone R v (single t r)) = single t r - cone R v (bd R (single t r)) := by
  rw [cone_single, map_smul, bd_coneFace R hv, smul_sub, smul_single_one, ← map_smul,
    ← map_smul, smul_single_one]

/-- `∂(v * c) = c - v * ∂c` for a chain `c` avoiding `v`. -/
theorem bd_cone {v : α} {c : Finset α →₀ R} (h : Avoids R v c) :
    bd R (cone R v c) = c - cone R v (bd R c) := by
  classical
  induction c using Finsupp.induction with
  | zero => simp
  | single_add t r c ht hr ih =>
    have hvt : v ∉ t := h t (by simp [Finsupp.notMem_support_iff.1 ht, hr])
    have hc : Avoids R v c := fun u hu => h u (by
      rw [Finsupp.add_apply]
      by_cases hut : u = t
      · subst hut; exact absurd (Finsupp.mem_support_iff.2 hu) ht
      · simpa [single_apply, Ne.symm hut] using hu)
    simp only [map_add]
    rw [ih hc, bd_cone_single R hvt]
    abel

/-- `v * (v * c) = 0`. -/
theorem cone_cone_self (v : α) (c : Finset α →₀ R) : cone R v (cone R v c) = 0 := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd, add_zero]
  | single t r =>
    rw [cone_single, map_smul]
    by_cases hv : v ∈ t
    · rw [coneFace_of_mem R hv, map_zero, smul_zero]
    · rw [coneFace_of_notMem R hv, map_smul, cone_single, coneFace_of_mem R (mem_insert_self v t)]
      simp

/-- `v * ∂t = t` for a face `t` containing `v`. -/
theorem cone_bdFace_of_mem {v : α} {t : Finset α} (hv : v ∈ t) :
    cone R v (bdFace R t) = single t 1 := by
  classical
  rw [bdFace, map_sum, Finset.sum_eq_single v]
  · rw [map_smul, cone_single, one_smul, coneFace_of_notMem R (notMem_erase v t),
      insert_erase hv, smul_smul, sgn_sq, one_smul]
  · intro w _ hwv
    rw [map_smul, cone_single, coneFace_of_mem R (mem_erase.2 ⟨Ne.symm hwv, hv⟩), smul_zero,
      smul_zero]
  · intro h
    exact absurd hv h

/-- `∂(v * c) = c - v * ∂c` for every chain `c`: on faces containing `v` both sides vanish. -/
theorem bd_cone_eq (v : α) (c : Finset α →₀ R) :
    bd R (cone R v c) = c - cone R v (bd R c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]; abel
  | single t r =>
    by_cases hv : v ∈ t
    · rw [cone_single, coneFace_of_mem R hv, smul_zero, map_zero, bd_single, map_smul,
        cone_bdFace_of_mem R hv, smul_single_one, sub_self]
    · exact bd_cone_single R hv r

/-- The coefficient of `v * c` on `insert v t`, for `v ∉ t`, is `±` the coefficient of `c` on
`t`. -/
theorem cone_apply_insert {v : α} {t : Finset α} (hv : v ∉ t) (c : Finset α →₀ R) :
    cone R v c (insert v t) = sgn R (insert v t) v * c t := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd, mul_add]
  | single u r =>
    rw [cone_single, Finsupp.smul_apply, smul_eq_mul]
    by_cases hu : u = t
    · subst hu
      rw [coneFace_of_notMem R hv, Finsupp.smul_apply, single_eq_same, single_eq_same,
        smul_eq_mul, mul_one, mul_comm]
    · rw [single_eq_of_ne' hu, mul_zero]
      by_cases hvu : v ∈ u
      · rw [coneFace_of_mem R hvu, Finsupp.zero_apply, mul_zero]
      · rw [coneFace_of_notMem R hvu, Finsupp.smul_apply, single_eq_of_ne', smul_zero, mul_zero]
        intro h
        apply hu
        rw [← erase_insert hvu, h, erase_insert hv]

/-- A face in the support of `v * c` is `insert v t` for a face `t ∌ v` in the support of `c`. -/
theorem exists_of_cone_apply_ne_zero {v : α} {c : Finset α →₀ R} {s : Finset α}
    (h : cone R v c s ≠ 0) : ∃ t, c t ≠ 0 ∧ v ∉ t ∧ s = insert v t := by
  classical
  rw [cone, linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply] at h
  obtain ⟨t, ht, hts⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finsupp.smul_apply] at hts
  have hface := right_ne_zero_of_smul hts
  by_cases hv : v ∈ t
  · rw [coneFace_of_mem R hv] at hface
    exact absurd rfl hface
  · rw [coneFace_of_notMem R hv, Finsupp.smul_apply] at hface
    have hs : insert v t = s := by
      by_contra hne
      rw [single_eq_of_ne' hne, smul_zero] at hface
      exact hface rfl
    exact ⟨t, Finsupp.mem_support_iff.1 ht, hv, hs.symm⟩

/-- The oriented simplex of a list without repetitions is `±` its face. -/
theorem oriented_apply_toFinset_eq_or {l : List α} (hl : l.Nodup) :
    oriented R l l.toFinset = 1 ∨ oriented R l l.toFinset = -1 := by
  classical
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.nodup_cons] at hl
    have hv : v ∉ l.toFinset := fun h => hl.1 (List.mem_toFinset.1 h)
    rw [oriented_cons, List.toFinset_cons, oriented_eq_smul R l, map_smul,
      Finsupp.smul_apply, cone_apply_insert R hv, single_eq_same, mul_one, smul_eq_mul]
    rcases ih hl.2 with h | h <;> rcases neg_one_pow_eq_or R (pos (insert v l.toFinset) v) with
      h' | h' <;> simp [sgn, h, h']

/-- **The boundary of an oriented simplex**, for a list without repetitions in any order:
`∂[v₀, …, vₘ] = ∑ⱼ (-1)^j [v₀, …, v̂ⱼ, …, vₘ]`. -/
theorem bd_oriented {l : List α} (hl : l.Nodup) :
    bd R (oriented R l) = ∑ j ∈ range l.length, (-1 : R) ^ j • oriented R (l.eraseIdx j) := by
  induction l with
  | nil => simp [bd_single_one, bdFace]
  | cons v l ih =>
    rw [List.nodup_cons] at hl
    rw [oriented_cons, bd_cone R (avoids_oriented R hl.1), ih hl.2, List.length_cons,
      sum_range_succ', map_sum]
    simp only [List.eraseIdx_cons_zero, pow_zero, one_smul, List.eraseIdx_cons_succ,
      oriented_cons, map_smul, pow_succ, mul_neg_one, neg_smul, sum_neg_distrib]
    abel

/-! ### Chain maps of vertex maps -/

section ChainMap

variable {β γ : Type*} [LinearOrder β] [LinearOrder γ]

/-- The chain map of a vertex map `f`: the face `s` with increasing enumeration `[v₀, …, vₘ]` goes
to the oriented simplex `[f v₀, …, f vₘ]`, which is zero if `f` is not injective on `s`. -/
def chainMap (f : α → β) : (Finset α →₀ R) →ₗ[R] (Finset β →₀ R) :=
  linearCombination R fun s => oriented R ((s.sort (· ≤ ·)).map f)

theorem chainMap_single (f : α → β) (s : Finset α) (r : R) :
    chainMap R f (single s r) = r • oriented R ((s.sort (· ≤ ·)).map f) := by
  simp [chainMap]

/-- The increasing enumeration of `insert v t` is that of `t` with `v` inserted at position
`pos (insert v t) v`. -/
theorem exists_sort_insert {v : α} {t : Finset α} (hv : v ∉ t) :
    ∃ l₁ l₂ : List α, (insert v t).sort (· ≤ ·) = l₁ ++ v :: l₂ ∧
      t.sort (· ≤ ·) = l₁ ++ l₂ ∧ l₁.length = pos (insert v t) v := by
  classical
  refine ⟨(t.filter (· < v)).sort (· ≤ ·), (t.filter (v < ·)).sort (· ≤ ·), ?_, ?_, ?_⟩
  · refine List.Pairwise.eq_of_mem_iff
      (List.sortedLT_iff_pairwise.1 (sortedLT_sort _)) ?_ fun a => ?_
    · rw [List.pairwise_append, List.pairwise_cons]
      refine ⟨List.sortedLT_iff_pairwise.1 (sortedLT_sort _),
        ⟨fun b hb => ?_, List.sortedLT_iff_pairwise.1 (sortedLT_sort _)⟩, fun a ha b hb => ?_⟩
      · exact (mem_filter.1 (mem_sort _ |>.1 hb)).2
      · have ha' := (mem_filter.1 (mem_sort _ |>.1 ha)).2
        rcases List.mem_cons.1 hb with rfl | hb
        · exact ha'
        · exact ha'.trans (mem_filter.1 (mem_sort _ |>.1 hb)).2
    · simp only [mem_sort, mem_insert, List.mem_append, List.mem_cons, mem_filter]
      constructor
      · rintro (rfl | ha)
        · exact Or.inr (Or.inl rfl)
        · rcases lt_trichotomy a v with h | rfl | h
          · exact Or.inl ⟨ha, h⟩
          · exact absurd ha hv
          · exact Or.inr (Or.inr ⟨ha, h⟩)
      · rintro (⟨ha, -⟩ | rfl | ⟨ha, -⟩)
        · exact Or.inr ha
        · exact Or.inl rfl
        · exact Or.inr ha
  · refine List.Pairwise.eq_of_mem_iff
      (List.sortedLT_iff_pairwise.1 (sortedLT_sort _)) ?_ fun a => ?_
    · rw [List.pairwise_append]
      refine ⟨List.sortedLT_iff_pairwise.1 (sortedLT_sort _),
        List.sortedLT_iff_pairwise.1 (sortedLT_sort _), fun a ha b hb => ?_⟩
      exact (mem_filter.1 (mem_sort _ |>.1 ha)).2.trans (mem_filter.1 (mem_sort _ |>.1 hb)).2
    · simp only [mem_sort, List.mem_append, mem_filter]
      constructor
      · intro ha
        rcases lt_trichotomy a v with h | rfl | h
        · exact Or.inl ⟨ha, h⟩
        · exact absurd ha hv
        · exact Or.inr ⟨ha, h⟩
      · rintro (⟨ha, -⟩ | ⟨ha, -⟩) <;> exact ha
  · rw [length_sort, pos, filter_insert]
    simp

theorem chainMap_coneFace (f : α → β) {v : α} {t : Finset α} (hv : v ∉ t) :
    chainMap R f (coneFace R v t) = cone R (f v) (chainMap R f (single t 1)) := by
  obtain ⟨l₁, l₂, h₁, h₂, h₃⟩ := exists_sort_insert hv
  rw [coneFace_of_notMem R hv, map_smul, chainMap_single, chainMap_single, one_smul, one_smul,
    h₁, h₂, List.map_append, List.map_cons, oriented_append_cons, List.length_map, h₃,
    ← oriented_cons, List.map_append, sgn, smul_smul, ← pow_add, ← two_mul, pow_mul]
  simp

/-- `f(v * c) = f v * f c` for a chain `c` avoiding `v`. -/
theorem chainMap_cone (f : α → β) {v : α} {c : Finset α →₀ R} (h : Avoids R v c) :
    chainMap R f (cone R v c) = cone R (f v) (chainMap R f c) := by
  classical
  induction c using Finsupp.induction with
  | zero => simp
  | single_add t r c ht hr ih =>
    have hvt : v ∉ t := h t (by simp [Finsupp.notMem_support_iff.1 ht, hr])
    have hc : Avoids R v c := fun u hu => h u (by
      rw [Finsupp.add_apply]
      by_cases hut : u = t
      · subst hut; exact absurd (Finsupp.mem_support_iff.2 hu) ht
      · simpa [single_apply, Ne.symm hut] using hu)
    simp only [map_add]
    rw [ih hc, cone_single, map_smul, chainMap_coneFace R f hvt, ← map_smul, ← map_smul,
      smul_single_one]

/-- **Naturality of oriented simplices**: `f [v₀, …, vₘ] = [f v₀, …, f vₘ]` for every list. -/
theorem chainMap_oriented (f : α → β) (l : List α) :
    chainMap R f (oriented R l) = oriented R (l.map f) := by
  induction l with
  | nil => simp [chainMap_single]
  | cons v l ih =>
    by_cases hv : v ∈ l
    · rw [oriented_of_not_nodup R (by simp [hv]), map_zero, oriented_of_not_nodup R]
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_and]
      exact fun h => absurd ⟨v, hv, rfl⟩ h
    · rw [oriented_cons, chainMap_cone R f (avoids_oriented R hv), ih, List.map_cons,
        oriented_cons]

theorem chainMap_comp (f : α → β) (g : β → γ) (c : Finset α →₀ R) :
    chainMap R g (chainMap R f c) = chainMap R (g ∘ f) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single s r => rw [chainMap_single, chainMap_single, map_smul, chainMap_oriented, List.map_map]

theorem chainMap_id (c : Finset α →₀ R) : chainMap R id c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single s r => rw [chainMap_single, List.map_id, oriented_sort, smul_single_one]

/-- The chain map of an injective vertex map commutes with the boundary. -/
theorem bd_chainMap {f : α → β} (hf : Function.Injective f) (c : Finset α →₀ R) :
    bd R (chainMap R f c) = chainMap R f (bd R c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single s r =>
    rw [← smul_single_one]
    simp only [map_smul]
    rw [← oriented_sort R s, chainMap_oriented, bd_oriented R ((sort_nodup _ _).map hf),
      bd_oriented R (sort_nodup _ _), map_sum, List.length_map]
    simp only [map_smul, chainMap_oriented, List.eraseIdx_map]

/-- The face of `f [v₀, …, vₘ]` for an injective `f`. -/
theorem chainMap_single_mem_supported {f : α → β} (hf : Function.Injective f) {T : Set (Finset β)}
    {m : ℕ} {s : Finset α} (hs : s.image f ∈ T) (hm : s.card = m) (r : R) :
    chainMap R f (single s r) ∈ Finsupp.supported R R (faces T m) := by
  classical
  rw [chainMap_single, oriented_eq_smul]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (single_mem_supported R _ ?_))
  have : ((s.sort (· ≤ ·)).map f).toFinset = s.image f := by ext; simp
  rw [this]
  exact ⟨hs, by rw [card_image_of_injective _ hf, hm]⟩

/-- The chain map of an injective vertex map sending faces of `S` to faces of `T` sends chains of
`S` to chains of `T`. -/
theorem supp_chainMap {f : α → β} (hf : Function.Injective f) {S : Set (Finset α)}
    {T : Set (Finset β)} (hST : ∀ s ∈ S, s.image f ∈ T) {m : ℕ} {c : Finset α →₀ R}
    (hc : supp R S m c) : supp R T m (chainMap R f c) := by
  classical
  rw [supp_iff] at hc
  unfold supp
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  obtain ⟨hsS, hsm⟩ := hc s (Finsupp.mem_support_iff.1 hs)
  exact chainMap_single_mem_supported R hf (hST s hsS) hsm _

end ChainMap

/-! ### Reduced homology, induced maps and the Kronecker pairing -/

section Homology

variable (S : Set (Finset α))

/-- The reduced cycles in degree `d`: chains on the faces of `S` with `d + 1` vertices with zero
(augmented) boundary. -/
def cycles (d : ℕ) : Submodule R (Finset α →₀ R) :=
  Finsupp.supported R R (faces S (d + 1)) ⊓ LinearMap.ker (bd R)

/-- The boundaries in degree `d`: boundaries of chains on the faces of `S` with `d + 2`
vertices. -/
def boundaries (d : ℕ) : Submodule R (Finset α →₀ R) :=
  (Finsupp.supported R R (faces S (d + 2))).map (bd R)

/-- The reduced simplicial homology `H̃_d(S; R)` of a family of faces `S`: cycles modulo
boundaries, as the image of the cycles in the chains modulo boundaries. -/
abbrev RedHom (d : ℕ) : Type _ :=
  ↥((cycles R S d).map (boundaries R S d).mkQ)

/-- The homology class of a cycle. -/
def homClass (d : ℕ) : cycles R S d →ₗ[R] RedHom R S d :=
  (boundaries R S d).mkQ.submoduleMap (cycles R S d)

variable {R S}

theorem mem_cycles {d : ℕ} {z : Finset α →₀ R} :
    z ∈ cycles R S d ↔ supp R S (d + 1) z ∧ bd R z = 0 := Iff.rfl

theorem homClass_surjective (d : ℕ) : Function.Surjective (homClass R S d) :=
  LinearMap.submoduleMap_surjective _ _

theorem coe_homClass {d : ℕ} (z : cycles R S d) :
    (homClass R S d z : (Finset α →₀ R) ⧸ boundaries R S d) =
      Submodule.Quotient.mk (z : Finset α →₀ R) := rfl

theorem homClass_eq_zero_iff {d : ℕ} {z : cycles R S d} :
    homClass R S d z = 0 ↔ (z : Finset α →₀ R) ∈ boundaries R S d := by
  rw [← Submodule.Quotient.mk_eq_zero, ← coe_homClass, ZeroMemClass.coe_eq_zero]

theorem homClass_eq_iff {d : ℕ} {z w : cycles R S d} :
    homClass R S d z = homClass R S d w ↔
      (z : Finset α →₀ R) - w ∈ boundaries R S d := by
  rw [← sub_eq_zero, ← map_sub, homClass_eq_zero_iff, Submodule.coe_sub]

/-- The boundary of a chain of a complex closed under subsets is a cycle. -/
theorem bd_mem_cycles (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {d : ℕ} {c : Finset α →₀ R}
    (hc : supp R S (d + 2) c) : bd R c ∈ cycles R S d :=
  ⟨supp_bd R hS hc, bd_bd R c⟩

/-- The class of a boundary is zero. -/
theorem homClass_bd (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {d : ℕ} {c : Finset α →₀ R}
    (hc : supp R S (d + 2) c) : homClass R S d ⟨bd R c, bd_mem_cycles hS hc⟩ = 0 :=
  homClass_eq_zero_iff.2 ⟨c, hc, rfl⟩

section Map

variable {β : Type*} [LinearOrder β] {T : Set (Finset β)} {f : α → β}

theorem boundaries_le_comap (hf : Function.Injective f) (hST : ∀ s ∈ S, s.image f ∈ T)
    (d : ℕ) : boundaries R S d ≤ (boundaries R T d).comap (chainMap R f) := by
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨chainMap R f c, supp_chainMap R hf hST hc, bd_chainMap R hf c⟩

theorem chainMap_mem_cycles (hf : Function.Injective f) (hST : ∀ s ∈ S, s.image f ∈ T)
    {d : ℕ} {z : Finset α →₀ R} (hz : z ∈ cycles R S d) : chainMap R f z ∈ cycles R T d :=
  ⟨supp_chainMap R hf hST hz.1, by
    rw [SetLike.mem_coe, LinearMap.mem_ker, bd_chainMap R hf, hz.2, map_zero]⟩

/-- The map induced on reduced homology by an injective vertex map `f` sending faces of `S` to
faces of `T`. -/
def RedHom.map (hf : Function.Injective f) (hST : ∀ s ∈ S, s.image f ∈ T) (d : ℕ) :
    RedHom R S d →ₗ[R] RedHom R T d :=
  ((boundaries R S d).mapQ (boundaries R T d) (chainMap R f)
    (boundaries_le_comap hf hST d)).restrict fun x hx => by
      obtain ⟨z, hz, rfl⟩ := hx
      exact ⟨chainMap R f z, chainMap_mem_cycles hf hST hz, rfl⟩

theorem RedHom.map_homClass (hf : Function.Injective f) (hST : ∀ s ∈ S, s.image f ∈ T) {d : ℕ}
    (z : cycles R S d) :
    RedHom.map hf hST d (homClass R S d z) =
      homClass R T d ⟨chainMap R f z, chainMap_mem_cycles hf hST z.2⟩ := rfl

end Map

variable (R) in
/-- Evaluation of a chain on a cochain `φ` (a function on faces). -/
def pair (φ : Finset α → R) : (Finset α →₀ R) →ₗ[R] R := linearCombination R φ

omit [LinearOrder α] in
theorem pair_single (φ : Finset α → R) (s : Finset α) (r : R) :
    pair R φ (single s r) = r * φ s := by
  simp [pair]

omit [LinearOrder α] in
theorem pair_apply (φ : Finset α → R) (c : Finset α →₀ R) :
    pair R φ c = c.sum fun s r => r * φ s := by
  simp [pair, linearCombination_apply]

theorem pair_bdFace (φ : Finset α → R) (s : Finset α) :
    pair R φ (bdFace R s) = ∑ v ∈ s, sgn R s v * φ (s.erase v) := by
  simp [bdFace, map_sum, pair_single]

variable (S) in
/-- A cocycle in degree `d`: a cochain vanishing on the boundaries of chains on faces of `S` with
`d + 2` vertices. -/
def IsCocycle (φ : Finset α → R) (d : ℕ) : Prop :=
  ∀ c ∈ Finsupp.supported R R (faces S (d + 2)), pair R φ (bd R c) = 0

/-- The Kronecker pairing of reduced homology with a cocycle. -/
def RedHom.pairing {φ : Finset α → R} {d : ℕ} (hφ : IsCocycle S φ d) : RedHom R S d →ₗ[R] R :=
  ((boundaries R S d).liftQ (pair R φ) fun _ ⟨c, hc, hcz⟩ => by
    rw [LinearMap.mem_ker, ← hcz]
    exact hφ c hc).comp (Submodule.subtype _)

theorem RedHom.pairing_homClass {φ : Finset α → R} {d : ℕ} (hφ : IsCocycle S φ d)
    (z : cycles R S d) : RedHom.pairing hφ (homClass R S d z) = pair R φ z := rfl

/-- A cocycle on the faces of a single top face vanishes on the boundary of a chain once it
vanishes on the boundary of each face. -/
theorem isCocycle_of_forall (φ : Finset α → R) (d : ℕ)
    (h : ∀ s ∈ faces S (d + 2), pair R φ (bdFace R s) = 0) : IsCocycle S φ d := by
  intro c hc
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum]
  refine sum_eq_zero fun s hs => ?_
  rw [bd_single, map_smul, h s (hc hs), smul_zero]

end Homology


end General

/-! ### Comparison with TauCeti's ordered chain complex and singular homology -/

section Comparison

open CategoryTheory

variable {α : Type} [LinearOrder α] (K : AbstractSimplicialComplex α) (R : Type) [CommRing R]

/-- The ordered chain complex of `K` in degrees `m + 2 → m + 1 → m`, on chains. -/
abbrev orderedSc (m : ℕ) : ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.mk (ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.boundary (K := K) R (m + 1)))
    (ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.boundary (K := K) R m)) (by
      rw [← ModuleCat.ofHom_comp, TauCeti.OrderedSimplicialChain.boundary_boundary (K := K)]
      rfl)

/-- The short complex of TauCeti's ordered chain complex in degree `m + 1` is `orderedSc`. -/
def orderedScIso (m : ℕ) :
    (TauCeti.orderedSimplicialChainComplex K R).sc' (m + 2) (m + 1) m ≅ orderedSc K R m :=
  ShortComplex.isoMk (eqToIso (TauCeti.orderedSimplicialChainComplex_X R (m + 2)))
    (eqToIso (TauCeti.orderedSimplicialChainComplex_X R (m + 1)))
    (eqToIso (TauCeti.orderedSimplicialChainComplex_X R m))
    (by simp [orderedSc, TauCeti.orderedSimplicialChainComplex_d])
    (by simp [orderedSc, TauCeti.orderedSimplicialChainComplex_d])

/-- Cycles of the ordered chain complex are cycles of set-indexed chains. -/
def orderedCyclesMap (m : ℕ) :
    LinearMap.ker (orderedSc K R m).g.hom →ₗ[R] cycles R (cxFaces K) (m + 1) :=
  ((toSet K R (m + 1)).comp (Submodule.subtype _)).codRestrict _ fun x => by
    refine ⟨?_, ?_⟩
    · change toSet K R (m + 1) x ∈ Finsupp.supported R R (faces (cxFaces K) (m + 2))
      rw [← range_toSet]
      exact LinearMap.mem_range_self _ _
    · have hx : TauCeti.OrderedSimplicialChain.boundary (K := K) R m x.1 = 0 := x.2
      change bd R (toSet K R (m + 1) x) = 0
      rw [← toSet_boundary, hx, map_zero]

theorem orderedCyclesMap_surjective (m : ℕ) : Function.Surjective (orderedCyclesMap K R m) := by
  rintro ⟨z, hz⟩
  obtain ⟨x, rfl⟩ : z ∈ LinearMap.range (toSet K R (m + 1)) := by
    rw [range_toSet]; exact hz.1
  refine ⟨⟨x, ?_⟩, rfl⟩
  change TauCeti.OrderedSimplicialChain.boundary R m x = 0
  apply toSet_injective R m
  rw [toSet_boundary, map_zero]
  exact hz.2

/-- The homology of the ordered chain complex in degree `m + 1` as kernel modulo image is
`H̃_{m+1}(cxFaces K; R)`. -/
def orderedHomologyLinearEquiv (m : ℕ) :
    (orderedSc K R m).moduleCatLeftHomologyData.H ≃ₗ[R] RedHom R (cxFaces K) (m + 1) := by
  let ψ := homClass R (cxFaces K) (m + 1) ∘ₗ orderedCyclesMap K R m
  have hψ : Function.Surjective ψ :=
    (homClass_surjective _).comp (orderedCyclesMap_surjective K R m)
  have hker : LinearMap.range (orderedSc K R m).moduleCatToCycles = LinearMap.ker ψ := by
    ext x
    rw [LinearMap.mem_ker]
    change _ ↔ homClass R (cxFaces K) (m + 1) (orderedCyclesMap K R m x) = 0
    rw [homClass_eq_zero_iff, LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨toSet K R (m + 2) y, ?_, ?_⟩
      · rw [← range_toSet]; exact LinearMap.mem_range_self _ _
      · change bd R (toSet K R (m + 2) y) =
          toSet K R (m + 1) (TauCeti.OrderedSimplicialChain.boundary R (m + 1) y)
        rw [toSet_boundary]
    · rintro ⟨c, hc, hcx⟩
      obtain ⟨y, rfl⟩ : c ∈ LinearMap.range (toSet K R (m + 2)) := by
        rw [range_toSet]; exact hc
      refine ⟨y, Subtype.ext ?_⟩
      apply toSet_injective R (m + 1)
      change toSet K R (m + 1) (TauCeti.OrderedSimplicialChain.boundary R (m + 1) y) = _
      rw [toSet_boundary]
      exact hcx
  exact (Submodule.quotEquivOfEq _ _ hker).trans (ψ.quotKerEquivOfSurjective hψ)

/-- **Simplicial and singular homology.** For an abstract simplicial complex `K` and
`d = m + 1 ≥ 1`, the reduced simplicial homology `H̃_d(cxFaces K; R)` of set-indexed chains is the
homology of TauCeti's ordered chain complex, and hence the singular homology of the realization
`|K|`. -/
def redHomSingularLinearEquiv (m : ℕ) :
    RedHom R (cxFaces K) (m + 1) ≃ₗ[R]
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (m + 1)).obj
        (ModuleCat.of R R)).obj (TopCat.of K.Realization) :=
  (orderedHomologyLinearEquiv K R m).symm.trans
    ((ShortComplex.homologyMapIso (((TauCeti.orderedSimplicialChainComplex K R).isoSc' (m + 2)
      (m + 1) m (by simp) (by simp)) ≪≫ orderedScIso K R m) ≪≫
        (orderedSc K R m).moduleCatHomologyIso).symm ≪≫
      TauCeti.orderedSimplicialHomologyIsoSingularHomology K R (m + 1)).toLinearEquiv

end Comparison

end TopComb.SetChain

namespace TopComb

/-! ### Bases from dual families -/

section Basis

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {m : ℕ}

/-- A family with a dual family of functionals is linearly independent. -/
theorem linearIndependent_of_dual (v : Fin m → M) (φ : Fin m → M →ₗ[R] R)
    (h : ∀ i j, φ i (v j) = if i = j then 1 else 0) : LinearIndependent R v := by
  refine LinearIndependent.of_comp (LinearMap.pi φ) ?_
  have : ⇑(LinearMap.pi φ) ∘ v = fun j => Pi.single j 1 := by
    funext j i
    simp only [Function.comp_apply, LinearMap.pi_apply, h, Pi.single_apply]
  rw [this]
  exact Pi.linearIndependent_single_one (Fin m) R

/-- In a module isomorphic to `R^m`, a family of `m` vectors with a dual family of functionals
spans. -/
theorem span_eq_top_of_dual (e : M ≃ₗ[R] (Fin m → R)) (v : Fin m → M) (φ : Fin m → M →ₗ[R] R)
    (h : ∀ i j, φ i (v j) = if i = j then 1 else 0) : Submodule.span R (Set.range v) = ⊤ := by
  let Γ : M →ₗ[R] (Fin m → R) := LinearMap.pi φ
  let A : (Fin m → R) →ₗ[R] M := Fintype.linearCombination R v
  have hΓA : ∀ x, Γ (A x) = x := by
    intro x
    funext i
    simp only [Γ, A, LinearMap.pi_apply, Fintype.linearCombination_apply, map_sum, map_smul, h,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hsurj : Function.Surjective (Γ ∘ₗ e.symm.toLinearMap) := fun x =>
    ⟨e (A x), by simp [hΓA]⟩
  have hinj : Function.Injective Γ := by
    have := OrzechProperty.injective_of_surjective_endomorphism _ hsurj
    intro x y hxy
    simpa using this (show (Γ ∘ₗ e.symm.toLinearMap) (e x) = (Γ ∘ₗ e.symm.toLinearMap) (e y) by
      simpa using hxy)
  rw [eq_top_iff]
  intro x _
  have hx : A (Γ x) = x := hinj (hΓA _)
  rw [← hx]
  exact (Fintype.range_linearCombination R v) ▸ LinearMap.mem_range_self A (Γ x)

end Basis

end TopComb
