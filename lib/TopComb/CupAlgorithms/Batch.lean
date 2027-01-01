module

public import TopComb.CupAlgorithms.Products
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
# Shared computations for cup and partition barcodes

A table indexed by degree lists stores the result of one ordered reduction per
extension. Its keys are closed under taking tails. Processing short lists first
allows each reduction to use the table of representatives for a shorter product.

For an `n` by `m` reduction, the model charges a square for ordering columns,
a cube for row coordinates and `n²` per column for reduction and conversion.
Only the target pivots and their columns are required from a rectangular reduction.
The source operations of that reduction certify correctness and need no storage.
Product evaluation is charged `n²` per column, allowing all vertex splits.
-/

@[expose] public section

open Finset

namespace TopComb.CupAlgorithms

/-- Keys for cup modules of all orders through `d`, including an empty sentinel. -/
def orders (d : ℕ) := (range (d + 1)).image fun k => List.replicate k 0

/-- Keys for all partitions up through dimension `d`. -/
noncomputable def partitions (d : ℕ) : Finset (List ℕ) :=
  (range (d + 1)).biUnion fun q => univ.image (parts (q := q))

theorem parts_mem {q d : ℕ} (hq : q ≤ d) (P : Nat.Partition q) : parts P ∈ partitions d :=
  mem_biUnion.mpr ⟨q, mem_range.mpr (Nat.lt_succ_of_le hq), mem_image.mpr ⟨P, mem_univ _, rfl⟩⟩

theorem mem_partitions {d : ℕ} {L : List ℕ} : L ∈ partitions d ↔
    L.Pairwise (· ≤ ·) ∧ (∀ k ∈ L, 0 < k) ∧ L.sum ≤ d := by
  constructor
  · intro h
    obtain ⟨q, hq, he⟩ := mem_biUnion.mp h
    obtain ⟨P, -, rfl⟩ := mem_image.mp he
    refine ⟨Multiset.pairwise_sort _ _, ?_, ?_⟩
    · intro k hk
      exact P.parts_pos (by simpa [parts] using hk)
    · rw [parts, ← Multiset.sum_coe, Multiset.sort_eq, P.parts_sum]
      exact Nat.le_of_lt_succ (mem_range.mp hq)
  · rintro ⟨hs, hp, hl⟩
    let P : Nat.Partition L.sum := ⟨L, fun {i} hi => hp i (Multiset.mem_coe.mp hi),
      Multiset.sum_coe L⟩
    have h : parts P = L := by
      unfold parts
      change (L : Multiset ℕ).sort _ = L
      rw [Multiset.coe_sort]
      exact List.mergeSort_of_pairwise (hs.imp fun h => decide_eq_true h)
    exact h ▸ parts_mem hl P

/-- Cost of a reduction with `n` rows and `m` columns. -/
def reductionCost (n m : ℕ) := m ^ 2 + n ^ 3 + 2 * m * n ^ 2

/-- One table entry. The square reductions select degrees and align a single
factor with the coboundaries. A longer request uses a rectangular product matrix. -/
def stepCost (n : ℕ) : List ℕ → ℕ
  | [] => n
  | [_] => 2 * reductionCost n n
  | _ :: _ :: _ => reductionCost n n + n ^ 2 * n ^ 2 + reductionCost n (n * n)

theorem stepCost_le (n : ℕ) (L : List ℕ) : stepCost n L ≤ 9 * (n + 1) ^ 4 := by
  match L with
  | [] => rw [stepCost]; ring_nf; omega
  | [_] => rw [stepCost, reductionCost]; ring_nf; omega
  | _ :: _ :: _ =>
    rw [stepCost, reductionCost, reductionCost]
    ring_nf
    omega

namespace Data

variable {K ι τ : Type*} [Field K] [LinearOrder τ] [Finite ι] (X : Data K ι τ)

/-- One extension using the cached value of the tail. -/
noncomputable def step (L : List ℕ) (A : Flag K ι τ) : Flag K ι τ :=
  match L with
  | [] => X.compute []
  | [p] => X.start p
  | p :: _ :: _ => X.extend p A

/-- Traverse a schedule from right to left, starting with shortest keys. -/
noncomputable def fill : List (List ℕ) → (List ℕ → Flag K ι τ) × ℕ
  | [] => (fun _ => X.compute [], reductionCost (Nat.card ι) (Nat.card ι))
  | L :: R =>
    let t := fill R
    (Function.update t.1 L (X.step L (t.1 L.tail)), t.2 + stepCost (Nat.card ι) L)

theorem fill_eq (R : List (List ℕ)) (hs : R.Pairwise fun a b => b.length ≤ a.length)
    (ht : ∀ L ∈ R, L ≠ [] → L.tail ∈ R) (L : List ℕ) (hl : L ∈ R) :
    (X.fill R).1 L = X.compute L := by
  induction R generalizing L with
  | nil => simp at hl
  | cons a R ih =>
    obtain ⟨hle, hR⟩ := List.pairwise_cons.mp hs
    have htail (l : List ℕ) (hl : l ∈ a :: R) (hne : l ≠ []) : l.tail ∈ R := by
      apply (List.mem_cons.mp (ht l hl hne)).resolve_left
      have hb : l.length ≤ a.length := by
        rcases List.mem_cons.mp hl with rfl | h
        · exact le_rfl
        exact hle _ h
      have hp := List.length_pos_iff.mpr hne
      intro he
      have h := List.length_tail (l := l)
      rw [he] at h
      omega
    specialize ih hR (fun l h => htail l (List.mem_cons_of_mem _ h))
    rw [fill]
    by_cases he : L = a
    · subst L
      simp only [Function.update_self]
      match a with
      | [] => rfl
      | [p] => rfl
      | p :: q :: l =>
        rw [ih _ (htail _ List.mem_cons_self (by simp))]
        rfl
    · simp only [Function.update_of_ne he]
      exact ih _ ((List.mem_cons.mp hl).resolve_left he)

theorem fill_cost (R : List (List ℕ)) :
    (X.fill R).2 ≤ (R.length + 1) * (9 * (Nat.card ι + 1) ^ 4) := by
  induction R with
  | nil =>
    simp only [fill, List.length_nil, zero_add, one_mul]
    exact (Nat.le_mul_of_pos_left _ (show 0 < 2 by decide)).trans (stepCost_le _ [0])
  | cons a R ih =>
    refine (Nat.add_le_add ih (stepCost_le _ a)).trans_eq ?_
    rw [List.length_cons, Nat.succ_mul (R.length + 1)]

/-- Evaluate the distinct requested words in order of length. -/
noncomputable def batch (C : Finset (List ℕ)) : (List ℕ → Flag K ι τ) × ℕ :=
  X.fill (C.toList.mergeSort (fun a b => decide (b.length ≤ a.length)))

theorem batch_eq (C : Finset (List ℕ)) (ht : ∀ L ∈ C, L.tail ∈ C)
    (L : List ℕ) (hl : L ∈ C) : (X.batch C).1 L = X.compute L := by
  apply X.fill_eq
  · apply List.Pairwise.imp (R := fun a b : List ℕ => decide (b.length ≤ a.length) = true)
      (fun h => of_decide_eq_true h)
    apply List.pairwise_mergeSort
    · simp only [decide_eq_true_eq]
      exact fun _ _ _ a b => b.trans a
    · simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact fun _ _ => le_total _ _
  · simpa using fun a ha _ => ht a ha
  · simpa using hl

theorem batch_cost (C : Finset (List ℕ)) :
    (X.batch C).2 ≤ (#C + 1) * (9 * (Nat.card ι + 1) ^ 4) := by
  unfold batch
  exact (X.fill_cost _).trans_eq (by rw [List.length_mergeSort, length_toList])

/-- Sections 3–4 of arXiv:2212.01633. All orders through `d` are obtained with
a single reduction for each extension and cost `O(d n⁴)`. -/
theorem all_orders (d : ℕ) :
    (∀ k ≤ d, (X.batch (orders d)).1 (List.replicate k 0) = X.compute (List.replicate k 0)) ∧
    (X.batch (orders d)).2 ≤ (d + 2) * (9 * (Nat.card ι + 1) ^ 4) := by
  constructor
  · intro k hk
    apply X.batch_eq
    · intro L h
      obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      refine mem_image.mpr ⟨j - 1, mem_range.mpr ((Nat.sub_le _ _).trans_lt (mem_range.mp hj)),
        ?_⟩
      cases j <;> simp [List.replicate_succ]
    exact mem_image.mpr ⟨k, mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
  · have hc : #(orders d) ≤ d + 1 := card_image_le.trans_eq (card_range _)
    exact (X.batch_cost _).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hc))

/-- Section 5.1 of arXiv:2212.01633. All partitions up through `d` use one table,
with cost bounded by the number of keys times `O(n⁴)`. -/
theorem all_partitions (d : ℕ) :
    (∀ q ≤ d, ∀ P : Nat.Partition q,
      (X.batch (partitions d)).1 (parts P) = X.compute (parts P)) ∧
    (X.batch (partitions d)).2 ≤ (#(partitions d) + 1) * (9 * (Nat.card ι + 1) ^ 4) := by
  refine ⟨fun _ hq P => X.batch_eq _ ?_ _ (parts_mem hq P), X.batch_cost _⟩
  intro L hl
  obtain ⟨hs, hp, hm⟩ := mem_partitions.mp hl
  exact mem_partitions.mpr ⟨hs.tail, fun k hk => hp k (List.mem_of_mem_tail hk),
    ((List.tail_sublist _).sum_le_sum (fun _ _ => Nat.zero_le _)).trans hm⟩

end Data

end TopComb.CupAlgorithms
