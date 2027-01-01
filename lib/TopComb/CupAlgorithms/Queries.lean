module

public import TopComb.CupAlgorithms.Length
public import TopComb.CupAlgorithms.Batch

/-!
# Persistent cup lengths from a shared table of barcodes

For all intervals, read the barcodes computed in a single execution of the
algorithm for the order-`k` cup modules. Each query scans the pivot rows at each
order. The cost counts a traversal of the square table of pairs of indices,
including the pairs in reverse order.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace TopComb.CupAlgorithms.Data

variable {K ι τ : Type*} [Field K] [LinearOrder τ] [Finite ι] (X : Data K ι τ)

/-- Extract the largest order having a surviving pivot. -/
def query (T : List ℕ → Flag K ι τ) (d : ℕ) (s t : τ) : ℕ :=
  (Finset.range (d + 1)).sup fun k =>
    if ∃ i, (T (List.replicate k 0)).time i ≤ s ∧ (t : WithTop τ) < X.death i
    then k else 0

theorem query_eq (d : ℕ) {s t : τ} (h : s ≤ t) :
    X.query (X.batch (orders d)).1 d s t = X.readLength d s t := by
  apply Finset.sup_congr rfl
  intro k hk
  rw [(X.all_orders d).1 _ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  let L := List.replicate k 0
  have he : (∃ i, (X.compute L).time i ≤ s ∧ (t : WithTop τ) < X.death i) ↔
      ∃ a, s ∈ X.barcode L a ∧ t ∈ X.barcode L a := by
    have hst := WithTop.coe_le_coe.mpr h
    constructor
    · rintro ⟨i, hi, ht⟩
      have hb : X.birth L i ≤ s := min_le_of_left_le hi
      exact ⟨⟨i, (hb.trans hst).trans_lt ht⟩, ⟨hb, hst.trans_lt ht⟩, hb.trans hst, ht⟩
    · rintro ⟨a, hs, ht⟩
      exact ⟨a.val, (min_le_iff.mp (show X.birth L a.val ≤ s from hs.1)).resolve_right
        hs.2.not_ge, ht.2⟩
  exact if_congr he rfl rfl

variable [Fintype τ]

/-- Compute the order table once and answer every endpoint query. -/
def lengthTable (d : ℕ) : (τ → τ → ℕ) × ℕ :=
  let T := X.batch (orders d)
  (X.query T.1 d, T.2 + Fintype.card τ ^ 2 * ((d + 1) * (Nat.card ι + 1)))

/-- Section 4.2 and Appendix A of arXiv:2212.01633. A simplex-wise filtration
has at most `n+1` levels. Computing the entire persistent cup-length function
has cost `O(d n⁴)` in the charged model. -/
theorem lengthTable_spec (hg : X.Graded) {d : ℕ} (hd : ∀ i, X.degree i ≤ d)
    (hn : Fintype.card τ ≤ Nat.card ι + 1) :
    (∀ s t, s ≤ t → IsGreatest {k | k = 0 ∨ X.survives (List.replicate k 0) s t}
      ((X.lengthTable d).1 s t)) ∧
    (X.lengthTable d).2 ≤ 10 * (d + 2) * (Nat.card ι + 1) ^ 4 := by
  constructor
  · intro s t h
    rw [lengthTable]
    dsimp only
    rw [X.query_eq d h]
    exact X.readLength_spec hg hd h
  · refine (Nat.add_le_add (X.all_orders d).2
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 2))).trans ?_
    generalize Nat.card ι = n
    ring_nf
    omega

end TopComb.CupAlgorithms.Data
