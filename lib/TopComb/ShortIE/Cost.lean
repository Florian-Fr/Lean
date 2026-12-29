module

public import TopComb.ShortIE.Growth

/-! # Cost of the deterministic algorithm of arXiv:1207.2591

A standardized input is the table of the nonempty membership patterns.
The cost model counts arithmetic and comparisons at unit cost and uses
bit vectors for subsets of the index set. A scan charges `64(n+1)(s+1)`
operations on `s` active rows. This includes the intersections, the
powers in one potential (by repeated multiplication), a sum and a test.
All powers have exponents at most `n` in trials `1,…,n`.

Each block uses two scans per index and four for initialization, correction,
scoring and filtering. The sweep also charges both schedule scores at each comparison.
In the final enumeration each word pays for a comparison against every
word, and one scan per block and one at the end for the coefficient test.
-/

@[expose] public section
namespace TopComb.ShortIE

open Finset

variable {n : ℕ}

/-- An allowance for a pass over the active rows. -/
def scan (V : Diagram n) := 64*(n+1)*(#V+1)

/-- Run one trial, recording the charged scans at each stage. -/
def trial (m b : ℕ) : ℕ → Diagram n → List (Finset (Fin n)) × ℕ
  | 0, W => ([],scan W)
  | j+1, W =>
    if W.sup card ≤ b then ([],scan W) else
      let H := block W m b (rate b (W.sup card))
      let q := trial m b j (rest W H)
      (H :: q.1, (2*n+4)*scan W + q.2)

theorem trial_spec (m b j : ℕ) (V : Diagram n) :
    (trial m b j V).1 = run m b j V ∧
      (trial m b j V).2 ≤ (j*(2*n+4)+1)*scan V := by
  induction j generalizing V with
  | zero => simp [trial,run]
  | succ j ih =>
    rw [trial,run]
    split
    · exact ⟨rfl,Nat.le_mul_of_pos_left _ (by omega)⟩
    let H := block V m b (rate b (V.sup card))
    have hs : scan (rest V H) ≤ scan V := Nat.mul_le_mul_left _
      (Nat.add_le_add_right (card_filter_le _ _) _)
    obtain ⟨he,hc⟩ := ih (rest V H)
    refine ⟨congrArg (List.cons H) he,?_⟩
    change (2*n+4)*scan V + (trial m b j (rest V H)).2 ≤ _
    refine (Nat.add_le_add_left (hc.trans (Nat.mul_le_mul_left _ hs)) _).trans ?_
    exact le_of_eq (by ring)

/-- Sweep over candidate block sizes. Scores are compared on return. -/
def sweep (V : Diagram n) : ℕ → List (Finset (Fin n)) × ℕ
  | 0 => ([],scan V)
  | b+1 =>
    let a := sweep V b
    let q := trial #V (b+1) (2*n+2) V
    (if score V a.1 ≤ score V q.1 then a.1 else q.1,a.2+q.2+2*(2*n+3)*scan V+1)

theorem sweep_spec (V : Diagram n) (b : ℕ) :
    (sweep V b).1 = best V b ∧
    (sweep V b).2 ≤ scan V + b * (((2*n+2)*(2*n+4)+1)*scan V+2*(2*n+3)*scan V+1) := by
  induction b with
  | zero => simp [sweep,best]
  | succ b ih =>
    have h := trial_spec #V (b+1) (2*n+2) V
    simp only [sweep,best,ih.1,h.1,true_and]
    rw [Nat.succ_mul b]
    omega

/-- List the terms with a conservative charge for repeated words,
including pairwise duplicate removal. -/
def listing (V : Diagram n) (L : List (Finset (Fin n))) : Diagram n × ℕ :=
  let k := score V L
  let W := Fintype.card (Fin k → Fin n)
  ((candidates n k).filter fun T => T ≠ ∅ ∧ keep V L T,
    (W+1) * (W+L.length+2) * scan V)

/-- The deterministic computation on a standardized input and its operation budget. -/
def compute (V : Diagram n) : Diagram n × ℕ :=
  let a := sweep V n
  let q := listing V a.1
  (q.1,a.2+q.2)

theorem compute_eq (V : Diagram n) : (compute V).1 = output V := by
  simp only [compute,listing,(sweep_spec V n).1,output]

theorem cost_le (V : Diagram n) :
    (compute V).2 ≤ 4096*(#V+1)*(n+1)^4*(n^score V (best V n)+1)^2 := by
  simp only [compute,listing,(sweep_spec V n).1,Fintype.card_fun,Fintype.card_fin]
  refine (Nat.add_le_add (sweep_spec V n).2
    (Nat.mul_le_mul_right (scan V) (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.add_le_add_left (best_length V n) _) 2)))).trans ?_
  unfold scan
  generalize #V = m
  generalize n^score V (best V n) = w
  ring_nf
  omega

end TopComb.ShortIE
