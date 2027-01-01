module

public import TopComb.PresentationReduction.Cost

/-!
# Cost of the recursive inversion and column reduction

A square problem at the next depth pays for four square problems of the
present capacity. For a fixed number of rows the growth factor is at
least `q`. Since `q > 2`, this covers both calls and the local products.
-/

@[expose] public section

noncomputable section

namespace TopComb.PresentationReduction

variable {q : ℝ} {ι κ α K : Type*} [LinearOrder ι] [LinearOrder κ]
  [Fintype ι] [Fintype κ] [Fintype α] [Field K]

theorem invert_cost (hq : 2 ≤ q) (d : ℕ) (A : Matrix κ κ K) (h : Triangular A)
    (hc : Fintype.card κ ≤ 2^d) :
    cost q (invert d A h hc).ops ≤ 4 * square q d := by
  induction d generalizing κ with
  | zero => norm_num [invert,square]
  | succ d ih =>
    have hl := left_le κ (2^d)
    have hr := right_le κ (2^d) (half_le hc)
    have u := ih (upperLeft A (2^d)) (h.principal _) hl
    have v := ih (lowerRight A (2^d)) (h.principal _) hr
    have x := product_le_square hq hl
    simp only [invert,times,cost_append]
    refine (add_le_add (add_le_add (add_le_add (add_le_add u v) x) x)
      (square_entries_le hq hc)).trans ?_
    linarith only [square_step hq d]

theorem clear_cost (hq : 2 ≤ q) (A : Matrix ι κ K) (B : Matrix ι α K)
    (d : ℕ) (hk : Fintype.card κ ≤ 2^d) (ha : Fintype.card α ≤ 2^d) :
    cost q (clear A B d hk ha).ops ≤ 14 * rect q (Fintype.card ι) d := by
  classical
  have hr := (rows_le A).trans hk
  have u := invert_cost hq d (pivotBlock A) (pivot_triangular A) hr
  have y := product_le_square hq hr
  have x := product_le_square hq hk
  have z := product_le hq (Fintype.card ι) d
  simp only [clear,times,cost_append]
  refine (add_le_add (add_le_add (add_le_add (add_le_add u y) x) z)
    (clear_entries_le hq _ _)).trans ?_
  linarith only [square_le_rect hq (Fintype.card ι) d]

theorem merge_cost (hq : 2 ≤ q) {b : ℕ} (A : Matrix ι κ K)
    (u : Reduction (left A b)) (c : Cleared (left A b * u.V) (right A b))
    (v : Reduction c.S) (d : ℕ) (hl : Fintype.card (L κ b) ≤ 2^d)
    (hr : Fintype.card (R κ b) ≤ 2^d) (hc : Fintype.card κ ≤ 2^(d+1)) :
    cost q (merge A u c v d hl hr).ops ≤ 8 * rect q (Fintype.card ι) d := by
  have x := product_le_square hq hl
  simp only [merge,times,cost_append]
  refine (add_le_add (add_le_add x x) (square_entries_le hq hc)).trans ?_
  linarith only [square_le_rect hq (Fintype.card ι) d]

/-- A uniform solution to the rectangular cost recurrence. -/
def factor (q : ℝ) := 1 + 23/(q-2)

theorem factor_ge (hq : 2 < q) : 1 ≤ factor q := by
  unfold factor
  have h : 0 < q-2 := by linarith
  exact le_add_of_nonneg_right (by positivity)

theorem recursion (hq : 2 < q) (m d : ℕ) :
    factor q * rect q m d + rect q m d + 14 * rect q m d +
      factor q * rect q m d + 8 * rect q m d ≤ factor q * rect q m (d+1) := by
  have hp : 0 < q-2 := by linarith
  have hq' : 0 < q := by linarith
  have hf : 0 ≤ factor q := le_trans (by norm_num) (factor_ge hq)
  have h : 23 ≤ factor q * (q-2) := by
    rw [factor,add_mul,div_mul_cancel₀ _ hp.ne']
    linarith
  have hr : 0 ≤ rect q m d := by unfold rect; positivity
  linarith only [mul_le_mul_of_nonneg_right h hr,
    mul_le_mul_of_nonneg_left (rect_step hq.le m d) hf]

theorem reduceAux_cost (hq : 2 < q) (d : ℕ) (A : Matrix ι κ K)
    (hc : Fintype.card κ ≤ 2^d) :
    cost q (reduceAux d A hc).ops ≤ factor q * rect q (Fintype.card ι) d := by
  induction d generalizing κ with
  | zero =>
    simp only [reduceAux,cost_entries,Nat.cast_one,rect,pow_zero,mul_one]
    exact one_le_mul_of_one_le_of_one_le (factor_ge hq) (by simp)
  | succ d ih =>
    have hl := left_le κ (2^d)
    have hr := right_le κ (2^d) (half_le hc)
    let u := reduceAux d (left A (2^d)) hl
    let Z := left A (2^d) * u.value.V
    let c := clear Z (right A (2^d)) d hl hr
    let v := reduceAux d c.value.S hr
    have h₁ := ih (left A (2^d)) hl
    have h₂ := product_le hq.le (Fintype.card ι) d
    have h₃ := clear_cost hq.le Z (right A (2^d)) d hl hr
    have h₄ := ih c.value.S hr
    have h₅ := merge_cost hq.le A u.value c.value v.value d hl hr hc
    simp only [reduceAux,times,cost_append]
    exact (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅).trans
      (recursion hq _ _)

theorem oneParam_cost (hq : 2 < q) (A : Matrix ι κ K) (track : Bool) :
    cost q (oneParam A track).ops ≤
      (factor q + 1) * rect q (Fintype.card ι) (depth (Fintype.card κ)) := by
  simp only [oneParam,times,cost_append,add_mul,one_mul]
  exact add_le_add (reduceAux_cost hq _ _ _) (product_le hq.le _ _)

end TopComb.PresentationReduction
