module

public import TopComb.RainbowRado.Fibonacci

/-! # A lower bound on the number of seed pairs (arXiv:1404.1537, §3) -/

@[expose] public section

namespace TopComb.RainbowRado
open Finset

/-- Positive seed pairs below the line joining `(0,t·a)` to `(t·b,0)`. -/
def triangle (a b t : ℕ) : Finset (ℕ × ℕ) :=
  {p ∈ Ico 1 (t * b) ×ˢ Ico 1 (t * a) | a * p.1 + b * p.2 ≤ t * a * b}

/-- Reflect the points above the diagonal into the triangle. -/
theorem triangle_card (a b t : ℕ) :
    (t * b - 1) * (t * a - 1) ≤ 2 * #(triangle a b t) := by
  let R := Ico 1 (t * b) ×ˢ Ico 1 (t * a)
  let f := fun (p : ℕ × ℕ) => (t * b - p.1, t * a - p.2)
  let U := {p ∈ R | ¬ a * p.1 + b * p.2 ≤ t * a * b}
  have hh (p) (hp : p ∈ U) : f (f p) = p := by
    obtain ⟨hp, -⟩ := mem_filter.mp hp
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    exact Prod.ext (Nat.sub_sub_self (mem_Ico.mp h₁).2.le)
      (Nat.sub_sub_self (mem_Ico.mp h₂).2.le)
  have he : #U ≤ #(triangle a b t) := by
    refine card_le_card_of_injOn f ?_ (fun p hp q hq e =>
      (hh p hp).symm.trans ((congrArg f e).trans (hh q hq)))
    intro p hp
    obtain ⟨hp, h⟩ := mem_filter.mp hp
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    obtain ⟨h₃, h₄⟩ := mem_Ico.mp h₁
    obtain ⟨h₅, h₆⟩ := mem_Ico.mp h₂
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr ?_, mem_Ico.mpr ?_⟩, ?_⟩
    · dsimp [f]
      omega
    · dsimp [f]
      omega
    · have he : a * (f p).1 + b * (f p).2 + (a * p.1 + b * p.2) = 2 * (t * a * b) := by
        calc
          _ = a * (t * b - p.1 + p.1) + b * (t * a - p.2 + p.2) := by dsimp [f]; ring
          _ = _ := by rw [Nat.sub_add_cancel h₄.le, Nat.sub_add_cancel h₆.le]; ring
      omega
  have htot : #(triangle a b t) + #U = #R := card_filter_add_card_filter_not _
  rw [show #R = _ from card_product _ _, Nat.card_Ico, Nat.card_Ico] at htot
  omega

theorem triangle_bound {a b D n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 2 ≤ n) :
    D * (((D + 1) * b * a) * n ^ 2) < 2 * #(triangle a b ((D + 1) * n)) := by
  let t := (D + 1) * n
  apply lt_of_lt_of_le _ (triangle_card a b t)
  have hl : 1 ≤ t * b := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (by omega)) hb
  have hr : 1 ≤ t * a := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (by omega)) ha
  have h₁ : a + b ≤ b * a * n := by
    have h := Nat.mul_le_mul_left (b * a) hn
    have h' : a ≤ b * a := le_mul_of_one_le_left ha.le hb
    have h'' : b ≤ b * a := le_mul_of_one_le_right hb.le ha
    omega
  have h₂ : t * b * (t * a) + 1 = (t * b - 1) * (t * a - 1) + t * (a + b) := by
    have he : (t * b - 1 + 1) * (t * a - 1 + 1) = t * b * (t * a) := by
      rw [Nat.sub_add_cancel hl, Nat.sub_add_cancel hr]
    rw [add_mul, mul_add, one_mul, mul_one] at he
    rw [mul_add t a b]
    omega
  have h₃ : D * (((D + 1) * b * a) * n ^ 2) + t * (b * a * n) = t * b * (t * a) :=
    by unfold t; ring
  have := Nat.mul_le_mul_left t h₁
  omega

end TopComb.RainbowRado
