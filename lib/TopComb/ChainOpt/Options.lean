module

public import TopComb.ChainOpt.Two

/-!
# Attainment of the length-two alternatives

The two endpoint choices for odd surplus both give strata of the
largest dimension. In all other cases the triple is uniquely determined.
-/

@[expose] public section

open Finset

namespace TopComb.ChainOpt

variable {n m k : ℕ} {a r s : ℕ → ℕ}

theorem Maximum.of_squares (h : Maximum n a r) (hs : Feasible n a s)
    (he : squares n a s = squares n a r) : Maximum n a s := by
  rw [maximum_iff hs,he]
  exact (maximum_iff h.1).mp h

private theorem equal_cost (hr : TwoCases a r) (hs : TwoCases a s) :
    squares 2 a r = squares 2 a s := by
  rw [two_squares,two_squares]
  by_cases h₀ : a 1 + a 2 ≤ a 0
  · obtain ⟨h₁,h₂,h₃⟩ := hr.left h₀
    obtain ⟨h₄,h₅,h₆⟩ := hs.left h₀
    rw [h₁,h₂,h₃,h₄,h₅,h₆]
  by_cases h₁ : a 0 + a 1 ≤ a 2
  · obtain ⟨h₂,h₃,h₄⟩ := hr.right h₁
    obtain ⟨h₅,h₆,h₇⟩ := hs.right h₁
    rw [h₂,h₃,h₄,h₅,h₆,h₇]
  by_cases h₂ : a 0 + a 2 ≤ a 1
  · obtain ⟨h₃,h₄,h₅⟩ := hr.middle h₂
    obtain ⟨h₆,h₇,h₈⟩ := hs.middle h₂
    rw [h₃,h₄,h₅,h₆,h₇,h₈]
  have ht : Triangle a := by unfold Triangle; omega
  rcases Nat.mod_two_eq_zero_or_one (surplus a) with he|ho
  · obtain ⟨h₃,h₄,h₅⟩ := hr.even ht he
    obtain ⟨h₆,h₇,h₈⟩ := hs.even ht he
    rw [h₃,h₄,h₅,h₆,h₇,h₈]
  obtain ⟨h₃,⟨h₄,h₅⟩|⟨h₄,h₅⟩⟩ := hr.odd ht ho <;>
    obtain ⟨h₆,⟨h₇,h₈⟩|⟨h₇,h₈⟩⟩ := hs.odd ht ho <;>
    rw [h₃,h₄,h₅,h₆,h₇,h₈] <;> ring

theorem length_two_iff (h : Feasible 2 a r) : Maximum 2 a r ↔ TwoCases a r := by
  refine ⟨length_two,fun hr => ?_⟩
  obtain ⟨s,hs⟩ := maximum_exists 2 a
  exact hs.of_squares h (equal_cost hr (length_two hs))

theorem attain_odd (ha : Triangle a) (ho : surplus a % 2 = 1)
    (x y : ℕ) (hxy : x + y = surplus a) (hx : x ≤ y+1) (hy : y ≤ x+1) :
    let r := pair (a 0-x) (a 2-y)
    Maximum 2 a r ∧ betti a r 0 = x ∧ betti a r 1 = 0 ∧ betti a r 2 = y := by
  intro r
  have hb : surplus a = a 0 + a 2 - a 1 := rfl
  unfold Triangle at ha
  have hf : Feasible 2 a r := pair_feasible (by omega) (by omega) (by omega)
  obtain ⟨h₀,h₁,h₂⟩ := pair_betti a (a 0-x) (a 2-y)
  have he : betti a r 0 = x ∧ betti a r 1 = 0 ∧ betti a r 2 = y := by unfold r; omega
  refine ⟨(length_two_iff hf).mpr ?_,he⟩
  constructor <;> intros <;> omega

theorem odd_options (ha : Triangle a) (ho : surplus a % 2 = 1) :
    let x := surplus a / 2
    let y := (surplus a+1) / 2
    ∃ r s, Maximum 2 a r ∧ Maximum 2 a s ∧ betti a r 0 = x ∧ betti a r 2 = y ∧
      betti a s 0 = y ∧ betti a s 2 = x ∧ betti a r 0 ≠ betti a s 0 := by
  intro x y
  have hz : y = x + 1 := by unfold x y; omega
  have he : x + y = surplus a := by unfold x y; omega
  obtain ⟨hr,h₀,_,h₂⟩ := attain_odd ha ho x y he (by omega) (by omega)
  obtain ⟨hs,h₀',_,h₂'⟩ := attain_odd ha ho y x (by omega) (by omega) (by omega)
  exact ⟨_,_,hr,hs,h₀,h₂,h₀',h₂',by omega⟩

end TopComb.ChainOpt
