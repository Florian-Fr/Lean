module

public import TopComb.ChainOpt.Exchange

/-!
# The Betti triples for chains of length two

Theorem 3.2 in terms of dimensions of rank strata. The second
endpoint case uses the sign in the calculation on page 7.
-/

@[expose] public section

open Finset

namespace TopComb.ChainOpt

variable {n m k : ℕ} {a r s : ℕ → ℕ}

theorem maximum_exists (n : ℕ) (a : ℕ → ℕ) : ∃ r, Maximum n a r := by
  classical
  let P (t : ℕ) := ∃ s, Feasible n a s ∧ squares n a s = t
  have h : ∃ t, P t :=
    ⟨_,fun _ => 0,⟨rfl,rfl,fun _ _ => Nat.zero_le _⟩,rfl⟩
  obtain ⟨r,hr,he⟩ := Nat.find_spec h
  refine ⟨r,(maximum_iff hr).mpr fun s hs => ?_⟩
  rw [he]
  exact Nat.find_min' h ⟨s,hs,rfl⟩

theorem two_total (h : Maximum 2 a r) :
    total 2 a r = (euler 2 a).natAbs := by
  rw [euler_formula h.1,eq_comm,Int.natAbs_eq_iff]
  have h₀ := h.adjacent 0 (by decide)
  have h₁ := h.adjacent 1 (by decide)
  simp only [Nat.reduceAdd] at h₀ h₁
  simp [total,euler,sum_range_succ]
  omega

/-- Value of the Euler characteristic in the triangle region. -/
def surplus (a : ℕ → ℕ) := a 0 + a 2 - a 1

/-- Inclusive triangle inequalities on a dimension triple. -/
def Triangle (a : ℕ → ℕ) : Prop :=
  a 0 ≤ a 1 + a 2 ∧ a 1 ≤ a 0 + a 2 ∧ a 2 ≤ a 0 + a 1

theorem triangle_euler (h : Triangle a) : euler 2 a = (surplus a : ℤ) := by
  simp [euler,sum_range_succ,surplus]
  unfold Triangle at h
  omega

/-- The five cases in Theorem 3.2, including their overlaps. -/
structure TwoCases (a r : ℕ → ℕ) : Prop where
  left : a 1 + a 2 ≤ a 0 →
    betti a r 0 = a 0 - a 1 ∧ betti a r 1 = 0 ∧ betti a r 2 = a 2
  right : a 0 + a 1 ≤ a 2 →
    betti a r 0 = a 0 ∧ betti a r 1 = 0 ∧ betti a r 2 = a 2 - a 1
  middle : a 0 + a 2 ≤ a 1 →
    betti a r 0 = 0 ∧ betti a r 1 = a 1 - (a 0 + a 2) ∧ betti a r 2 = 0
  even : Triangle a → surplus a % 2 = 0 →
    betti a r 0 = surplus a / 2 ∧ betti a r 1 = 0 ∧ betti a r 2 = surplus a / 2
  odd : Triangle a → surplus a % 2 = 1 → betti a r 1 = 0 ∧
    ((betti a r 0 = surplus a / 2 ∧ betti a r 2 = (surplus a + 1) / 2) ∨
      (betti a r 0 = (surplus a + 1) / 2 ∧ betti a r 2 = surplus a / 2))

theorem length_two (h : Maximum 2 a r) : TwoCases a r := by
  have h₀ := h.adjacent 0 (by decide)
  have h₁ := h.adjacent 1 (by decide)
  simp only [Nat.reduceAdd] at h₀ h₁
  obtain ⟨h₂,h₃,h₄⟩ := two_split h.1
  have hl := exchange_left h
  have hr := exchange_right h
  have hm : a 1 ≤ a 0 + a 2 → betti a r 1 = 0 := by omega
  have ht (ha : Triangle a) : betti a r 1 = 0 ∧
      betti a r 0 + betti a r 2 = surplus a ∧
      betti a r 0 ≤ betti a r 2 + 1 ∧ betti a r 2 ≤ betti a r 0 + 1 := by
    unfold Triangle at ha
    unfold surplus
    omega
  refine ⟨fun _ => by omega,fun _ => by omega,fun _ => by omega,?_,?_⟩
  · intro ha he
    have H := ht ha
    omega
  intro ha he
  have H := ht ha
  omega

end TopComb.ChainOpt
