module

public import Mathlib.Data.ENat.Lattice

@[expose] public section

/-!
# Arithmetic for dimensions of joins

The index and coindex take values in `WithBot ℕ∞`, where `⊥` represents dimension `-1`.
The function `WithBot.succ` sends these dimensions to `ℕ∞`: `⊥` becomes `0`, a natural
dimension `n` becomes `n + 1`, and `⊤` remains `⊤`. Thus the join formula is ordinary
addition after applying `WithBot.succ`, including empty factors and infinite values.

The comparison lemmas convert natural-dimensional bounds to this shifted form. The
upper comparison uses the identities for empty factors; the lower comparison uses
the inclusions of the factors in the join.
-/

namespace TopComb.Z2

@[simp] theorem withBotSucc_natCast (n : ℕ) :
    WithBot.succ (n : WithBot ℕ∞) = (n + 1 : ℕ) := by
  exact ENat.succ_natCast n

@[simp] theorem withBotSucc_top : WithBot.succ (⊤ : WithBot ℕ∞) = ⊤ := rfl

/-- A finite upper bound on shifted dimension is the corresponding dimension bound. -/
theorem withBotSucc_le_natCast_succ_iff {a : WithBot ℕ∞} {n : ℕ} :
    WithBot.succ a ≤ (n + 1 : ℕ) ↔ a ≤ n := by
  cases a using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    rw [← WithBot.coe_natCast, WithBot.coe_le_coe, WithBot.succ_coe]
    rw [Order.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
      ENat.add_le_add_iff_right ENat.one_ne_top]

/-- A finite lower bound on shifted dimension is the corresponding dimension bound. -/
theorem natCast_succ_le_withBotSucc_iff {a : WithBot ℕ∞} {n : ℕ} :
    (n + 1 : ℕ) ≤ WithBot.succ a ↔ (n : WithBot ℕ∞) ≤ a := by
  cases a using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    rw [← WithBot.coe_natCast, WithBot.coe_le_coe, WithBot.succ_coe]
    rw [Order.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
      ENat.add_le_add_iff_right ENat.one_ne_top]

/-- Finite join upper bounds, together with the empty-factor bounds, imply the
join inequality for shifted dimensions. -/
theorem withBotSucc_le_add_of_nat_bounds {a b c : WithBot ℕ∞}
    (ha : a = ⊥ → c ≤ b) (hb : b = ⊥ → c ≤ a)
    (h : ∀ m n : ℕ, a ≤ m → b ≤ n → c ≤ (m + n + 1 : ℕ)) :
    WithBot.succ c ≤ WithBot.succ a + WithBot.succ b := by
  cases a using WithBot.recBotCoe with
  | bot => simpa using WithBot.succ_le_succ (ha rfl)
  | coe a =>
    cases b using WithBot.recBotCoe with
    | bot => simpa using WithBot.succ_le_succ (hb rfl)
    | coe b =>
      induction a using ENat.recTopCoe with
      | top => simp
      | coe m =>
        induction b using ENat.recTopCoe with
        | top => simp
        | coe n =>
          have hs := WithBot.succ_le_succ (h m n le_rfl le_rfl)
          rw [withBotSucc_natCast] at hs
          simp only [WithBot.succ_coe]
          simpa [Nat.cast_add, add_assoc, add_comm, add_left_comm, one_add_one_eq_two] using hs

/-- Finite join lower bounds and the inclusions of the two factors imply the
join inequality for shifted dimensions. -/
theorem add_withBotSucc_le_of_nat_bounds {a b c : WithBot ℕ∞}
    (ha : a ≤ c) (hb : b ≤ c)
    (h : ∀ m n : ℕ, (m : WithBot ℕ∞) ≤ a → (n : WithBot ℕ∞) ≤ b →
      (m + n + 1 : ℕ) ≤ c) :
    WithBot.succ a + WithBot.succ b ≤ WithBot.succ c := by
  cases a using WithBot.recBotCoe with
  | bot => simpa using WithBot.succ_le_succ hb
  | coe a =>
    cases b using WithBot.recBotCoe with
    | bot => simpa using WithBot.succ_le_succ ha
    | coe b =>
      induction a using ENat.recTopCoe with
      | top =>
        have hc : c = ⊤ := top_le_iff.mp ha
        simp [hc]
      | coe m =>
        induction b using ENat.recTopCoe with
        | top =>
          have hc : c = ⊤ := top_le_iff.mp hb
          simp [hc]
        | coe n =>
          have hs := WithBot.succ_le_succ (h m n le_rfl le_rfl)
          rw [withBotSucc_natCast] at hs
          simp only [WithBot.succ_coe]
          simpa [Nat.cast_add, add_assoc, add_comm, add_left_comm, one_add_one_eq_two] using hs

end TopComb.Z2
