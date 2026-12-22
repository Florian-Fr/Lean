module

public import NeuralCodes.ArithmeticStep

/-!
# Halting under the prime-power encoding

The labels of the counter program and its arithmetic simulation agree after
every number of steps. Before halting, the integer position encodes all registers
that an instruction may read or change. A halting label stays fixed even though
the integer position then advances.
-/

@[expose] public section

namespace NeuralCodes.Counter

open Function Finset

variable {Q : Type} (prog : Q → Instr Q)

private def register : Instr Q → ℕ
  | .inc i _ | .branch i _ _ => i
  | _ => 0

private def MatchAt (k : ℕ) (x : Q × ℤ) (y : Q × Store) : Prop :=
  x.1 = y.1 ∧ (prog y.1 ≠ .halt → x.2 = (number k y.2 : ℤ))

private theorem match_step (k : ℕ) (h : ∀ q, register (prog q) < k)
    {x : Q × ℤ} {y : Q × Store} (hx : MatchAt prog k x y) :
    MatchAt prog k (tick prog x) (next prog y) := by
  rcases x with ⟨q, z⟩
  rcases y with ⟨r, s⟩
  change q = r ∧ (prog r ≠ .halt → z = (number k s : ℤ)) at hx
  obtain ⟨rfl, he⟩ := hx
  have hk := h q
  cases hp : prog q with
  | halt => simp [MatchAt, tick, next, hp]
  | jump a =>
    have hz := he (by rw [hp]; simp)
    simp [MatchAt, tick, next, hp, hz]
  | inc i a =>
    have hz := he (by rw [hp]; simp)
    rw [hp, register] at hk
    simp [MatchAt, tick, next, hp, hz, number_inc hk]
  | branch i a b =>
    have hz := he (by rw [hp]; simp)
    rw [hp, register] at hk
    have ht : z % (prime i : ℤ) ≠ 0 ↔ s i = 0 := by
      rw [hz, ← Int.natCast_emod, ← number_zero hk s]
      exact_mod_cast Iff.rfl
    by_cases hs : s i = 0
    · simp only [MatchAt, tick, next, hp, ht.mpr hs, hs, ↓reduceIte]
      exact ⟨trivial, fun _ => hz⟩
    have hm : z % (prime i : ℤ) = 0 := by_contra fun hn => hs (ht.mp hn)
    have hd : z / (prime i : ℤ) = (number k (update s i (s i - 1)) : ℤ) := by
      rw [hz, number_dec hk (Nat.pos_of_ne_zero hs), Int.natCast_mul]
      exact Int.mul_ediv_cancel_left _ (by exact_mod_cast Nat.ne_of_gt (prime_pos i))
    simp [MatchAt, tick, next, hp, hm, hs, hd]

/-- The simulated label agrees with the counter program at every step, including
after a halting instruction has been reached. -/
theorem tick_label [Fintype Q] (q : Q) (n t : ℕ) :
    ((tick prog)^[t] (q, (2 : ℤ) ^ n)).1 = ((next prog)^[t] (q, input n)).1 := by
  let k := univ.sup (register ∘ prog) + 1
  have hk (r : Q) : register (prog r) < k :=
    Nat.lt_succ_of_le (le_sup (f := register ∘ prog) (mem_univ r))
  suffices MatchAt prog k ((tick prog)^[t] (q, (2 : ℤ) ^ n))
      ((next prog)^[t] (q, input n)) from this.1
  induction t with
  | zero =>
    exact ⟨rfl, fun _ => by simp [number_input (show 0 < k by unfold k; omega), prime_zero]⟩
  | succ t ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    exact match_step prog k hk ih

/-- Starting the arithmetic simulation at `2 ^ n` preserves and reflects halting
from the counter input `n`. -/
theorem finishes_iff [Fintype Q] (q : Q) (n : ℕ) :
    Finishes prog q ((2 : ℤ) ^ n) ↔ Stops prog q (input n) := by
  simp only [Finishes, Stops, tick_label]

end NeuralCodes.Counter
