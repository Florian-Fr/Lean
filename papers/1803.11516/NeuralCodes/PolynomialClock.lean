module

public import NeuralCodes.Tableau

/-!
# Polynomial bounds for computation tableaux

Acceptance within a polynomial time bound gives a square tiling problem with side length
a constant times a power of one plus the input length. Making accepting states absorbing
allows all successful runs to stop at the same row.
-/

@[expose] public section

namespace NeuralCodes.Cook

/-- A binary language has a nondeterministic finite-stack recognizer whose accepting runs
are sound at every time and whose positive instances have polynomially bounded witnesses. -/
def InStackNP (L : List Bool → Prop) : Prop :=
  ∃ (A K S D : Type) (_ : Fintype A) (_ : Fintype K) (_ : DecidableEq K)
    (_ : Fintype S) (_ : Fintype D) (_ : Nonempty D) (M : NMachine A K S D)
    (p : Polynomial ℕ),
    (∀ w t, M.Accepts w t → L w) ∧ ∀ w, L w → ∃ t ≤ p.eval w.length, M.Accepts w t

namespace NMachine

variable {A K S D : Type} (M : NMachine A K S D)

/-- Keep an accepting state and all stacks fixed for every subsequent choice. -/
noncomputable def absorb : NMachine A K S D := by
  classical
  exact { M with
    step := fun s d u => if M.accept s then (s, fun _ => Stack.Op.stay) else M.step s d u }

private theorem tick_accept (c : S × (K → List A)) (d : D) (ha : M.accept c.1) :
    M.absorb.tick d c = c := by
  simp [tick, absorb, ha, Stack.Op.act]

private theorem tick_other (c : S × (K → List A)) (d : D) (ha : ¬M.accept c.1) :
    M.absorb.tick d c = M.tick d c := by
  simp [tick, absorb, ha]

variable [DecidableEq K] (w : List Bool) (d : ℕ → D)

private theorem run_absorb (t : ℕ) :
    M.absorb.run w d t = M.run w d t ∨
      ∃ s ≤ t, M.accept (M.run w d s).1 ∧ M.absorb.run w d t = M.run w d s := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [run]
    rcases ih with he | ⟨s, hs, ha, he⟩
    · rw [he]
      by_cases ha : M.accept (M.run w d t).1
      · exact Or.inr ⟨t, Nat.le_succ t, ha, M.tick_accept _ _ ha⟩
      · rw [M.tick_other _ _ ha]
        exact Or.inl rfl
    rw [he]
    exact Or.inr ⟨s, Nat.le_succ_of_le hs, ha, M.tick_accept _ _ ha⟩

private theorem persists {s t : ℕ} (hs : s ≤ t) (ha : M.accept (M.run w d s).1) :
    M.accept (M.absorb.run w d t).1 := by
  induction t, hs using Nat.le_induction with
  | base =>
    rcases M.run_absorb w d s with he | ⟨_, -, ha', he⟩
    · exact he.symm ▸ ha
    · exact he.symm ▸ ha'
  | succ t _ ih => rwa [run, M.tick_accept _ _ ih]

/-- The machine with absorbing accepting states accepts at time `t` exactly when the
original machine accepts at some time up to and including `t`. -/
theorem absorb_iff (t : ℕ) : M.absorb.Accepts w t ↔ ∃ s ≤ t, M.Accepts w s := by
  constructor
  · rintro ⟨d, ha⟩
    change M.accept (M.absorb.run w d t).1 at ha
    rcases M.run_absorb w d t with he | ⟨s, hs, ha', -⟩
    · exact ⟨t, le_rfl, d, he ▸ ha⟩
    · exact ⟨s, hs, d, ha'⟩
  rintro ⟨s, hs, d, ha⟩
  exact ⟨d, M.persists w d hs ha⟩

end NMachine

private theorem majorize (p : Polynomial ℕ) :
    ∃ c d : ℕ, ∀ n : ℕ, p.eval n ≤ c * (n + 1) ^ d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, i, hi⟩ := hp
    obtain ⟨b, j, hj⟩ := hq
    refine ⟨a + b, i + j, fun n => ?_⟩
    rw [Polynomial.eval_add, Nat.add_mul]
    exact Nat.add_le_add ((hi n).trans (Nat.mul_le_mul_left a
      (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_right _ _))))
      ((hj n).trans (Nat.mul_le_mul_left b
        (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_left _ _))))
  | monomial i a =>
    refine ⟨a, i, fun n => ?_⟩
    rw [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.le_succ n) i)

/-- The number of steps covered by the square is one less than its side length. -/
theorem polynomial_clock (p : Polynomial ℕ) :
    ∃ c d : ℕ, ∀ n : ℕ, p.eval n ≤ (c + 1) * (n + 1) ^ (d + 1) - 1 := by
  obtain ⟨c, d, hd⟩ := majorize p
  refine ⟨c, d, fun n => ?_⟩
  have hp := Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ d))
  have hl := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self c)
    (Nat.pow_pos (n := d + 1) (Nat.succ_pos n))
  exact Nat.le_sub_one_of_lt (((hd n).trans hp).trans_lt hl)

/-- A single finite system of local constraints recognizes the language by square tilings
with side length a constant times a positive power of one plus the input length. -/
theorem np_tiles {L : List Bool → Prop} (h : InStackNP L) :
    ∃ (T : Type) (_ : Fintype T) (R : System T) (c d : ℕ), ∀ w : List Bool,
      L w ↔ Tiles R w ((c + 1) * (w.length + 1) ^ (d + 1) - 1) := by
  obtain ⟨A, K, S, D, _, _, _, _, _, _, M, p, hs, hc⟩ := h
  obtain ⟨c, d, hd⟩ := polynomial_clock p
  refine ⟨TableauTile A K S D, inferInstance, tableau M.absorb, c, d, fun w => ?_⟩
  rw [tableau_iff, NMachine.absorb_iff]
  constructor
  · intro hw
    obtain ⟨t, ht, ha⟩ := hc w hw
    exact ⟨t, ht.trans (hd _), ha⟩
  · rintro ⟨t, -, ha⟩
    exact hs w t ha

end NeuralCodes.Cook
