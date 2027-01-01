module

public import TopComb.SquareBraids.Distant

/-!
# The change of free generators

Prefixes are built in increasing order. At the second position of
a swapped pair the preceding letter is moved to the right. The
triangular formulas give two-sided inverses over every group.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.SquareBraids

variable {A : Type u} [Group A] {m φ i j : ℕ} {g h : ℕ → A}

/-- Increment of a prefix at the position j+1. -/
def step (φ : ℕ) (h : ℕ → A) (j : ℕ) :=
  if SwapAt φ j then (h j)⁻¹ * h (j+1) * h j else h (j+1)

/-- The substitution φ of Proposition 7.1. -/
def encode (φ : ℕ) (h : ℕ → A) : ℕ → A
  | 0 => h 0
  | j+1 => (if 2 ≤ j then encode φ h j else 1) * step φ h j

theorem next (j : ℕ) : encode φ h (j+1) = pre (encode φ h) j * step φ h j := by
  rw [encode,pre]

theorem first : encode φ h 1 = h 1 := by simp [encode,step,SwapAt]

theorem increment (j : ℕ) : delta (encode φ h) j = step φ h j := by
  rw [delta,next,inv_mul_cancel_left]

theorem ordinary_step (hs : ¬SwapAt φ j) :
    encode φ h (j+1) = pre (encode φ h) j * h (j+1) := by
  rw [next,step,ite_eq_right hs]

theorem pair_step (hs : SwapAt φ j) :
    encode φ h (j+1) = pre (encode φ h) (j-1) * h (j+1) * h j := by
  have hp := hs.1
  have hn : ¬SwapAt φ (j-1) := by unfold SwapAt at *; omega
  have he : encode φ h j = pre (encode φ h) (j-1) * h j := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ j by omega)] using
      (ordinary_step (h := h) hn)
  rw [next,step,ite_eq_left hs,pre,ite_eq_left hp,he]
  group

theorem decode_encode : decode φ (encode φ h) = h := by
  funext v
  rcases v with _|j
  · simp [decode,encode]
  by_cases hj : j = 0
  · subst j
    simp [decode,first]
  by_cases hs : SwapAt φ j
  · have hn : ¬SwapAt φ (j-1) := by unfold SwapAt at *; omega
    rw [swapped hs,increment,increment,step,ite_eq_right hn,step,ite_eq_left hs,
      Nat.sub_add_cancel (by omega : 1 ≤ j)]
    group
  rw [plain (by omega) hs,increment,step,ite_eq_right hs]

theorem step_decode (j : ℕ) : step φ (decode φ g) j = delta g j := by
  by_cases hj : j = 0
  · subst j
    simp [step,SwapAt,decode,delta,pre]
  by_cases hs : SwapAt φ j
  · rw [step,ite_eq_left hs,before_swap hs,swapped hs]
    group
  rw [step,ite_eq_right hs,plain (by omega) hs]

theorem encode_decode : encode φ (decode φ g) = g := by
  funext v
  induction v with
  | zero => simp [encode,decode]
  | succ j ih =>
    rw [next,step_decode,pre,ih,delta,pre,mul_inv_cancel_left]

theorem Distant.encode_first (hd : Distant m h g) : Distant m (encode φ h) g := by
  intro i j hi hij hj
  induction i with
  | zero => omega
  | succ i ih =>
    rw [next,pre,step]
    apply Commute.mul_left
    · split
      · exact ih (by omega) (by omega)
      exact Commute.one_left _
    split
    · rename_i hs
      have hp := hd i j (by have := hs.1; omega) (by omega) hj
      exact (hp.inv_left.mul_left (hd _ _ hi hij hj)).mul_left hp
    exact hd _ _ hi hij hj

/-- Equivalence of (27) after substitution with (29). -/
theorem proposition71 : Raw φ m (encode φ h) ↔ Distant m h h := by
  rw [raw_iff,decode_encode]
  refine ⟨fun hd => ?_,fun hd => hd.encode_first⟩
  simpa only [decode_encode] using (hd.decode_first (φ := φ))

end TopComb.SquareBraids
