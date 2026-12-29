module

public import TopComb.RainbowRado.Classification
public import Mathlib.Data.Nat.Fib.Basic

/-! # Fibonacci systems (arXiv:1404.1537, §3) -/

@[expose] public section

namespace TopComb.RainbowRado
open Matrix Nat

/-- The `d - 2` equations with consecutive coefficients `1, 1, -1`. -/
def fibMatrix (d : ℕ) : Matrix (Fin (d - 2)) (Fin d) ℚ :=
  of fun r => Pi.single ⟨r.val, by omega⟩ 1 + Pi.single ⟨r.val + 1, by omega⟩ 1 -
    Pi.single ⟨r.val + 2, by omega⟩ 1

/-- Term of a Fibonacci sequence with seeds `p`, numbered from zero. -/
def term (p : ℕ × ℕ) : ℕ → ℕ
  | 0 => p.1
  | n + 1 => fib n * p.1 + fib (n + 1) * p.2

theorem term_one (p) : term p 1 = p.2 := by simp [term]

theorem step (p) (n : ℕ) : term p (n + 2) = term p n + term p (n + 1) := by
  cases n with
  | zero => simp [term, fib_add_two]
  | succ n =>
    change fib (n + 2) * p.1 + fib (n + 1 + 2) * p.2 =
      fib n * p.1 + fib (n + 1) * p.2 + (fib (n + 1) * p.1 + fib (n + 2) * p.2)
    rw [fib_add_two (n := n + 1), fib_add_two (n := n)]
    ring

theorem term_positive {p} (hp : 0 < p.1) (hq : 0 < p.2) (n) : 0 < term p n := by
  cases n with
  | zero => exact hp
  | succ n => exact Nat.add_pos_right _ (Nat.mul_pos (fib_pos.mpr (Nat.succ_pos n)) hq)

theorem term_le {n i : ℕ} (p) (h : i ≤ n + 2) : term p i ≤ term p (n + 2) := by
  induction n with
  | zero =>
    rw [step]
    have h' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h' with rfl | rfl | rfl
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left _ _
    · rw [step]
  | succ n ih =>
    rcases h.eq_or_lt with rfl | h'
    · exact le_rfl
    rw [step]
    exact le_add_left (ih (by omega))

variable {d : ℕ}

theorem fib_kernel (x : Fin d → ℕ) :
    fibMatrix d *ᵥ (fun i => (x i : ℚ)) = 0 ↔
      ∀ (n : ℕ) (h : n + 2 < d), x ⟨n + 2, h⟩ =
        x ⟨n, by omega⟩ + x ⟨n + 1, by omega⟩ := by
  have he (r : Fin (d - 2)) :
      (fibMatrix d *ᵥ (fun i => (x i : ℚ))) r = 0 ↔
      x ⟨r.val + 2, by omega⟩ = x ⟨r.val, by omega⟩ + x ⟨r.val + 1, by omega⟩ := by
    simp only [fibMatrix, mulVec, of_apply]
    rw [sub_dotProduct, add_dotProduct, single_dotProduct, single_dotProduct, single_dotProduct,
      one_mul, one_mul, one_mul, sub_eq_zero, eq_comm]
    norm_cast
  exact ⟨fun h n hn => (he ⟨n, by omega⟩).mp (congrFun h _),
    fun h => funext fun r => (he r).mpr (h _ (by omega))⟩

/-- The finite sequence parameterized by its seeds. -/
def fibVector (d : ℕ) (p : ℕ × ℕ) : Fin d → ℕ := fun i => term p i.val

theorem fibVector_kernel (d p) :
    fibMatrix d *ᵥ (fun i => (fibVector d p i : ℚ)) = 0 :=
  (fib_kernel _).mpr fun n _ => step p n

theorem fibVector_positive (d) {p : ℕ × ℕ} (hp : 0 < p.1) (hq : 0 < p.2) :
    Positive (fibMatrix d) (fibVector d p) :=
  ⟨fun _ => term_positive hp hq _, fibVector_kernel _ _⟩

theorem fib_solution (hd : 2 ≤ d) {x : Fin d → ℕ} (hx : Positive (fibMatrix d) x) :
    ∃ p : ℕ × ℕ, 0 < p.1 ∧ 0 < p.2 ∧ x = fibVector d p := by
  let p := (x ⟨0, by omega⟩, x ⟨1, by omega⟩)
  refine ⟨p, hx.1 _, hx.1 _, ?_⟩
  have he (n) : ∀ h : n < d, x ⟨n, h⟩ = term p n := by
    induction n using Nat.twoStepInduction with
    | zero => intro; rfl
    | one => intro; exact (term_one p).symm
    | more n h₁ h₂ =>
      intro h
      rw [(fib_kernel _).mp hx.2 n h, h₁, h₂, step]
  exact funext fun i => he _ i.isLt

theorem term_shift (p : ℕ × ℕ) (i n : ℕ) :
    term p (i + n) = term (term p i, term p (i + 1)) n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rw [term_one]
  | more n h₁ h₂ => rw [← add_assoc, step, h₁, add_assoc, h₂, step]

theorem term_pair {i j : ℕ} (hij : i < j) {p q : ℕ × ℕ}
    (hi : term p i = term q i) (hj : term p j = term q j) : p = q := by
  have hn : term p (i + 1) = term q (i + 1) := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j from hij)
    rw [show j = i + (n + 1) by omega, term_shift p, term_shift q, term, term] at hj
    dsimp at hj
    rw [hi] at hj
    exact Nat.eq_of_mul_eq_mul_left (fib_pos.mpr (Nat.succ_pos _)) (Nat.add_left_cancel hj)
  clear hj hij
  induction i with
  | zero => exact Prod.ext hi (by simpa [term_one] using hn)
  | succ i ih =>
    rw [step, step, hi] at hn
    exact ih (Nat.add_right_cancel hn) hi

/-- Any two distinct coordinates of a Fibonacci sequence determine its seeds. -/
theorem fib_injective (i j : Fin d) (hij : i ≠ j) :
    Function.Injective (fun p => (fibVector d p i, fibVector d p j)) := by
  intro p q h
  obtain ⟨hi, hj⟩ := Prod.mk.inj h
  rcases lt_or_gt_of_ne hij with h | h
  · exact term_pair (Fin.lt_def.mp h) hi hj
  · exact term_pair (Fin.lt_def.mp h) hj hi

end TopComb.RainbowRado
