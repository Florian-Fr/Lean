module

public import TopComb.RainbowRado.Triangle
public import TopComb.RainbowRado.FibLower

/-! # Bounds for the rainbow number of the Fibonacci matrices -/

@[expose] public section

namespace TopComb.RainbowRado
open Nat Finset

theorem fib_last {d : ℕ} (hd : 3 < d) (p) (i : Fin d) :
    fibVector d p i ≤ fib (d - 2) * p.1 + fib (d - 1) * p.2 := by
  have h : term p i.val ≤ term p (d - 3 + 2) := term_le p (by omega)
  rw [show d - 3 + 2 = d - 2 + 1 by omega] at h
  change term p i.val ≤ fib (d - 2) * p.1 + fib (d - 2 + 1) * p.2 at h
  rw [show d - 2 + 1 = d - 1 by omega] at h
  exact h

theorem strict_seeds : StrictMono (term (1,2)) := by
  apply strictMono_nat_of_lt_succ
  intro i
  cases i with
  | zero => rw [term_one]; exact Nat.lt_succ_self 1
  | succ n =>
    rw [step]
    exact lt_add_of_pos_left _ (term_positive (by decide) (by decide) _)

/-- Singleton color classes admit the explicit strictly increasing sequence
starting at 1 and 2. -/
theorem fib_singletons {d k : ℕ} (hd : 3 < d) (c : ℕ → Fin k) (hc : Equitable 1 c)
    (hk : fib (d - 2) + 2 * fib (d - 1) ≤ k) : Rainbow (fibMatrix d) (k * 1) c := by
  have hx : Positive (fibMatrix d) (fibVector d (1,2)) :=
    fibVector_positive _ (by decide) (by decide)
  have hu (i : Fin d) : fibVector d (1,2) i ≤ k * 1 := by
    have hb := fib_last hd (1,2) i
    dsimp at hb
    linarith
  refine ⟨_, hx, hu, fun i j e => ?_⟩
  have hl := card_le_one.mp (hc (c (fibVector d (1,2) j))).le
  apply Fin.ext
  apply strict_seeds.injective
  exact hl _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hx.1 i, hu i⟩, e⟩)
    _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hx.1 j, hu j⟩, rfl⟩)

/-- Upper bound in Theorem 3.1 of arXiv:1404.1537, witnessed by partition
regularity at the stated value. -/
theorem fib_upper {d : ℕ} (hd : 3 < d) :
    PartitionRegular (fibMatrix d) ((d ^ 2 - d + 1) * fib (d - 1) * fib (d - 2)) := by
  rw [sq]
  let D := d * d - d
  let a := fib (d - 2)
  let b := fib (d - 1)
  let k := (D + 1) * b * a
  have ha : 0 < a := fib_pos.mpr (by omega)
  have hb : 0 < b := fib_pos.mpr (by omega)
  have hk : 0 < k := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hb) ha
  refine ⟨hk, fun n hn c hc => ?_⟩
  rcases eq_or_ne n 1 with rfl | h
  · exact fib_singletons hd c hc (by
      change a + 2 * b ≤ k
      have hD : 3 ≤ D + 1 := by
        have hdd : 4 * d ≤ d * d := Nat.mul_le_mul_right _ hd
        unfold D
        omega
      have he := Nat.mul_le_mul_right (b * a) hD
      have h₁ : a ≤ b * a := le_mul_of_one_le_left ha.le hb
      have h₂ : b ≤ b * a := le_mul_of_one_le_right hb.le ha
      unfold k
      linarith)
  by_contra h'
  let t := (D + 1) * n
  have hv (p) (hp : p ∈ triangle a b t) :
      Positive (fibMatrix d) (fibVector d p) ∧ ∀ i, fibVector d p i ≤ k * n := by
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    refine ⟨fibVector_positive _ (mem_Ico.mp h₁).1 (mem_Ico.mp h₂).1, fun i => ?_⟩
    exact ((fib_last hd p i).trans he).trans_eq (by unfold k t; ring)
  have hu := collision_bound _ _ hv fib_injective c (fun i => (hc i).le) h'
  rw [Fintype.card_fin] at hu
  exact (triangle_bound (D := D) (n := n) ha hb (by omega)).not_ge hu

/-- Theorem 3.1 of arXiv:1404.1537. The rainbow number is the least positive
number of colors giving partition regularity. -/
theorem fibonacci_bounds {d : ℕ} (hd : 3 < d) :
    ∃ r, IsLeast {k | PartitionRegular (fibMatrix d) k} r ∧
      fib (d + 1) ≤ r ∧ r ≤ (d ^ 2 - d + 1) * fib (d - 1) * fib (d - 2) := by
  classical
  have he : ∃ k, PartitionRegular (fibMatrix d) k := ⟨_, fib_upper hd⟩
  exact ⟨_, Nat.isLeast_find he, fib_lower hd (Nat.find_spec he),
    Nat.find_min' he (fib_upper hd)⟩

end TopComb.RainbowRado
