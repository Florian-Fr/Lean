module

public import TopComb.RainbowRado.Fibonacci

/-! # Rainbow regularity and the first four terms of Fibonacci sequences -/

@[expose] public section

namespace TopComb.RainbowRado
open Finset Nat

theorem term_scale (a b m i) : term (m * a, m * b) i = m * term (a,b) i := by
  cases i <;> simp [term]
  ring

/-- Rainbow regularity of the Fibonacci matrices in §3 of arXiv:1404.1537. -/
theorem fibonacci_regular (d) : Regular (fibMatrix d) ∧ Robust (fibMatrix d) := by
  let x := fibVector d (1, 1)
  let y := fibVector d (1, 2)
  have hx : Positive (fibMatrix d) x := fibVector_positive _ (by decide) (by decide)
  have hy : Positive (fibMatrix d) y := fibVector_positive _ (by decide) (by decide)
  have hs : Separates (fibMatrix d) := by
    intro i j hij
    refine ⟨_, _, hx.2, hy.2, fun e => ?_⟩
    have h : x i * y j = x j * y i := by exact_mod_cast e
    have he : (y i * 1, y i * 1) = (x i * 1, x i * 2) := by
      apply fib_injective i j hij
      apply Prod.ext
      · exact (term_scale _ _ _ _).trans
          ((mul_comm (y i) (x i)).trans (term_scale _ _ _ _).symm)
      · exact (term_scale _ _ _ _).trans
          (((mul_comm (y i) (x j)).trans h.symm).trans (term_scale _ _ _ _).symm)
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    have := hx.1 i
    omega
  have hr := robust_of_separates ⟨⟨x, hx⟩, hs⟩
  exact ⟨robust_regular hr, hr⟩

/-- Cardinality obstruction for partition regularity. -/
theorem colors_needed {ρ ι : Type*} [Fintype ι] {A : Matrix ρ ι ℚ} {k : ℕ}
    (h : PartitionRegular A k) : Fintype.card ι ≤ k := by
  obtain ⟨n, hn, c, hc, -⟩ := block_ratio h.1 h.1 h.1
  obtain ⟨x, -, -, hxc⟩ := h.2 n hn c hc
  simpa using Fintype.card_le_of_injective (c ∘ x) hxc

/-- Pair `(1,4), (2,3), (5,7), (6,8)`, followed by consecutive pairs. -/
theorem paired_coloring {k : ℕ} (hk : 4 ≤ k) :
    ∃ c : ℕ → Fin k, Equitable 2 c ∧
      c 1 = c 4 ∧ c 2 = c 3 ∧ c 5 = c 7 ∧ c 6 = c 8 := by
  let σ := (Equiv.swap (2 : ℕ) 4).trans (Equiv.swap 6 7)
  let : NeZero k := ⟨by omega⟩
  let c := fun x => Fin.ofNat k ((σ x - 1) / 2)
  have hσ (x) (hx : x ∈ Icc 1 (k * 2)) : 1 ≤ σ x ∧ σ x ≤ k * 2 := by
    obtain ⟨hl, hu⟩ := mem_Icc.mp hx
    simp only [σ, Equiv.trans_apply, Equiv.swap_apply_def]
    split_ifs <;> omega
  refine ⟨c, equitable_of_le (fun i => ?_), ?_, ?_, ?_, ?_⟩
  all_goals try apply congrArg (Fin.ofNat k); unfold σ; decide
  refine le_trans (card_le_card_of_injOn σ (t := {2 * i.val + 1, 2 * i.val + 2}) ?_
    σ.injective.injOn) card_le_two
  intro x hx
  obtain ⟨hx, he⟩ := mem_filter.mp hx
  obtain ⟨hl, hu⟩ := hσ x hx
  have hi := congrArg Fin.val he
  change (σ x - 1) / 2 % k = i.val at hi
  rw [Nat.mod_eq_of_lt (by omega)] at hi
  exact mem_insert.mpr (by rw [mem_singleton]; omega)

end TopComb.RainbowRado
