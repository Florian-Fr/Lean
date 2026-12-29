module

public import TopComb.RainbowRado.Obstruction
public import TopComb.RainbowRado.Grid
public import Mathlib.Order.LiminfLimsup

/-! # The rainbow analogue of Rado's theorem (arXiv:1404.1537, §1) -/

@[expose] public section

namespace TopComb.RainbowRado
open Finset Filter
open scoped Real

variable {ρ ι : Type*} [Fintype ι] {A : Matrix ρ ι ℚ}

theorem robust_of_separates (h : (∃ x, Positive A x) ∧ Separates A) : Robust A := by
  obtain ⟨C, L, hC, he⟩ := small_classes h
  refine ⟨C, hC, fun ε hε => ⟨L + 1, fun k hk N hN c hs hc => ?_⟩⟩
  have hkn : #(univ : Finset (Fin k)) ≤ #(Icc 1 N) := by
    refine card_le_card_of_surjOn c ?_
    intro i _
    obtain ⟨x, hx⟩ := hs i
    exact ⟨x, mem_filter.mp hx⟩
  simp [Nat.card_Icc] at hkn
  refine he (by omega) (by omega) c (fun i => (hc i).trans ?_)
  gcongr
  linarith

theorem robust_regular (h : Robust A) : Regular A := by
  obtain ⟨C, hC, h⟩ := h
  have hC' : 0 < C / 2 := by positivity
  obtain ⟨L, hL⟩ := h (C / 2) hC'
  obtain ⟨M, hM⟩ := exists_nat_gt ((C / 2)⁻¹ ^ 2)
  refine ⟨L + M + 1, fun k hk => ⟨by omega, fun n hn c hc => ?_⟩⟩
  have hk' : 0 < k := by omega
  refine hL k (by omega) _ (Nat.mul_pos hk' hn) c
    (fun i => card_pos.mp ((hc i).symm ▸ hn)) (fun i => ?_)
  rw [hc, Nat.cast_mul, show C - C / 2 = C / 2 by ring]
  have hs : (C / 2)⁻¹ ≤ √k := (Real.le_sqrt (by positivity) (by positivity)).mpr
    (hM.le.trans (by exact_mod_cast (show M ≤ k by omega)))
  have hm := (inv_le_iff_one_le_mul₀ hC').mp hs
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (n : ℝ) * √k * (√k * (C / 2)) := le_mul_of_one_le_right (by positivity) hm
    _ = C / 2 * ((k : ℝ) * n) := by
      rw [show (n : ℝ) * √k * (√k * (C / 2)) = C / 2 * ((√k)^2 * n) by ring,
        Real.sq_sqrt (by positivity)]

/-- Theorem 1.5 of arXiv:1404.1537, conditions (i) through (iv). -/
theorem classification [Finite ρ] (A : Matrix ρ ι ℚ) :
    (Regular A ↔ Robust A) ∧
    (Regular A ↔ (∃ x, Positive A x) ∧ StableRank A) ∧
    (Regular A ↔ (∃ x, Positive A x) ∧ Separates A) := by
  have he : Regular A ↔ (∃ x, Positive A x) ∧ Separates A :=
    ⟨necessary, fun h => robust_regular (robust_of_separates h)⟩
  exact ⟨⟨fun h => robust_of_separates (necessary h), robust_regular⟩,
    by rw [stableRank_iff]; exact he, he⟩

/-- Upper asymptotic density of color `i` on the positive integers. -/
noncomputable def upperDensity {k : ℕ} (c : ℕ → Fin k) (i : Fin k) : ℝ :=
  limsup (fun N : ℕ => (#(part N c i) : ℝ) / N) atTop

/-- Corollary 1.6 of arXiv:1404.1537. The conclusion also holds if some colors are absent. -/
theorem density (h : Regular A) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → ∀ c : ℕ → Fin k,
      (∀ i, upperDensity c i < C / √k) →
      ∃ x, Positive A x ∧ Function.Injective (c ∘ x) := by
  obtain ⟨C, L, hC, he⟩ := small_classes (necessary h)
  refine ⟨C, hC, fun k hk c hc => ?_⟩
  have hall : ∀ᶠ N : ℕ in atTop, ∀ i, (#(part N c i) : ℝ) / N < C / √k := by
    refine eventually_all.mpr fun i => eventually_lt_of_limsup_lt (hc i)
      (isBoundedUnder_of_eventually_le (a := 1) ?_)
    filter_upwards [eventually_gt_atTop 0] with N hN
    apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    have hb : #(part N c i) ≤ #(Icc 1 N) := card_filter_le _ _
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hb
    exact_mod_cast hb
  obtain ⟨N, hN, h'⟩ := ((eventually_ge_atTop (L + 1)).and hall).exists
  have hN' : 0 < N := by omega
  have hf (i) : (#(part N c i) : ℝ) ≤ C * N / √k := by
    rw [mul_div_right_comm]
    exact ((div_lt_iff₀ (by positivity)).mp (h' i)).le
  obtain ⟨x, hx, -, hxc⟩ := he hk (by omega) c hf
  exact ⟨x, hx, hxc⟩

end TopComb.RainbowRado
