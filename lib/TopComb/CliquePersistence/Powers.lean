module

public import TopComb.CliquePersistence.Sparse

/-!
# Exponents and time grids for multiplicative persistence

The difference of the two critical exponents is `1/(k(k+1))`. A grid of `k` late times
separated by at most this exponent bounds every ratio, provided the homology vanishes
at those times and through an early cutoff.
-/

@[expose] public section

noncomputable section

namespace TopComb.CliquePersistence

open RandomGraph SetChain Finset unitInterval

variable {n k : ℕ}

/-- The limiting exponent in Theorem 4.1 of arXiv:2209.05713. -/
def exponent (k : ℕ) : ℝ := 1 / ((k : ℝ) * (k + 1))

theorem exponent_pos (hk : 1 ≤ k) : 0 < exponent k := by
  unfold exponent
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

theorem exponent_eq (hk : 1 ≤ k) :
    exponent k = 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  unfold exponent
  field_simp
  ring

theorem exponent_mul (hk : 1 ≤ k) :
    exponent k * k = 1 / ((k : ℝ) + 1) := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  unfold exponent
  field_simp

/-- Exponents for the two-time estimate. If `u` measures how far the late time lies
below its threshold, choose the corresponding early displacement `t` so that
`(2k(k+1)+1)t = u`. The expected number of early copies then has exponent `u - t`. -/
theorem exists_lower_exponents (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ α β : ℝ, 0 ≤ β ∧ β ≤ α ∧ 1 < α * (k + 1) ∧ α * k < 1 ∧
      2 * (k + 1) * (1 - α * k) < β ∧
      2 * (k + 1) * (1 - α * k) + 1 < β * (k + 1) ∧ exponent k - ε ≤ α - β := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let a := 1 / (k : ℝ)
  let b := 1 / ((k : ℝ) + 1)
  have hb : 0 < b := by unfold b; positivity
  have ha' : a * k = 1 := by unfold a; field_simp
  have hb' : b * (k + 1) = 1 := by unfold b; field_simp
  have hc : exponent k = a - b := exponent_eq hk
  obtain ⟨u, hu, huc⟩ := exists_between (show (0 : ℝ) < min ε (exponent k) / 2 by
    exact half_pos (lt_min hε (exponent_pos hk)))
  have hue : 2 * u < ε := by linarith [min_le_left ε (exponent k)]
  have hue' : 2 * u < exponent k := by linarith [min_le_right ε (exponent k)]
  let t := u / (2 * ((k : ℝ) + 1) * k + 1)
  have ht : 0 < t := by unfold t; positivity
  have hu' : (2 * ((k : ℝ) + 1) * k + 1) * t = u := by unfold t; field_simp
  have ht' : t < u := by nlinarith [show 0 < 2 * ((k : ℝ) + 1) * k * t by positivity]
  have he : 2 * ((k : ℝ) + 1) * (1 - (a - t) * k) = u - t := by
    calc 2 * ((k : ℝ) + 1) * (1 - (a - t) * k) =
          2 * ((k : ℝ) + 1) * (t * k) := by rw [sub_mul, ha']; ring
      _ = u - t := by linarith
  refine ⟨a - t, b + u, by positivity, by linarith, ?_, ?_, ?_, ?_, by linarith⟩
  · apply (div_lt_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mp
    change b < a - t
    linarith
  · nlinarith
  · rw [he]
    linarith
  · rw [he, add_mul b, hb']
    nlinarith

theorem pw_pos {α : ℝ} (ha : 0 ≤ α) (hn : 1 ≤ n) : 0 < (pw α n : ℝ) := by
  rw [pw_coe ha hn]
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

theorem pw_ratio {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hn : 1 ≤ n) :
    (pw β n : ℝ) / pw α n = (n : ℝ) ^ (α - β) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [pw_coe ha hn, pw_coe hb hn, ← Real.rpow_sub hn']
  ring_nf

/-- At each step down the grid a persistent interval either ends before the next test
time or has ratio at most the grid spacing. -/
private theorem end_le_grid {K : Type} [Field K] {ω : Clock n} {p q : I}
    (hz : Persists K k (graphAt ω p) (graphAt ω q))
    {s : ℝ} (hs : 0 ≤ s) (hn : 1 ≤ n) (hlarge : (n : ℝ) ^ s < (q : ℝ) / p)
    (m : ℕ) (h : ∀ i < m, HZero K (cliqueFaces (graphAt ω (pw ((i + 1) * s) n)) univ) k) :
    (q : ℝ) ≤ pw (m * s) n := by
  induction m with
  | zero => simpa [pw_coe le_rfl hn] using q.2.2
  | succ m ih =>
    push_cast
    have hq := ih (fun i hi => h i (by omega))
    by_cases hle : p ≤ pw (((m : ℝ) + 1) * s) n
    · exact le_of_not_ge fun ht => hz.not_hZero (graphAt_mono ω hle) (graphAt_mono ω ht)
        (h m (by omega))
    · have hsmall := div_le_div₀ (pw_nonneg _ _) hq
        (pw_pos (by positivity : 0 ≤ ((m : ℝ) + 1) * s) hn) (le_of_not_ge hle)
      rw [pw_ratio (by positivity) (by positivity) hn,
        show ((m : ℝ) + 1) * s - m * s = s by ring] at hsmall
      exact (hlarge.not_ge hsmall).elim

/-- The uniform upper bound from an early cutoff and finitely many late tests. -/
theorem grid_bound {K : Type} [Field K] {ω : Clock n} {a s B : ℝ} (hn : 1 ≤ n)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hsB : s ≤ B) (haB : a - k * s ≤ B)
    (he : ∀ t ≤ pw a n, HZero K (cliqueFaces (graphAt ω t) univ) k)
    (hl : ∀ i < k, HZero K (cliqueFaces (graphAt ω (pw ((i + 1) * s) n)) univ) k) :
    maximalPersistence K k ω ≤ (n : ℝ) ^ B := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply maximalPersistence_le (by positivity)
  rintro _ ⟨p, q, _, hpq, hz, rfl⟩
  rcases le_or_gt ((q : ℝ) / p) ((n : ℝ) ^ s) with h | h
  · exact h.trans (Real.rpow_le_rpow_of_exponent_le hn' hsB)
  have hq := end_le_grid hz hs hn h k hl
  refine (div_le_div₀ (pw_nonneg _ _) hq (pw_pos ha hn) (lt_birth he hpq hz).le).trans ?_
  rw [pw_ratio ha (by positivity) hn]
  exact Real.rpow_le_rpow_of_exponent_le hn' haB

end TopComb.CliquePersistence
