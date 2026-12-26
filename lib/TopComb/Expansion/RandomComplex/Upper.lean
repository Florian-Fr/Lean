module

public import TopComb.Expansion.RandomComplex.Domination
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Vanishing of the cohomology of random complexes above the threshold

The upper part of the theorem of R. Meshulam and N. Wallach, *Homological connectivity of random
k-dimensional complexes* (arXiv:math/0609773), for coefficients `ℤ/2`: if `p = (k log n + ω) / n`
with `ω → ∞`, then the cohomology of the random complex `Y_k(n, p)` in degree `k - 1` vanishes with
probability tending to `1`. For `k = 1` this is the connectivity threshold of P. Erdős and A. Rényi
for random graphs, for `k = 2` it is due to N. Linial and R. Meshulam.

* `sum_small_le`, `sum_large_le`: the expected number of minimal cocycles with `m` faces, for
  `m ≤ n / (2k)` and for `m ≥ n / (2k)`;
* `exists_real_not_vanishes_le`: the probability that the cohomology does not vanish is at most
  `C (exp(-ω / 3) + n^(-1 / (2k + 2)))`, where `C` depends only on `k`;
* `tendsto_real_vanishes`: the limit statement.

The proof follows the paper with one simplification: the sum over all cocycles with `m ≥ n / (2k)`
faces is estimated at once, by the bound `|R| ≤ ε m + b / (n - k)` for the part `R` that is not
dominated, in place of a sum over the size `b` of the coboundary.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Filter Topology

namespace TopComb.Expansion

variable {k : ℕ}

theorem log_natCast_le_self (n : ℕ) : Real.log n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Real.log_le_sub_one_of_pos (by exact_mod_cast hn)).trans (by linarith)

theorem one_sub_pow_le_exp {p : ℝ} (hp1 : p ≤ 1) (b : ℕ) :
    (1 - p) ^ b ≤ Real.exp (-(p * b)) := by
  calc (1 - p) ^ b ≤ (Real.exp (-p)) ^ b :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) b
    _ = _ := by rw [← Real.exp_nat_mul]; ring_nf

/-! ### Cocycles with few faces -/

/-- `k m log n / n ≤ log m + k` for `1 ≤ m ≤ n / (2k)`. -/
theorem mul_log_div_le {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * k * m ≤ n) (hk : 1 ≤ k) :
    k * m * Real.log n / n ≤ Real.log m + k := by
  have hn : 1 ≤ n := by nlinarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmn' : (2 : ℝ) * k * m ≤ n := by exact_mod_cast hmn
  have h1 : Real.log n = Real.log m + Real.log (n / m) := by
    rw [Real.log_div hn'.ne' hm'.ne']; ring
  have h2 : Real.log (n / m) ≤ n / m :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h3 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  rw [div_le_iff₀ hn', h1]
  have h4 : (k : ℝ) * m * Real.log (n / m) ≤ k * n := by
    calc (k : ℝ) * m * Real.log (n / m) ≤ k * m * (n / m) := by gcongr
      _ = k * n := by field_simp
  have h5 : (k : ℝ) * m * Real.log m ≤ n * Real.log m := by
    refine mul_le_mul_of_nonneg_right ?_ h3
    have : (0 : ℝ) ≤ k * m := by positivity
    linarith
  nlinarith

/-- **Few faces.** The expected number of cocycles with `m ≤ n / (2k)` faces, for
`p ≥ k log n / n`. -/
theorem sum_small_le {n m : ℕ} (hk : 1 ≤ k) (hn : 6 * k ≤ n) (hm : 1 ≤ m) (hmn : 2 * k * m ≤ n)
    {p : ℝ} (hp1 : p ≤ 1) (hp : k * Real.log n ≤ n * p) :
    ∑ F ∈ ((univ : Finset (Fin n)).powersetCard k).powersetCard m, (1 - p) ^ #(cobdSupport k F) ≤
      (Real.exp (k ^ 2 + k + 1) * Real.exp (-(n * p - k * Real.log n) / 3)) ^ m := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hp0 : 0 ≤ p := by
    have : 0 ≤ k * Real.log n := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n)
    exact nonneg_of_mul_nonneg_right (this.trans hp) hn0
  set ω := n * p - k * Real.log n with hω
  have hω0 : 0 ≤ ω := by rw [hω]; linarith
  have hnk : 6 * (k : ℝ) ≤ n := by exact_mod_cast hn
  have hmn' : (2 : ℝ) * k * m ≤ n := by exact_mod_cast hmn
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2m : (2 : ℝ) * m ≤ n := by nlinarith
  have hlog0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  -- the bound for one set of faces
  set e : ℝ := -(m * (k * Real.log n + ω / 3 - k ^ 2 - k - Real.log m)) with he
  have key : ∀ F ∈ ((univ : Finset (Fin n)).powersetCard k).powersetCard m,
      (1 - p) ^ #(cobdSupport k F) ≤ Real.exp e := by
    intro F hF
    obtain ⟨hFk, hFm⟩ := Finset.mem_powersetCard.1 hF
    have h1 := card_mul_le_card_cobdSupport_add
      fun s hs => (Finset.mem_powersetCard.1 (hFk hs)).2
    rw [Fintype.card_fin, hFm] at h1
    have h2 : (m : ℝ) * (n - k - m) ≤ #(cobdSupport k F) := by
      have h3 : (m : ℝ) * (n + 1) ≤ #(cobdSupport k F) + m * (k + m) := by exact_mod_cast h1
      nlinarith
    refine (one_sub_pow_le_exp hp1 _).trans (Real.exp_le_exp.2 ?_)
    rw [he, neg_le_neg_iff]
    have h4 : p = (k * Real.log n + ω) / n := by rw [hω]; field_simp; ring
    have h5 : p * (m * (n - k - m)) ≤ p * #(cobdSupport k F) := by gcongr
    refine le_trans ?_ h5
    have h6 : p * (m * (n - k - m)) = m * (k * Real.log n + ω * ((n - k - m) / n) -
        k ^ 2 * (Real.log n / n) - k * m * Real.log n / n) := by
      rw [h4]; field_simp; ring
    rw [h6]
    refine mul_le_mul_of_nonneg_left ?_ hm0.le
    have h7 : (1 : ℝ) / 3 ≤ (n - k - m) / n := by
      rw [div_le_div_iff₀ (by norm_num) hn0]; linarith
    have h8 : ω / 3 ≤ ω * ((n - k - m) / n) := by nlinarith
    have h9 : Real.log n / n ≤ 1 := (div_le_one hn0).2 (log_natCast_le_self n)
    have h10 := mul_log_div_le hm hmn hk
    have h11 : (k : ℝ) ^ 2 * (Real.log n / n) ≤ k ^ 2 := by nlinarith [sq_nonneg (k : ℝ)]
    linarith
  -- the number of sets of faces
  have hcount : (#(((univ : Finset (Fin n)).powersetCard k).powersetCard m) : ℝ) ≤
      Real.exp (m * (k * Real.log n + 1 - Real.log m)) := by
    rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have h1 : ((n.choose k).choose m : ℝ) ≤ ((n : ℝ) ^ k) ^ m / m.factorial := by
      refine (Nat.choose_le_pow_div m _).trans ?_
      gcongr
      exact_mod_cast Nat.choose_le_pow n k
    refine h1.trans ?_
    have h2 := Real.pow_div_factorial_le_exp (m : ℝ) hm0.le m
    rw [div_le_iff₀ (by positivity)] at h2 ⊢
    have h3 : Real.exp (m * (k * Real.log n + 1 - Real.log m)) =
        ((n : ℝ) ^ k) ^ m * Real.exp m / (m : ℝ) ^ m := by
      rw [eq_div_iff (by positivity)]
      have h4 : ((n : ℝ) ^ k) ^ m = Real.exp (m * (k * Real.log n)) := by
        rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hn0]
      have h5 : (m : ℝ) ^ m = Real.exp (m * Real.log m) := by
        rw [Real.exp_nat_mul, Real.exp_log hm0]
      rw [h4, h5, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    rw [h3, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc]
    gcongr
  calc _ ≤ ∑ _F ∈ ((univ : Finset (Fin n)).powersetCard k).powersetCard m, Real.exp e :=
        Finset.sum_le_sum key
    _ ≤ Real.exp (m * (k * Real.log n + 1 - Real.log m)) * Real.exp e := by
        rw [Finset.sum_const, nsmul_eq_mul]; gcongr
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul, he]
        ring_nf

/-! ### Cocycles with many faces -/

/-- Sum of `x^|R|` over all sets `R` with at most `m` elements. -/
theorem sum_powerset_pow_le {ι : Type*} (K : Finset ι) (m : ℕ) {x c : ℝ} (hx : 0 ≤ x)
    (hc : 1 ≤ c) (h : x * #K ≤ c * m) :
    ∑ R ∈ K.powerset.filter (fun R => #R ≤ m), x ^ #R ≤ c ^ m * Real.exp m := by
  have hc0 : 0 < c := one_pos.trans_le hc
  calc ∑ R ∈ K.powerset.filter (fun R => #R ≤ m), x ^ #R ≤
        ∑ R ∈ K.powerset.filter (fun R => #R ≤ m), c ^ m * (x / c) ^ #R := by
        refine Finset.sum_le_sum fun R hR => ?_
        rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (Finset.mem_filter.1 hR).2)
          (by positivity)
    _ ≤ ∑ R ∈ K.powerset, c ^ m * (x / c) ^ #R :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = c ^ m * (x / c + 1) ^ #K := by
        rw [← Finset.mul_sum, ← Finset.sum_pow_mul_eq_add_pow]
        simp
    _ ≤ c ^ m * (Real.exp (x / c)) ^ #K := by
        gcongr
        exact Real.add_one_le_exp _
    _ ≤ _ := by
        rw [← Real.exp_nat_mul]
        gcongr
        rw [mul_div_assoc', div_le_iff₀ hc0]
        linarith

/-- **Many faces.** For `k ≥ 1` there is a constant `C` such that the expected number of cocycles
with `m ≥ n / (2k)` faces that satisfy the expansion inequality is at most
`(C n^(-1 / (2k + 2)))^m`, for `p ≥ k log n / n`. -/
theorem sum_large_le (hk : 1 ≤ k) : ∃ C > (0 : ℝ), ∀ n m : ℕ, 6 * k ≤ n → n ≤ 2 * k * m →
    ∀ p : ℝ, p ≤ 1 → k * Real.log n ≤ n * p →
      ∑ F ∈ (((univ : Finset (Fin n)).powersetCard k).powersetCard m).filter
        (fun F => n * #F ≤ (k + 1) * #(cobdSupport k F)), (1 - p) ^ #(cobdSupport k F) ≤
          (C * Real.exp (-(Real.log n / (2 * (k + 1))))) ^ m := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set ε : ℝ := 1 / (2 * k ^ 2) with hε
  have hε0 : 0 < ε := by positivity
  set l : ℝ := Real.log (1 / ε) with hl
  have hl0 : 0 ≤ l := by
    refine Real.log_nonneg ?_
    rw [hε, one_div_one_div]
    nlinarith
  set A : ℝ := 2 * l + 2 * k with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨Real.exp (k ^ 2 + 2 * k * A + 1) * (2 * k), by positivity, fun n m hn hnm p hp1 hp => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnk : 6 * (k : ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n : ℝ) ≤ 2 * k * m := by exact_mod_cast hnm
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · omega
    · exact h
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hkn : k < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have hlog0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hlogn : Real.log n ≤ n := log_natCast_le_self n
  set D : ℝ := n - k with hD
  have hD2 : (n : ℝ) / 2 ≤ D := by rw [hD]; linarith
  have hD0 : 0 < D := by linarith [half_pos hn0]
  -- the length of the sequences
  set t : ℕ := ⌈m * l / D⌉₊ with ht
  have ht1 : m * l ≤ t * D := by
    rw [← div_le_iff₀ hD0]; exact Nat.le_ceil _
  have ht2 : (t : ℝ) * n ≤ A * m := by
    have h1 : (t : ℝ) ≤ m * l / D + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : m * l / D ≤ 2 * (m * l) / n := by
      rw [div_le_div_iff₀ hD0 hn0]
      have : 0 ≤ m * l := by positivity
      nlinarith
    have h3 : (t : ℝ) * n ≤ (2 * (m * l) / n + 1) * n := by gcongr; linarith
    have h4 : (2 * (m * l) / n + 1) * n = 2 * (m * l) + n := by field_simp
    rw [hA]
    linarith
  classical
  set K := (univ : Finset (Fin n)).powersetCard k with hK
  set 𝓐 := (K.powersetCard m).filter
    (fun F => n * #F ≤ (k + 1) * #(cobdSupport k F)) with h𝓐
  have hAmem : ∀ F ∈ 𝓐, (∀ s ∈ F, #s = k) ∧ F ⊆ K ∧ #F = m ∧
      n * m ≤ (k + 1) * #(cobdSupport k F) := fun F hF => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hF
    obtain ⟨h3, h4⟩ := Finset.mem_powersetCard.1 h1
    rw [h4] at h2
    exact ⟨fun s hs => (Finset.mem_powersetCard.1 (h3 hs)).2, h3, h4, h2⟩
  -- a dominating sequence for each set of faces
  have hdom : ∀ F, ∃ g : Fin t → Finset (Fin n), F ∈ 𝓐 → (∀ i, g i ∈ F) ∧
      (#(F \ univ.biUnion fun i => faceNbrs k (g i)) : ℝ) ≤
        ε * m + (∑ s ∈ F, #(privateVertices F s) : ℕ) / D := by
    intro F
    by_cases hF : F ∈ 𝓐
    · obtain ⟨h1, h2, h3, h4⟩ := hAmem F hF
      obtain ⟨g, h5, h6⟩ := exists_dominating h1 (Finset.card_pos.1 (by omega)) hkn hε0 (t := t)
        (by rw [h3, Fintype.card_fin]; exact ht1)
      rw [h3, Fintype.card_fin] at h6
      exact ⟨g, fun _ => ⟨h5, h6⟩⟩
    · exact ⟨fun _ => ∅, fun h => absurd h hF⟩
  choose g hg using hdom
  let U : (Fin t → Finset (Fin n)) → Finset (Finset (Fin n)) :=
    fun h => univ.biUnion fun i => faceNbrs k (h i)
  -- the bound for one set of faces
  set c : ℝ := 1 / (2 * (k + 1)) with hc
  set x : ℝ := Real.exp (-((k - 1) * Real.log n)) with hx
  set B : ℝ := Real.exp (m * k ^ 2 - m * (c * Real.log n)) with hB
  have key : ∀ F ∈ 𝓐, (1 - p) ^ #(cobdSupport k F) ≤ B * x ^ #(F \ U (g F)) := by
    intro F hF
    obtain ⟨h1, h2, h3, h4⟩ := hAmem F hF
    obtain ⟨-, h5⟩ := hg F hF
    set b : ℝ := ((#(cobdSupport k F) : ℕ) : ℝ) with hb
    set j : ℝ := ((#(F \ U (g F)) : ℕ) : ℝ) with hj
    set β : ℝ := ((∑ s ∈ F, #(privateVertices F s) : ℕ) : ℝ) with hβ
    have h6 : β ≤ b := by
      simp only [hβ, hb]
      exact_mod_cast sum_card_privateVertices_le h1
    have h7 : β ≤ m * D := by
      have h8 : ∑ s ∈ F, #(privateVertices F s) ≤ #F • (n - k) :=
        Finset.sum_le_card_nsmul _ _ _ fun s hs => by
          simpa using card_privateVertices_le (F := F) (h1 s hs)
      rw [h3, smul_eq_mul] at h8
      have h9 : ((n - k : ℕ) : ℝ) = D := Nat.cast_sub (by omega)
      rw [← h9]
      simp only [hβ]
      exact_mod_cast h8
    have h8 : (n : ℝ) * m ≤ (k + 1) * b := by simp only [hb]; exact_mod_cast h4
    have h9 : j ≤ ε * m + b / n + m * k / n := by
      have h10 : β / D ≤ β / n + m * k / n := by
        have h11 : β / D = β / n + β * k / (n * D) := by
          have : (n : ℝ) = D + k := by rw [hD]; ring
          rw [this]; field_simp
        have h13 : β * k / (n * D) ≤ m * k / n := by
          rw [div_le_div_iff₀ (mul_pos hn0 hD0) hn0]
          calc β * k * n ≤ m * D * k * n := by gcongr
            _ = m * k * (n * D) := by ring
        linarith
      have h11 : β / n ≤ b / n := by gcongr
      have h12 : j ≤ ε * m + β / D := h5
      linarith
    refine (one_sub_pow_le_exp hp1 _).trans ?_
    rw [hB, hx, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have h10 : k * Real.log n * (b / n) ≤ p * b := by
      have : k * Real.log n / n ≤ p := by rw [div_le_iff₀ hn0]; linarith
      calc k * Real.log n * (b / n) = k * Real.log n / n * b := by ring
        _ ≤ p * b := by gcongr
    have h11 : (m : ℝ) / (k + 1) ≤ b / n := by
      rw [div_le_div_iff₀ (by positivity) hn0]; linarith
    have hk0 : (0 : ℝ) ≤ k - 1 := by linarith
    have h12 : (k - 1) * Real.log n * j ≤
        (k - 1) * Real.log n * (ε * m + b / n + m * k / n) := by gcongr
    have h13 : (k - 1) * Real.log n * (m * k / n) ≤ m * k ^ 2 := by
      have h14 : Real.log n / n ≤ 1 := (div_le_one hn0).2 hlogn
      calc (k - 1) * Real.log n * (m * k / n) = (k - 1) * (m * k) * (Real.log n / n) := by ring
        _ ≤ (k - 1) * (m * k) * 1 := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg hm0.le (Nat.cast_nonneg (α := ℝ) k)]
    have h15 : (k - 1) * ε + c ≤ 1 / (k + 1) := by
      rw [hε, hc]
      have h16 : 1 / ((k : ℝ) + 1) - (k - 1) * (1 / (2 * k ^ 2)) - 1 / (2 * (k + 1)) =
          1 / (2 * k ^ 2 * (k + 1)) := by field_simp; ring
      have h17 : (0 : ℝ) < 1 / (2 * k ^ 2 * (k + 1)) := by positivity
      linarith
    have h16 : m * Real.log n * ((k - 1) * ε + c) ≤ m * Real.log n * (1 / (k + 1)) := by gcongr
    have h17 : Real.log n * (m / (k + 1)) ≤ Real.log n * (b / n) := by gcongr
    have h18 : m * Real.log n * (1 / ((k : ℝ) + 1)) = Real.log n * (m / (k + 1)) := by ring
    linarith
  -- the sum over the sets of faces with a given sequence
  have hfib : ∀ h : Fin t → Finset (Fin n), (∀ i, #(h i) = k) →
      ∑ F ∈ 𝓐.filter (fun F => g F = h), (1 - p) ^ #(cobdSupport k F) ≤
        B * (Real.exp (k * A * m) * ((2 * k) ^ m * Real.exp m)) := by
    intro h hh
    have hU : (#(U h) : ℝ) ≤ k * A * m := by
      have h1 : #(U h) ≤ t * (n * k) := by
        refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_card_nsmul _ _ (n * k) fun i _ => ?_).trans ?_
        · simpa using card_faceNbrs_le (hh i)
        · simp
      calc (#(U h) : ℝ) ≤ t * (n * k) := by exact_mod_cast h1
        _ = k * (t * n) := by ring
        _ ≤ k * (A * m) := by gcongr
        _ = _ := by ring
    calc _ ≤ ∑ F ∈ 𝓐.filter (fun F => g F = h), B * x ^ #(F \ U h) := by
          refine Finset.sum_le_sum fun F hF => ?_
          obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hF
          exact key F h1
      _ = ∑ q ∈ (𝓐.filter (fun F => g F = h)).image (fun F => (F ∩ U h, F \ U h)),
            B * x ^ #q.2 := by
          rw [Finset.sum_image]
          intro F _ F' _ h1
          rw [Prod.mk.injEq] at h1
          rw [← Finset.sdiff_union_inter F (U h), h1.1, h1.2, Finset.sdiff_union_inter]
      _ ≤ ∑ q ∈ (U h).powerset ×ˢ K.powerset.filter (fun R => #R ≤ m), B * x ^ #q.2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun _ _ _ => by positivity
          obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hq
          obtain ⟨-, h2, h3, -⟩ := hAmem F (Finset.mem_filter.1 hF).1
          refine Finset.mem_product.2 ⟨Finset.mem_powerset.2 Finset.inter_subset_right,
            Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.sdiff_subset.trans h2), ?_⟩⟩
          exact h3 ▸ Finset.card_le_card Finset.sdiff_subset
      _ = B * (2 ^ #(U h) * ∑ R ∈ K.powerset.filter (fun R => #R ≤ m), x ^ #R) := by
          rw [Finset.sum_product]
          dsimp only
          rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul,
            ← Finset.mul_sum]
          push_cast
          ring
      _ ≤ _ := by
          have h1 : (2 : ℝ) ^ #(U h) ≤ Real.exp (k * A * m) := by
            calc (2 : ℝ) ^ #(U h) ≤ Real.exp 1 ^ #(U h) := by
                  gcongr
                  linarith [Real.add_one_le_exp (1 : ℝ)]
              _ = Real.exp (#(U h)) := by rw [← Real.exp_nat_mul, mul_one]
              _ ≤ _ := Real.exp_le_exp.2 hU
          have h2 : x * #K ≤ 2 * k * m := by
            refine le_trans ?_ hnm'
            have h3 : (#K : ℝ) ≤ (n : ℝ) ^ k := by
              rw [hK, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
              exact_mod_cast Nat.choose_le_pow n k
            calc x * #K ≤ x * (n : ℝ) ^ k := by gcongr
              _ = Real.exp (Real.log n) := by
                  rw [hx, ← Real.exp_log hn0, ← Real.exp_nat_mul, ← Real.exp_add,
                    Real.log_exp]
                  ring_nf
              _ = n := Real.exp_log hn0
          have h3 := sum_powerset_pow_le K m (Real.exp_pos _).le (by linarith : (1 : ℝ) ≤ 2 * k) h2
          refine mul_le_mul_of_nonneg_left (mul_le_mul h1 h3 ?_ (Real.exp_pos _).le) (by positivity)
          exact Finset.sum_nonneg fun _ _ => pow_nonneg (Real.exp_pos _).le _
  -- the number of sequences
  have hseq : (#(Fintype.piFinset fun _ : Fin t => K) : ℝ) ≤ Real.exp (k * A * m) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hK,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    calc (((n.choose k) ^ t : ℕ) : ℝ) ≤ ((n : ℝ) ^ k) ^ t := by
          push_cast
          gcongr
          exact_mod_cast Nat.choose_le_pow n k
      _ = Real.exp (k * (t * Real.log n)) := by
          rw [← pow_mul, ← Real.exp_log hn0, ← Real.exp_nat_mul, Real.log_exp]
          push_cast
          ring_nf
      _ ≤ _ := by
          rw [Real.exp_le_exp, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hlogn (Nat.cast_nonneg t)).trans ht2) (Nat.cast_nonneg k)
  have hmaps : ∀ F ∈ 𝓐, g F ∈ Fintype.piFinset fun _ : Fin t => K := fun F hF =>
    Fintype.mem_piFinset.2 fun i => (hAmem F hF).2.1 ((hg F hF).1 i)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc _ ≤ ∑ _h ∈ Fintype.piFinset fun _ : Fin t => K,
        B * (Real.exp (k * A * m) * ((2 * k) ^ m * Real.exp m)) :=
        Finset.sum_le_sum fun h hh => hfib h fun i =>
          (Finset.mem_powersetCard.1 (Fintype.mem_piFinset.1 hh i)).2
    _ ≤ Real.exp (k * A * m) * (B * (Real.exp (k * A * m) * ((2 * k) ^ m * Real.exp m))) := by
        rw [Finset.sum_const, nsmul_eq_mul]; gcongr
    _ = _ := by
        have h1 : Real.exp (k ^ 2 + 2 * k * A + 1) ^ m *
            Real.exp (-(Real.log n / (2 * (k + 1)))) ^ m =
            Real.exp (k * A * m) * B * Real.exp (k * A * m) * Real.exp m := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, hB, ← Real.exp_add, ← Real.exp_add,
            ← Real.exp_add, ← Real.exp_add, hc]
          ring_nf
        have h2 : ∀ a b q : ℝ, (a * b * q) ^ m = a ^ m * q ^ m * b ^ m := fun a b q => by
          rw [mul_pow, mul_pow]; ring
        rw [h2, h1]
        ring

/-! ### The theorem -/

/-- **Homological connectivity of random complexes, upper part, with an error term** (R. Meshulam
and N. Wallach, arXiv:math/0609773, for the coefficients `ℤ/2`). For every `k ≥ 1` there is a
constant `C` such that for all `n ≥ 6 k` and all `p ≥ k log n / n` the cohomology of the random
complex `Y_k(n, p)` in degree `k - 1` with coefficients `ℤ/2` does not vanish with probability at
most `C (exp(-(n p - k log n) / 3) + n^(-1 / (2k + 2)))`. -/
theorem exists_real_not_vanishes_le (hk : 1 ≤ k) : ∃ C > (0 : ℝ), ∀ n : ℕ, 6 * k ≤ n →
    ∀ p : unitInterval, k * Real.log n ≤ n * p →
      (linialMeshulam (Fin n) k p).real {Y | ¬ CohomologyVanishes (lmComplex k Y) k} ≤
        C * (Real.exp (-(n * p - k * Real.log n) / 3) + (n : ℝ) ^ (-(1 / (2 * (k + 1)) : ℝ))) := by
  obtain ⟨C₂, hC₂, hlarge⟩ := sum_large_le hk
  set C₁ : ℝ := Real.exp (k ^ 2 + k + 1) with hC₁
  have hC₁0 : 0 < C₁ := Real.exp_pos _
  refine ⟨2 * max C₁ C₂, by positivity, fun n hn p hp => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set q₁ : ℝ := Real.exp (-(n * p - k * Real.log n) / 3) with hq₁
  have hq₂ : (n : ℝ) ^ (-(1 / (2 * (k + 1)) : ℝ)) = Real.exp (-(Real.log n / (2 * (k + 1)))) := by
    rw [Real.rpow_def_of_pos hn0]; ring_nf
  rw [hq₂]
  set q₂ : ℝ := Real.exp (-(Real.log n / (2 * (k + 1))))
  have hq₁0 : 0 < q₁ := Real.exp_pos _
  have hq₂0 : 0 < q₂ := Real.exp_pos _
  set Q : ℝ := max C₁ C₂ * (q₁ + q₂) with hQ
  have hQ0 : 0 < Q := by positivity
  rcases le_total (1 / 2) Q with hQ1 | hQ1
  · refine measureReal_le_one.trans ?_
    rw [mul_assoc]
    linarith
  -- the sum over the number `m` of faces
  set K := (univ : Finset (Fin n)).powersetCard k with hK
  have hterm : ∀ m, 1 ≤ m → ∑ F ∈ (K.powersetCard m).filter
      (fun F => n * #F ≤ (k + 1) * #(cobdSupport k F)), (1 - p : ℝ) ^ #(cobdSupport k F) ≤
        Q ^ m := by
    intro m hm
    have hp1 : (0 : ℝ) ≤ 1 - p := by linarith [p.2.2]
    rcases le_total (2 * k * m) n with h | h
    · calc _ ≤ ∑ F ∈ K.powersetCard m, (1 - p : ℝ) ^ #(cobdSupport k F) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => by positivity
        _ ≤ (C₁ * q₁) ^ m := sum_small_le hk hn hm h p.2.2 hp
        _ ≤ Q ^ m := by
            refine pow_le_pow_left₀ (by positivity) ?_ m
            exact mul_le_mul (le_max_left _ _) (by linarith) hq₁0.le (by positivity)
    · refine (hlarge n m hn h p p.2.2 hp).trans ?_
      change (C₂ * q₂) ^ m ≤ _
      refine pow_le_pow_left₀ (by positivity) ?_ m
      exact mul_le_mul (le_max_right _ _) (by linarith) hq₂0.le (by positivity)
  have hmaps : ∀ F ∈ K.powerset.filter
      (fun F => F.Nonempty ∧ Fintype.card (Fin n) * #F ≤ (k + 1) * #(cobdSupport k F)),
        #F ∈ Finset.Icc 1 #K := fun F hF => by
    obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hF
    exact Finset.mem_Icc.2 ⟨h2.card_pos, Finset.card_le_card (Finset.mem_powerset.1 h1)⟩
  calc _ ≤ _ := linialMeshulam_real_not_vanishes_le p
    _ ≤ ∑ m ∈ Finset.Icc 1 #K, Q ^ m := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_le_sum fun m hm => ?_
        refine le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl))
          (hterm m (Finset.mem_Icc.1 hm).1)
        ext F
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.mem_powerset, Fintype.card_fin]
        constructor
        · rintro ⟨⟨h1, -, h2⟩, h3⟩
          exact ⟨⟨h1, h3⟩, h2⟩
        · rintro ⟨⟨h1, h3⟩, h2⟩
          exact ⟨⟨h1, Finset.card_pos.1 (h3 ▸ (Finset.mem_Icc.1 hm).1), h2⟩, h3⟩
    _ ≤ 2 * Q := by
        have h1 : ∑ m ∈ Finset.Icc 1 #K, Q ^ m = Q * ∑ m ∈ Finset.range #K, Q ^ m := by
          rw [Finset.mul_sum, Finset.range_eq_Ico, Finset.sum_Ico_eq_sum_range,
            ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr (by simp) fun i _ => ?_
          rw [zero_add, ← pow_succ']
          ring_nf
        have h2 : ∑ m ∈ Finset.range #K, Q ^ m ≤ 2 := by
          have h3 := geom_sum_mul Q #K
          have h4 : 0 ≤ Q ^ #K := by positivity
          have h5 : 0 ≤ ∑ m ∈ Finset.range #K, Q ^ m :=
            Finset.sum_nonneg fun _ _ => pow_nonneg hQ0.le _
          nlinarith
        rw [h1]
        nlinarith
    _ = _ := by rw [hQ]; ring

/-- **Homological connectivity of random complexes, upper part** (R. Meshulam and N. Wallach,
arXiv:math/0609773, Theorem 1.1, for the coefficients `ℤ/2`; N. Linial and R. Meshulam for `k = 2`,
P. Erdős and A. Rényi for `k = 1`). If `n p_n - k log n → ∞`, then the cohomology of the random
complex `Y_k(n, p_n)` in degree `k - 1` vanishes with probability tending to `1`. -/
theorem tendsto_real_vanishes (hk : 1 ≤ k) {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ => n * (p n : ℝ) - k * Real.log n) atTop atTop) :
    Tendsto (fun n => (linialMeshulam (Fin n) k (p n)).real
      {Y | CohomologyVanishes (lmComplex k Y) k}) atTop (𝓝 1) := by
  obtain ⟨C, hC, h⟩ := exists_real_not_vanishes_le hk
  have h1 : Tendsto (fun n : ℕ => C * (Real.exp (-(n * (p n : ℝ) - k * Real.log n) / 3) +
      (n : ℝ) ^ (-(1 / (2 * (k + 1)) : ℝ)))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => Real.exp (-(n * (p n : ℝ) - k * Real.log n) / 3)) atTop
        (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact (tendsto_neg_atTop_atBot.comp hp).atBot_div_const (by norm_num)
    have h3 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / (2 * (k + 1)) : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    simpa using (h2.add h3).const_mul C
  have h4 : Tendsto (fun n => (linialMeshulam (Fin n) k (p n)).real
      {Y | ¬ CohomologyVanishes (lmComplex k Y) k}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hp.eventually_ge_atTop 0, eventually_ge_atTop (6 * k)] with n h5 h6
    exact h n h6 (p n) (by linarith)
  have h5 : ∀ n, (linialMeshulam (Fin n) k (p n)).real {Y | CohomologyVanishes (lmComplex k Y) k} =
      1 - (linialMeshulam (Fin n) k (p n)).real
        {Y | ¬ CohomologyVanishes (lmComplex k Y) k} := fun n => by
    rw [← probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    congr 1
    ext Y
    simp
  simp_rw [h5]
  simpa using h4.const_sub 1

end TopComb.Expansion
