module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TopComb.TverbergCounts.Counts

/-!
# Exponential rates of the bounds for the number of Tverberg partitions

The numbers `β_r` and `β'_r` of arXiv:2610.32086 (Corollaries 1.6 and 1.10) and the asymptotic
estimates for them.

* `TopComb.TverbergCounts.IsDecomposition`: the decompositions `r = k q + s`, `q = p ^ α`;
* `TopComb.TverbergCounts.blockRate`: the number `β_r`;
* `TopComb.TverbergCounts.averagedRate`: the number `β'_r`;
* `TopComb.TverbergCounts.isMaxOn_averagedRateTerm`: the supremum in the definition of `β'_r` is
  attained at the positive root of a quadratic equation;
* `TopComb.TverbergCounts.pow_le_mul_choose`: the largest term of the binomial expansion;
* `TopComb.TverbergCounts.tendsto_choose_rpow_one_div`: the limit of
  `binom((a + b) (d + 1) + 1, a (d + 1)) ^ (1 / d)`;
* `TopComb.TverbergCounts.le_liminf_rpow_one_div`: a lower bound for the lower limit of `d`-th
  roots.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace TopComb.TverbergCounts

/-! ### Decompositions and rates -/

/-- The decomposition `r = k q + s` with a prime power `q = p ^ α`, `α ≥ 1`, `k ≥ 1` and `s ≥ 0`. -/
structure IsDecomposition (r p α k s : ℕ) : Prop where
  /-- The number `p` is a prime. -/
  prime : p.Prime
  /-- The exponent `α` is positive. -/
  one_le_exponent : 1 ≤ α
  /-- There is at least one block. -/
  one_le_blocks : 1 ≤ k
  /-- The sum of the numbers of labels in blocks and of fixed labels. -/
  eq : r = k * p ^ α + s

namespace IsDecomposition

variable {r p α k s : ℕ}

theorem two_le_pow (h : IsDecomposition r p α k s) : 2 ≤ p ^ α :=
  h.prime.two_le.trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 h.one_le_exponent) p)

theorem add_two_le (h : IsDecomposition r p α k s) : s + 2 ≤ r := by
  have := Nat.mul_le_mul h.one_le_blocks h.two_le_pow
  have := h.eq
  omega

theorem exponent_add_one_le (h : IsDecomposition r p α k s) : α + 1 ≤ p ^ α :=
  Nat.lt_pow_self h.prime.one_lt

theorem mem_range (h : IsDecomposition r p α k s) :
    (p, α, k, s) ∈ range (r + 1) ×ˢ range (r + 1) ×ˢ range (r + 1) ×ˢ range (r + 1) := by
  have h1 := Nat.mul_le_mul_right (p ^ α) h.one_le_blocks
  have h2 := Nat.mul_le_mul_left k (h.two_le_pow.trans' one_le_two)
  have h3 := Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 h.one_le_exponent) p
  have h4 := h.exponent_add_one_le
  have h5 := h.eq
  simp only [mem_product, Finset.mem_range]
  omega

/-- The decomposition `r = 1 · 2 + (r - 2)`. -/
theorem two (hr : 2 ≤ r) : IsDecomposition r 2 1 1 (r - 2) :=
  ⟨Nat.prime_two, le_rfl, le_rfl, by omega⟩

end IsDecomposition

/-- The number `β_r` of arXiv:2610.32086, Section 1: the maximum of `(q / (α + 1)) ^ ((r - 1 - 2 s)
/ 2)` over the decompositions `r = k q + s` with `q = p ^ α` a prime power, `k ≥ 1` and `s ≥ 0`. It
is a maximum by `isGreatest_blockRate`. -/
def blockRate (r : ℕ) : ℝ :=
  sSup {x | ∃ p α k s, IsDecomposition r p α k s ∧
    x = ((p : ℝ) ^ α / (α + 1)) ^ (((r : ℝ) - 1 - 2 * s) / 2)}

/-- The expression `(r - 1) ^ (r - 1) u ^ (r - 1 - s) / (s ^ s (r - 1 - s) ^ (r - 1 - s) (1 + 2 u +
t u ^ 2) ^ ((r - 1) / 2))` in the definition of `β'_r`, where `t = (α + 1) / q`. -/
def averagedRateTerm (r s : ℕ) (t u : ℝ) : ℝ :=
  ((r - 1 : ℕ) : ℝ) ^ (r - 1) * u ^ (r - 1 - s) /
    ((s : ℝ) ^ s * ((r - 1 - s : ℕ) : ℝ) ^ (r - 1 - s) *
      (1 + 2 * u + t * u ^ 2) ^ (((r : ℝ) - 1) / 2))

theorem averagedRateTerm_pos {r s : ℕ} {t u : ℝ} (ht : 0 < t) (hs : 1 ≤ s) (hsr : s + 2 ≤ r)
    (hu : 0 < u) : 0 < averagedRateTerm r s t u := by
  have h1 : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
  have h2 : (0 : ℝ) < ((r - 1 - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1 - s)
  have h3 : (0 : ℝ) < s := by exact_mod_cast hs
  rw [averagedRateTerm]
  positivity

/-- The number `β'_r` of arXiv:2610.32086, Section 1: the supremum of `averagedRateTerm` over all `u
> 0` and all decompositions `r = k q + s` with `q = p ^ α` a prime power, `k ≥ 1` and `s ≥ 1`. -/
def averagedRate (r : ℕ) : ℝ :=
  sSup {x | ∃ p α k s, IsDecomposition r p α k s ∧ 1 ≤ s ∧ ∃ u : ℝ, 0 < u ∧
    x = averagedRateTerm r s ((α + 1) / (p : ℝ) ^ α) u}

theorem isGreatest_blockRate {r : ℕ} (hr : 2 ≤ r) :
    IsGreatest {x | ∃ p α k s, IsDecomposition r p α k s ∧
      x = ((p : ℝ) ^ α / (α + 1)) ^ (((r : ℝ) - 1 - 2 * s) / 2)} (blockRate r) := by
  refine (?_ : Set.Nonempty _).csSup_mem ?_ |> fun h => ⟨h, fun x hx => le_csSup ?_ hx⟩
  · exact ⟨_, 2, 1, 1, r - 2, .two hr, rfl⟩
  all_goals
    have hfin : {x : ℝ | ∃ p α k s, IsDecomposition r p α k s ∧
      x = ((p : ℝ) ^ α / (α + 1)) ^ (((r : ℝ) - 1 - 2 * s) / 2)}.Finite := by
      refine (Set.toFinite ((fun x : ℕ × ℕ × ℕ × ℕ => ((x.1 : ℝ) ^ x.2.1 / (x.2.1 + 1)) ^
        (((r : ℝ) - 1 - 2 * x.2.2.2) / 2)) '' (range (r + 1) ×ˢ range (r + 1) ×ˢ range (r + 1) ×ˢ
          range (r + 1) : Finset (ℕ × ℕ × ℕ × ℕ)))).subset ?_
      rintro x ⟨p, α, k, s, h, rfl⟩
      exact ⟨(p, α, k, s), h.mem_range, rfl⟩
  · exact hfin
  · exact hfin.bddAbove

/-! ### The supremum over `u` -/

section Root

variable {r s : ℕ} {t : ℝ}

/-- The quadratic equation for the maximum has exactly one positive root. -/
theorem existsUnique_pos_root (ht : 0 < t) (hs : 1 ≤ s) (hsr : s + 2 ≤ r) :
    ∃! u : ℝ, 0 < u ∧ t * s * u ^ 2 - ((r : ℝ) - 1 - 2 * s) * u - ((r : ℝ) - 1 - s) = 0 := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsr' : (s : ℝ) + 2 ≤ r := by exact_mod_cast hsr
  have hA : 0 < t * s := by positivity
  have hC : 0 < (r : ℝ) - 1 - s := by linarith
  generalize (r : ℝ) - 1 - s = C at hC
  generalize (r : ℝ) - 1 - 2 * s = B
  generalize t * s = A at hA
  have hAC : 0 < A * C := by positivity
  have h0 : 0 ≤ B ^ 2 + 4 * (A * C) := by positivity
  have hsq := Real.sq_sqrt h0
  set w := √(B ^ 2 + 4 * (A * C)) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hwB : 0 < B + w := by
    by_contra hcon
    nlinarith
  refine ⟨(B + w) / (2 * A), ⟨by positivity, ?_⟩, ?_⟩
  · field_simp
    linear_combination hsq
  · rintro v ⟨hv, hv'⟩
    rw [eq_div_iff (by positivity)]
    have h1 : (2 * A * v - B - w) * (2 * A * v - B + w) = 0 := by
      linear_combination 4 * A * hv' - hsq
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · exfalso
      have h2 : A * v ^ 2 = B * v + C := by linarith
      have h3 : 2 * A * v * v = (B - w) * v := by rw [show 2 * A * v = B - w by linarith]
      nlinarith

/-- **The supremum in the definition of `β'_r` is attained** at the positive root `u₀` of the
equation `t s u ^ 2 - (r - 1 - 2 s) u - (r - 1 - s) = 0` (Section 1 of arXiv:2610.32086). -/
theorem isMaxOn_averagedRateTerm (ht : 0 < t) (hsr : s + 2 ≤ r) {u₀ : ℝ} (hu₀ : 0 < u₀)
    (h : t * s * u₀ ^ 2 - ((r : ℝ) - 1 - 2 * s) * u₀ - ((r : ℝ) - 1 - s) = 0) :
    IsMaxOn (averagedRateTerm r s t) (Set.Ioi 0) u₀ := by
  intro u hu
  have hu : 0 < u := hu
  have hsr' : (s : ℝ) + 2 ≤ r := by exact_mod_cast hsr
  have hr1 : 0 < (r : ℝ) - 1 := by linarith [s.cast_nonneg (α := ℝ)]
  set P : ℝ → ℝ := fun u => 1 + 2 * u + t * u ^ 2 with hP
  have hP0 : 0 < P u₀ := by positivity
  have hPu : 0 < P u := by positivity
  have hcast : ((r - 1 - s : ℕ) : ℝ) = (r : ℝ) - 1 - s := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have key : (u / u₀) ^ (2 * ((r : ℝ) - 1 - s) / (r - 1)) ≤ P u / P u₀ := by
    have h1 := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1 / P u₀) (w₂ := 2 * u₀ / P u₀)
      (w₃ := t * u₀ ^ 2 / P u₀) (p₁ := 1) (p₂ := u / u₀) (p₃ := (u / u₀) ^ (2 : ℝ))
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by rw [← add_div, ← add_div]; exact div_self hP0.ne')
    rw [Real.one_rpow, one_mul, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
      at h1
    convert h1 using 2
    · field_simp
      simp only [hP]
      linear_combination -h
    · rw [Real.rpow_two]
      field_simp
      simp only [hP]
      ring
  have h2 := Real.rpow_le_rpow (by positivity) key (show 0 ≤ ((r : ℝ) - 1) / 2 by positivity)
  rw [← Real.rpow_mul (by positivity),
    show 2 * ((r : ℝ) - 1 - s) / (r - 1) * ((r - 1) / 2) = ((r - 1 - s : ℕ) : ℝ) by
      rw [hcast]; field_simp, Real.rpow_natCast, Real.div_rpow hPu.le hP0.le, div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)] at h2
  have hD : (0 : ℝ) < (s : ℝ) ^ s * ((r - 1 - s : ℕ) : ℝ) ^ (r - 1 - s) := by
    have h1 : 0 < r - 1 - s := by omega
    have h2 : (0 : ℝ) < (s : ℝ) ^ s := by
      rcases s.eq_zero_or_pos with rfl | hs <;> [simp; positivity]
    positivity
  change _ * _ / (_ * P u ^ _) ≤ _ * _ / (_ * P u₀ ^ _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ = (((r - 1 : ℕ) : ℝ) ^ (r - 1) * ((s : ℝ) ^ s * ((r - 1 - s : ℕ) : ℝ) ^ (r - 1 - s))) *
        (u ^ (r - 1 - s) * P u₀ ^ (((r : ℝ) - 1) / 2)) := by ring
    _ ≤ (((r - 1 : ℕ) : ℝ) ^ (r - 1) * ((s : ℝ) ^ s * ((r - 1 - s : ℕ) : ℝ) ^ (r - 1 - s))) *
        (P u ^ (((r : ℝ) - 1) / 2) * u₀ ^ (r - 1 - s)) := by gcongr
    _ = _ := by ring

end Root

/-- The number `β'_r` is attained for a decomposition and a number `u > 0`. -/
theorem isGreatest_averagedRate {r : ℕ} (hr : 3 ≤ r) :
    IsGreatest {x | ∃ p α k s, IsDecomposition r p α k s ∧ 1 ≤ s ∧ ∃ u : ℝ, 0 < u ∧
      x = averagedRateTerm r s ((α + 1) / (p : ℝ) ^ α) u} (averagedRate r) := by
  set A := {x | ∃ p α k s, IsDecomposition r p α k s ∧ 1 ≤ s ∧ ∃ u : ℝ, 0 < u ∧
      x = averagedRateTerm r s ((α + 1) / (p : ℝ) ^ α) u}
  suffices ∃ x, IsGreatest A x by
    obtain ⟨x, hx⟩ := this
    rwa [averagedRate, hx.csSup_eq]
  have hroot (p α k s) (h : IsDecomposition r p α k s) (hs : 1 ≤ s) : ∃ u₀ : ℝ, 0 < u₀ ∧
      IsMaxOn (averagedRateTerm r s ((α + 1) / (p : ℝ) ^ α)) (Set.Ioi 0) u₀ := by
    have hp : (0 : ℝ) < p := by exact_mod_cast h.prime.pos
    have ht : 0 < ((α : ℝ) + 1) / (p : ℝ) ^ α := by positivity
    obtain ⟨u₀, ⟨h0, h1⟩, -⟩ := existsUnique_pos_root ht hs h.add_two_le
    exact ⟨u₀, h0, isMaxOn_averagedRateTerm ht h.add_two_le h0 h1⟩
  choose! v hv0 hv using hroot
  let D : Set (ℕ × ℕ × ℕ × ℕ) := {x | IsDecomposition r x.1 x.2.1 x.2.2.1 x.2.2.2 ∧ 1 ≤ x.2.2.2}
  have hD : D.Finite := (Set.toFinite _).subset fun x hx => mem_coe.2 hx.1.mem_range
  have hne : D.Nonempty := ⟨(2, 1, 1, r - 2), .two (by omega), by change 1 ≤ r - 2; omega⟩
  obtain ⟨⟨p, α, k, s⟩, ⟨h, hs⟩, hmax⟩ := Set.exists_max_image D (fun x =>
    averagedRateTerm r x.2.2.2 ((x.2.1 + 1) / (x.1 : ℝ) ^ x.2.1) (v x.1 x.2.1 x.2.2.1 x.2.2.2))
    hD hne
  refine ⟨_, ⟨p, α, k, s, h, hs, _, hv0 p α k s h hs, rfl⟩, ?_⟩
  rintro x ⟨p', α', k', s', h', hs', u, hu, rfl⟩
  exact (hv p' α' k' s' h' hs' hu).trans (hmax (p', α', k', s') ⟨h', hs'⟩)

/-! ### The largest term of the binomial expansion -/

/-- The term with the index `a m` is the largest one in the binomial expansion of
`(a + b) ^ ((a + b) m)`. -/
theorem choose_mul_pow_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (m i : ℕ) (hi : i ≤ (a + b) * m) :
    ((a + b) * m).choose i * a ^ i * b ^ ((a + b) * m - i) ≤
      ((a + b) * m).choose (a * m) * a ^ (a * m) * b ^ (b * m) := by
  set n := (a + b) * m with hn
  have hn' : n = a * m + b * m := by rw [hn, add_mul]
  let T (i : ℕ) : ℕ := n.choose i * a ^ i * b ^ (n - i)
  have hstep (i : ℕ) (hi : i < n) : T (i + 1) * ((i + 1) * b) = T i * ((n - i) * a) := by
    have h1 := Nat.choose_succ_right_eq n i
    have h2 : b ^ (n - i) = b ^ (n - (i + 1)) * b := by
      rw [← pow_succ]
      congr 1
      omega
    simp only [T]
    rw [h2, pow_succ]
    linear_combination (a ^ i * a * b ^ (n - (i + 1)) * b) * h1
  have hup (i : ℕ) (hi : i < a * m) : T i ≤ T (i + 1) := by
    have h1 : (i + 1) * b ≤ (n - i) * a := by
      calc (i + 1) * b ≤ (a * m) * b := Nat.mul_le_mul_right _ hi
        _ = (b * m) * a := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    refine Nat.le_of_mul_le_mul_right ((hstep i (by omega)).symm.trans_le
      (Nat.mul_le_mul_left _ h1)) (Nat.mul_pos (by omega) ha)
  have hdown (i : ℕ) (h1 : a * m ≤ i) (h2 : i < n) : T (i + 1) ≤ T i := by
    have h3 : (n - i) * a ≤ (i + 1) * b := by
      calc (n - i) * a ≤ (b * m) * a := Nat.mul_le_mul_right _ (by omega)
        _ = (a * m) * b := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    refine Nat.le_of_mul_le_mul_right ((hstep i h2).trans_le
      (Nat.mul_le_mul_left _ h3)) (Nat.mul_pos (by omega) hb)
  have hT : T i ≤ T (a * m) := by
    rcases le_total i (a * m) with h | h
    · refine Nat.decreasingInduction (motive := fun j _ => T j ≤ T (a * m))
        (fun j hj ih => (hup j hj).trans ih) le_rfl h
    · induction i, h using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih => exact (hdown j hj (by omega)).trans (ih (by omega))
  have : n - a * m = b * m := by omega
  simpa only [T, this] using hT

/-- A lower bound for a binomial coefficient by the largest term of the binomial expansion. -/
theorem pow_le_mul_choose {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    ((a + b) ^ (a + b)) ^ m ≤
      ((a + b) * m + 1) * ((a + b) * m).choose (a * m) * (a ^ a * b ^ b) ^ m := by
  rw [← pow_mul, add_pow a b ((a + b) * m)]
  refine (sum_le_card_nsmul _ _ (((a + b) * m).choose (a * m) * a ^ (a * m) * b ^ (b * m))
    fun i hi => ?_).trans_eq ?_
  · have := choose_mul_pow_le ha hb m i (by simpa [Nat.lt_succ_iff] using hi)
    linarith
  · rw [card_range, smul_eq_mul, mul_pow, ← pow_mul, ← pow_mul]
    ring

/-! ### Roots -/

/-- The `d`-th roots of `C E ^ (d + 1) / d` converge to `E`. -/
theorem tendsto_rpow_one_div_div {C E : ℝ} (hC : 0 < C) (hE : 0 < E) :
    Tendsto (fun d : ℕ => (C * E ^ (d + 1) / d) ^ (1 / (d : ℝ))) atTop (𝓝 E) := by
  have h0 : Tendsto (fun d : ℕ => 1 / (d : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h1 : Tendsto (fun d : ℕ => (C * E) ^ (1 / (d : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := C * E)).rpow h0 (.inl (by positivity))
  have h2 : Tendsto (fun d : ℕ => (d : ℝ) ^ (1 / (d : ℝ))) atTop (𝓝 1) :=
    tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
  have h3 := (h1.mul_const E).div h2 one_ne_zero
  rw [one_mul, div_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Pi.div_apply, Real.div_rpow (by positivity) hd'.le]
  congr 1
  rw [pow_succ', ← mul_assoc, Real.mul_rpow (x := C * E) (by positivity) (by positivity), one_div,
    Real.pow_rpow_inv_natCast hE.le hd.ne']

/-- If `x_d ≥ C E ^ (d + 1) / d` for `d ≥ 1` with constants `C, E > 0`, and the `d`-th roots of
`x_d` are bounded, then `E ≤ liminf x_d ^ (1 / d)`. -/
theorem le_liminf_rpow_one_div {x : ℕ → ℝ} {C E : ℝ} (hC : 0 < C) (hE : 0 < E)
    (h : ∀ d : ℕ, 1 ≤ d → C * E ^ (d + 1) / d ≤ x d)
    (hb : IsBoundedUnder (· ≤ ·) atTop fun d : ℕ => x d ^ (1 / (d : ℝ))) :
    E ≤ liminf (fun d : ℕ => x d ^ (1 / (d : ℝ))) atTop := by
  have h1 := tendsto_rpow_one_div_div hC hE
  rw [← h1.liminf_eq]
  refine liminf_le_liminf ?_ h1.isBoundedUnder_ge hb.isCoboundedUnder_ge
  filter_upwards [eventually_ge_atTop 1] with d hd
  exact Real.rpow_le_rpow (by positivity) (h d hd) (by positivity)

/-- **The rate of the binomial coefficients** in Corollary 1.10 of arXiv:2610.32086: the limit of
`binom((a + b) (d + 1) + 1, a (d + 1)) ^ (1 / d)` is `(a + b) ^ (a + b) / (a ^ a b ^ b)`. -/
theorem tendsto_choose_rpow_one_div {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun d : ℕ => (((a + b) * (d + 1) + 1).choose (a * (d + 1)) : ℝ) ^ (1 / (d : ℝ))) atTop
      (𝓝 (((a : ℝ) + b) ^ (a + b) / ((a : ℝ) ^ a * (b : ℝ) ^ b))) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set K : ℝ := ((a : ℝ) + b) ^ (a + b) / ((a : ℝ) ^ a * (b : ℝ) ^ b) with hK
  have hK0 : 0 < K := by positivity
  have h1 := tendsto_rpow_one_div_div (C := 1 / (2 * (a + b + 1))) (by positivity) hK0
  have h2 : Tendsto (fun d : ℕ => ((a + b) / b * K ^ (d + 1)) ^ (1 / (d : ℝ))) atTop (𝓝 K) := by
    have h3 : Tendsto (fun d : ℕ => (d : ℝ) ^ (1 / (d : ℝ))) atTop (𝓝 1) :=
      tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
    have h4 := (tendsto_rpow_one_div_div (C := (a + b) / b) (by positivity) hK0).mul h3
    rw [mul_one] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_cancel₀ _ hd'.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have h3 : (((a : ℝ) + b) ^ (a + b)) ^ (d + 1) ≤ ((a + b) * (d + 1) + 1) *
        ((a + b) * (d + 1)).choose (a * (d + 1)) * ((a : ℝ) ^ a * (b : ℝ) ^ b) ^ (d + 1) := by
      exact_mod_cast pow_le_mul_choose ha hb (d + 1)
    have h4 : (((a + b) * (d + 1)).choose (a * (d + 1)) : ℝ) ≤
        ((a + b) * (d + 1) + 1).choose (a * (d + 1)) := by
      exact_mod_cast Nat.choose_le_succ _ _
    rw [hK, div_pow, div_le_iff₀ (by positivity), div_mul_eq_mul_div, one_mul,
      div_div, div_le_iff₀ (by positivity)]
    refine h3.trans ?_
    calc _ ≤ (2 * (a + b + 1) * d) * (((a + b) * (d + 1) + 1).choose (a * (d + 1)) : ℝ) *
          ((a : ℝ) ^ a * (b : ℝ) ^ b) ^ (d + 1) := by
          gcongr
          nlinarith
      _ = _ := by ring
  · filter_upwards with d
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have h3 : ((a + b) * (d + 1) + 1).choose (a * (d + 1)) * a ^ (a * (d + 1)) *
        b ^ (b * (d + 1) + 1) ≤ (a + b) ^ ((a + b) * (d + 1) + 1) := by
      rw [add_pow a b ((a + b) * (d + 1) + 1)]
      have h5 : a * (d + 1) ∈ range ((a + b) * (d + 1) + 1 + 1) := by
        rw [Finset.mem_range, add_mul]
        omega
      refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => Nat.zero_le _) h5)
      rw [show (a + b) * (d + 1) + 1 - a * (d + 1) = b * (d + 1) + 1 by rw [add_mul]; omega,
        Nat.cast_id]
      ring
    have h4 : (((a + b) * (d + 1) + 1).choose (a * (d + 1)) : ℝ) * (a : ℝ) ^ (a * (d + 1)) *
        (b : ℝ) ^ (b * (d + 1) + 1) ≤ ((a : ℝ) + b) ^ ((a + b) * (d + 1) + 1) := by
      exact_mod_cast h3
    rw [hK, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, div_mul_div_comm,
      le_div_iff₀ (by positivity)]
    calc _ = _ := by ring
      _ ≤ _ := h4
      _ = _ := by ring

end TopComb.TverbergCounts
