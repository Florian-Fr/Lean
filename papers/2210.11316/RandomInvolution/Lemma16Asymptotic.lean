module

public import RandomInvolution.Lemma16
public import RandomInvolution.LinkLaw
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma 16 of arXiv:2210.11316

**Lemma 16.** Fix `d ≥ 1` and `α < 1/d`. With overwhelming probability, for `k + ℓ = 2d + 1`
the graph `H ∼ H(n − (2d + 1), n^{-kα}(1 − n^{-α})^ℓ, n^{-ℓα}(1 − n^{-α})^k, n^{-α})` is nonempty,
and for `k + ℓ = 2d` the graph `H ∼ H(n − 2d, n^{-kα}(1 − n^{-α})^ℓ, n^{-ℓα}(1 − n^{-α})^k, n^{-α})`
is connected.

* `lemma_16_nonempty_uniform`, `lemma_16_connected_uniform`: the failure probabilities are at most
  `exp (-n^{1-dα}/8)`, resp. `8 n² exp (-(log 2 / 32) n^{1-dα})`, for all large `n`, uniformly over
  the ground sets `W` with `n − (2d + 1)`, resp. `n − 2d`, elements;
* `lemma_16`: the statement of the paper, both parts as superpolynomially small failure
  probabilities on the ground sets `Fin (n − (2d + 1))`, `Fin (n − 2d)` (`SuperPolySmall`, i.e.
  "with overwhelming probability").

The edge probability is `pw α n = n^{-α}`; `H(m, p_A, p_B, q)` is
`auxMeasure W p_A p_B q q (1 − q)`.
We assume `0 < α` (the paper's range is `1/(d+1) < α < 1/d`; only `0 < α < 1/d` is used).
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace RandomInvolution

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Finset Filter
  TopComb.RandomGraph

/-- The parameters `p_A = p^k (1 - p)^ℓ`, `p_B = p^ℓ (1 - p)^k` of the common link. -/
def sideProb (p : I) (k ℓ : ℕ) : ℝ := (p : ℝ) ^ k * (1 - p) ^ ℓ

theorem sideProb_nonneg (p : I) (k ℓ : ℕ) : 0 ≤ sideProb p k ℓ :=
  mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)

theorem sideProb_add_le_one (p : I) {k ℓ : ℕ} (hkl : 1 ≤ k + ℓ) :
    sideProb p k ℓ + sideProb p ℓ k ≤ 1 :=
  pA_add_pB_le_one p hkl

/-- The model `H(W, p^k (1 - p)^ℓ, p^ℓ (1 - p)^k, p)` of the common link. -/
abbrev linkModel (W : Type) [Fintype W] (p : I) (k ℓ : ℕ) :
    Measure ((W → Slot) × SimpleGraph W) :=
  auxMeasure W (sideProb p k ℓ) (sideProb p ℓ k) p p (σ p)

/-! ### Asymptotic estimates -/

section Asymptotic

variable {α ε : ℝ}

theorem natCast_sub_ge_half {n c : ℕ} (hn : 2 * c ≤ n) : (n : ℝ) / 2 ≤ ((n - c : ℕ) : ℝ) := by
  rw [Nat.cast_sub (by omega)]
  have : (2 * c : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem rpow_one_sub_eq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (n : ℝ) ^ (1 - x) = n * (n : ℝ) ^ (-x) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_one]

/-- For large `n`, `(n - c) p^k (1 - p)^j ≥ n^{1 - kα} / 4`, `p = n^{-α}`. -/
theorem eventually_side_ge (hα0 : 0 < α) (c k j : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 - k * α) / 4 ≤ ((n - c : ℕ) : ℝ) * sideProb (pw α n) k j := by
  filter_upwards [eventually_ge_atTop (2 * c + 1), eventually_one_sub_pw_pow_ge hα0 j]
    with n hn hj
  have h1 : 1 ≤ n := by omega
  have hm := natCast_sub_ge_half (c := c) (n := n) (by omega)
  rw [rpow_one_sub_eq h1, sideProb, pw_pow hα0.le h1]
  have hpk : (0 : ℝ) ≤ (n : ℝ) ^ (-(k * α)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  calc (n : ℝ) * (n : ℝ) ^ (-(k * α)) / 4 = (n / 2) * ((n : ℝ) ^ (-(k * α)) * (1 / 2)) := by ring
    _ ≤ ((n - c : ℕ) : ℝ) * ((n : ℝ) ^ (-(k * α)) * (1 - (pw α n : ℝ)) ^ j) := by
        gcongr

theorem rpow_le_rpow_of_le {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (h : x ≤ y) :
    (n : ℝ) ^ x ≤ (n : ℝ) ^ y :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) h

/-- `r^a ≤ exp (-(log 2) x)` for `0 ≤ r ≤ 1/2` and `x ≤ a`. -/
theorem pow_le_exp_of_le_half {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) {a : ℕ} {x : ℝ}
    (hx : x ≤ a) : r ^ a ≤ Real.exp (-(Real.log 2 * x)) := by
  have h2 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  calc r ^ a ≤ (1 / 2 : ℝ) ^ a := pow_le_pow_left₀ hr0 hr a
    _ = Real.exp (-(Real.log 2 * a)) := by rw [h2, ← Real.exp_nat_mul]; ring_nf
    _ ≤ _ := by
        rw [Real.exp_le_exp]
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        nlinarith

theorem one_le_dα_lt {d : ℕ} (hd : 1 ≤ d) (hα : α < 1 / d) : (d : ℝ) * α < 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [lt_div_iff₀ hd'] at hα
  linarith

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_two_lt_d9; norm_num at this; linarith

theorem exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h := Real.exp_one_lt_d9
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

/-- The estimates behind Lemma 16, for `X = m p_s ≥ N/4` and `a₀ = ⌊X/4⌋`, with
`E = exp (-(log 2 / 32) N)`: `e^{a₀ - X/2} ≤ E`, `r^{a₀} ≤ 2E` for `r ≤ 1/2`, and
`e^{-q a₀/2} ≤ 2E` when `q X ≥ N/4`, `q ≤ 1`. -/
theorem floor_estimates {N X : ℝ} (hN : 0 ≤ N) (hX : N / 4 ≤ X) :
    Real.exp (⌊X / 4⌋₊ - X / 2) ≤ Real.exp (-(Real.log 2 / 32 * N)) ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 → r ^ ⌊X / 4⌋₊ ≤ 2 * Real.exp (-(Real.log 2 / 32 * N))) ∧
    (∀ q : ℝ, 0 ≤ q → q ≤ 1 → N / 4 ≤ q * X →
      Real.exp (-(q * ⌊X / 4⌋₊ / 2)) ≤ 2 * Real.exp (-(Real.log 2 / 32 * N))) := by
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  have hfl : ((⌊X / 4⌋₊ : ℕ) : ℝ) ≤ X / 4 := Nat.floor_le (by positivity)
  have hfl' : X / 4 - 1 < ⌊X / 4⌋₊ := Nat.sub_one_lt_floor _
  have hl2 := log_two_le_one
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.exp_le_exp]
    nlinarith
  · intro r hr0 hr
    refine (pow_le_exp_of_le_half hr0 hr hfl'.le).trans ?_
    have : -(Real.log 2 * (X / 4 - 1)) = Real.log 2 + -(Real.log 2 * (X / 4)) := by ring
    rw [this, Real.exp_add, Real.exp_log (by norm_num)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)
  · intro q hq0 hq1 hqX
    have h1 : -(q * ⌊X / 4⌋₊ / 2) ≤ 1 / 2 + -(N / 32) := by
      have : q * (X / 4 - 1) ≤ q * ⌊X / 4⌋₊ := mul_le_mul_of_nonneg_left hfl'.le hq0
      nlinarith
    refine (Real.exp_le_exp.mpr h1).trans ?_
    rw [Real.exp_add]
    gcongr
    · exact exp_half_le_two
    · nlinarith

end Asymptotic

/-! ### Lemma 16 -/

section Lemma16

variable {α ε : ℝ} {d : ℕ}

/-- **Lemma 16 (nonempty), uniform form.** For large `n`, on every ground set with
`n − (2d + 1)` elements, `H` is empty with probability at most `exp (-n^{1-dα}/8)`. -/
theorem lemma_16_nonempty_uniform (hα0 : 0 < α) {k ℓ : ℕ} (hkl : k + ℓ = 2 * d + 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : Type) [Fintype W],
      Fintype.card W = n - (2 * d + 1) →
      (linkModel W (pw α n) k ℓ).real {x | ¬ AuxNonempty x} ≤
        Real.exp (-((1 / 8) * (n : ℝ) ^ (1 - d * α))) := by
  -- the side with at most `d` signs
  have key : ∀ k' ℓ' : ℕ, k' ≤ d → ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 - d * α) / 4 ≤
      ((n - (2 * d + 1) : ℕ) : ℝ) * sideProb (pw α n) k' ℓ' := by
    intro k' ℓ' hk'
    filter_upwards [eventually_side_ge hα0 (2 * d + 1) k' ℓ', eventually_ge_atTop 1] with n hn h1
    have hle : (n : ℝ) ^ (1 - d * α) ≤ (n : ℝ) ^ (1 - k' * α) :=
      rpow_le_rpow_of_le h1 (by nlinarith [(show (k' : ℝ) ≤ d by exact_mod_cast hk')])
    linarith
  rcases le_or_gt k d with hk | hk
  · filter_upwards [key k ℓ hk] with n hn W _ hW
    have := aux_real_not_nonempty_le (W := W) (sideProb_nonneg (pw α n) k ℓ)
      (sideProb_nonneg (pw α n) ℓ k) (sideProb_add_le_one (pw α n) (by omega)) (pw α n) (pw α n)
      (σ (pw α n)) (s := .A) (by simp)
    refine this.trans (Real.exp_le_exp.mpr ?_)
    simp only [slotProb, hW]
    linarith
  · filter_upwards [key ℓ k (by omega)] with n hn W _ hW
    have := aux_real_not_nonempty_le (W := W) (sideProb_nonneg (pw α n) k ℓ)
      (sideProb_nonneg (pw α n) ℓ k) (sideProb_add_le_one (pw α n) (by omega)) (pw α n) (pw α n)
      (σ (pw α n)) (s := .B) (by simp)
    refine this.trans (Real.exp_le_exp.mpr ?_)
    simp only [slotProb, hW]
    linarith

/-- For `j ≤ d`, eventually `(n - c) p_s ≥ n^{1-dα}/4`; for `j + 1 ≤ d`, also
`p (n - c) p_s ≥ n^{1-dα}/4`, where `p_s = p^j (1 - p)^{j'}` and `p = n^{-α}`. -/
theorem eventually_side_ge_d (hα0 : 0 < α) (c j j' : ℕ) (hj : j ≤ d) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 - d * α) / 4 ≤ ((n - c : ℕ) : ℝ) * sideProb (pw α n) j j' := by
  filter_upwards [eventually_side_ge hα0 c j j', eventually_ge_atTop 1] with n hn h1
  have hle : (n : ℝ) ^ (1 - d * α) ≤ (n : ℝ) ^ (1 - j * α) :=
    rpow_le_rpow_of_le h1 (by nlinarith [(show (j : ℝ) ≤ d by exact_mod_cast hj)])
  linarith

theorem eventually_pw_mul_side_ge_d (hα0 : 0 < α) (c j j' : ℕ) (hj : j + 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 - d * α) / 4 ≤ (pw α n : ℝ) * (((n - c : ℕ) : ℝ) * sideProb (pw α n) j j') := by
  filter_upwards [eventually_side_ge hα0 c j j', eventually_ge_atTop 1] with n hn h1
  have hpos : (0 : ℝ) < n := by exact_mod_cast h1
  have hle : (n : ℝ) ^ (1 - d * α) ≤ (pw α n : ℝ) * (n : ℝ) ^ (1 - j * α) := by
    rw [pw_coe hα0.le h1, ← Real.rpow_add hpos]
    exact rpow_le_rpow_of_le h1 (by
      have : ((j + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hj
      push_cast at this
      nlinarith)
  have hp0 : (0 : ℝ) ≤ pw α n := pw_nonneg α n
  nlinarith

theorem final_arith {m n E a b c : ℝ} (hE : 0 ≤ E) (hm0 : 0 ≤ m) (hm : m ≤ n) (hn : 1 ≤ n)
    (ha : a ≤ 2 * E) (hb : b ≤ 2 * E) (hc : c ≤ 2 * E) :
    a + (m ^ 2 * b + m * c) ≤ 8 * n ^ 2 * E := by
  have hn2 : n ≤ n ^ 2 := by nlinarith
  have h1 : m ^ 2 * b ≤ n ^ 2 * (2 * E) :=
    (mul_le_mul_of_nonneg_left hb (sq_nonneg m)).trans (by gcongr)
  have h2 : m * c ≤ n ^ 2 * (2 * E) :=
    (mul_le_mul_of_nonneg_left hc hm0).trans (by gcongr; linarith)
  have h3 : a ≤ n ^ 2 * (2 * E) := ha.trans (by nlinarith)
  nlinarith

theorem eventually_rpow_ge (hε : 0 < ε) (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ ε :=
  ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

/-- **Lemma 16 (connected), uniform form.** For large `n`, on every ground set with `n − 2d`
elements, `H` is disconnected with probability at most `8 n² exp (-(log 2 / 32) n^{1-dα})`. -/
theorem lemma_16_connected_uniform (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / d) {k ℓ : ℕ}
    (hkl : k + ℓ = 2 * d) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : Type) [Fintype W], Fintype.card W = n - 2 * d →
      (linkModel W (pw α n) k ℓ).real {x | ¬ AuxConnected x} ≤
        8 * (n : ℝ) ^ 2 * Real.exp (-(Real.log 2 / 32 * (n : ℝ) ^ (1 - d * α))) := by
  have hε : 0 < 1 - d * α := by linarith [one_le_dα_lt hd hα]
  set ε := 1 - (d : ℝ) * α
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- the common estimates for a side with sign count `j ≤ d`
  have common : ∀ (j j' : ℕ) (n : ℕ) (W : Type) [Fintype W], 1 ≤ n → Fintype.card W = n - 2 * d →
      (n : ℝ) ^ ε / 4 ≤ ((n - 2 * d : ℕ) : ℝ) * sideProb (pw α n) j j' → 16 ≤ (n : ℝ) ^ ε →
      1 ≤ ⌊(Fintype.card W : ℝ) * sideProb (pw α n) j j' / 4⌋₊ ∧
      (Fintype.card W : ℝ) ≤ n := by
    intro j j' n W _ h1 hW hX h16
    refine ⟨?_, ?_⟩
    · rw [Nat.one_le_floor_iff, hW]; linarith
    · rw [hW]; exact_mod_cast Nat.sub_le n (2 * d)
  have hE0 : ∀ n : ℕ, 0 ≤ Real.exp (-(Real.log 2 / 32 * (n : ℝ) ^ ε)) :=
    fun n => (Real.exp_pos _).le
  -- one large side `s` with sign count `j ≤ d - 1` (`j'` on the other side)
  have asym : ∀ (j j' : ℕ) (s : Slot) (hs : s ≠ .out), j + 1 ≤ d →
      (∀ n, slotProb (sideProb (pw α n) k ℓ) (sideProb (pw α n) ℓ k) s =
        sideProb (pw α n) j j') →
      ∀ᶠ n : ℕ in atTop, ∀ (W : Type) [Fintype W], Fintype.card W = n - 2 * d →
        (linkModel W (pw α n) k ℓ).real {x | ¬ AuxConnected x} ≤
          8 * (n : ℝ) ^ 2 * Real.exp (-(Real.log 2 / 32 * (n : ℝ) ^ ε)) := by
    intro j j' s hs hj hslot
    filter_upwards [eventually_side_ge_d (d := d) hα0 (2 * d) j j' (by omega),
      eventually_pw_mul_side_ge_d (d := d) hα0 (2 * d) j j' hj, eventually_ge_atTop 1,
      eventually_rpow_ge hε 16, eventually_pw_le hα0 (by norm_num : (0 : ℝ) < 1 / 2)]
      with n hX hqX h1 h16 hq W _ hW
    obtain ⟨ha0, hm⟩ := common j j' n W h1 hW hX h16
    set X := (Fintype.card W : ℝ) * sideProb (pw α n) j j' with hXdef
    have hXeq : X = ((n - 2 * d : ℕ) : ℝ) * sideProb (pw α n) j j' := by rw [hXdef, hW]
    have hXe : (n : ℝ) ^ ε / 4 ≤ X := hXeq ▸ hX
    have hqXe : (n : ℝ) ^ ε / 4 ≤ (pw α n : ℝ) * X := hXeq ▸ hqX
    obtain ⟨e1, e2, e3⟩ := floor_estimates (Real.rpow_nonneg (Nat.cast_nonneg n) ε) hXe
    have hb := aux_real_not_connected_le_asym (W := W) (sideProb_nonneg (pw α n) k ℓ)
      (sideProb_nonneg (pw α n) ℓ k) (sideProb_add_le_one (pw α n) (by omega)) (pw α n)
      hs ⌊X / 4⌋₊ ha0
    rw [hslot n] at hb
    refine hb.trans (final_arith (hE0 n) (Nat.cast_nonneg _) hm (by exact_mod_cast h1)
      (e1.trans (by linarith [hE0 n])) (e3 _ (pw_nonneg α n) (pw_le_one α n) hqXe)
      (e2 _ (pw_nonneg α n) hq))
  rcases lt_trichotomy k ℓ with hlt | heq | hgt
  · exact asym k ℓ .A (by simp) (by omega) fun n => rfl
  · -- two large sides (`k = ℓ = d`)
    subst heq
    have hkd : k = d := by omega
    subst hkd
    filter_upwards [eventually_side_ge_d (d := k) hα0 (2 * k) k k le_rfl, eventually_ge_atTop 1,
      eventually_rpow_ge hε 16, eventually_pw_le hα0 (by norm_num : (0 : ℝ) < 1 / 4)]
      with n hX h1 h16 hq W _ hW
    obtain ⟨ha0, hm⟩ := common k k n W h1 hW hX h16
    set X := (Fintype.card W : ℝ) * sideProb (pw α n) k k with hXdef
    have hXeq : X = ((n - 2 * k : ℕ) : ℝ) * sideProb (pw α n) k k := by rw [hXdef, hW]
    have hXe : (n : ℝ) ^ ε / 4 ≤ X := hXeq ▸ hX
    obtain ⟨e1, e2, -⟩ := floor_estimates (Real.rpow_nonneg (Nat.cast_nonneg n) ε) hXe
    have hb := aux_real_not_connected_le_sym (W := W) (sideProb_nonneg (pw α n) k k)
      (sideProb_nonneg (pw α n) k k) (sideProb_add_le_one (pw α n) (by omega)) (pw α n)
      ⌊X / 4⌋₊ ha0
    have hq0 : (0 : ℝ) ≤ pw α n := pw_nonneg α n
    have hr0 : 0 ≤ 1 - (1 - (pw α n : ℝ)) ^ 2 := by nlinarith [pw_le_one α n]
    have hr : 1 - (1 - (pw α n : ℝ)) ^ 2 ≤ 1 / 2 := by nlinarith
    refine hb.trans (final_arith (hE0 n) (Nat.cast_nonneg _) hm (by exact_mod_cast h1)
      (by linarith [hE0 n]) (e2 _ hr0 hr) (e2 _ hq0 (by linarith)))
  · exact asym ℓ k .B (by simp) (by omega) fun n => rfl

/-- **Lemma 16** (arXiv:2210.11316). Fix `d ≥ 1` and `0 < α < 1/d`. With overwhelming probability,
for `k + ℓ = 2d + 1` the outcome of `H(n − (2d + 1), n^{-kα}(1 − n^{-α})^ℓ, n^{-ℓα}(1 − n^{-α})^k,
n^{-α})` is nonempty, and for `k + ℓ = 2d` the outcome of
`H(n − 2d, n^{-kα}(1 − n^{-α})^ℓ, n^{-ℓα}(1 − n^{-α})^k, n^{-α})` is connected: the failure
probabilities are superpolynomially small in `n`. -/
theorem lemma_16 (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / d) :
    (∀ k ℓ : ℕ, k + ℓ = 2 * d + 1 → SuperPolySmall fun n =>
      (linkModel (Fin (n - (2 * d + 1))) (pw α n) k ℓ).real {x | ¬ AuxNonempty x}) ∧
    (∀ k ℓ : ℕ, k + ℓ = 2 * d → SuperPolySmall fun n =>
      (linkModel (Fin (n - 2 * d)) (pw α n) k ℓ).real {x | ¬ AuxConnected x}) := by
  have hε : 0 < 1 - d * α := by linarith [one_le_dα_lt hd hα]
  refine ⟨fun k ℓ hkl => ?_, fun k ℓ hkl => ?_⟩
  · refine (SuperPolySmall.exp_neg_rpow (by norm_num : (0 : ℝ) < 1 / 8) hε).mono ?_
    filter_upwards [lemma_16_nonempty_uniform hα0 hkl] with n hn
    exact hn _ (Fintype.card_fin _)
  · refine ((SuperPolySmall.exp_neg_rpow (by positivity : (0 : ℝ) < Real.log 2 / 32)
      hε).const_mul_pow (by norm_num : (0 : ℝ) ≤ 8) 2).mono ?_
    filter_upwards [lemma_16_connected_uniform hd hα0 hα hkl] with n hn
    exact hn _ (Fintype.card_fin _)

end Lemma16

end RandomInvolution
