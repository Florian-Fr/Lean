module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Subcritical peeling recursion

For a Poisson number of groups, each with `d` independent children, the probability
of a full peeling witness satisfies `q₀ = 1` and
`qₜ₊₁ = 1 - exp (-a qₜ^d)`. Below the fixed-point threshold the iteration converges
to zero and, after a finite entry time, decays doubly exponentially.
-/

@[expose] public section

noncomputable section
open Filter Set Topology

namespace TopComb.RandomGraph

/-- The scalar update for a depth-one peeling witness. -/
def peelingStep (d : ℕ) (a x : ℝ) : ℝ :=
  1 - Real.exp (-(a * x ^ d))

/-- The sequence of probabilities of a complete depth-`t` peeling witness. -/
def peelingProb (d : ℕ) (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => peelingStep d a (peelingProb d a t)

@[simp] theorem peelingProb_zero (d : ℕ) (a : ℝ) : peelingProb d a 0 = 1 := rfl

@[simp] theorem peelingProb_succ (d : ℕ) (a : ℝ) (t : ℕ) :
    peelingProb d a (t + 1) = peelingStep d a (peelingProb d a t) := rfl

/-- The usual critical parameter, expressed as an infimum over positive proposed fixed points. -/
def peelingThreshold (d : ℕ) : ℝ :=
  sInf ((fun x : ℝ => -Real.log (1 - x) / x ^ d) '' Ioo 0 1)

/-- A strict parameter inequality excluding positive fixed points. -/
def PeelingSubcritical (d : ℕ) (a : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 → a < -Real.log (1 - x) / x ^ d

theorem peelingSubcritical_of_lt_threshold {d : ℕ} {a : ℝ}
    (ha : a < peelingThreshold d) : PeelingSubcritical d a := by
  have hbd : BddBelow ((fun x : ℝ => -Real.log (1 - x) / x ^ d) '' Ioo 0 1) := by
    refine ⟨0, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith [hx.2])
      (by linarith [hx.1]))) (pow_nonneg hx.1.le _)
  intro x hx hx'
  exact ha.trans_le (csInf_le hbd ⟨x, ⟨hx, hx'⟩, rfl⟩)

theorem peelingStep_nonneg {d : ℕ} {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    0 ≤ peelingStep d a x := by
  unfold peelingStep
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg ha (pow_nonneg hx _))))

theorem peelingStep_lt_one (d : ℕ) (a x : ℝ) :
    peelingStep d a x < 1 := by
  unfold peelingStep
  linarith [Real.exp_pos (-(a * x ^ d))]

theorem peelingStep_le_mul_pow (d : ℕ) (a x : ℝ) :
    peelingStep d a x ≤ a * x ^ d := by
  unfold peelingStep
  linarith [Real.add_one_le_exp (-(a * x ^ d))]

/-- Strictly below the threshold, the update reduces each positive point in `(0,1]`. -/
theorem peelingStep_lt_self {d : ℕ} {a x : ℝ}
    (ha : PeelingSubcritical d a) (hx : 0 < x) (hx' : x ≤ 1) :
    peelingStep d a x < x := by
  by_cases h : x = 1
  · subst x
    exact peelingStep_lt_one d a 1
  · have hxa := ha x hx (lt_of_le_of_ne hx' h)
    have hm := (lt_div_iff₀ (pow_pos hx d)).mp hxa
    have hlog : Real.log (1 - x) < -(a * x ^ d) := by linarith
    have he := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_log (by linarith [lt_of_le_of_ne hx' h])] at he
    unfold peelingStep
    linarith

theorem peelingProb_nonneg {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (t : ℕ) :
    0 ≤ peelingProb d a t := by
  induction t with
  | zero => simp
  | succ t ih => exact peelingStep_nonneg ha ih

theorem peelingProb_le_one (d : ℕ) (a : ℝ) (t : ℕ) :
    peelingProb d a t ≤ 1 := by
  cases t with
  | zero => simp
  | succ t => exact (peelingStep_lt_one d a (peelingProb d a t)).le

/-- Monotonicity of the subcritical iteration. -/
theorem peelingProb_antitone {d : ℕ} {a : ℝ} (hd : 2 ≤ d) (ha : 0 ≤ a)
    (hs : PeelingSubcritical d a) : Antitone (peelingProb d a) := by
  apply antitone_nat_of_succ_le
  intro t
  rw [peelingProb_succ]
  by_cases h : peelingProb d a t = 0
  · simp [h, peelingStep, zero_pow (by omega : d ≠ 0)]
  · exact (peelingStep_lt_self hs (lt_of_le_of_ne (peelingProb_nonneg ha t) (Ne.symm h))
      (peelingProb_le_one d a t)).le

/-- Strict subcriticality gives convergence to zero. -/
theorem tendsto_peelingProb_zero {d : ℕ} {a : ℝ} (hd : 2 ≤ d) (ha : 0 ≤ a)
    (hs : PeelingSubcritical d a) : Tendsto (peelingProb d a) atTop (𝓝 0) := by
  let l : ℝ := ⨅ t, peelingProb d a t
  have hb : BddBelow (range (peelingProb d a)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact peelingProb_nonneg ha t
  have hl : Tendsto (peelingProb d a) atTop (𝓝 l) :=
    tendsto_atTop_ciInf (peelingProb_antitone hd ha hs) hb
  have hl0 : 0 ≤ l := le_ciInf fun t => peelingProb_nonneg ha t
  have hl1 : l ≤ 1 := (ciInf_le hb 0).trans (by simp)
  have hc : Continuous (peelingStep d a) := by unfold peelingStep; fun_prop
  have hshift : Tendsto (fun t => peelingProb d a (t + 1)) atTop (𝓝 l) :=
    hl.comp (tendsto_add_atTop_nat 1)
  have hstep : Tendsto (fun t => peelingProb d a (t + 1)) atTop (𝓝 (peelingStep d a l)) := by
    simpa only [Function.comp_def, peelingProb_succ] using hc.continuousAt.tendsto.comp hl
  have hfix : l = peelingStep d a l := tendsto_nhds_unique hshift hstep
  have hz : l = 0 := by
    by_contra hne
    exact (ne_of_lt (peelingStep_lt_self hs (lt_of_le_of_ne hl0 (Ne.symm hne)) hl1)) hfix.symm
  simpa only [hz] using hl

/-- After a finite entry time the subcritical recursion decays doubly exponentially. -/
theorem peelingProb_double_exponential {d : ℕ} {a : ℝ} (hd : 2 ≤ d) (ha : 0 ≤ a)
    (hs : PeelingSubcritical d a) :
    ∃ N : ℕ, ∀ t : ℕ, peelingProb d a (N + t) ≤ (1 / 2 : ℝ) ^ (d ^ t) := by
  let b : ℝ := max 1 a
  have hb1 : 1 ≤ b := le_max_left _ _
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  have hba : a ≤ b := le_max_right _ _
  have hpow : b ^ 2 ≤ b ^ d := pow_le_pow_right₀ hb1 hd
  have hmul : b * a ≤ b ^ d :=
    (mul_le_mul_of_nonneg_left hba hb0.le).trans (by simpa [pow_two] using hpow)
  have hrec (t : ℕ) : b * peelingProb d a (t + 1) ≤ (b * peelingProb d a t) ^ d := by
    rw [peelingProb_succ]
    calc
      _ ≤ b * (a * peelingProb d a t ^ d) :=
        mul_le_mul_of_nonneg_left (peelingStep_le_mul_pow d a _) hb0.le
      _ = (b * a) * peelingProb d a t ^ d := by ring
      _ ≤ b ^ d * peelingProb d a t ^ d :=
        mul_le_mul_of_nonneg_right hmul (pow_nonneg (peelingProb_nonneg ha t) _)
      _ = _ := (mul_pow _ _ _).symm
  have hevent : ∀ᶠ t : ℕ in atTop, peelingProb d a t < (1 / 2 : ℝ) / b :=
    (tendsto_peelingProb_zero hd ha hs).eventually (Iio_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  have hentry : b * peelingProb d a N ≤ 1 / 2 := by
    have hh := (lt_div_iff₀ hb0).mp (hN N le_rfl)
    linarith [hh]
  have hscale (t : ℕ) : b * peelingProb d a (N + t) ≤ (1 / 2 : ℝ) ^ (d ^ t) := by
    induction t with
    | zero => simpa using hentry
    | succ t ih =>
      rw [Nat.add_succ]
      calc
        _ ≤ (b * peelingProb d a (N + t)) ^ d := hrec _
        _ ≤ ((1 / 2 : ℝ) ^ (d ^ t)) ^ d :=
          pow_le_pow_left₀ (mul_nonneg hb0.le (peelingProb_nonneg ha _)) ih d
        _ = _ := by rw [← pow_mul, pow_succ]
  refine ⟨N, fun t => ?_⟩
  exact (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hb1 (peelingProb_nonneg ha (N + t)) :
      peelingProb d a (N + t) ≤ b * peelingProb d a (N + t)).trans (hscale t)

/-- The same doubly exponential estimate stated directly below the infimum threshold. -/
theorem peelingProb_double_exponential_of_lt_threshold {d : ℕ} {a : ℝ}
    (hd : 2 ≤ d) (ha : 0 ≤ a) (hcrit : a < peelingThreshold d) :
    ∃ N : ℕ, ∀ t : ℕ, peelingProb d a (N + t) ≤ (1 / 2 : ℝ) ^ (d ^ t) :=
  peelingProb_double_exponential hd ha (peelingSubcritical_of_lt_threshold hcrit)

/-- Explicit exponential form of the bound, useful for estimating a witness depth. -/
theorem peelingProb_exp_bound {d : ℕ} {a : ℝ} (hd : 2 ≤ d) (ha : 0 ≤ a)
    (hs : PeelingSubcritical d a) :
    ∃ N : ℕ, ∀ (t : ℕ) (u : ℝ), u ≤ (↑(d ^ t) : ℝ) * Real.log 2 →
      peelingProb d a (N + t) ≤ Real.exp (-u) := by
  obtain ⟨N, hN⟩ := peelingProb_double_exponential hd ha hs
  have he : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  refine ⟨N, fun t u hu => ?_⟩
  calc
    _ ≤ (1 / 2 : ℝ) ^ (d ^ t) := hN t
    _ = Real.exp ((↑(d ^ t) : ℝ) * (-Real.log 2)) := by rw [Real.exp_nat_mul, he]
    _ ≤ Real.exp (-u) := Real.exp_monotone (by linarith)

end TopComb.RandomGraph
