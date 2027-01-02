module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# One more function from a monotone parameter

Let `P` be a compact space with symmetries, such that every continuous map `P → ℝ^n` with certain
signs under the symmetries has a zero in a closed set `Q`. Let `D₀, …, D_n` be `n + 1` continuous
functions of `p ∈ P` and a real number `b` that are nondecreasing in `b` and have the same signs if
`b` is multiplied by the sign. Then there is a `p ∈ Q` such that all `D i p b` vanish for a common
`b`, or for all `b` all of them are at most `0`, or for all `b` all of them are at least `0`
(`TopComb.MassPartition.exists_common_level`).

This is used for partitions of `n + 1` measures by level sets of functions: `D i p b` is the
difference of the masses of `{φ p < b}` and `{φ p > b}` for the `i`-th measure. A level `b` that
halves the measure number `0` need not be unique, and there may be no choice that is continuous in
`p`. The proof uses the unique solution `b` of `D 0 p b + δ b = 0`, which is continuous in `p`, and
the limit `δ → 0`.
-/

noncomputable section

open Set Filter Topology

namespace TopComb.MassPartition

variable {P : Type*} [TopologicalSpace P]

/-- A function `G p b` that is continuous in `(p, b)` and strictly increasing in `b`, with a zero
for every `p`, has a zero that is continuous in `p`. -/
theorem exists_continuous_zero {G : P → ℝ → ℝ} (hG : Continuous (Function.uncurry G))
    (hmono : ∀ p, StrictMono (G p)) (hz : ∀ p, ∃ b, G p b = 0) :
    ∃ a : P → ℝ, Continuous a ∧ ∀ p, G p (a p) = 0 := by
  choose a ha using hz
  refine ⟨a, continuous_iff_continuousAt.2 fun p₀ => Metric.tendsto_nhds.2 fun ε hε => ?_, ha⟩
  have hc (b : ℝ) : Continuous fun p => G p b := hG.comp (Continuous.prodMk_left b)
  have h1 : G p₀ (a p₀ - ε) < 0 := by rw [← ha p₀]; exact hmono p₀ (by linarith)
  have h2 : 0 < G p₀ (a p₀ + ε) := by rw [← ha p₀]; exact hmono p₀ (by linarith)
  filter_upwards [(hc _).tendsto p₀ |>.eventually (gt_mem_nhds h1),
    (hc _).tendsto p₀ |>.eventually (lt_mem_nhds h2)] with p hp1 hp2
  rw [← ha p] at hp1 hp2
  have h1 := (hmono p).lt_iff_lt.1 hp1
  have h2 := (hmono p).lt_iff_lt.1 hp2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **A common level.** Let `τ j` be maps of a compact space `P` to itself and `ε j = ±1` signs,
such that every continuous map `f : P → ℝ^n` with `f (τ j p) = ε j • f p` for all `j` has a zero in
a given closed set `Q`. Let `D i p b`, `i = 0, …, n`, be continuous in `(p, b) ∈ P × ℝ`,
nondecreasing in `b`, and such that `D i (τ j p) (ε j * b) = ε j * D i p b`. Then there is a
`p ∈ Q` such that `D i p b = 0` for all `i` and some `b`, or `D i p b ≤ 0` for all `i` and `b`, or
`0 ≤ D i p b` for all `i` and `b`. -/
theorem exists_common_level [CompactSpace P] {n : ℕ} {J : Type*} (τ : J → P → P) (ε : J → ℝ)
    {Q : Set P} (hQ : IsClosed Q)
    (hzero : ∀ f : P → Fin n → ℝ, Continuous f → (∀ j p, f (τ j p) = ε j • f p) →
      ∃ p ∈ Q, f p = 0)
    (D : Fin (n + 1) → P → ℝ → ℝ) (hD : ∀ i, Continuous (Function.uncurry (D i)))
    (hmono : ∀ i p, Monotone (D i p))
    (hsymm : ∀ i j p b, D i (τ j p) (ε j * b) = ε j * D i p b) :
    ∃ p ∈ Q, (∃ b, ∀ i, D i p b = 0) ∨ (∀ i b, D i p b ≤ 0) ∨ ∀ i b, 0 ≤ D i p b := by
  -- the approximate solutions
  have step (m : ℕ) : ∃ p ∈ Q, ∃ b,
      D 0 p b + (1 / ((m : ℝ) + 1)) * b = 0 ∧ ∀ i : Fin n, D i.succ p b = 0 := by
    set δ : ℝ := 1 / ((m : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    have hG : Continuous (Function.uncurry fun p b => D 0 p b + δ * b) :=
      (hD 0).add (continuous_const.mul continuous_snd)
    have hs (p : P) : StrictMono fun b => D 0 p b + δ * b := fun b c h =>
      add_lt_add_of_le_of_lt (hmono 0 p h.le) (mul_lt_mul_of_pos_left h hδ)
    obtain ⟨a, hac, ha⟩ := exists_continuous_zero hG hs fun p => by
      have hc : Continuous fun b => D 0 p b + δ * b := hG.comp (Continuous.prodMk_right p)
      have h1 : D 0 p (-|D 0 p 0| / δ) + δ * (-|D 0 p 0| / δ) ≤ 0 := by
        have h := hmono 0 p (show -|D 0 p 0| / δ ≤ 0 from
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (abs_nonneg _)) hδ.le)
        rw [mul_div_cancel₀ _ hδ.ne']
        linarith [le_abs_self (D 0 p 0)]
      have h2 : 0 ≤ D 0 p (|D 0 p 0| / δ) + δ * (|D 0 p 0| / δ) := by
        have h := hmono 0 p (show 0 ≤ |D 0 p 0| / δ by positivity)
        rw [mul_div_cancel₀ _ hδ.ne']
        linarith [neg_abs_le (D 0 p 0)]
      exact mem_range_of_exists_le_of_exists_ge hc ⟨_, h1⟩ ⟨_, h2⟩
    have hasymm (j : J) (p : P) : a (τ j p) = ε j * a p := by
      refine (hs (τ j p)).injective ?_
      rw [ha, hsymm]
      linear_combination -(ε j) * ha p
    obtain ⟨p, hpQ, hp⟩ := hzero (fun p i => D i.succ p (a p))
      (continuous_pi fun i => (hD i.succ).comp (continuous_id.prodMk hac))
      fun j p => funext fun i => by simp [hasymm, hsymm]
    exact ⟨p, hpQ, a p, ha p, fun i => congrFun hp i⟩
  choose p hpQ b hb0 hb using step
  -- limits along an ultrafilter
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨q, -, hq⟩ := isCompact_univ.ultrafilter_le_nhds (U.map p) (by simp)
  obtain ⟨l, -, hl⟩ := isCompact_univ.ultrafilter_le_nhds (U.map fun m => (b m : EReal)) (by simp)
  have hq : Tendsto p U (𝓝 q) := hq
  have hl : Tendsto (fun m => (b m : EReal)) U (𝓝 l) := hl
  have hδ : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU
  have hlim (i : Fin (n + 1)) (c : ℝ) : Tendsto (fun m => D i (p m) c) U (𝓝 (D i q c)) :=
    ((hD i).comp (Continuous.prodMk_left c)).continuousAt.tendsto.comp hq
  refine ⟨q, hQ.mem_of_tendsto hq (Eventually.of_forall hpQ), ?_⟩
  induction l with
  | coe c =>
    have hc : Tendsto b U (𝓝 c) := EReal.tendsto_coe.1 hl
    refine Or.inl ⟨c, fun i => ?_⟩
    have h1 : Tendsto (fun m => D i (p m) (b m)) U (𝓝 (D i q c)) :=
      ((hD i).tendsto (q, c)).comp (hq.prodMk_nhds hc)
    refine tendsto_nhds_unique h1 ?_
    induction i using Fin.cases with
    | zero =>
      have h2 : Tendsto (fun m : ℕ => -(1 / ((m : ℝ) + 1) * b m)) U (𝓝 (-(0 * c))) :=
        (hδ.mul hc).neg
      rw [zero_mul, neg_zero] at h2
      exact h2.congr fun m => by linarith [hb0 m]
    | succ i => simp only [hb]; exact tendsto_const_nhds
  | top =>
    refine Or.inr (Or.inl fun i c => le_of_tendsto (hlim i c) ?_)
    filter_upwards [hl.eventually (lt_mem_nhds (EReal.coe_lt_top (max c 0)))] with m hm
    have hm : max c 0 < b m := EReal.coe_lt_coe_iff.1 hm
    refine (hmono i (p m) ((le_max_left c 0).trans hm.le)).trans ?_
    induction i using Fin.cases with
    | zero =>
      have : 0 ≤ 1 / ((m : ℝ) + 1) * b m :=
        mul_nonneg (by positivity) ((le_max_right c 0).trans hm.le)
      linarith [hb0 m]
    | succ i => exact (hb m i).le
  | bot =>
    refine Or.inr (Or.inr fun i c => ge_of_tendsto (hlim i c) ?_)
    filter_upwards [hl.eventually (gt_mem_nhds (EReal.bot_lt_coe (min c 0)))] with m hm
    have hm : b m < min c 0 := EReal.coe_lt_coe_iff.1 hm
    refine le_trans ?_ (hmono i (p m) (hm.le.trans (min_le_left c 0)))
    induction i using Fin.cases with
    | zero =>
      have : 1 / ((m : ℝ) + 1) * b m ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (hm.le.trans (min_le_right c 0))
      linarith [hb0 m]
    | succ i => exact (hb m i).ge

end TopComb.MassPartition
