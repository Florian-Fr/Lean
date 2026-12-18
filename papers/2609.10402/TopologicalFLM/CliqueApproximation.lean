module

public import TopologicalFLM.Graphs
public import TopComb.Index.BoxComplex
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Approximating the clique number through the box complex

For a graph `G` on `n` vertices the paper proves

`ω(G) - 1 ≤ coind |B₀(G)| ≤ ind |B₀(G)| ≤ 4 ω(G) log²(2n)`

(`BoxComplex.cliqueNum_coindex`, `CoindexGE.le_index`, `Box.index_bound`). The introduction then
remarks that approximating `ω` within `n^{1-ε}` is NP-hard for every `ε ∈ (0, 1)`
(Zuckerman), so the same holds for `coind |B₀(G)|` and `ind |B₀(G)|`.

`Box.clique_approximation` is the inequality behind that remark. If `a` is at most
`ind |B₀(G)|` and `coind |B₀(G)|` is at most `n^{1-ε} a`, then
`b = max 1 (a / (4 log²(2n)))` approximates `ω(G)` within `n^{1-ε/2}` once `n` is large.
The hypothesis covers an approximation of the index (`Box.clique_approximation_index`), of
the coindex (`Box.clique_approximation_coindex`), or of any quantity between them.

The reduction keeps the graph and computes `b` from `a`. So an efficient
`n^{1-ε}`-approximation of `coind |B₀(G)|` or `ind |B₀(G)|` would give an efficient
`n^{1-ε/2}`-approximation of `ω`, which Zuckerman's theorem rules out unless P = NP.
The separate `CliqueHardness` module formalizes a polynomial-time promise-gap transfer
using binary integer thresholds.
-/

@[expose] public section

noncomputable section

open Filter Asymptotics

namespace TopologicalFLM.Box
open TopComb TopComb.BoxComplex

/-- For each `ε > 0`, eventually `4 log²(2n) + 1 ≤ n^{ε/2}`. -/
theorem eventually_log_sq_le {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 4 * Real.log (2 * n) ^ 2 + 1 ≤ (n : ℝ) ^ (ε / 2) := by
  have hr : 0 < ε / 2 := by linarith
  have ho := (isLittleO_log_rpow_rpow_atTop 2 hr).bound (show (0 : ℝ) < 1 / 32 by norm_num)
  have hev : ∀ᶠ x : ℝ in atTop, 4 * Real.log (2 * x) ^ 2 + 1 ≤ x ^ (ε / 2) := by
    filter_upwards [ho, (tendsto_rpow_atTop hr).eventually_ge_atTop 2,
      eventually_ge_atTop (2 : ℝ)] with x hx hx2 hxge
    have hxpos : 0 < x := by linarith
    have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hxge
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl : Real.log (2 * x) = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hxpos.ne'
    have hpow : 0 ≤ x ^ (ε / 2) := Real.rpow_nonneg hxpos.le _
    rw [Real.rpow_two, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg hpow] at hx
    have h2 : Real.log (2 * x) ^ 2 ≤ 4 * Real.log x ^ 2 := by
      rw [hl]; nlinarith
    nlinarith
  obtain ⟨a, ha⟩ := eventually_atTop.mp hev
  refine ⟨⌈a⌉₊, fun n hn => ha n ?_⟩
  exact (Nat.le_ceil a).trans (by exact_mod_cast hn)

/-- **The approximation behind the hardness remark.** Let `0 < ε ≤ 1`. For all large `n`,
let `G` be a graph on `n` vertices and `a` a real number with `a ≤ ind |B₀(G)|` and
`coind |B₀(G)| ≤ n^{1-ε} a`. Then `b = max 1 (a / (4 log²(2n)))` satisfies
`b ≤ ω(G) ≤ n^{1-ε/2} b`. So an `n^{1-ε}`-approximation of the coindex or the index gives an
`n^{1-ε/2}`-approximation of the clique number. -/
theorem clique_approximation {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V),
      n₀ ≤ Fintype.card V → ∀ a : ℝ, (a : WithTop ℝ) ≤ index (involution G) →
      (∀ d : ℕ, CoindexGE (involution G) d → (d : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - ε) * a) →
      max 1 (a / (4 * Real.log (2 * (Fintype.card V : ℝ)) ^ 2)) ≤ (G.cliqueNum : ℝ) ∧
        (G.cliqueNum : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - ε / 2) *
          max 1 (a / (4 * Real.log (2 * (Fintype.card V : ℝ)) ^ 2)) := by
  obtain ⟨n₀, hn₀⟩ := eventually_log_sq_le hε
  refine ⟨n₀, fun {V} _ _ G hn a ha hc => ?_⟩
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  set L : ℝ := Real.log (2 * n) ^ 2 with hL_def
  set b : ℝ := max 1 (a / (4 * L)) with hb_def
  have hn1 : 1 ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
  have hL : 0 < L := by
    have : 0 < Real.log (2 * n) := Real.log_pos (by linarith)
    positivity
  have hω1 : (1 : ℝ) ≤ G.cliqueNum := by
    exact_mod_cast Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
  -- `a ≤ ind |B₀(G)| ≤ 4 ω log²(2n)`
  have hup : a ≤ 4 * G.cliqueNum * L := WithTop.coe_le_coe.mp (ha.trans (index_bound G))
  -- `ω - 1 ≤ coind |B₀(G)| ≤ n^{1-ε} a`
  have hlow : (G.cliqueNum : ℝ) - 1 ≤ n ^ (1 - ε) * a := by
    have h := hc _ (cliqueNum_coindex G)
    rwa [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr G.cliqueNum_ne_zero_of_finite),
      Nat.cast_one] at h
  have hb1 : 1 ≤ b := le_max_left _ _
  have hab : a / (4 * L) ≤ b := le_max_right _ _
  refine ⟨max_le hω1 ((div_le_iff₀ (by positivity)).mpr (by linarith)), ?_⟩
  have hρ1 : 1 ≤ n ^ (1 - ε) := Real.one_le_rpow hn1 (by linarith)
  have hkey : 4 * L + 1 ≤ n ^ (ε / 2) := hn₀ _ hn
  have hsplit : n ^ (1 - ε / 2) = n ^ (ε / 2) * n ^ (1 - ε) := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  -- `n^{1-ε} a = n^{1-ε} (4L) (a / 4L) ≤ n^{1-ε} (4L) b`
  have hρa : n ^ (1 - ε) * a ≤ n ^ (1 - ε) * (4 * L) * b := by
    have : a = 4 * L * (a / (4 * L)) := by field_simp
    calc n ^ (1 - ε) * a = n ^ (1 - ε) * (4 * L) * (a / (4 * L)) := by rw [mul_assoc, ← this]
      _ ≤ n ^ (1 - ε) * (4 * L) * b := by gcongr
  calc (G.cliqueNum : ℝ) ≤ n ^ (1 - ε) * (4 * L) * b + b := by linarith
    _ = (4 * L * n ^ (1 - ε) + 1) * b := by ring
    _ ≤ ((4 * L + 1) * n ^ (1 - ε)) * b := by gcongr; nlinarith
    _ ≤ (n ^ (ε / 2) * n ^ (1 - ε)) * b := by gcongr
    _ = n ^ (1 - ε / 2) * b := by rw [hsplit]

/-- `Box.clique_approximation` for an approximation of the index:
`a ≤ ind |B₀(G)| ≤ n^{1-ε} a`. -/
theorem clique_approximation_index {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V),
      n₀ ≤ Fintype.card V → ∀ a : ℝ, (a : WithTop ℝ) ≤ index (involution G) →
      index (involution G) ≤ ((Fintype.card V : ℝ) ^ (1 - ε) * a : ℝ) →
      max 1 (a / (4 * Real.log (2 * (Fintype.card V : ℝ)) ^ 2)) ≤ (G.cliqueNum : ℝ) ∧
        (G.cliqueNum : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - ε / 2) *
          max 1 (a / (4 * Real.log (2 * (Fintype.card V : ℝ)) ^ 2)) := by
  obtain ⟨n₀, h⟩ := clique_approximation hε hε1
  exact ⟨n₀, fun G hn a ha hb => h G hn a ha fun d hd =>
    WithTop.coe_le_coe.mp (hd.le_index.trans hb)⟩

/-- `Box.clique_approximation` for an approximation of the coindex: some `d ≥ a` has
`coind |B₀(G)| ≥ d`, and every such `d` is at most `n^{1-ε} a`. -/
theorem clique_approximation_coindex {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V),
      n₀ ≤ Fintype.card V → ∀ a : ℝ, (∃ d : ℕ, a ≤ d ∧ CoindexGE (involution G) d) →
      (∀ d : ℕ, CoindexGE (involution G) d → (d : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - ε) * a) →
      max 1 (a / (4 * Real.log (2 * (Fintype.card V : ℝ)) ^ 2)) ≤ (G.cliqueNum : ℝ) ∧
        (G.cliqueNum : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - ε / 2) *
          max 1 (a / (4 * Real.log (2 * (Fintype.card V : ℝ)) ^ 2)) := by
  obtain ⟨n₀, h⟩ := clique_approximation hε hε1
  refine ⟨n₀, fun G hn a ⟨d, had, hd⟩ hc => h G hn a ?_ hc⟩
  exact (WithTop.coe_le_coe.mpr had).trans hd.le_index

end TopologicalFLM.Box
