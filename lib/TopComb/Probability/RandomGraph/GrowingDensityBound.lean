module

public import TopComb.Probability.RandomGraph.SmallSubgraphs

@[expose] public section

/-! # Uniform first moment for growing vertex support

If every forbidden edge count `e v` satisfies `l * e v ≥ (l*d+1)*v`,
then a geometric-series bound controls all vertex supports up to `B`,
including `B` depending on the ambient number of vertices. The rational
density gap is `1/l`. The parameter `q` is a scalar upper bound for
`n (B²p)^(d+1/l)` expressed without real powers. This is the finite
probability estimate used in the small-support part of the collapse proof;
no asymptotic substitution or deterministic collapse theorem is asserted.
-/

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph Finset Filter Topology

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V]

/-- A uniform finite first-moment bound with a rational density gap and
arbitrary support cap `B`. -/
theorem real_exists_dense_support_le (p : unitInterval) (B d l : ℕ)
    (e : ℕ → ℕ) {q : ℝ} (hl : 0 < l) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hr1 : (B : ℝ)^2 * (p : ℝ) ≤ 1)
    (he : ∀ v, 1 ≤ v → v ≤ B → (l*d+1)*v ≤ l*e v)
    (hq : (Fintype.card V : ℝ)^l * ((B : ℝ)^2 * (p : ℝ))^(l*d+1) ≤ q^l) :
    (G(V,p)).real {G | ∃ v, 1 ≤ v ∧ v ≤ B ∧ HasDense G v (e v)} ≤ q/(1-q) := by
  classical
  let r : ℝ := (B : ℝ)^2 * (p : ℝ)
  have hp : 0 ≤ (p : ℝ) := p.2.1
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hvbound (v : ℕ) (hv1 : 1 ≤ v) (hvB : v ≤ B) :
      (G(V,p)).real {G | HasDense G v (e v)} ≤ q^v := by
    have hbase : (v.choose 2 : ℝ) ≤ (B : ℝ)^2 := by
      calc (v.choose 2 : ℝ) ≤ (v : ℝ)^2 := by exact_mod_cast Nat.choose_le_pow v 2
        _ ≤ (B : ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hvB) _
    have hc : ((v.choose 2).choose (e v) : ℝ) ≤ ((B : ℝ)^2)^(e v) := by
      calc ((v.choose 2).choose (e v) : ℝ) ≤ (v.choose 2 : ℝ)^(e v) := by
            exact_mod_cast Nat.choose_le_pow (v.choose 2) (e v)
        _ ≤ ((B : ℝ)^2)^(e v) := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _
    apply (real_hasDense_le p v (e v)).trans
    calc (Fintype.card V : ℝ)^v * ((v.choose 2).choose (e v) : ℝ) * (p : ℝ)^(e v)
        ≤ (Fintype.card V : ℝ)^v * ((B : ℝ)^2)^(e v) * (p : ℝ)^(e v) := by gcongr
      _ = (Fintype.card V : ℝ)^v * r^(e v) := by simp [r, mul_pow, mul_assoc]
      _ ≤ q^v := by
        apply (pow_le_pow_iff_left₀ (by positivity) (pow_nonneg hq0 v) hl.ne').mp
        have hle : (l*d+1)*v ≤ e v*l := by simpa [Nat.mul_comm (e v) l] using he v hv1 hvB
        have hpow : r^(e v*l) ≤ r^((l*d+1)*v) := pow_le_pow_of_le_one hr0 hr1 hle
        calc ((Fintype.card V : ℝ)^v * r^(e v))^l
            = (Fintype.card V : ℝ)^(l*v) * r^(e v*l) := by
                rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm v l]
          _ ≤ (Fintype.card V : ℝ)^(l*v) * r^((l*d+1)*v) := by gcongr
          _ = ((Fintype.card V : ℝ)^l * r^(l*d+1))^v := by simp [mul_pow, ← pow_mul]
          _ ≤ (q^l)^v := pow_le_pow_left₀ (by positivity) hq _
          _ = (q^v)^l := by rw [← pow_mul, ← pow_mul, Nat.mul_comm l v]
  have hset : {G : SimpleGraph V | ∃ v, 1 ≤ v ∧ v ≤ B ∧ HasDense G v (e v)} ⊆
      ⋃ i ∈ range B, {G : SimpleGraph V | HasDense G (i+1) (e (i+1))} := by
    intro G hG
    obtain ⟨v,hv1,hvB,hG⟩ := hG
    simp only [Set.mem_iUnion]
    refine ⟨v-1, Finset.mem_range.mpr (by omega), ?_⟩
    have h : v-1+1=v := by omega
    rwa [h]
  have hgeom : (∑ i ∈ range B, q^i) ≤ 1/(1-q) := by
    have hm := geom_sum_mul q B
    apply (le_div_iff₀ (by linarith)).2
    nlinarith [pow_nonneg hq0 B]
  calc (G(V,p)).real {G | ∃ v, 1 ≤ v ∧ v ≤ B ∧ HasDense G v (e v)}
      ≤ (G(V,p)).real (⋃ i ∈ range B, {G : SimpleGraph V | HasDense G (i+1) (e (i+1))}) :=
        measureReal_mono hset (measure_ne_top _ _)
    _ ≤ ∑ i ∈ range B, (G(V,p)).real {G | HasDense G (i+1) (e (i+1))} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ range B, q^(i+1) := sum_le_sum fun i hi => hvbound (i+1) (by omega) (by simpa using Nat.succ_le_of_lt (mem_range.mp hi))
    _ = q * ∑ i ∈ range B, q^i := by simp [pow_succ', mul_sum]
    _ ≤ q * (1/(1-q)) := mul_le_mul_of_nonneg_left hgeom hq0
    _ = q/(1-q) := by ring

/-- The same estimate in the with-high-probability interface, for arbitrary
varying support caps and edge probabilities satisfying the scalar budget. -/
theorem whp_no_dense_support_of_scalar_budget (p : ℕ → unitInterval) (B : ℕ → ℕ)
    (d l : ℕ) (e : ℕ → ℕ) (q : ℕ → ℝ) (hl : 0 < l)
    (he : ∀ v, 1 ≤ v → (l*d+1)*v ≤ l*e v)
    (hq_lim : Tendsto q atTop (𝓝 0))
    (hq0 : ∀ᶠ n : ℕ in atTop, 0 ≤ q n) (hq1 : ∀ᶠ n : ℕ in atTop, q n < 1)
    (hr : ∀ᶠ n : ℕ in atTop, (B n : ℝ)^2 * (p n : ℝ) ≤ 1)
    (hq : ∀ᶠ n : ℕ in atTop, (n : ℝ)^l * ((B n : ℝ)^2 * (p n : ℝ))^(l*d+1) ≤ (q n)^l) :
    WHP p (fun n G => ¬ ∃ v, 1 ≤ v ∧ v ≤ B n ∧ HasDense G v (e v)) := by
  rw [whp_iff_tendsto_zero]
  simp_rw [not_not]
  have hlim : Tendsto (fun n => q n / (1-q n)) atTop (𝓝 0) := by
    convert hq_lim.div (tendsto_const_nhds.sub hq_lim) (by norm_num : (1:ℝ)-0 ≠ 0) using 1; norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hq0,hq1,hr,hq] with n hn0 hn1 hn hnq
  apply real_exists_dense_support_le (p n) (B n) d l e hl hn0 hn1 hn
      (fun v hv _ => he v hv)
  simpa using hnq

end TopComb.RandomGraph
