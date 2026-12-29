module

public import TopComb.RainbowFractional.Profile

/-! # Minimizing the squared excess load

Aharoni, Holzman and Jiang, arXiv:1805.09732.
-/

@[expose] public section
noncomputable section
namespace TopComb.RainbowFractional

open Finset

variable {C E V : Type*} [Fintype C] [Fintype V] {n t : ℝ}
  {a : E → V → ℝ} {σ : C → E} {w : C → ℝ} {U : C → Finset E}

/-- Excess above the threshold, truncated at zero. -/
def excess (t : ℝ) (x : V → ℝ) (v : V) := max 0 (x v - t)

/-- Sum of squares of the excesses. -/
def cost (t : ℝ) (x : V → ℝ) := ∑ v, excess t x v ^ 2

/-- Evaluation by a linear objective. -/
def score (g x : V → ℝ) := ∑ v, g v * x v

theorem score_load (g : V → ℝ) (a : E → V → ℝ) (σ : C → E) (w : C → ℝ) :
    score g (load a σ w) = ∑ i, w i * score g (a (σ i)) := by
  simp only [load,score,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by ring

theorem best [Nonempty C] (hu : ∀ i, (U i).Nonempty) (hn : 0 ≤ n) (a : E → V → ℝ) (t : ℝ) :
    ∃ σ ∈ choices U, ∃ w ∈ weights C n,
      (∀ σ' ∈ choices U, ∀ y ∈ weights C n, cost t (load a σ w) ≤ cost t (load a σ' y)) ∧
      ∀ y ∈ weights C n, cost t (load a σ y) = cost t (load a σ w) →
        ∑ i, y i ^ 2 ≤ ∑ i, w i ^ 2 := by
  let F (σ : C → E) (w : C → ℝ) := cost t (load a σ w)
  have hc (σ) : Continuous (F σ) := by
    unfold F cost excess load
    fun_prop
  obtain ⟨σ,hσ,w,hw,hmin⟩ := minimize hu hn F hc
  have hk := (compact_weights C n).inter_right
    (isClosed_eq (hc σ) (continuous_const (y := F σ w)))
  obtain ⟨z,⟨hz,hz'⟩,hmax⟩ := hk.exists_isMaxOn ⟨w,hw,rfl⟩
    (f := fun y => ∑ i, y i ^ 2) (by fun_prop)
  change F σ z = F σ w at hz'
  exact ⟨σ,hσ,z,hz,fun σ' hs y hy => hz'.trans_le (hmin σ' hs y hy),
    fun y hy he => hmax ⟨hy,he.trans hz'⟩⟩

private theorem excess_step (t x y : ℝ) : (max 0 (y-t))^2 ≤
    (max 0 (x-t))^2 + 2 * max 0 (x-t) * (y-x) + (y-x)^2 := by
  rcases le_total (y-t) 0 with hy|hy
  · rw [max_eq_left hy]
    nlinarith [sq_nonneg (max 0 (x-t) + (y-x))]
  · rw [max_eq_right hy]
    rcases le_total 0 (x-t) with hx|hx
    · rw [max_eq_right hx]
      exact le_of_eq (by ring)
    · rw [max_eq_left hx]
      nlinarith

open Filter Topology

theorem separating_score {x y : V → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → cost t x ≤ cost t (fun v => x v + ε*(y v - x v))) :
    score (excess t x) x ≤ score (excess t x) y := by
  by_contra! hn
  let g := excess t x
  let δ := 2 * (score g y - score g x)
  let C₀ := ∑ v, (y v - x v)^2
  have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), δ + ε*C₀ < 0 := by
    have ht : Continuous (fun ε : ℝ => δ + ε*C₀) := by fun_prop
    exact (ht.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto.eventually
      (gt_mem_nhds (show δ + 0*C₀ < 0 by simp only [δ,g,zero_mul,add_zero]; linarith))
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num) : ∀ᶠ x in 𝓝 (0 : ℝ), x < 1).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨ε,⟨hε,h1⟩,h2⟩ := ((he.and h1).and self_mem_nhdsWithin).exists
  have h0 : 0 < ε := h2
  have hle : cost t (fun v => x v + ε*(y v - x v)) ≤ cost t x + ε*(δ + ε*C₀) := by
    unfold cost δ C₀ score
    rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro v _
    refine (excess_step t (x v) (x v + ε * (y v - x v))).trans_eq ?_
    unfold g excess
    ring
  exact (h ε h0 h1).not_gt (hle.trans_lt (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg h0 hε)))

theorem edge_score (hw : w ∈ weights C n)
    (h : ∀ y ∈ weights C n, cost t (load a σ w) ≤ cost t (load a σ y))
    (i : C) :
    score (excess t (load a σ w)) (load a σ w) ≤
      n * score (excess t (load a σ w)) (a (σ i)) := by
  classical
  let y : C → ℝ := Pi.single i n
  have hy : y ∈ weights C n := by
    have hn : 0 ≤ n := hw.2 ▸ sum_nonneg fun i _ => hw.1 i
    exact ⟨fun j => by simp [y,Pi.single_apply]; split <;> simp [hn],
      by simp [y,Pi.single_apply]⟩
  have hs : score (excess t (load a σ w)) (load a σ w) ≤
      score (excess t (load a σ w)) (load a σ y) := by
    apply separating_score
    intro ε he he'
    let z (i) := w i + ε*(y i - w i)
    have hz : z ∈ weights C n := by
      refine ⟨fun j => ?_,?_⟩
      · unfold z
        nlinarith [hw.1 j,hy.1 j]
      · unfold z
        rw [sum_add_distrib,← mul_sum,sum_sub_distrib,hy.2,hw.2]
        ring
    have hload (v : V) :
        load a σ z v = load a σ w v + ε * (load a σ y v - load a σ w v) := by
      unfold load z
      rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    simpa only [funext hload] using h z hz
  rw [score_load (w := y)] at hs
  simpa [y,Pi.single_apply,ite_mul] using hs

end TopComb.RainbowFractional
