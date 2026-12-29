module

public import TopComb.RainbowFractional.Penalty

/-! # Supporting prices at a rainbow minimum

Aharoni, Holzman and Jiang, arXiv:1805.09732.
-/

@[expose] public section
noncomputable section
namespace TopComb.RainbowFractional

open Finset

variable {C E V : Type*} [Fintype C] [Fintype V] {n t : ℝ}
  {a : E → V → ℝ} {σ : C → E} {w : C → ℝ} {U : C → Finset E}

/-- A cheap edge of each color for every nonnegative linear objective. -/
def Affordable (U : C → Finset E) (a : E → V → ℝ) (n : ℝ) :=
  ∀ i, ∀ g : V → ℝ, (∀ v, 0 ≤ g v) →
    ∃ e ∈ U i, n * score g (a e) ≤ ∑ v, g v

theorem high_score {x : V → ℝ} (ht : 1 < t) (hu : ∃ v, t < x v) :
    ∑ v, excess t x v < score (excess t x) x := by
  obtain ⟨u,hu⟩ := hu
  apply sum_lt_sum
  · intro v _
    unfold excess
    by_cases h : x v ≤ t
    · simp [max_eq_left (sub_nonpos.mpr h)]
    exact le_mul_of_one_le_right (le_max_left _ _) (ht.le.trans (le_of_not_ge h))
  · exact ⟨u,mem_univ _,lt_mul_of_one_lt_right (lt_max_of_lt_right (sub_pos.mpr hu))
      (ht.trans hu)⟩

theorem all_used (ha : Affordable U a n) (hw : w ∈ weights C n) (hs : σ ∈ choices U)
    (h : ∀ σ' ∈ choices U, ∀ y ∈ weights C n, cost t (load a σ w) ≤ cost t (load a σ' y))
    (ht : 1 < t) (hu : ∃ v, t < load a σ w v) :
    ∀ i, 0 < w i := by
  classical
  intro i
  by_contra! hn
  have hz := hn.antisymm (hw.1 i)
  obtain ⟨e,he,h'⟩ := ha i (excess t (load a σ w)) fun _ => le_max_left _ _
  let σ' := Function.update σ i e
  have hs' : σ' ∈ choices U := by
    apply mem_choices.mpr
    intro j
    by_cases hij : j = i
    · simpa [σ',hij] using he
    simpa [σ',hij] using mem_choices.mp hs j
  have heq : load a σ' w = load a σ w := by
    funext v
    apply sum_congr rfl
    intro j _
    by_cases hij : j = i <;> simp [σ',hij,hz]
  have hm := h σ' hs'
  rw [← heq] at hm
  have hlow := edge_score hw hm i
  rw [heq,show σ' i = e by simp [σ']] at hlow
  exact (high_score ht hu).not_ge (hlow.trans h')

theorem equal_prices (hw : w ∈ weights C n) (hp : ∀ i, 0 < w i)
    (h : ∀ y ∈ weights C n, cost t (load a σ w) ≤ cost t (load a σ y))
    (i : C) :
    n * score (excess t (load a σ w)) (a (σ i)) =
    score (excess t (load a σ w)) (load a σ w) := by
  let g := excess t (load a σ w)
  let m := score g (load a σ w)
  have he : ∑ j, w j * (n * score g (a (σ j)) - m) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hw.2]
    have he : ∑ j, w j * (n * score g (a (σ j))) = n * m := by
      rw [show m = _ from score_load _ _ _ _,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [he,sub_self]
  have hzero := (sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hw.1 j) (sub_nonneg.mpr (edge_score hw h j)))).mp he i (mem_univ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (hp i).ne')

theorem kernel_total (h : ∀ i, n * score (excess t (load a σ w)) (a (σ i)) =
    score (excess t (load a σ w)) (load a σ w))
    (ht : 1 < t) (hu : ∃ v, t < load a σ w v)
    (d : C → ℝ) (hd : ∀ v, t ≤ load a σ w v → load a σ d v = 0) :
    ∑ i, d i = 0 := by
  let g := excess t (load a σ w)
  let m := score g (load a σ w)
  have hm : 0 < m := lt_of_le_of_lt (sum_nonneg fun _ _ => le_max_left _ _) (high_score ht hu)
  have hg : score g (load a σ d) = 0 := by
    apply sum_eq_zero
    intro v _
    rcases le_total t (load a σ w v) with hv|hv
    · rw [hd v hv,mul_zero]
    simp [g,excess,max_eq_left (sub_nonpos.mpr hv)]
  apply (mul_eq_zero.mp (show (∑ i, d i) * m = 0 from ?_)).resolve_right hm.ne'
  calc
    _ = n * score g (load a σ d) := by
      rw [score_load,sum_mul,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      change d i * m = _
      rw [mul_left_comm]
      exact congrArg (d i * ·) (h i).symm
    _ = 0 := by rw [hg,mul_zero]

end TopComb.RainbowFractional
