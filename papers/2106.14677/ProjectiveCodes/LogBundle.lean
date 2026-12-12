module

public import ProjectiveCodes.HamSandwich
public import TopComb.OddMaps.ProjCodeDimension
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Cutting a bundle of logs

Theorem 10 of arXiv:2106.14677, with an explicit monotone sequence of cuts
whose interval lengths are the weights of a balanced probability vector.
-/

noncomputable section

open scoped BigOperators InnerProductSpace ENNReal
open TopComb TopComb.Rips TopComb.OddMaps MeasureTheory Set

namespace ProjectiveCodes

/-- Realize a finite probability vector as lengths of consecutive intervals. -/
theorem cuts_of_weights {m : ℕ} (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∃ t : Fin (m + 1) → ℝ, Monotone t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
      ∀ i : Fin m, t i.succ - t i.castSucc = w i := by
  classical
  let t : Fin (m + 1) → ℝ := fun i => ∑ j : Fin m with j.val < i.val, w j
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact lt_of_lt_of_le hi hab
    · intro i _ _
      exact hw i
  · simp [t]
  · simpa [t] using hs
  · intro i
    have hfilter : (Finset.univ.filter fun j : Fin m => j.val < i.val + 1) =
        insert i (Finset.univ.filter fun j : Fin m => j.val < i.val) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      omega
    have hnot : i ∉ Finset.univ.filter fun j : Fin m => j.val < i.val := by simp
    change (∑ j : Fin m with j.val < i.val + 1, w j) -
      (∑ j : Fin m with j.val < i.val, w j) = w i
    rw [hfilter, Finset.sum_insert hnot]
    exact add_sub_cancel_right _ _

/-- Weighted half-space balances give cuts: if `∑ w_i vol(A_j ∩ H⁺(p_i)) = ∑ w_i vol(A_j ∩ H⁻(p_i))`
for every log, the intervals of lengths `w_i` give an equipartition of the bundle. -/
theorem log_bundle_of_weights {d n m : ℕ} (A : Fin n → Set (E d))
    (hb : ∀ j, A j ⊆ Metric.closedBall 0 1) (p : Fin (m + 1) → S d) (w : Fin (m + 1) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hreal : ∀ j, (∑ i, w i * (volume (A j ∩ posHalf (p i))).toReal) =
      ∑ i, w i * (volume (A j ∩ negHalf (p i))).toReal) :
    ∃ t : Fin (m + 2) → ℝ, Monotone t ∧ t 0 = 0 ∧ t (Fin.last _) = 1 ∧
      ∀ j, ∑ i, volume ((A j ∩ posHalf (p i)) ×ˢ Icc (t i.castSucc) (t i.succ)) =
        ∑ i, volume ((A j ∩ negHalf (p i)) ×ˢ Icc (t i.castSucc) (t i.succ)) := by
  have hfin (j : Fin n) (B : Set (E d)) : volume (A j ∩ B) ≠ ∞ := by
    exact ne_top_of_le_ne_top (isCompact_closedBall (0 : E d) 1).measure_ne_top
      (measure_mono (inter_subset_left.trans (hb j)))
  obtain ⟨t, ht, ht₀, ht₁, htlen⟩ := cuts_of_weights w hw hs
  refine ⟨t, ht, ht₀, ht₁, fun j => ?_⟩
  have hconvert (B : Fin (m + 1) → Set (E d)) :
      ENNReal.ofReal (∑ i, w i * (volume (A j ∩ B i)).toReal) =
        ∑ i, volume (A j ∩ B i) * ENNReal.ofReal (w i) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hw i) ENNReal.toReal_nonneg)]
    apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_mul (hw i), ENNReal.ofReal_toReal (hfin j (B i)), mul_comm]
  have heq := congrArg ENNReal.ofReal (hreal j)
  rw [hconvert (fun i => posHalf (p i)), hconvert (fun i => negHalf (p i))] at heq
  simpa only [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, htlen] using heq

/-- A projective code produces `n` cuts and a normal for each of the `n+1`
pieces, with equal total volume on their two sides for every log. -/
theorem log_bundle_of_code {d n : ℕ} {α : ℝ} (hα : α ≤ Real.pi / 2)
    (x : Fin (n + 1) → S d) (hx : ∀ i j, i ≠ j → α ≤ sep (x i) (x j))
    (A : Fin n → Set (E d)) (hb : ∀ j, A j ⊆ Metric.closedBall 0 1) :
    ∃ t : Fin (n + 2) → ℝ, Monotone t ∧ t 0 = 0 ∧ t (Fin.last _) = 1 ∧
      ∃ p : Fin (n + 1) → S d, (∀ i j, θ (p i) (p j) ≤ Real.pi - α) ∧
      ∀ j, ∑ i, volume ((A j ∩ posHalf (p i)) ×ˢ Icc (t i.castSucc) (t i.succ)) =
        ∑ i, volume ((A j ∩ negHalf (p i)) ×ˢ Icc (t i.castSucc) (t i.succ)) := by
  let F : S d → Fin n → ℝ := fun a j =>
    (volume (A j ∩ posHalf a)).toReal - (volume (A j ∩ negHalf a)).toReal
  have hodd : ∀ a, F (-a) = -F a := by
    intro a
    funext j
    simp [F]
  obtain ⟨p, w, hw, hs, hd, hsum⟩ := exists_indexed_balanced_of_code hα x hx
    (by simp) F hodd
  have hreal : ∀ j, (∑ i, w i * (volume (A j ∩ posHalf (p i))).toReal) =
      ∑ i, w i * (volume (A j ∩ negHalf (p i))).toReal := by
    intro j
    have hj := congrArg (fun v : Fin n → ℝ => v j) hsum
    simpa [F, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hj
  obtain ⟨t, ht, ht₀, ht₁, hm⟩ := log_bundle_of_weights A hb p w hw hs hreal
  exact ⟨t, ht, ht₀, ht₁, p, hd, hm⟩

/-- Theorem 10 of arXiv:2106.14677: a bundle of `n` bounded measurable logs admits at most `n`
transverse cuts and suitably aligned longitudinal bisections, with no antipodal normals. -/
theorem theorem_10 {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (A : Fin n → Set (E d))
    (_hA : ∀ j, MeasurableSet (A j)) (hb : ∀ j, A j ⊆ Metric.closedBall 0 1) :
    ∃ k ≤ n, ∃ t : Fin (k + 2) → ℝ, Monotone t ∧ t 0 = 0 ∧ t (Fin.last _) = 1 ∧
      ∃ p : Fin (k + 1) → S d,
        (∀ i j, θ (p i) (p j) ≤ Real.pi - projCode d (n + 1)) ∧
        (∀ i j, p i ≠ -p j) ∧
        ∀ j, ∑ i, volume ((A j ∩ posHalf (p i)) ×ˢ Icc (t i.castSucc) (t i.succ)) =
          ∑ i, volume ((A j ∩ negHalf (p i)) ×ˢ Icc (t i.castSucc) (t i.succ)) := by
  obtain ⟨x, hx⟩ := exists_lifted_code d (show 2 ≤ n + 1 by omega)
  obtain ⟨t, ht, ht₀, ht₁, p, hdiam, hm⟩ := log_bundle_of_code
    (projCode_le_pi_div_two d (by omega)) x hx A hb
  refine ⟨n, le_rfl, t, ht, ht₀, ht₁, p, hdiam, ?_, hm⟩
  intro i j hij
  have hpos := projCode_pos hd (show 2 ≤ n + 1 by omega)
  have h := hdiam i j
  rw [hij, neg_left, self] at h
  linarith

end ProjectiveCodes
