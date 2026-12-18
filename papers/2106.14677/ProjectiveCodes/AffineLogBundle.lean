module

public import ProjectiveCodes.LogBundle
public import ProjectiveCodes.Classical

@[expose] public section

/-!
# Cutting a bundle of logs with affine hyperplanes

Remark 6.1 of arXiv:2106.14677: without the requirement that the hyperplanes pass through the
origin, `n + 1` logs admit an equipartition by `n + 1` hyperplanes whose normals are at pairwise
angle at most `π − p_{n+1}(ℝP^d)`.

The paper states the remark without proof. The argument here is supplied by the formalization.
For every unit normal `p`, the hyperplane `{⟪x, p⟫ = c}` is placed at a median `c = m(p)` of the
last set in the direction `p`, and the choice is odd: `m(−p) = −m(p)`. This is possible because
the medians in the direction `p` form an interval, and the medians in the direction `−p` are their
negatives. The remaining `n` sets give an odd function `S^d → ℝⁿ`, which need not be continuous,
and `exists_indexed_balanced_of_code` (Theorem 1 for arbitrary odd functions) balances it on `n + 1`
normals at pairwise angle at most `π − p_{n+1}(ℝP^d)`. Every hyperplane bisects the last set, so
the cuts of Theorem 10 equipartition all `n + 1` logs.
-/

noncomputable section

open scoped BigOperators InnerProductSpace ENNReal
open TopComb TopComb.Rips TopComb.OddMaps MeasureTheory Set Filter Topology

namespace ProjectiveCodes

/-- The closed half-space `{y | c ≤ ⟪y, p⟫}`. -/
def posHalfAff {d : ℕ} (p : S d) (c : ℝ) : Set (E d) := {y | c ≤ ⟪y, p.val⟫_ℝ}

/-- The closed half-space `{y | ⟪y, p⟫ ≤ c}`. -/
def negHalfAff {d : ℕ} (p : S d) (c : ℝ) : Set (E d) := {y | ⟪y, p.val⟫_ℝ ≤ c}

theorem posHalfAff_neg {d : ℕ} (p : S d) (c : ℝ) : posHalfAff (-p) (-c) = negHalfAff p c := by
  ext y
  simp [posHalfAff, negHalfAff]

theorem negHalfAff_neg {d : ℕ} (p : S d) (c : ℝ) : negHalfAff (-p) (-c) = posHalfAff p c := by
  ext y
  simp [posHalfAff, negHalfAff]

theorem posHalfAff_zero {d : ℕ} (p : S d) : posHalfAff p 0 = posHalf p := rfl

theorem negHalfAff_zero {d : ℕ} (p : S d) : negHalfAff p 0 = negHalf p := rfl

theorem measurableSet_posHalfAff {d : ℕ} (p : S d) (c : ℝ) : MeasurableSet (posHalfAff p c) :=
  (isClosed_le continuous_const (by fun_prop)).measurableSet

theorem measurableSet_negHalfAff {d : ℕ} (p : S d) (c : ℝ) : MeasurableSet (negHalfAff p c) :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

/-- Affine hyperplanes of `ℝ^{d+1}` are Lebesgue-null. -/
theorem volume_hyperplane {d : ℕ} (p : S d) (c : ℝ) :
    volume {y : E d | ⟪y, p.val⟫_ℝ = c} = 0 := by
  have hS : volume {x : E d | ⟪x, p.val⟫_ℝ = 0} = 0 := by
    have hker : {x : E d | ⟪x, p.val⟫_ℝ = 0} =
        (LinearMap.ker (innerₛₗ ℝ p.val) : Set (E d)) := by
      ext x
      simp [real_inner_comm]
    rw [hker]
    apply Measure.addHaar_submodule
    intro htop
    have hp : p.val ∈ LinearMap.ker (innerₛₗ ℝ p.val) := htop ▸ Submodule.mem_top
    simp at hp
  have hpp : ⟪p.val, p.val⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, unit]
    norm_num
  have heq : {y : E d | ⟪y, p.val⟫_ℝ = c} =
      (fun y => (-c) • p.val + y) ⁻¹' {x : E d | ⟪x, p.val⟫_ℝ = 0} := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, inner_add_left, inner_smul_left, hpp,
      RCLike.conj_to_real, mul_one]
    constructor <;> intro h <;> linarith
  rw [heq, measure_preimage_add]
  exact hS

/-- The signed balance `μ(H⁺) − μ(H⁻)` of the two closed sides of the hyperplane
`{⟪y, p⟫ = c}`. -/
def bal {d : ℕ} (μ : Measure (E d)) (p : S d) (c : ℝ) : ℝ :=
  (μ (posHalfAff p c)).toReal - (μ (negHalfAff p c)).toReal

theorem bal_neg {d : ℕ} (μ : Measure (E d)) (p : S d) (c : ℝ) :
    bal μ (-p) (-c) = -bal μ p c := by
  simp only [bal, posHalfAff_neg, negHalfAff_neg]
  ring

theorem bal_neg' {d : ℕ} (μ : Measure (E d)) (p : S d) (c : ℝ) :
    bal μ p (-c) = -bal μ (-p) c := by
  have := bal_neg μ (-p) c
  rw [neg_neg] at this
  exact this

theorem bal_antitone {d : ℕ} (μ : Measure (E d)) [IsFiniteMeasure μ] (p : S d) :
    Antitone (bal μ p) := by
  intro c c' hcc'
  have h₁ : (μ (posHalfAff p c')).toReal ≤ (μ (posHalfAff p c)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun y (hy : c' ≤ _) =>
      show c ≤ _ from hcc'.trans hy)
  have h₂ : (μ (negHalfAff p c)).toReal ≤ (μ (negHalfAff p c')).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun y (hy : _ ≤ c) =>
      show _ ≤ c' from hy.trans hcc')
  simp only [bal]
  linarith

/-- The measure of a moving closed half-space `{y | c ≤ ⟪y, p⟫}` depends continuously on `c`
when the hyperplanes orthogonal to `p` are null. -/
theorem continuous_measure_posHalfAff {d : ℕ} (μ : Measure (E d)) [IsFiniteMeasure μ] (p : S d)
    (hnull : ∀ c, μ {y | ⟪y, p.val⟫_ℝ = c} = 0) :
    Continuous fun c : ℝ => (μ (posHalfAff p c)).toReal := by
  rw [continuous_iff_continuousAt]
  intro c
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ?_
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 c)
    (measurableSet_posHalfAff p c) (fun c' => measurableSet_posHalfAff p c') ?_
  have hae : ∀ᵐ y ∂μ, ⟪y, p.val⟫_ℝ ≠ c := by
    rw [ae_iff]
    simpa using hnull c
  filter_upwards [hae] with y hy
  simp only [posHalfAff, mem_ofPred_eq]
  rcases hy.lt_or_gt with hlt | hgt
  · filter_upwards [lt_mem_nhds hlt] with c' hc'
    constructor <;> intro h <;> linarith
  · filter_upwards [gt_mem_nhds hgt] with c' hc'
    constructor <;> intro h <;> linarith

theorem continuous_bal {d : ℕ} (μ : Measure (E d)) [IsFiniteMeasure μ] (p : S d)
    (hnull : ∀ (q : S d) c, μ {y | ⟪y, q.val⟫_ℝ = c} = 0) :
    Continuous (bal μ p) := by
  have hneg : (fun c : ℝ => (μ (negHalfAff p c)).toReal) =
      (fun c : ℝ => (μ (posHalfAff (-p) c)).toReal) ∘ fun c => -c := by
    funext c
    simp only [Function.comp_apply, posHalfAff_neg]
  exact (continuous_measure_posHalfAff μ p (hnull p)).sub
    (hneg ▸ (continuous_measure_posHalfAff μ (-p) (hnull (-p))).comp continuous_neg)

/-- A measure concentrated on the closed unit ball has nonnegative balance at `c = −1`. -/
theorem bal_neg_one_nonneg {d : ℕ} (μ : Measure (E d)) [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall 0 1)ᶜ = 0) (p : S d) : 0 ≤ bal μ p (-1) := by
  have hsub : (posHalfAff p (-1))ᶜ ⊆ (Metric.closedBall (0 : E d) 1)ᶜ := by
    refine compl_subset_compl.mpr fun y hy => ?_
    have hy' : ‖y‖ ≤ 1 := by simpa using hy
    have h := abs_real_inner_le_norm y p.val
    rw [unit, mul_one] at h
    show -1 ≤ ⟪y, p.val⟫_ℝ
    linarith [neg_abs_le ⟪y, p.val⟫_ℝ]
  have hpos : μ (posHalfAff p (-1)) = μ univ := by
    rw [← measure_add_measure_compl (measurableSet_posHalfAff p (-1)),
      measure_mono_null hsub hμ, add_zero]
  simp only [bal, hpos, sub_nonneg]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))

/-- A median of a measure concentrated on the closed unit ball, in every direction. -/
theorem exists_bal_eq_zero {d : ℕ} (μ : Measure (E d)) [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall 0 1)ᶜ = 0) (hnull : ∀ (q : S d) c, μ {y | ⟪y, q.val⟫_ℝ = c} = 0)
    (p : S d) : ∃ c ∈ Icc (-1 : ℝ) 1, bal μ p c = 0 := by
  have h₀ := bal_neg_one_nonneg μ hμ p
  have h₁ : bal μ p 1 ≤ 0 := by
    have := bal_neg_one_nonneg μ hμ (-p)
    rw [← neg_neg (1 : ℝ), bal_neg']
    simpa using this
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1)
    (continuous_bal μ p hnull).continuousOn ⟨h₁, h₀⟩
  exact ⟨c, hc, hc0⟩

/-- The zeros of an antitone function form an interval. -/
theorem eq_zero_of_between {f : ℝ → ℝ} (hf : Antitone f) {a b x : ℝ} (ha : f a = 0)
    (hb : f b = 0) (h : (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)) : f x = 0 := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact le_antisymm (ha ▸ hf h₁) (hb ▸ hf h₂)
  · exact le_antisymm (hb ▸ hf h₁) (ha ▸ hf h₂)

/-- An odd choice of medians: a function `m` with `m(−p) = −m(p)` such that the hyperplane
`{⟪y, p⟫ = m(p)}` balances `μ` for every `p`. -/
theorem exists_odd_median {d : ℕ} (μ : Measure (E d)) [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall 0 1)ᶜ = 0) (hnull : ∀ (q : S d) c, μ {y | ⟪y, q.val⟫_ℝ = c} = 0) :
    ∃ m : S d → ℝ, (∀ p, m (-p) = -m p) ∧ (∀ p, m p ∈ Icc (-1 : ℝ) 1) ∧
      ∀ p, bal μ p (m p) = 0 := by
  choose z hz hz0 using exists_bal_eq_zero μ hμ hnull
  refine ⟨fun p => (z p - z (-p)) / 2, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · simp only [neg_neg]
    ring
  · obtain ⟨h₁, h₂⟩ := hz p
    obtain ⟨h₃, h₄⟩ := hz (-p)
    constructor <;> linarith
  · have hneg : bal μ p (-z (-p)) = 0 := by
      rw [bal_neg', hz0, neg_zero]
    refine eq_zero_of_between (bal_antitone μ p) (hz0 p) hneg ?_
    rcases le_total (z p) (-z (-p)) with h | h
    · left
      constructor <;> linarith
    · right
      constructor <;> linarith

/-- Weighted balances give cuts, for arbitrary pairs of sides: if
`∑ w_i vol(A_j ∩ P_i) = ∑ w_i vol(A_j ∩ N_i)` for every log, the intervals of lengths `w_i` give
an equipartition of the bundle. -/
theorem log_bundle_of_weights_sets {d n m : ℕ} (A : Fin n → Set (E d))
    (hb : ∀ j, A j ⊆ Metric.closedBall 0 1) (P N : Fin (m + 1) → Set (E d))
    (w : Fin (m + 1) → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hreal : ∀ j, (∑ i, w i * (volume (A j ∩ P i)).toReal) =
      ∑ i, w i * (volume (A j ∩ N i)).toReal) :
    ∃ t : Fin (m + 2) → ℝ, Monotone t ∧ t 0 = 0 ∧ t (Fin.last _) = 1 ∧
      ∀ j, ∑ i, volume ((A j ∩ P i) ×ˢ Icc (t i.castSucc) (t i.succ)) =
        ∑ i, volume ((A j ∩ N i) ×ˢ Icc (t i.castSucc) (t i.succ)) := by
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
  rw [hconvert P, hconvert N] at heq
  simpa only [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, htlen] using heq

/-- The restriction of Lebesgue measure to a set in the closed unit ball is finite. -/
theorem isFiniteMeasure_restrict_ball {d : ℕ} {A : Set (E d)}
    (hb : A ⊆ Metric.closedBall 0 1) : IsFiniteMeasure (volume.restrict A) :=
  isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
    (isCompact_closedBall (0 : E d) 1).measure_ne_top (measure_mono hb))

theorem restrict_ball_compl {d : ℕ} {A : Set (E d)} (hb : A ⊆ Metric.closedBall 0 1) :
    volume.restrict A (Metric.closedBall 0 1)ᶜ = 0 := by
  rw [Measure.restrict_apply Metric.isClosed_closedBall.isOpen_compl.measurableSet]
  exact measure_mono_null (fun y hy => hy.1 (hb hy.2)) (measure_empty (μ := volume))

theorem restrict_hyperplane {d : ℕ} (A : Set (E d)) (q : S d) (c : ℝ) :
    volume.restrict A {y | ⟪y, q.val⟫_ℝ = c} = 0 :=
  nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (volume_hyperplane q c).le)

theorem bal_restrict {d : ℕ} (A : Set (E d)) (p : S d) (c : ℝ) :
    bal (volume.restrict A) p c =
      (volume (A ∩ posHalfAff p c)).toReal - (volume (A ∩ negHalfAff p c)).toReal := by
  rw [bal, Measure.restrict_apply (measurableSet_posHalfAff p c),
    Measure.restrict_apply (measurableSet_negHalfAff p c), inter_comm (posHalfAff p c),
    inter_comm (negHalfAff p c)]

/-- The affine log bundle from a projective code: `n + 1` logs, `n + 1` hyperplanes whose normals
are at pairwise angle at most `π − α`, each of which bisects the last log. -/
theorem affine_log_bundle_of_code {d n : ℕ} {α : ℝ} (hα : α ≤ Real.pi / 2)
    (x : Fin (n + 1) → S d) (hx : ∀ i j, i ≠ j → α ≤ sep (x i) (x j))
    (A : Fin (n + 1) → Set (E d)) (hb : ∀ j, A j ⊆ Metric.closedBall 0 1) :
    ∃ t : Fin (n + 2) → ℝ, Monotone t ∧ t 0 = 0 ∧ t (Fin.last _) = 1 ∧
      ∃ (p : Fin (n + 1) → S d) (c : Fin (n + 1) → ℝ),
        (∀ i j, θ (p i) (p j) ≤ Real.pi - α) ∧ (∀ i, c i ∈ Icc (-1 : ℝ) 1) ∧
        (∀ i, volume (A (Fin.last n) ∩ posHalfAff (p i) (c i)) =
          volume (A (Fin.last n) ∩ negHalfAff (p i) (c i))) ∧
        ∀ j, ∑ i, volume ((A j ∩ posHalfAff (p i) (c i)) ×ˢ Icc (t i.castSucc) (t i.succ)) =
          ∑ i, volume ((A j ∩ negHalfAff (p i) (c i)) ×ˢ Icc (t i.castSucc) (t i.succ)) := by
  have hfinite : ∀ j, IsFiniteMeasure (volume.restrict (A j)) := fun j =>
    isFiniteMeasure_restrict_ball (hb j)
  have hfin (j : Fin (n + 1)) (B : Set (E d)) : volume (A j ∩ B) ≠ ∞ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0 : E d) 1).measure_ne_top
      (measure_mono (inter_subset_left.trans (hb j)))
  obtain ⟨m, hmodd, hmI, hm0⟩ := exists_odd_median (volume.restrict (A (Fin.last n)))
    (restrict_ball_compl (hb _)) (restrict_hyperplane _)
  let F : S d → Fin n → ℝ := fun q j => bal (volume.restrict (A j.castSucc)) q (m q)
  have hodd : ∀ q, F (-q) = -F q := by
    intro q
    funext j
    simp only [F, Pi.neg_apply, hmodd, bal_neg]
  obtain ⟨p, w, hw, hs, hd, hsum⟩ := exists_indexed_balanced_of_code hα x hx
    (V := Fin n → ℝ) (by simp) F hodd
  have hlast : ∀ i, (volume (A (Fin.last n) ∩ posHalfAff (p i) (m (p i)))).toReal =
      (volume (A (Fin.last n) ∩ negHalfAff (p i) (m (p i)))).toReal := by
    intro i
    have := hm0 (p i)
    rw [bal_restrict, sub_eq_zero] at this
    exact this
  have hreal : ∀ j, (∑ i, w i * (volume (A j ∩ posHalfAff (p i) (m (p i)))).toReal) =
      ∑ i, w i * (volume (A j ∩ negHalfAff (p i) (m (p i)))).toReal := by
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · exact Finset.sum_congr rfl fun i _ => by rw [hlast i]
    · have hj := congrArg (fun v : Fin n → ℝ => v j) hsum
      simp only [F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        bal_restrict, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hj
      exact hj
  obtain ⟨t, ht, ht₀, ht₁, hm⟩ := log_bundle_of_weights_sets A hb
    (fun i => posHalfAff (p i) (m (p i))) (fun i => negHalfAff (p i) (m (p i))) w hw hs hreal
  refine ⟨t, ht, ht₀, ht₁, p, fun i => m (p i), hd, fun i => hmI _, fun i => ?_, hm⟩
  exact (ENNReal.toReal_eq_toReal_iff' (hfin _ _) (hfin _ _)).mp (hlast i)

/-- Remark 6.1 of arXiv:2106.14677, with each hyperplane bisecting the last log: `n + 1` bounded
logs admit `n` transverse cuts and `n + 1` affine longitudinal cuts, with normals at pairwise angle
at most `π − p_{n+1}(ℝP^d)` and no two normals antipodal, that equipartition every log; moreover
each of the `n + 1` hyperplanes bisects the last set. -/
theorem remark_6_1_bisecting {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (A : Fin (n + 1) → Set (E d))
    (hb : ∀ j, A j ⊆ Metric.closedBall 0 1) :
    ∃ t : Fin (n + 2) → ℝ, Monotone t ∧ t 0 = 0 ∧ t (Fin.last _) = 1 ∧
      ∃ (p : Fin (n + 1) → S d) (c : Fin (n + 1) → ℝ),
        (∀ i j, θ (p i) (p j) ≤ Real.pi - projCode d (n + 1)) ∧ (∀ i j, p i ≠ -p j) ∧
        (∀ i, volume (A (Fin.last n) ∩ posHalfAff (p i) (c i)) =
          volume (A (Fin.last n) ∩ negHalfAff (p i) (c i))) ∧
        ∀ j, ∑ i, volume ((A j ∩ posHalfAff (p i) (c i)) ×ˢ Icc (t i.castSucc) (t i.succ)) =
          ∑ i, volume ((A j ∩ negHalfAff (p i) (c i)) ×ˢ Icc (t i.castSucc) (t i.succ)) := by
  obtain ⟨x, hx⟩ := exists_lifted_code d (show 2 ≤ n + 1 by omega)
  obtain ⟨t, ht, ht₀, ht₁, p, c, hdiam, -, hbis, hm⟩ := affine_log_bundle_of_code
    (projCode_le_pi_div_two d (by omega)) x hx A hb
  refine ⟨t, ht, ht₀, ht₁, p, c, hdiam, ?_, hbis, hm⟩
  intro i j hij
  have hpos := projCode_pos hd (show 2 ≤ n + 1 by omega)
  have h := hdiam i j
  rw [hij, neg_left, self] at h
  linarith

/-- Remark 6.1 of arXiv:2106.14677: dropping the requirement that the hyperplanes of Theorem 10
pass through the origin, `n + 1` bounded measurable logs are equipartitioned by `n + 1`
hyperplanes `{⟪x, p_i⟫ = c_i}` on consecutive slabs, with normals at pairwise angle at most
`π − p_{n+1}(ℝP^d)` and no two normals antipodal. -/
theorem remark_6_1 {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (A : Fin (n + 1) → Set (E d))
    (_hA : ∀ j, MeasurableSet (A j)) (hb : ∀ j, A j ⊆ Metric.closedBall 0 1) :
    ∃ t : Fin (n + 2) → ℝ, Monotone t ∧ t 0 = 0 ∧ t (Fin.last _) = 1 ∧
      ∃ (p : Fin (n + 1) → S d) (c : Fin (n + 1) → ℝ),
        (∀ i j, θ (p i) (p j) ≤ Real.pi - projCode d (n + 1)) ∧ (∀ i j, p i ≠ -p j) ∧
        ∀ j, ∑ i, volume ((A j ∩ posHalfAff (p i) (c i)) ×ˢ Icc (t i.castSucc) (t i.succ)) =
          ∑ i, volume ((A j ∩ negHalfAff (p i) (c i)) ×ˢ Icc (t i.castSucc) (t i.succ)) := by
  obtain ⟨t, ht, ht₀, ht₁, p, c, hdiam, hanti, -, hm⟩ := remark_6_1_bisecting hd hn A hb
  exact ⟨t, ht, ht₀, ht₁, p, c, hdiam, hanti, hm⟩

/-- A hyperplane `{⟪y, u⟫ = c}` with `u ≠ 0` is the hyperplane `{⟪y, p⟫ = c / ‖u‖}` of the unit
normal `p = u / ‖u‖`. -/
theorem exists_unit_normal {d : ℕ} {u : E d} (hu : u ≠ 0) (c : ℝ) :
    ∃ (p : S d) (c' : ℝ), posHalfAff p c' = {y | c ≤ ⟪y, u⟫_ℝ} ∧
      {y : E d | ⟪y, p.val⟫_ℝ = c'} = {y | ⟪y, u⟫_ℝ = c} := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  refine ⟨⟨‖u‖⁻¹ • u, by simp [norm_smul, hn.ne']⟩, ‖u‖⁻¹ * c, ?_, ?_⟩
  · ext y
    simp only [posHalfAff, mem_ofPred_eq, inner_smul_right]
    exact mul_le_mul_iff_of_pos_left (inv_pos.mpr hn)
  · ext y
    simp only [mem_ofPred_eq, inner_smul_right]
    exact mul_right_inj' (inv_ne_zero hn.ne')

/-- Remark 6.2 of arXiv:2106.14677 for Remark 6.1: at `n = d` and `δ = 0` all normals coincide, and
the form of Remark 6.1 is Theorem 9 in `ℝ^{d+1}`: one hyperplane `{⟪x, p⟫ = c}` cuts each of
`d + 1` bounded measurable logs `A_j × [0, 1]` into two halves of equal volume. -/
theorem remark_6_2_remark_6_1 {d : ℕ} (A : Fin (d + 1) → Set (E d))
    (_hA : ∀ j, MeasurableSet (A j)) (hb : ∀ j, A j ⊆ Metric.closedBall 0 1) :
    ∃ (p : S d) (c : ℝ), ∀ j,
      volume ((A j ∩ posHalfAff p c) ×ˢ Icc (0 : ℝ) 1) =
        volume ((A j ∩ negHalfAff p c) ×ˢ Icc (0 : ℝ) 1) := by
  have hfinite : ∀ j, IsFiniteMeasure (volume.restrict (A j)) := fun j =>
    isFiniteMeasure_restrict_ball (hb j)
  obtain ⟨u, c, hu, hbis⟩ := theorem_9 (d := d + 1) (by omega)
    (fun j => volume.restrict (A j)) (fun j u c hu => by
      obtain ⟨p, c', -, hhyp⟩ := exists_unit_normal hu c
      rw [← hhyp]
      exact restrict_hyperplane (A j) p c')
  obtain ⟨p, c', hpos, hhyp⟩ := exists_unit_normal hu c
  refine ⟨p, c', fun j => ?_⟩
  set μ := volume.restrict (A j)
  have hP : μ (posHalfAff p c') = μ univ / 2 := hpos ▸ hbis j
  have hunion : posHalfAff p c' ∪ negHalfAff p c' = univ := by
    ext y
    simp only [posHalfAff, negHalfAff, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact le_total _ _
  have hinter : posHalfAff p c' ∩ negHalfAff p c' = {y : E d | ⟪y, p.val⟫_ℝ = c'} := by
    ext y
    simp only [posHalfAff, negHalfAff, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  have hsum := measure_union_add_inter (μ := μ) (posHalfAff p c')
    (measurableSet_negHalfAff p c')
  rw [hunion, hinter, restrict_hyperplane, add_zero] at hsum
  have hfin : μ univ ≠ ∞ := measure_ne_top _ _
  have hN : μ (negHalfAff p c') = μ univ / 2 := by
    rw [hP] at hsum
    have h2 : μ univ / 2 + μ univ / 2 = μ univ := ENNReal.add_halves _
    exact (ENNReal.add_right_inj (ENNReal.div_ne_top hfin two_ne_zero)).mp
      (hsum.symm.trans h2.symm)
  have hAP : volume (A j ∩ posHalfAff p c') = volume (A j ∩ negHalfAff p c') := by
    have h₁ := Measure.restrict_apply (μ := volume) (s := A j) (measurableSet_posHalfAff p c')
    have h₂ := Measure.restrict_apply (μ := volume) (s := A j) (measurableSet_negHalfAff p c')
    rw [inter_comm, ← h₁, inter_comm, ← h₂]
    exact hP.trans hN.symm
  simp only [Measure.volume_eq_prod, Measure.prod_prod, hAP]

end ProjectiveCodes
