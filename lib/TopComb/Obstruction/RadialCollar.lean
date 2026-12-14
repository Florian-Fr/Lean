module

public import TopComb.Index.Hyperoctahedral.Collar

@[expose] public section

/-!
# Degree comparison through a radial collar

A homotopy on the closed unit ball gives a map on the ball of radius two by running the
homotopy along the outward radial collar. Its degree is the degree of the final map on the
unit ball. Splitting the collar into paired pieces compares the parities of the endpoint
degrees. This supplies the collar argument for Lemma 2.3 of arXiv:1902.00935.
-/

noncomputable section

open Set Metric Topology TauCeti

namespace TopComb.RadialCollar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial retraction onto the closed unit ball. -/
def retract (z : E) : E := (max 1 ‖z‖)⁻¹ • z

/-- Time in the outward collar. -/
def time (z : E) : ℝ := max 0 (‖z‖ - 1)

/-- The map which follows a homotopy in the outward radial collar. -/
def collarMap (H : ℝ → E → E) (z : E) : E := H (time z) (retract z)

/-- The homotopy from the collar map to the retracted final map. -/
def collarHomotopy (H : ℝ → E → E) (p : ℝ × E) : E :=
  H (p.1 + (1 - p.1) * time p.2) (retract p.2)

theorem continuous_retract : Continuous (retract (E := E)) := by
  exact ((continuous_const.max continuous_norm).inv₀
    fun z => (zero_lt_one.trans_le (le_max_left (1 : ℝ) ‖z‖)).ne').smul continuous_id

omit [NormedSpace ℝ E] in
theorem continuous_time : Continuous (time (E := E)) :=
  continuous_const.max (continuous_norm.sub continuous_const)

@[simp] theorem retract_eq_self {z : E} (hz : ‖z‖ ≤ 1) : retract z = z := by
  simp [retract, max_eq_left hz]

@[simp] theorem retract_neg (z : E) : retract (-z) = -retract z := by
  simp [retract]

theorem norm_retract (z : E) : ‖retract z‖ = (max 1 ‖z‖)⁻¹ * ‖z‖ := by
  rw [retract, norm_smul, Real.norm_eq_abs, abs_of_nonneg]
  exact inv_nonneg.2 (zero_le_one.trans (le_max_left _ _))

theorem norm_retract_le (z : E) : ‖retract z‖ ≤ 1 := by
  rw [norm_retract]
  rcases le_total ‖z‖ 1 with hz | hz
  · simpa [max_eq_left hz] using hz
  · rw [max_eq_right hz, inv_mul_cancel₀ (by linarith : ‖z‖ ≠ 0)]

theorem norm_retract_of_one_le {z : E} (hz : 1 ≤ ‖z‖) : ‖retract z‖ = 1 := by
  rw [norm_retract, max_eq_right hz, inv_mul_cancel₀ (by linarith : ‖z‖ ≠ 0)]

omit [NormedSpace ℝ E] in
theorem time_eq_zero {z : E} (hz : ‖z‖ ≤ 1) : time z = 0 :=
  max_eq_left (sub_nonpos.2 hz)

omit [NormedSpace ℝ E] in
theorem time_mem {z : E} (hz : ‖z‖ ≤ 2) : time z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩

omit [NormedSpace ℝ E] in
theorem frontier_ball_norm {r : ℝ} {z : E} (hz : z ∈ frontier (ball (0 : E) r)) :
    ‖z‖ = r := by
  have he : ball (0 : E) r = {x : E | ‖x‖ < r} := by ext x; simp
  rw [he] at hz
  exact frontier_lt_subset_eq continuous_norm continuous_const hz

theorem continuous_collarHomotopy {H : ℝ → E → E}
    (hH : Continuous fun p : ℝ × E => H p.1 p.2) : Continuous (collarHomotopy H) :=
  hH.comp ((continuous_fst.add ((continuous_const.sub continuous_fst).mul
    (continuous_time.comp continuous_snd))).prodMk
      (continuous_retract.comp continuous_snd))

theorem continuous_collarMap {H : ℝ → E → E}
    (hH : Continuous fun p : ℝ × E => H p.1 p.2) : Continuous (collarMap H) :=
  hH.comp (continuous_time.prodMk continuous_retract)

theorem collarHomotopy_zero (H : ℝ → E → E) (z : E) :
    collarHomotopy H (0, z) = collarMap H z := by simp [collarHomotopy, collarMap]

theorem collarHomotopy_one (H : ℝ → E → E) (z : E) :
    collarHomotopy H (1, z) = H 1 (retract z) := by simp [collarHomotopy]

theorem collarMap_eq_zero_time (H : ℝ → E → E) {z : E} (hz : ‖z‖ ≤ 1) :
    collarMap H z = H 0 z := by rw [collarMap, time_eq_zero hz, retract_eq_self hz]

variable [FiniteDimensional ℝ E]

/-- The degree on the radial collar equals the final degree on the unit ball.
This is the collar comparison used in Lemma 2.3 of arXiv:1902.00935. -/
theorem brouwerDegree_collar_eq_endpoint {H : ℝ → E → E}
    (hH : Continuous fun p : ℝ × E => H p.1 p.2)
    (h1 : ∀ z : E, ‖z‖ = 1 → H 1 z ≠ 0) :
    brouwerDegree (collarMap H) (ball 0 2) 0 = brouwerDegree (H 1) (ball 0 1) 0 := by
  have hc : Continuous fun z : E => H 1 (retract z) :=
    hH.comp (continuous_const.prodMk continuous_retract)
  have hn : ∀ z ∈ frontier (ball (0 : E) 2), H 1 (retract z) ≠ 0 := by
    intro z hz
    exact h1 _ (norm_retract_of_one_le (by rw [frontier_ball_norm hz]; norm_num))
  have hh := brouwerDegree_eq_of_homotopyOn (p := (0 : E)) isOpen_ball
    (isBounded_ball (x := (0 : E)) (r := 2)) (continuous_collarHomotopy hH).continuousOn
    (fun t _ z hz => by
      have hz2 := frontier_ball_norm hz
      have ht : time z = 1 := by norm_num [time, hz2]
      simpa [collarHomotopy, ht] using hn z hz)
  simp only [collarHomotopy_zero, collarHomotopy_one] at hh
  rw [hh]
  have hk := isCompact_zeros_of_notMem_image_frontier isOpen_ball
    (isBounded_ball (x := (0 : E)) (r := 2)) hc.continuousOn
    (fun ⟨z, hz, he⟩ => hn z hz he)
  have he := brouwerDegree_eq_of_zeros_subset isOpen_ball isOpen_ball
    (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)) hc.continuousOn hk
    (fun z _ hz => by
      apply mem_ball_zero_iff.2
      by_contra h
      exact h1 _ (norm_retract_of_one_le (not_lt.1 h)) hz)
  rw [← he]
  exact brouwerDegree_congr_on fun z hz => by rw [retract_eq_self (mem_ball_zero_iff.1 hz).le]

/-- The zeros of the collar map form a compact set if the final map is nonzero on the
unit sphere, as used in Lemma 2.3 of arXiv:1902.00935. -/
theorem isCompact_zeros_collar {H : ℝ → E → E}
    (hH : Continuous fun p : ℝ × E => H p.1 p.2)
    (h1 : ∀ z : E, ‖z‖ = 1 → H 1 z ≠ 0) :
    IsCompact {z ∈ ball 0 2 | collarMap H z = 0} := by
  refine isCompact_zeros_of_notMem_image_frontier isOpen_ball
    (isBounded_ball (x := (0 : E)) (r := 2)) (continuous_collarMap hH).continuousOn ?_
  rintro ⟨z, hz, he⟩
  have hz2 := frontier_ball_norm hz
  have ht : time z = 1 := by norm_num [time, hz2]
  exact h1 _ (norm_retract_of_one_le (by rw [hz2]; norm_num)) (by simpa [collarMap, ht] using he)

/-- Degree additivity for a radial collar partition. The summands measure the boundary
contributions in the proof of Lemma 2.3 of arXiv:1902.00935. -/
theorem degree_eq_add_sum {ι : Type*} [Fintype ι] {H : ℝ → E → E}
    (hH : Continuous fun p : ℝ × E => H p.1 p.2)
    (h1 : ∀ z : E, ‖z‖ = 1 → H 1 z ≠ 0) (Ω : ι → Set E)
    (hopen : ∀ i, IsOpen (Ω i)) (hsub : ∀ i, Ω i ⊆ ball 0 2)
    (houter : ∀ i, Disjoint (ball 0 1) (Ω i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (Ω i) (Ω j))
    (hcover : ∀ z ∈ ball 0 2, collarMap H z = 0 →
      z ∈ ball 0 1 ∨ ∃ i, z ∈ Ω i) :
    brouwerDegree (H 1) (ball 0 1) 0 = brouwerDegree (H 0) (ball 0 1) 0 +
      ∑ i, brouwerDegree (collarMap H) (Ω i) 0 := by
  let U : Option ι → Set E := fun i => Option.elim i (ball 0 1) Ω
  have he := Hyperoctahedral.brouwerDegree_eq_sum (f := collarMap H) (Ω' := U)
    isOpen_ball (fun i => by cases i with
      | none => exact isOpen_ball
      | some i => exact hopen i)
    (fun i => by cases i with
      | none => exact ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)
      | some i => exact hsub i)
    (continuous_collarMap hH).continuousOn (isCompact_zeros_collar hH h1)
    (fun z hz he => by
      rcases hcover z hz he with h | ⟨i, hi⟩
      · exact ⟨none, h⟩
      · exact ⟨some i, hi⟩)
    (fun i j hij => by
      cases i with
      | none =>
        cases j with
        | none => exact (hij rfl).elim
        | some j => exact houter j
      | some i =>
        cases j with
        | none => exact (houter i).symm
        | some j => exact hdisj i j (fun h => hij (congrArg some h)))
  rw [brouwerDegree_collar_eq_endpoint hH h1, Fintype.sum_option] at he
  rw [he]
  congr 1
  exact brouwerDegree_congr_on fun z hz =>
    collarMap_eq_zero_time H (mem_ball_zero_iff.1 hz).le

/-- Paired collar pieces give an even change of degree, the parity argument in
Lemma 2.3 of arXiv:1902.00935. -/
theorem even_sub_degrees {ι : Type*} [Fintype ι] {H : ℝ → E → E}
    (hH : Continuous fun p : ℝ × E => H p.1 p.2)
    (h1 : ∀ z : E, ‖z‖ = 1 → H 1 z ≠ 0) (Ω : ι → Set E)
    (hopen : ∀ i, IsOpen (Ω i)) (hsub : ∀ i, Ω i ⊆ ball 0 2)
    (houter : ∀ i, Disjoint (ball 0 1) (Ω i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (Ω i) (Ω j))
    (hcover : ∀ z ∈ ball 0 2, collarMap H z = 0 →
      z ∈ ball 0 1 ∨ ∃ i, z ∈ Ω i)
    (heven : ∀ i, Even (brouwerDegree (collarMap H) (Ω i) 0)) :
    Even (brouwerDegree (H 1) (ball 0 1) 0 - brouwerDegree (H 0) (ball 0 1) 0) := by
  rw [degree_eq_add_sum hH h1 Ω hopen hsub houter hdisj hcover, add_sub_cancel_left]
  exact Finset.even_sum _ fun i _ => heven i

end TopComb.RadialCollar
