module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Radial coordinates with prescribed radii

For a strictly increasing sequence `0 = R 0 < R 1 < …` with limit `1` there is a homeomorphism of a
normed space with its open unit ball that preserves the rays from the origin and carries the sphere
of radius `j` to the sphere of radius `R j` (`exists_radial_coordinates`). If a self-map of the open
ball moves points from the ball of radius `R j` only into the ball of radius `R (j + 1)`, and
conversely, then it changes the norm by at most `2` in these coordinates
(`abs_norm_sub_norm_le_two`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace TopComb.PseudosphereArrangements

/-- The piecewise linear function with the values `R j` at the integers `j`. -/
private noncomputable def interpolation (R : ℕ → ℝ) (x : ℝ) : ℝ :=
  R ⌊x⌋₊ + (x - ⌊x⌋₊) * (R (⌊x⌋₊ + 1) - R ⌊x⌋₊)

private theorem interpolation_nat (R : ℕ → ℝ) (j : ℕ) : interpolation R j = R j := by
  simp [interpolation]

private theorem interpolation_mem {R : ℕ → ℝ} (hR : StrictMono R) {x : ℝ} (hx : 0 ≤ x) :
    R ⌊x⌋₊ ≤ interpolation R x ∧ interpolation R x < R (⌊x⌋₊ + 1) := by
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one x
  have h3 := hR (Nat.lt_succ_self ⌊x⌋₊)
  rw [Nat.succ_eq_add_one] at h3
  unfold interpolation
  constructor <;> nlinarith

private theorem interpolation_lt {R : ℕ → ℝ} (hR : StrictMono R) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x < y) : interpolation R x < interpolation R y := by
  rcases (Nat.floor_mono hxy.le).eq_or_lt with h | h
  · have h3 := hR (Nat.lt_succ_self ⌊x⌋₊)
    rw [Nat.succ_eq_add_one] at h3
    unfold interpolation
    rw [← h]
    nlinarith
  · exact ((interpolation_mem hR hx).2.trans_le (hR.monotone h)).trans_le
      (interpolation_mem hR (hx.trans hxy.le)).1

/-- There is a homeomorphism of the half-lines with prescribed values at the integers. -/
private theorem exists_homeomorph_interpolation {R : ℕ → ℝ} (hR : StrictMono R) (h0 : R 0 = 0)
    (h1 : Tendsto R atTop (𝓝 1)) :
    ∃ e : Ici (0 : ℝ) ≃o Ico (0 : ℝ) 1, ∀ j : ℕ, (e ⟨j, Nat.cast_nonneg j⟩ : ℝ) = R j := by
  have hlt : ∀ j, R j < 1 := fun j =>
    (hR (Nat.lt_succ_self j)).trans_le (hR.monotone.ge_of_tendsto h1 _)
  have hnn : ∀ j, 0 ≤ R j := fun j => h0 ▸ hR.monotone (Nat.zero_le j)
  let u : Ici (0 : ℝ) → Ico (0 : ℝ) 1 := fun x =>
    ⟨interpolation R x, (hnn _).trans (interpolation_mem hR x.2).1,
      (interpolation_mem hR x.2).2.trans (hlt _)⟩
  have hu : StrictMono u := fun x y hxy => interpolation_lt hR x.2 hxy
  have hs : Function.Surjective u := by
    rintro ⟨r, hr0, hr1⟩
    have hex : ∃ j, r < R j := (h1.eventually (lt_mem_nhds hr1)).exists
    classical
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
      have := Nat.find_spec hex
      rw [h, h0] at this
      exact this.not_ge hr0
    have h2 : r < R (j + 1) := hj ▸ Nat.find_spec hex
    have h3 : R j ≤ r := not_lt.1 (Nat.find_min hex (hj ▸ Nat.lt_succ_self j))
    have h4 := hR (Nat.lt_succ_self j)
    rw [Nat.succ_eq_add_one] at h4
    have h5 : 0 < R (j + 1) - R j := sub_pos.2 h4
    set t := (r - R j) / (R (j + 1) - R j)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 h3) h5.le
    have ht1 : t < 1 := (div_lt_one h5).2 (by linarith)
    have hf : ⌊(j : ℝ) + t⌋₊ = j := by
      rw [Nat.floor_eq_iff (by positivity)]
      constructor <;> linarith
    refine ⟨⟨j + t, add_nonneg (Nat.cast_nonneg j) ht0⟩, Subtype.ext ?_⟩
    change interpolation R (j + t) = r
    rw [interpolation, hf, add_sub_cancel_left, div_mul_cancel₀ _ h5.ne']
    ring
  exact ⟨hu.orderIsoOfSurjective u hs, fun j => interpolation_nat R j⟩

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The radial map with the radial function `u`. -/
private noncomputable def radial (u : ℝ → ℝ) (x : Q) : Q := (u ‖x‖ / ‖x‖) • x

private theorem norm_radial {u : ℝ → ℝ} (h0 : u 0 = 0) {x : Q} (hx : 0 ≤ u ‖x‖) :
    ‖radial u x‖ = u ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | h
  · simp [radial, h0]
  · rw [radial, norm_smul, Real.norm_of_nonneg (div_nonneg hx (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 h)]

private theorem continuousOn_radial {u : ℝ → ℝ} (h0 : u 0 = 0) {I : Set ℝ} (hu : ContinuousOn u I)
    (hn : ∀ t ∈ I, 0 ≤ u t) : ContinuousOn (radial u) {x : Q | ‖x‖ ∈ I} := by
  intro x hx
  have h1 : ContinuousWithinAt (fun x : Q => u ‖x‖) {x : Q | ‖x‖ ∈ I} x :=
    (hu _ hx).comp continuous_norm.continuousWithinAt fun y hy => hy
  rcases eq_or_ne x 0 with rfl | h
  · have h2 : radial u (0 : Q) = 0 := by simp [radial]
    rw [ContinuousWithinAt, h2, tendsto_zero_iff_norm_tendsto_zero]
    rw [ContinuousWithinAt, norm_zero, h0] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (norm_radial h0 (hn _ hy)).symm
  · exact (h1.div continuous_norm.continuousWithinAt (norm_ne_zero_iff.2 h)).smul
      continuousWithinAt_id

private theorem radial_radial {u v : ℝ → ℝ} (h0 : u 0 = 0) {x : Q} (hx : 0 ≤ u ‖x‖)
    (hvu : v (u ‖x‖) = ‖x‖) (hv0 : v 0 = 0) : radial v (radial u x) = x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp [radial]
  · have h1 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 h
    have h2 : u ‖x‖ ≠ 0 := fun h2 => h1 (by rw [← hvu, h2, hv0])
    rw [radial, norm_radial h0 hx, hvu, radial, smul_smul, div_mul_div_cancel₀ h2, div_self h1,
      one_smul]

/-- **Radial coordinates on the open unit ball** with the radii `R j`: a homeomorphism `ψ` of the
space with the open unit ball, with the inverse `φ`, that preserves the rays from the origin and
carries the sphere of radius `j` to the sphere of radius `R j`. -/
theorem exists_radial_coordinates {R : ℕ → ℝ} (hR : StrictMono R) (h0 : R 0 = 0)
    (h1 : Tendsto R atTop (𝓝 1)) :
    ∃ ψ φ : Q → Q, Continuous ψ ∧ ContinuousOn φ (ball 0 1) ∧ (∀ x, ‖ψ x‖ < 1) ∧
      (∀ x, φ (ψ x) = x) ∧ (∀ p, ‖p‖ < 1 → ψ (φ p) = p) ∧ (∀ p, ‖p‖ • φ p = ‖φ p‖ • p) ∧
      (∀ p (j : ℕ), ‖p‖ < 1 → ‖p‖ ≤ R j → ‖φ p‖ ≤ j) ∧
      ∀ p (j : ℕ), ‖p‖ < 1 → R j ≤ ‖p‖ → j ≤ ‖φ p‖ := by
  classical
  obtain ⟨e, he⟩ := exists_homeomorph_interpolation hR h0 h1
  let u : ℝ → ℝ := fun t => if ht : 0 ≤ t then e ⟨t, ht⟩ else 0
  let v : ℝ → ℝ := fun t => if ht : t ∈ Ico (0 : ℝ) 1 then e.symm ⟨t, ht⟩ else 0
  have hu : ∀ t (ht : 0 ≤ t), u t = e ⟨t, ht⟩ := fun t ht => dite_eq_left ht
  have hv : ∀ t (ht : t ∈ Ico (0 : ℝ) 1), v t = e.symm ⟨t, ht⟩ := fun t ht => dite_eq_left ht
  have huc : ContinuousOn u (Ici 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.continuous).congr fun t => (hu t t.2).symm
  have hvc : ContinuousOn v (Ico 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.symm.continuous).congr fun t => (hv t t.2).symm
  have hum : ∀ t, 0 ≤ t → u t ∈ Ico (0 : ℝ) 1 := fun t ht => hu t ht ▸ (e _).2
  have hvm : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ v t := fun t ht => hv t ht ▸ (e.symm _).2
  have hvu : ∀ t, 0 ≤ t → v (u t) = t := fun t ht => by
    rw [hv _ (hum t ht)]
    have : (⟨u t, hum t ht⟩ : Ico (0 : ℝ) 1) = e ⟨t, ht⟩ := Subtype.ext (hu t ht)
    rw [this, e.symm_apply_apply]
  have huv : ∀ t ∈ Ico (0 : ℝ) 1, u (v t) = t := fun t ht => by
    rw [hu _ (hvm t ht)]
    have : (⟨v t, hvm t ht⟩ : Ici (0 : ℝ)) = e.symm ⟨t, ht⟩ := Subtype.ext (hv t ht)
    rw [this, e.apply_symm_apply]
  have huj : ∀ j : ℕ, u j = R j := fun j => (hu _ (Nat.cast_nonneg j)).trans (he j)
  have hu0 : u 0 = 0 := by simpa [h0] using huj 0
  have hv0 : v 0 = 0 := by simpa [hu0] using hvu 0 le_rfl
  have hRm : ∀ j, R j ∈ Ico (0 : ℝ) 1 := fun j => huj j ▸ hum j (Nat.cast_nonneg j)
  have hvj : ∀ j : ℕ, v (R j) = j := fun j => by rw [← huj, hvu _ (Nat.cast_nonneg j)]
  have hvmono : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, s ≤ t → v s ≤ v t := by
    intro s hs t ht hst
    rw [hv s hs, hv t ht]
    exact e.symm.monotone (show (⟨s, hs⟩ : Ico (0 : ℝ) 1) ≤ ⟨t, ht⟩ from hst)
  have hpm : ∀ p : Q, ‖p‖ < 1 → ‖p‖ ∈ Ico (0 : ℝ) 1 := fun p hp => ⟨norm_nonneg p, hp⟩
  have hvn : ∀ p : Q, 0 ≤ v ‖p‖ := fun p => by
    by_cases h : ‖p‖ ∈ Ico (0 : ℝ) 1
    · exact hvm _ h
    · exact (dite_eq_right h : v ‖p‖ = 0).ge
  refine ⟨radial u, radial v, ?_, ?_, fun x => ?_, fun x => ?_, fun p hp => ?_, fun p => ?_,
    fun p j hp hj => ?_, fun p j hp hj => ?_⟩
  · have h2 := continuousOn_radial (Q := Q) hu0 huc fun t ht => (hum t ht).1
    have h3 : {x : Q | ‖x‖ ∈ Ici (0 : ℝ)} = univ := eq_univ_of_forall fun x => norm_nonneg x
    rwa [h3, continuousOn_univ] at h2
  · refine (continuousOn_radial (Q := Q) hv0 hvc hvm).mono fun p hp => ?_
    exact hpm p (mem_ball_zero_iff.1 hp)
  · rw [norm_radial hu0 (hum _ (norm_nonneg x)).1]
    exact (hum _ (norm_nonneg x)).2
  · exact radial_radial hu0 (hum _ (norm_nonneg x)).1 (hvu _ (norm_nonneg x)) hv0
  · exact radial_radial hv0 (hvn p) (huv _ (hpm p hp)) hu0
  · rw [norm_radial hv0 (hvn p)]
    rcases eq_or_ne p 0 with rfl | h
    · simp [radial]
    · rw [radial, smul_smul, mul_div_cancel₀ _ (norm_ne_zero_iff.2 h)]
  · rw [norm_radial hv0 (hvn p), ← hvj j]
    exact hvmono _ (hpm p hp) _ (hRm j) hj
  · rw [norm_radial hv0 (hvn p), ← hvj j]
    exact hvmono _ (hRm j) _ (hpm p hp) hj

omit [NormedSpace ℝ Q] in
/-- **Slow radial coordinates.** Let `S` be a relation on the points of the open ball such that
related points `p`, `q` satisfy `‖q‖ ≤ R (j + 1)` if `‖p‖ ≤ R j`, and conversely. Then the norms of
`p` and `q` in the radial coordinates differ by at most `2`. -/
theorem abs_norm_sub_norm_le_two {R : ℕ → ℝ} (h0 : R 0 = 0) (h1 : Tendsto R atTop (𝓝 1)) {φ : Q → Q}
    (hφ : ∀ p (j : ℕ), ‖p‖ < 1 → ‖p‖ ≤ R j → ‖φ p‖ ≤ j)
    (hφ' : ∀ p (j : ℕ), ‖p‖ < 1 → R j ≤ ‖p‖ → j ≤ ‖φ p‖) {p q : Q} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1)
    (hpq : ∀ j, ‖p‖ ≤ R j → ‖q‖ ≤ R (j + 1)) (hqp : ∀ j, ‖q‖ ≤ R j → ‖p‖ ≤ R (j + 1)) :
    |‖φ q‖ - ‖φ p‖| ≤ 2 := by
  have key : ∀ p q : Q, ‖p‖ < 1 → ‖q‖ < 1 → (∀ j, ‖p‖ ≤ R j → ‖q‖ ≤ R (j + 1)) →
      ‖φ q‖ ≤ ‖φ p‖ + 2 := by
    intro p q hp hq h
    have hex : ∃ j, ‖p‖ < R j := (h1.eventually (lt_mem_nhds hp)).exists
    classical
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
      have := Nat.find_spec hex
      rw [h, h0] at this
      exact this.not_ge (norm_nonneg p)
    have h2 : ‖p‖ < R (j + 1) := hj ▸ Nat.find_spec hex
    have h3 : R j ≤ ‖p‖ := not_lt.1 (Nat.find_min hex (hj ▸ Nat.lt_succ_self j))
    have h4 := hφ' p j hp h3
    have h5 := hφ q (j + 1 + 1) hq (h _ h2.le)
    push_cast at h5
    linarith
  rw [abs_le]
  constructor
  · linarith [key q p hq hp hqp]
  · linarith [key p q hp hq hpq]

end TopComb.PseudosphereArrangements
