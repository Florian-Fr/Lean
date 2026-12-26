module

public import TopComb.PseudosphereArrangements.PinchedCollar
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Balls from self-homeomorphisms with control at infinity

Let `Q` be a normed space of finite dimension and `V = Q × ℝ` with the maximum norm. The map
`v ↦ v / (1 + ‖v‖)` identifies `V` with the open unit ball. A continuous bijection `F` of `V` such
that `‖F v - v‖ ≤ ε ‖v‖ + C` for every `ε > 0` with a constant `C = C(ε)` extends by the identity to
a homeomorphism of the closed ball (`exists_extension_closedBall`).

If in addition `F v` has a positive last coordinate for all `v` with nonnegative last coordinate,
then the points `F v` with `v.2 ≤ 0 ≤ (F v).2`, together with their limits at infinity, form a ball
(`nonempty_homeomorph_closedBall_region`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace TopComb.PseudosphereArrangements

section Compress

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The radial homeomorphism of a normed space with its open unit ball. -/
noncomputable def compress (v : V) : V := (1 + ‖v‖)⁻¹ • v

/-- The inverse of `compress`. -/
noncomputable def expand (y : V) : V := (1 - ‖y‖)⁻¹ • y

theorem norm_compress (v : V) : ‖compress v‖ = ‖v‖ / (1 + ‖v‖) := by
  rw [compress, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]

theorem norm_compress_lt (v : V) : ‖compress v‖ < 1 := by
  rw [norm_compress, div_lt_one (by positivity)]
  linarith

theorem continuous_compress : Continuous (compress : V → V) := by
  have h : ∀ v : V, 1 + ‖v‖ ≠ 0 := fun v => by positivity
  unfold compress
  fun_prop (disch := exact h _)

theorem continuousOn_expand : ContinuousOn (expand : V → V) (ball 0 1) := by
  have h : ∀ y ∈ ball (0 : V) 1, 1 - ‖y‖ ≠ 0 := fun y hy => by
    rw [mem_ball_zero_iff] at hy
    linarith
  exact ((continuousOn_const.sub continuous_norm.continuousOn).inv₀ h).smul continuousOn_id

theorem expand_compress (v : V) : expand (compress v) = v := by
  have h : 1 + ‖v‖ ≠ 0 := by positivity
  have h1 : 1 - ‖v‖ / (1 + ‖v‖) = (1 + ‖v‖)⁻¹ := by field_simp; ring
  rw [expand, norm_compress, h1, inv_inv, compress, smul_smul, mul_inv_cancel₀ h, one_smul]

theorem compress_expand {y : V} (hy : ‖y‖ < 1) : compress (expand y) = y := by
  have h : 1 - ‖y‖ ≠ 0 := by linarith
  have h0 : 0 < 1 - ‖y‖ := by linarith
  have h1 : ‖expand y‖ = ‖y‖ / (1 - ‖y‖) := by
    rw [expand, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h0.le), inv_mul_eq_div]
  have h2 : 1 + ‖y‖ / (1 - ‖y‖) = (1 - ‖y‖)⁻¹ := by field_simp; ring
  rw [compress, h1, h2, inv_inv, expand, smul_smul, mul_inv_cancel₀ h, one_smul]

theorem norm_compress_sub_le (v w : V) :
    ‖compress w - compress v‖ ≤ 2 * ‖w - v‖ / (1 + ‖v‖) := by
  have h1 : (0 : ℝ) < 1 + ‖v‖ := by positivity
  have h2 : (0 : ℝ) < 1 + ‖w‖ := by positivity
  have h3 : compress w - compress v =
      (1 + ‖v‖)⁻¹ • (w - v) + ((1 + ‖w‖)⁻¹ - (1 + ‖v‖)⁻¹) • w := by
    rw [compress, compress]
    module
  have h4 : ‖((1 + ‖w‖)⁻¹ - (1 + ‖v‖)⁻¹) • w‖ ≤ ‖w - v‖ / (1 + ‖v‖) := by
    have h5 : (1 + ‖w‖)⁻¹ - (1 + ‖v‖)⁻¹ = (‖v‖ - ‖w‖) / ((1 + ‖w‖) * (1 + ‖v‖)) := by
      field_simp; ring
    have h6 : |‖v‖ - ‖w‖| ≤ ‖w - v‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le w v
    rw [h5, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos h2 h1), div_mul_eq_mul_div,
      div_le_div_iff₀ (mul_pos h2 h1) h1]
    have h7 : |‖v‖ - ‖w‖| * ‖w‖ ≤ ‖w - v‖ * (1 + ‖w‖) :=
      mul_le_mul h6 (by linarith) (norm_nonneg _) (norm_nonneg _)
    nlinarith
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  calc _ ≤ ‖w - v‖ / (1 + ‖v‖) + ‖w - v‖ / (1 + ‖v‖) := by gcongr
    _ = _ := by ring

/-- **Extension to the ball.** A continuous bijection `F` with `‖F v - v‖ ≤ ε ‖v‖ + C(ε)` extends to
the closed unit ball by the identity on the sphere. -/
theorem exists_extension_closedBall {F : V → V} (hF : Continuous F) (hb : Function.Bijective F)
    (h : ∀ ε > 0, ∃ C, ∀ v, ‖F v - v‖ ≤ ε * ‖v‖ + C) :
    ∃ G : V → V, ContinuousOn G (closedBall 0 1) ∧ BijOn G (closedBall 0 1) (closedBall 0 1) ∧
      (∀ v, G (compress v) = compress (F v)) ∧ ∀ y, ‖y‖ = 1 → G y = y := by
  classical
  let G : V → V := fun y => if ‖y‖ < 1 then compress (F (expand y)) else y
  have h1 : ∀ v, G (compress v) = compress (F v) := fun v => by
    simp only [G, norm_compress_lt, ite_true, expand_compress]
  have h2 : ∀ y, ‖y‖ = 1 → G y = y := fun y hy => by simp [G, hy]
  have hcases : ∀ y ∈ closedBall (0 : V) 1, (∃ v, compress v = y) ∨ ‖y‖ = 1 := fun y hy => by
    rw [mem_closedBall_zero_iff] at hy
    exact hy.lt_or_eq.imp_left fun h => ⟨_, compress_expand h⟩
  refine ⟨G, fun y hy => ?_, ⟨?_, ?_, ?_⟩, h1, h2⟩
  · rw [mem_closedBall_zero_iff] at hy
    rcases hy.lt_or_eq with hy1 | hy1
    · -- continuity at the points of the open ball
      have h3 : ball (0 : V) 1 ∈ 𝓝 y := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy1)
      have h4 : ContinuousAt (fun y => compress (F (expand y))) y :=
        (continuous_compress.comp hF).continuousAt.comp (continuousOn_expand.continuousAt h3)
      refine (h4.congr ?_).continuousWithinAt
      filter_upwards [h3] with z hz
      exact (ite_eq_left (mem_ball_zero_iff.1 hz)).symm
    · -- continuity at the points of the sphere
      rw [ContinuousWithinAt, h2 y hy1, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨C, hC⟩ := h (ε / 8) (by positivity)
      -- points that are close to the sphere are moved by at most `ε / 2`
      have h3 : ∀ z, ‖z‖ ≤ 1 → 1 - ‖z‖ < ε / (8 * (|C| + 1)) → ‖G z - z‖ ≤ ε / 2 := by
        intro z hz hz1
        rcases hz.lt_or_eq with hz2 | hz2
        · obtain ⟨v, rfl⟩ : ∃ v, compress v = z := ⟨_, compress_expand hz2⟩
          have hv : (0 : ℝ) < 1 + ‖v‖ := by positivity
          have h4 : 1 - ‖compress v‖ = (1 + ‖v‖)⁻¹ := by rw [norm_compress]; field_simp; ring
          rw [h4] at hz1
          have h5 : |C| * (1 + ‖v‖)⁻¹ ≤ ε / 8 := by
            have h6 : (0 : ℝ) < |C| + 1 := by positivity
            calc |C| * (1 + ‖v‖)⁻¹ ≤ (|C| + 1) * (ε / (8 * (|C| + 1))) := by gcongr; linarith
              _ = ε / 8 := by field_simp
          rw [h1]
          refine (norm_compress_sub_le v (F v)).trans ?_
          have h7 : ‖F v - v‖ ≤ ε / 8 * (1 + ‖v‖) + |C| := by
            linarith [hC v, le_abs_self C]
          calc 2 * ‖F v - v‖ / (1 + ‖v‖) ≤ 2 * (ε / 8 * (1 + ‖v‖) + |C|) / (1 + ‖v‖) := by gcongr
            _ = 2 * (ε / 8 + |C| * (1 + ‖v‖)⁻¹) := by field_simp
            _ ≤ ε / 2 := by linarith
        · rw [h2 z hz2, sub_self, norm_zero]
          positivity
      refine ⟨min (ε / 2) (ε / (8 * (|C| + 1))), by positivity, fun z hz hzy => ?_⟩
      rw [mem_closedBall_zero_iff] at hz
      rw [lt_min_iff, dist_eq_norm] at hzy
      have h4 : 1 - ‖z‖ ≤ ‖z - y‖ := by
        rw [← hy1, norm_sub_rev]
        exact norm_sub_norm_le y z
      have h5 := h3 z hz (h4.trans_lt hzy.2)
      calc dist (G z) y ≤ ‖G z - z‖ + ‖z - y‖ := by
            rw [dist_eq_norm]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε := by linarith [hzy.1]
  · intro y hy
    rcases hcases y hy with ⟨v, rfl⟩ | h3
    · rw [h1, mem_closedBall_zero_iff]
      exact (norm_compress_lt _).le
    · rwa [h2 y h3]
  · intro y hy z hz hyz
    rcases hcases y hy with ⟨v, rfl⟩ | h3 <;> rcases hcases z hz with ⟨w, rfl⟩ | h4
    · rw [h1, h1] at hyz
      have h5 := congrArg expand hyz
      rw [expand_compress, expand_compress] at h5
      rw [hb.1 h5]
    · rw [h1, h2 z h4] at hyz
      exact absurd h4 (hyz ▸ (norm_compress_lt _).ne)
    · rw [h1, h2 y h3] at hyz
      exact absurd h3 (hyz ▸ (norm_compress_lt _).ne)
    · rwa [h2 y h3, h2 z h4] at hyz
  · intro y hy
    rcases hcases y hy with ⟨v, rfl⟩ | h3
    · obtain ⟨w, rfl⟩ := hb.2 v
      exact ⟨compress w, mem_closedBall_zero_iff.2 (norm_compress_lt _).le, h1 w⟩
    · exact ⟨y, hy, h2 y h3⟩

end Compress

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- The points of the open ball that correspond to the points `F v` with `v.2 ≤ 0 ≤ (F v).2`, and
the points `(a, 0)` with `‖a‖ = 1`. -/
def region (F : Q × ℝ → Q × ℝ) : Set (Q × ℝ) :=
  {y | (∃ v, v.2 ≤ 0 ∧ 0 ≤ (F v).2 ∧ compress (F v) = y) ∨ ‖y.1‖ = 1 ∧ y.2 = 0}

omit [FiniteDimensional ℝ Q] in
theorem snd_compress_nonneg {v : Q × ℝ} : 0 ≤ (compress v).2 ↔ 0 ≤ v.2 := by
  have h : (0 : ℝ) < (1 + ‖v‖)⁻¹ := by positivity
  change 0 ≤ (1 + ‖v‖)⁻¹ * v.2 ↔ _
  exact mul_nonneg_iff_of_pos_left h

omit [FiniteDimensional ℝ Q] in
theorem snd_compress_nonpos {v : Q × ℝ} : (compress v).2 ≤ 0 ↔ v.2 ≤ 0 := by
  have h : (0 : ℝ) < (1 + ‖v‖)⁻¹ := by positivity
  change (1 + ‖v‖)⁻¹ * v.2 ≤ 0 ↔ _
  exact mul_nonpos_iff_pos_imp_nonpos.trans
    ⟨fun h1 => h1.1 h, fun h1 => ⟨fun _ => h1, fun _ => h.le⟩⟩

omit [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
private theorem isClosed_lower : IsClosed {y : Q × ℝ | y.2 ≤ 0} :=
  isClosed_le continuous_snd continuous_const

omit [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
private theorem isClosed_upper : IsClosed {y : Q × ℝ | 0 ≤ y.2} :=
  isClosed_le continuous_const continuous_snd

private theorem nonempty_homeomorph_half (n : ℕ) (hn : Module.finrank ℝ Q + 1 = n) :
    Nonempty ({y ∈ closedBall (0 : Q × ℝ) 1 | y.2 ≤ 0} ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  let L : (Q × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [hn])
  set A : Set (Q × ℝ) := {y ∈ closedBall (0 : Q × ℝ) 1 | y.2 ≤ 0}
  have hAc : IsClosed A := (isClosed_closedBall (x := (0 : Q × ℝ)) (ε := 1)).inter isClosed_lower
  have hAb : Bornology.IsBounded A := isBounded_closedBall.subset fun y hy => hy.1
  have hAv : Convex ℝ A := (convex_closedBall _ _).inter
    (convex_halfSpace_le (LinearMap.snd ℝ Q ℝ).isLinear 0)
  have hAi : (interior A).Nonempty := by
    refine ⟨(0, -1 / 2), mem_interior.2 ⟨ball (0, -1 / 2) (1 / 4), fun y hy => ?_, isOpen_ball,
      mem_ball_self (by norm_num)⟩⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.dist_eq, abs_lt] at hy
    obtain ⟨h1, h2, h3⟩ := hy
    dsimp only at h1 h2 h3
    exact ⟨mem_closedBall_zero_iff.2 (max_le (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)),
      by linarith⟩
  have e₁ : A ≃ₜ L '' A := L.toHomeomorph.image A
  obtain ⟨h, -, h2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := L '' A) (hAv.linear_image L.toLinearMap)
    (by
      have h3 := L.toHomeomorph.image_interior A
      exact h3 ▸ hAi.image _)
    (L.toContinuousLinearMap.lipschitzWith.isBounded_image hAb)
  have h4 : IsClosed (L '' A) := L.toHomeomorph.isClosedMap _ hAc
  rw [h4.closure_eq] at h2
  exact ⟨e₁.trans ((h.image _).trans (Homeomorph.setCongr h2))⟩

/-- **The region between two walls is a ball.** Let `F` be a continuous bijection of `Q × ℝ` with
`‖F v - v‖ ≤ ε ‖v‖ + C(ε)`, such that `0 < (F v).2` if `0 ≤ v.2`. Then `region F` is a ball. -/
theorem nonempty_homeomorph_closedBall_region {F : Q × ℝ → Q × ℝ} (hF : Continuous F)
    (hb : Function.Bijective F) (h : ∀ ε > 0, ∃ C, ∀ v, ‖F v - v‖ ≤ ε * ‖v‖ + C)
    (hpos : ∀ v, 0 ≤ v.2 → 0 < (F v).2) {n : ℕ} (hn : Module.finrank ℝ Q + 1 = n) :
    Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ region F) := by
  have : ProperSpace (Q × ℝ) := FiniteDimensional.proper ℝ _
  obtain ⟨G, hG, hGb, hG1, hG2⟩ := exists_extension_closedBall hF hb h
  set A : Set (Q × ℝ) := {y ∈ closedBall (0 : Q × ℝ) 1 | y.2 ≤ 0}
  have hA : IsCompact A := (isCompact_closedBall (0 : Q × ℝ) 1).inter_right
    isClosed_lower
  have hAs : A ⊆ closedBall 0 1 := fun y hy => hy.1
  have hcases : ∀ y ∈ closedBall (0 : Q × ℝ) 1, (∃ v, compress v = y) ∨ ‖y‖ = 1 := fun y hy => by
    rw [mem_closedBall_zero_iff] at hy
    exact hy.lt_or_eq.imp_left fun h => ⟨_, compress_expand h⟩
  obtain ⟨e₁⟩ := nonempty_homeomorph_half (Q := Q) n hn
  obtain ⟨e₂, -⟩ := exists_homeomorph_of_bijOn hA (hG.mono hAs) (hGb.injOn.mono hAs).bijOn_image
  have hmem : ∀ v, compress (F v) ∈ G '' A ↔ v.2 ≤ 0 := by
    intro v
    rw [← hG1]
    have h1 : compress v ∈ closedBall (0 : Q × ℝ) 1 :=
      mem_closedBall_zero_iff.2 (norm_compress_lt _).le
    rw [hGb.injOn.mem_image_iff hAs h1]
    exact ⟨fun h => snd_compress_nonpos.1 h.2, fun h => ⟨h1, snd_compress_nonpos.2 h⟩⟩
  have hmem1 : ∀ y : Q × ℝ, ‖y‖ = 1 → (y ∈ G '' A ↔ y.2 ≤ 0) := by
    intro y hy
    have h1 : y ∈ closedBall (0 : Q × ℝ) 1 := mem_closedBall_zero_iff.2 hy.le
    nth_rewrite 1 [← hG2 y hy]
    rw [hGb.injOn.mem_image_iff hAs h1]
    exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩
  have hsub : G '' A ⊆ closedBall 0 1 := image_subset_iff.2 fun y hy => hGb.mapsTo hy.1
  obtain ⟨e₃⟩ := nonempty_homeomorph_inter_upper (P := G '' A)
    (hA.image_of_continuousOn (hG.mono hAs)).isClosed (fun y hy => by
      have h1 := mem_closedBall_zero_iff.1 (hsub hy)
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le] at h1
      exact h1) (fun y h1 h2 h3 => by
      have h4 : ‖y‖ ≤ 1 := max_le h1 (abs_le.2 ⟨h2, h3.trans zero_le_one⟩)
      rcases h4.lt_or_eq with h5 | h5
      · obtain ⟨v, rfl⟩ : ∃ v, compress v = y := ⟨_, compress_expand h5⟩
        obtain ⟨w, rfl⟩ := hb.2 v
        rw [hmem]
        by_contra! hcon
        exact (hpos w hcon.le).not_ge (snd_compress_nonpos.1 h3)
      · exact (hmem1 y h5).2 h3) (fun a ha => by
      -- the image of the upper half is closed and does not contain the point
      have h1 : ‖((a, 0) : Q × ℝ)‖ < 1 := by simpa [Prod.norm_def] using ha
      set K : Set (Q × ℝ) := {y ∈ closedBall (0 : Q × ℝ) 1 | 0 ≤ y.2}
      have hK : IsCompact K := (isCompact_closedBall (0 : Q × ℝ) 1).inter_right
        isClosed_upper
      have hKs : K ⊆ closedBall 0 1 := fun y hy => hy.1
      have hKc : IsClosed (G '' K) := (hK.image_of_continuousOn (hG.mono hKs)).isClosed
      refine mem_interior.2 ⟨ball 0 1 ∩ (G '' K)ᶜ, ?_, isOpen_ball.inter hKc.isOpen_compl,
        mem_ball_zero_iff.2 h1, ?_⟩
      · rintro y ⟨hy, hyK⟩
        obtain ⟨z, hz, rfl⟩ := hGb.surjOn (ball_subset_closedBall hy)
        exact ⟨z, ⟨hz, not_lt.1 fun h0 => hyK ⟨z, ⟨hz, h0.le⟩, rfl⟩⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hz0⟩, hza⟩
        rcases hcases z hz with ⟨w, rfl⟩ | h3
        · rw [hG1] at hza
          have h4 := hpos w (snd_compress_nonneg.1 hz0)
          refine h4.not_ge (snd_compress_nonpos.1 ?_)
          rw [hza]
        · rw [hG2 z h3] at hza
          rw [hza] at h3
          exact h1.ne h3)
  have hreg : region F = {x ∈ G '' A | 0 ≤ x.2} := by
    ext y
    constructor
    · rintro (⟨v, h1, h2, rfl⟩ | ⟨h1, h2⟩)
      · exact ⟨(hmem v).2 h1, snd_compress_nonneg.2 h2⟩
      · have h3 : ‖y‖ = 1 := by rw [Prod.norm_def, h1, h2, norm_zero]; simp
        exact ⟨(hmem1 y h3).2 h2.le, h2.ge⟩
    · rintro ⟨h1, h2⟩
      rcases hcases y (hsub h1) with ⟨v, rfl⟩ | h3
      · obtain ⟨w, rfl⟩ := hb.2 v
        exact Or.inl ⟨w, (hmem w).1 h1, snd_compress_nonneg.1 h2, rfl⟩
      · have h4 : y.2 = 0 := le_antisymm ((hmem1 y h3).1 h1) h2
        refine Or.inr ⟨?_, h4⟩
        rw [Prod.norm_def, h4, norm_zero, max_eq_left (norm_nonneg _)] at h3
        exact h3
  rw [hreg]
  exact ⟨e₁.symm.trans (e₂.trans e₃)⟩

end TopComb.PseudosphereArrangements
