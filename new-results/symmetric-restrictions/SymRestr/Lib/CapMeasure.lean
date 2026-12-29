module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Module.Span
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The measure of a spherical cap

Let `V` be a Euclidean space of dimension `k ≥ 1` and `u ∈ V` a unit vector. A cap of angular radius
`θ < π/2` on the unit sphere of `V` has normalized measure at most `½ sin^{k-1} θ`.

* `SymRestr.capCone u c`: the cone `{y ∈ B : ⟨u, y⟩ ≥ c|y|}` over the cap `{⟨u, y⟩ ≥ c}` of the unit
  sphere in the unit ball `B`;
* `SymRestr.two_mul_volume_capCone_le`: `2 vol {y ∈ B : ⟨u, y⟩ ≥ |y| cos θ} ≤ sin^{k-1} θ vol B`;
* `SymRestr.two_mul_toSphere_cap_le`: the same for the surface measure of the cap;
* `SymRestr.two_le_mul_of_caps_cover`: if `N` caps of angular radius `θ` cover the unit sphere, then
  `N sin^{k-1} θ ≥ 2`.

**Proof.** The points of the cone are `(z, h)` with `z ⊥ u` and `|z| cot θ ≤ h ≤ √(1 - |z|²)`. After
the substitution `z = (sin θ) w` the height `h` ranges over the interval from `|w| cos θ` to
`√(1 - |w|² sin² θ)`, whose length is at most `√(1 - |w|²)`, one half of the length of the
intersection of the ball with the line `w + ℝu`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Module Metric

open scoped Pointwise ENNReal

namespace SymRestr

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The cone in the closed unit ball over the cap `{y : ⟨u, y⟩ ≥ c}` of the unit sphere. -/
def capCone (u : V) (c : ℝ) : Set V := {y | ‖y‖ ≤ 1 ∧ c * ‖y‖ ≤ inner ℝ u y}

theorem isClosed_capCone (u : V) (c : ℝ) : IsClosed (capCone u c) :=
  (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le (continuous_const.mul continuous_norm) (continuous_const.inner continuous_id))

/-- The estimate for the intersection of the cone with a line in the direction `u`: here
`c = cos θ`, `s = sin θ` and `r = |w|`. -/
theorem slice_subset {c s r : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) (hr : 0 ≤ r) :
    2 * volume {h : ℝ | (s * r) ^ 2 + h ^ 2 ≤ 1 ∧ c * √((s * r) ^ 2 + h ^ 2) ≤ h} ≤
      volume {h : ℝ | r ^ 2 + h ^ 2 ≤ 1} := by
  -- on the slice of the cone `h ≥ c r`
  have h1 {h : ℝ} (hh : c * √((s * r) ^ 2 + h ^ 2) ≤ h) : c * r ≤ h := by
    have h0 : 0 ≤ h := le_trans (by positivity) hh
    refine abs_le_of_sq_le_sq' ?_ h0 |>.2
    have h2 : (c * √((s * r) ^ 2 + h ^ 2)) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (by positivity) hh 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
    have h3 : s ^ 2 * (c * r) ^ 2 ≤ s ^ 2 * h ^ 2 := by nlinarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  by_cases hr1 : r ≤ 1
  · have h2 : {h : ℝ | (s * r) ^ 2 + h ^ 2 ≤ 1 ∧ c * √((s * r) ^ 2 + h ^ 2) ≤ h} ⊆
        Icc (c * r) (c * r + √(1 - r ^ 2)) := by
      rintro h ⟨ha, hb⟩
      refine ⟨h1 hb, ?_⟩
      have h3 : 0 ≤ 1 - r ^ 2 := by nlinarith
      have h4 := Real.sq_sqrt h3
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      have h5 : 0 ≤ c * r * √(1 - r ^ 2) := by positivity
      nlinarith
    have h3 : Icc (-√(1 - r ^ 2)) √(1 - r ^ 2) ⊆ {h : ℝ | r ^ 2 + h ^ 2 ≤ 1} := by
      intro h hh
      have h4 := Real.sq_sqrt (show 0 ≤ 1 - r ^ 2 by nlinarith)
      have h5 := sq_le_sq' hh.1 hh.2
      change r ^ 2 + h ^ 2 ≤ 1
      linarith
    refine (mul_le_mul_right (measure_mono h2) 2).trans (le_trans ?_ (measure_mono h3))
    rw [Real.volume_Icc, Real.volume_Icc, add_sub_cancel_left, sub_neg_eq_add, ← two_mul,
      ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
  · have h2 : {h : ℝ | (s * r) ^ 2 + h ^ 2 ≤ 1 ∧ c * √((s * r) ^ 2 + h ^ 2) ≤ h} = ∅ := by
      refine eq_empty_of_forall_notMem fun h hh => hr1 ?_
      have h3 := h1 hh.2
      have h4 : (c * r) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      have h5 := hh.1
      have h6 : r ^ 2 = (c * r) ^ 2 + (s * r) ^ 2 := by linear_combination -r ^ 2 * hcs
      exact (sq_le_one_iff₀ hr).1 (by linarith)
    rw [h2, measure_empty, mul_zero]
    exact zero_le

section Volume

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Coordinates `(z, h)` with respect to a unit vector `u`: a volume preserving map from
`uᗮ × ℝ` to `V`, `(z, h) ↦ h u + z`. -/
theorem exists_height_coordinates {u : V} (hu : ‖u‖ = 1) :
    ∃ f : (ℝ ∙ u)ᗮ × ℝ → V, MeasurePreserving f ∧ (∀ p, ‖f p‖ ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2) ∧
      ∀ p, inner ℝ u (f p) = p.2 := by
  let K := ℝ ∙ u
  let e : ℝ ≃ₗᵢ[ℝ] K := LinearIsometryEquiv.toSpanUnitSingleton u hu
  let g : WithLp 2 (K × Kᗮ) ≃ₗᵢ[ℝ] V := K.orthogonalDecomposition.symm
  have hg (p : WithLp 2 (K × Kᗮ)) : g p = p.fst + p.snd := by
    exact K.orthogonalDecomposition_symm_apply p
  have h1 : MeasurePreserving (fun p : Kᗮ × ℝ => (e p.2, p.1)) :=
    (e.measurePreserving.prod (.id (volume : Measure Kᗮ))).comp Measure.measurePreserving_swap
  have h2 : MeasurePreserving fun p : K × Kᗮ => g (WithLp.toLp 2 p) :=
    g.measurePreserving.comp (WithLp.volume_preserving_toLp K Kᗮ)
  have hf (p : Kᗮ × ℝ) : g (WithLp.toLp 2 (e p.2, p.1)) = p.2 • u + p.1 := by
    rw [hg]
    rfl
  have hz (z : Kᗮ) : inner ℝ u (z : V) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 z.2
  refine ⟨_, h2.comp h1, fun p => ?_, fun p => ?_⟩
  · change ‖g (WithLp.toLp 2 (e p.2, p.1))‖ ^ 2 = _
    rw [hf, norm_add_sq_real, inner_smul_left, hz, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
    simp [add_comm]
  · change inner ℝ u (g (WithLp.toLp 2 (e p.2, p.1))) = _
    rw [hf, inner_add_right, inner_smul_right, hz, real_inner_self_eq_norm_sq, hu]
    simp

/-- The substitution `w ↦ s w` in an integral. -/
theorem lintegral_comp_smul_pos (F : V → ℝ≥0∞) {s : ℝ} (hs : 0 < s) :
    ∫⁻ w, F (s • w) = ENNReal.ofReal (s ^ finrank ℝ V)⁻¹ * ∫⁻ z, F z := by
  have h1 : MeasurableEmbedding fun w : V => s • w :=
    (Homeomorph.smulOfNeZero s hs.ne').measurableEmbedding
  rw [← h1.lintegral_map, Measure.map_addHaar_smul _ hs.ne', lintegral_smul_measure,
    abs_of_nonneg (by positivity), smul_eq_mul]

/-- **The volume of the cone over a cap.** Let `V` be a Euclidean space of dimension `k`, `u ∈ V` a
unit vector, `c = cos θ ≥ 0` and `s = sin θ > 0`. The cone over the cap of angular radius `θ` around
`u` has at most `½ s^{k-1}` times the volume of the unit ball. -/
theorem two_mul_volume_capCone_le {u : V} (hu : ‖u‖ = 1) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s)
    (hcs : c ^ 2 + s ^ 2 = 1) : 2 * volume (capCone u c) ≤
      ENNReal.ofReal (s ^ (finrank ℝ V - 1)) * volume (closedBall (0 : V) 1) := by
  obtain ⟨f, hf, hf1, hf2⟩ := exists_height_coordinates hu
  have hnorm (p) : ‖f p‖ = √(‖p.1‖ ^ 2 + p.2 ^ 2) := by
    rw [← hf1, Real.sqrt_sq (norm_nonneg _)]
  have hle (p) : ‖f p‖ ≤ 1 ↔ ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 := by
    rw [← hf1, sq_le_one_iff₀ (norm_nonneg _)]
  have hC := (isClosed_capCone u c).measurableSet
  have hB : MeasurableSet (closedBall (0 : V) 1) := isClosed_closedBall.measurableSet
  rw [← hf.measure_preimage hC.nullMeasurableSet, ← hf.measure_preimage hB.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply (hf.measurable hC),
    Measure.prod_apply (hf.measurable hB)]
  have hdim : finrank ℝ (ℝ ∙ u)ᗮ = finrank ℝ V - 1 := by
    have h1 := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (by rintro rfl; simp at hu)] at h1
    omega
  -- the substitution `z = s w`
  let F : (ℝ ∙ u)ᗮ → ℝ≥0∞ := fun z => volume (Prod.mk z ⁻¹' (f ⁻¹' capCone u c))
  have hsub : ∫⁻ z, F z = ENNReal.ofReal (s ^ (finrank ℝ V - 1)) * ∫⁻ w, F (s • w) := by
    rw [lintegral_comp_smul_pos F hs, hdim, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  change 2 * ∫⁻ z, F z ≤ _
  rw [hsub, mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine mul_le_mul_right (lintegral_mono fun w => ?_) _
  convert slice_subset hc hs hcs (norm_nonneg w) using 3
  · ext h
    change ‖f (s • w, h)‖ ≤ 1 ∧ c * ‖f (s • w, h)‖ ≤ inner ℝ u (f (s • w, h)) ↔ _
    rw [hle, hnorm, hf2, norm_smul, Real.norm_of_nonneg hs.le]
    rfl
  · ext h
    change f (w, h) ∈ closedBall 0 1 ↔ _
    rw [mem_closedBall_zero_iff, hle]

/-- **The measure of a cap.** Let `V` be a Euclidean space of dimension `k`, `u ∈ V` a unit vector,
`c = cos θ ≥ 0` and `s = sin θ > 0`. The cap of angular radius `θ` around `u` has at most
`½ s^{k-1}` times the surface measure of the unit sphere. -/
theorem two_mul_toSphere_cap_le {u : V} (hu : ‖u‖ = 1) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    2 * (volume : Measure V).toSphere {y | c ≤ inner ℝ u (y : V)} ≤
      ENNReal.ofReal (s ^ (finrank ℝ V - 1)) * (volume : Measure V).toSphere univ := by
  have h1 : MeasurableSet {y : sphere (0 : V) 1 | c ≤ inner ℝ u (y : V)} :=
    (isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet
  have h2 : Ioo (0 : ℝ) 1 • ((↑) '' {y : sphere (0 : V) 1 | c ≤ inner ℝ u (y : V)}) ⊆
      capCone u c := by
    rintro _ ⟨t, ht, _, ⟨y, hy, rfl⟩, rfl⟩
    have hy1 : ‖(y : V)‖ = 1 := by simp
    have hy2 : c ≤ inner ℝ u (y : V) := hy
    have hn : ‖t • (y : V)‖ = t := by rw [norm_smul, hy1, mul_one, Real.norm_of_nonneg ht.1.le]
    refine ⟨hn.trans_le ht.2.le, ?_⟩
    change c * ‖t • (y : V)‖ ≤ inner ℝ u (t • (y : V))
    rw [hn, inner_smul_right, mul_comm]
    exact mul_le_mul_of_nonneg_left hy2 ht.1.le
  rw [Measure.toSphere_apply' _ h1, Measure.toSphere_apply_univ,
    ← Measure.addHaar_unitClosedBall_eq_addHaar_unitBall, mul_left_comm 2,
    mul_left_comm (ENNReal.ofReal _)]
  exact mul_le_mul_right ((mul_le_mul_right (measure_mono h2) 2).trans
    (two_mul_volume_capCone_le hu hc hs hcs)) _

/-- **Covering the sphere by caps.** If the caps of angular radius `θ` around the unit vectors `wᵢ`
cover the unit sphere of a Euclidean space of dimension `k ≥ 1`, then their number `N` satisfies
`N sin^{k-1} θ ≥ 2`. Here `c = cos θ ≥ 0` and `s = sin θ > 0`. -/
theorem two_le_mul_of_caps_cover [Nontrivial V] {ι : Type*} [Fintype ι] {w : ι → V}
    (hw : ∀ i, ‖w i‖ = 1) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hcover : ∀ y : V, ‖y‖ = 1 → ∃ i, c ≤ inner ℝ (w i) y) :
    2 ≤ Fintype.card ι * s ^ (finrank ℝ V - 1) := by
  have h1 : closedBall (0 : V) 1 ⊆ ⋃ i, capCone (w i) c := by
    intro y hy
    rw [mem_closedBall_zero_iff] at hy
    rw [mem_iUnion]
    rcases eq_or_ne y 0 with rfl | hy0
    · obtain ⟨z, hz⟩ := exists_norm_eq V zero_le_one
      obtain ⟨i, -⟩ := hcover z hz
      exact ⟨i, by simp [capCone]⟩
    · have hn : 0 < ‖y‖ := norm_pos_iff.2 hy0
      obtain ⟨i, hi⟩ := hcover (‖y‖⁻¹ • y) (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
      refine ⟨i, hy, ?_⟩
      rwa [inner_smul_right, inv_mul_eq_div, le_div_iff₀ hn] at hi
  have hB0 : volume (closedBall (0 : V) 1) ≠ 0 :=
    (measure_closedBall_pos volume 0 one_pos).ne'
  have hB1 : volume (closedBall (0 : V) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  have h2 : 2 * volume (closedBall (0 : V) 1) ≤
      ENNReal.ofReal (Fintype.card ι * s ^ (finrank ℝ V - 1)) * volume (closedBall (0 : V) 1) := by
    calc 2 * volume (closedBall (0 : V) 1) ≤ 2 * ∑ i, volume (capCone (w i) c) :=
          mul_le_mul_right ((measure_mono h1).trans (measure_iUnion_fintype_le _ _)) 2
      _ = ∑ i, 2 * volume (capCone (w i) c) := Finset.mul_sum _ _ _
      _ ≤ ∑ _i : ι, ENNReal.ofReal (s ^ (finrank ℝ V - 1)) * volume (closedBall (0 : V) 1) :=
          Finset.sum_le_sum fun i _ => two_mul_volume_capCone_le (hw i) hc hs hcs
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have h3 := (ENNReal.mul_le_mul_iff_left hB0 hB1).1 h2
  rwa [← ENNReal.ofReal_ofNat, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3

end Volume

end SymRestr
