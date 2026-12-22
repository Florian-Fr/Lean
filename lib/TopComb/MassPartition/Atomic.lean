module

public import TopComb.MassPartition.Masses

/-!
# Open orthants for measures with atoms

An equipartition theorem for absolutely continuous probability measures gives an upper
bound on the mass of each open orthant for arbitrary probability measures. The bound
is attained as an inequality in a limit of equipartitions of smoothed measures.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace TopComb.MassPartition

open TopComb.Products

variable {d k j : ℕ}

/-- If the cuts converge and all the smoothed masses of a given open orthant are
bounded by `c`, so is the mass of the limiting open orthant. -/
theorem measure_orthant_le_of_smoothMeasure_le (μ : Measure (E d)) [SFinite μ]
    {x : ℕ → Fin k → Examples.Sphere d} {x₀ : Fin k → Examples.Sphere d}
    (hx : Tendsto x atTop (𝓝 x₀)) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (β : Fin k → ZMod 2) {c : ℝ≥0∞}
    (h : ∀ n, smoothMeasure μ (r n) (orthant (fun i => (x n i : E (d + 1))) β) ≤ c) :
    μ (orthant (fun i => (x₀ i : E (d + 1))) β) ≤ c := by
  let O := orthant (fun i => (x₀ i : E (d + 1))) β
  let f (n : ℕ) (y : E d) :=
    cond volume (Metric.ball (0 : E d) ((r n : ℝ) + 1)⁻¹)
      {z | y + z ∈ orthant (fun i => (x n i : E (d + 1))) β}
  have hm : ∀ n, Measurable (f n) := fun n =>
    measurable_measure_prodMk_left (measurable_add_pair (measurableSet_orthant _ β))
  rw [← lintegral_indicator_one (measurableSet_orthant _ β)]
  calc
    _ ≤ ∫⁻ y, liminf (fun n => f n y) atTop ∂μ := by
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ O
      · have hne : ∀ i, hypValue (x₀ i : E (d + 1)) y ≠ 0 := fun i heq => by
          have := hy i
          simp [heq] at this
        exact (tendsto_cond_ball_orthant hx hr hne β).liminf_eq.ge
      · rw [indicator_of_notMem hy]
        exact bot_le
    _ ≤ liminf (fun n => ∫⁻ y, f n y ∂μ) atTop := lintegral_liminf_le hm
    _ ≤ c := by
      simp_rw [smoothMeasure_apply _ _ (measurableSet_orthant _ β)] at h
      exact liminf_le_of_frequently_le (Eventually.of_forall h).frequently

/-- An open orthant bound for arbitrary probability measures in any dimension
admitting equipartitions of absolutely continuous probability measures. Atoms lying
on the hyperplanes do not contribute to the open orthants. -/
theorem EquipartPropK.exists_affineOrthant_le (hj : 1 ≤ j) (h : EquipartPropK j k d)
    (μ : Fin j → Measure (E d)) [∀ l, IsProbabilityMeasure (μ l)] :
    ∃ (u : Fin k → E d) (a : Fin k → ℝ), (∀ i, u i ≠ 0) ∧
      ∀ l β, μ l (affineOrthant u a β) ≤ (2 ^ k)⁻¹ := by
  classical
  choose x hx using fun n : ℕ => h (fun l => smoothMeasure (μ l) n) fun l =>
    ⟨inferInstance, smoothMeasure_absolutelyContinuous _ n⟩
  obtain ⟨x₀, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := x) fun _ => trivial
  refine ⟨fun i => hypNormal (x₀ i : E (d + 1)),
    fun i => (x₀ i : E (d + 1)) (Fin.last d), ?_, fun l β =>
    measure_orthant_le_of_smoothMeasure_le (μ l) hlim hφ.tendsto_atTop β
      (fun n => (hx (φ n) l β).le)⟩
  -- If a plane escapes to infinity, one limiting open half-space contains every
  -- point. The opposite side contains an orthant of fixed positive mass at each scale.
  intro i hi
  have hn : (x₀ i : E (d + 1)) ≠ 0 := fun h0 => by simpa [h0] using (x₀ i).2
  have ha := (hypNormal_ne_zero_or hn).resolve_left (by simpa using hi)
  let b : ZMod 2 := if (x₀ i : E (d + 1)) (Fin.last d) < 0 then 0 else 1
  let H (v : Examples.Sphere d) :=
    orthant (fun _ : Fin 1 => (v : E (d + 1))) (fun _ => b)
  have hfull : H (x₀ i) = univ := by
    refine eq_univ_of_forall fun y m => ?_
    simp only [hypValue, hi, inner_zero_left, zero_sub, b]
    split_ifs with hb
    · rw [walshSign_zero]
      linarith
    · rw [walshSign_one]
      exact by simpa using lt_of_le_of_ne (le_of_not_gt hb) (Ne.symm ha)
  let l : Fin j := ⟨0, hj⟩
  have hbound (n : ℕ) :
      smoothMeasure (μ l) (φ n) (H (x (φ n) i)) ≤ 1 - (2 ^ k)⁻¹ := by
    let O := orthant (fun m => (x (φ n) m : E (d + 1))) (fun _ => b + 1)
    have hdis : H (x (φ n) i) ⊆ Oᶜ := by
      intro y hy hy'
      have h₁ := hy 0
      have h₂ := hy' i
      rw [walshSign_add_one, neg_mul] at h₂
      exact (not_lt.mpr h₁.le) (neg_pos.mp h₂)
    refine (measure_mono hdis).trans ?_
    unfold O
    rw [measure_compl (measurableSet_orthant _ _) (measure_ne_top _ _), measure_univ, hx]
  have ht : Tendsto (fun n (_ : Fin 1) => x (φ n) i) atTop (𝓝 (fun _ => x₀ i)) :=
    tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mp hlim i
  have hup : μ l (H (x₀ i)) ≤ 1 - (2 ^ k)⁻¹ :=
    measure_orthant_le_of_smoothMeasure_le (μ l) ht hφ.tendsto_atTop (fun _ => b) hbound
  rw [hfull, measure_univ] at hup
  exact (not_lt.mpr hup) (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (ENNReal.inv_ne_zero.mpr (by simp)))

open scoped Classical

/-- The empirical probability measure of a finite configuration. The empty
configuration uses a Dirac mass at zero so that empty classes can be included. -/
def empiricalMass {n : ℕ} (p : Fin n → E d) : Measure (E d) :=
  if n = 0 then Measure.dirac 0 else (n : ℝ≥0∞)⁻¹ • Measure.count.map p

instance isProbabilityMeasure_empiricalMass {n : ℕ} (p : Fin n → E d) :
    IsProbabilityMeasure (empiricalMass p) := by
  unfold empiricalMass
  split
  · infer_instance
  · rename_i hn
    constructor
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_of_finite p)
      MeasurableSet.univ, preimage_univ]
    simp [Measure.count_univ, ENat.card_eq_coe_fintype_card,
      ENNReal.inv_mul_cancel (by exact_mod_cast hn : (n : ℝ≥0∞) ≠ 0) (by simp)]

/-- A mass bound for the empirical measure bounds the number of labels in a cell. -/
theorem card_mul_le_of_empiricalMass_le {n : ℕ} (p : Fin n → E d)
    {s : Set (E d)} (hs : MeasurableSet s) (h : empiricalMass p s ≤ (2 ^ k)⁻¹) :
    2 ^ k * (Finset.univ.filter (fun i => p i ∈ s)).card ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hpre : p ⁻¹' s = ↑(Finset.univ.filter (fun i => p i ∈ s)) := by
    ext y
    simp
  rw [empiricalMass, ite_eq_right hn.ne', smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_of_finite p) hs, hpre, Measure.count_apply_finset,
    ENNReal.inv_mul_le_iff (by positivity) (by simp), ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), mul_comm] at h
  exact_mod_cast h

/-- A discrete partition for any family of finite labeled configurations, whenever
the corresponding mass equipartition theorem holds. Locations may coincide. -/
theorem MassEquipartPropK.discrete (hj : 1 ≤ j) (h : MassEquipartPropK j k d)
    {n : Fin j → ℕ} (p : ∀ l, Fin (n l) → E d) :
    ∃ (u : Fin k → E d) (a : Fin k → ℝ), (∀ i, u i ≠ 0) ∧
      ∀ l β, 2 ^ k * (Finset.univ.filter (fun i => p l i ∈ affineOrthant u a β)).card ≤ n l := by
  obtain ⟨u, a, hu, hle⟩ := h.equipartPropK.exists_affineOrthant_le hj
    (fun l => empiricalMass (p l))
  refine ⟨u, a, hu, fun l β => card_mul_le_of_empiricalMass_le (p l) ?_ (hle l β)⟩
  rw [affineOrthant_eq_orthant]
  exact measurableSet_orthant _ β

end TopComb.MassPartition
