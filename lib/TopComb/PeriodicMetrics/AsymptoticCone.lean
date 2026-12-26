module

public import TopComb.MetricConvergence.ScaledSpace
public import TopComb.PeriodicMetrics.StableNorm

/-!
# The asymptotic cone of a lattice with an invariant metric

Let `p` be an invariant metric on a lattice `L` in `V`, written as a seminorm `p g = d (0, g)`, and
let `N` be its stable norm. The maps `g ↦ c • g` from `L` with the metric `c * d` to `V` with the
seminorm `N` change distances in balls of a fixed radius of the norm of `V` by an amount that tends
to `0` for `c → 0` (`eventually_abs_mul_sub_stableNorm_le`). If `N` is a norm, then the space
`(V, N)` is the asymptotic cone of `(L, d)`: the maps satisfy the conditions of the pointed
convergence of the spaces `(L, c * d, 0)` to `(V, N, 0)` (`eventually_smul_approx`). If moreover
`p - N` is bounded, then the Gromov–Hausdorff distance of `(L, d)` and `(V, N)` is finite
(`correspondenceEGHDist_ne_top_of_le_stableNorm_add`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 8.5.4 and
  Remark 8.5.9
-/

@[expose] public section

open Filter Module Set Topology Metric TopComb.MetricConvergence

namespace TopComb.PeriodicMetrics

/-- For small `c > 0` the map `g ↦ c • g` from `L` with the distances `c * p (g - h)` to `V` with
the stable norm of `p` changes the distances in the ball `c * ‖g‖ ≤ R` by at most `ε`. Here the
stable norm can be any seminorm. -/
theorem eventually_abs_mul_sub_stableNorm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    (p : AddGroupSeminorm L) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ g h : L, c * ‖g‖ ≤ R → c * ‖h‖ ≤ R →
      |c * p (g - h) - stableNorm p (c • (g : V) - c • (h : V))| ≤ ε := by
  obtain ⟨C, hC, h⟩ := exists_le_stableNorm_add p (ε := ε / (4 * R + 1)) (by positivity)
  have hlim : Tendsto (fun c : ℝ ↦ c * C) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using tendsto_id.mul_const (x := 𝓝 (0 : ℝ)) C)
  filter_upwards [hlim.eventually_le_const (half_pos hε), self_mem_nhdsWithin]
    with c hc hc0 g g' hg hg'
  have hc0 : 0 < c := hc0
  rw [← smul_sub, map_smul_eq_mul, Real.norm_of_nonneg hc0.le, ← mul_sub, abs_mul, abs_of_pos hc0]
  have h1 : stableNorm p ((g : V) - g') ≤ p (g - g') := stableNorm_le p (g - g')
  have h2 : p (g - g') ≤ stableNorm p ((g : V) - g') + ε / (4 * R + 1) * ‖g - g'‖ + C := h (g - g')
  rw [abs_of_nonneg (sub_nonneg.2 h1)]
  have h3 : c * ‖g - g'‖ ≤ 2 * R :=
    (mul_le_mul_of_nonneg_left (norm_sub_le g g') hc0.le).trans (by linarith)
  have h4 : ε / (4 * R + 1) * (c * ‖g - g'‖) ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc c * (p (g - g') - stableNorm p ((g : V) - g'))
      ≤ c * (ε / (4 * R + 1) * ‖g - g'‖ + C) := mul_le_mul_of_nonneg_left (by linarith) hc0.le
    _ = ε / (4 * R + 1) * (c * ‖g - g'‖) + c * C := by ring
    _ ≤ ε := by linarith

/-- **The asymptotic cone of a lattice with an invariant metric.** Let the stable norm `N` of `p` be
a norm. For all `R` and `ε > 0` and all sufficiently small `c > 0`, the map `g ↦ c • g` changes the
distances `c * p (g - h)` of the points of the ball `c * p g ≤ R` by at most `ε`, and the image of
this ball meets the `ε`-neighbourhood of every point of the ball of radius `R - ε` of `(V, N)`. (D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 8.5.4 (2).) -/
theorem eventually_smul_approx {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    (p : AddGroupSeminorm L) (hN : ∀ x, stableNorm p x = 0 → x = 0) {R ε : ℝ} (hR : 0 ≤ R)
    (hε : 0 < ε) :
    ∀ᶠ c : ℝ in 𝓝[>] 0,
      (∀ g h : L, c * p g ≤ R → c * p h ≤ R →
        |stableNorm p (c • (g : V) - c • (h : V)) - c * p (g - h)| ≤ ε) ∧
      ∀ v, stableNorm p v ≤ R - ε → ∃ g : L, c * p g ≤ R ∧ stableNorm p (c • (g : V) - v) ≤ ε := by
  obtain ⟨a, ha, haN⟩ := exists_mul_norm_le hN
  obtain ⟨K, hK, hKN⟩ := exists_seminorm_le_mul_norm (stableNorm p)
  obtain ⟨r, E, hE0, hE, -⟩ := exists_rounding L
  have hlim : Tendsto (fun c : ℝ ↦ c * (K * E)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using tendsto_id.mul_const (x := 𝓝 (0 : ℝ)) (K * E))
  have hlim' : Tendsto (fun c : ℝ ↦ c * E) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using tendsto_id.mul_const (x := 𝓝 (0 : ℝ)) E)
  filter_upwards [eventually_abs_mul_sub_stableNorm_le p (R := R / a + 1) (by positivity)
      (half_pos hε),
    hlim.eventually_le_const (half_pos hε), hlim'.eventually_le_const one_pos,
    self_mem_nhdsWithin] with c h1 h2 h3 hc
  have hc : 0 < c := hc
  have hball {g : L} (hg : c * stableNorm p g ≤ R) : c * ‖g‖ ≤ R / a := by
    rw [le_div_iff₀ ha, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) hg
    rw [mul_comm]
    exact haN g
  have hball' {g : L} (hg : c * p g ≤ R) : c * ‖g‖ ≤ R / a + 1 :=
    (hball ((mul_le_mul_of_nonneg_left (stableNorm_le p g) hc.le).trans hg)).trans (by linarith)
  refine ⟨fun g h hg hh ↦ ?_, fun v hv ↦ ?_⟩
  · rw [abs_sub_comm]
    exact (h1 g h (hball' hg) (hball' hh)).trans (by linarith)
  · set g := r (c⁻¹ • v)
    have h4 : c • (g : V) - v = c • ((g : V) - c⁻¹ • v) := by
      rw [smul_sub, smul_inv_smul₀ hc.ne']
    have h5 : ‖c • (g : V) - v‖ ≤ c * E := by
      rw [h4, norm_smul, Real.norm_of_nonneg hc.le]
      exact mul_le_mul_of_nonneg_left (hE _) hc.le
    have h6 : stableNorm p (c • (g : V) - v) ≤ ε / 2 := by
      refine ((hKN _).trans (mul_le_mul_of_nonneg_left h5 hK.le)).trans ?_
      linarith [mul_left_comm K c E]
    have h7 : c * ‖g‖ ≤ R / a + 1 := by
      have h8 : ‖v‖ ≤ R / a := by
        rw [le_div_iff₀ ha, mul_comm]
        exact (haN v).trans (by linarith)
      have h9 : c * ‖(g : V)‖ = ‖c • (g : V)‖ := by rw [norm_smul, Real.norm_of_nonneg hc.le]
      change c * ‖(g : V)‖ ≤ _
      rw [h9]
      linarith [norm_le_norm_add_norm_sub' (c • (g : V)) v]
    have h8 := h1 g 0 h7 (by rw [norm_zero, mul_zero]; positivity)
    rw [sub_zero, ZeroMemClass.coe_zero, smul_zero, sub_zero, abs_le] at h8
    have h9 : stableNorm p (c • (g : V)) ≤ stableNorm p (c • (g : V) - v) + stableNorm p v := by
      simpa using map_add_le_add (stableNorm p) (c • (g : V) - v) v
    exact ⟨g, by linarith [h8.2], by linarith⟩

/-- **Finite distance from the asymptotic cone.** Let `X` be the lattice `L` with an invariant
metric `p` that differs from its stable norm by a bounded function, for example with the word metric
of a finite set of generators, and let `W` be `V` with the stable norm, assumed to be a norm. Then
the Gromov–Hausdorff distance of `X` and `W` is finite. (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Remark 8.5.9.) -/
theorem correspondenceEGHDist_ne_top_of_le_stableNorm_add {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {L : Submodule ℤ V} [DiscreteTopology L]
    [IsZLattice ℝ L] {p : AddGroupSeminorm L} {C : ℝ}
    (hC : ∀ g, p g ≤ stableNorm p g + C) {X : Type*} [MetricSpace X] (e : X ≃ L)
    (he : ∀ x y, dist x y = p (e x - e y)) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : V ≃ₗ[ℝ] W) (hf : ∀ v, ‖f v‖ = stableNorm p v) : correspondenceEGHDist X W ≠ ⊤ := by
  obtain ⟨r, E, hE0, hE, -⟩ := exists_rounding L
  obtain ⟨K, hK, hKN⟩ := exists_seminorm_le_mul_norm (stableNorm p)
  have h : IsApproxIsometry (max C (K * E)) fun x ↦ f (e x) := by
    refine ⟨fun x y ↦ ?_, fun w ↦ ⟨e.symm (r (f.symm w)), ?_⟩⟩
    · have h1 : stableNorm p ((e x : V) - e y) ≤ p (e x - e y) := stableNorm_le p (e x - e y)
      have h2 : p (e x - e y) ≤ stableNorm p ((e x : V) - e y) + C := hC (e x - e y)
      rw [dist_eq_norm, ← map_sub, hf, he, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)]
      exact le_trans (by linarith) (le_max_left _ _)
    · have h1 : f (r (f.symm w)) - w = f ((r (f.symm w) : V) - f.symm w) := by simp
      rw [Equiv.apply_symm_apply, dist_eq_norm, h1, hf]
      exact ((hKN _).trans (mul_le_mul_of_nonneg_left (hE _) hK.le)).trans (le_max_right _ _)
  exact ne_top_of_le_ne_top (by simp) h.correspondenceEGHDist_le

end TopComb.PeriodicMetrics
