module

public import TopComb.AlmostSphericalSections.Basic
public import TopComb.AlmostSphericalSections.Nets
public import TopComb.AlmostSphericalSections.RandomRotations
public import TopComb.MeasureConcentration.SphereIsoperimetry
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Subspaces with a net outside a set of small measure

Let `B` be a set of small measure on the unit sphere of a Euclidean space `E`. Some rotated copy of
a fine net on the unit sphere of a `k`-dimensional subspace does not meet `B`, if `k` is not too
large. For a function `f` with the Lipschitz constant `1` and the set `B` of the points where `f` is
far from its median this gives a subspace on whose unit sphere `f` is almost constant.

The dimension of the subspace depends on the exponent in the concentration of measure on the sphere.
Here the exponent `t² n / 2` is used, which follows from the isoperimetric inequality.

* `TopComb.exists_submodule_net_notMem`: a net outside a set of small measure.
* `TopComb.exists_submodule_abs_sub_le_exp`: a subspace of dimension at least
  `δ² n / (8 log (8 / δ)) - 1` on whose unit sphere `|f - M| ≤ δ`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Proposition 14.3.4.
-/

public section

open MeasureTheory Metric Module TauCeti.Probability

open scoped NNReal

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : sphere (0 : E) 1 → ℝ} {M : ℝ} {k : ℕ}

/-- **A net outside a set of small measure.** Let `B` be a measurable set on the unit sphere of `E`
with `(1 + 2 / η)^k P B < 1`, where `k` is at most the dimension of `E`. Then there are a
`k`-dimensional subspace `L` and an `η`-net on the unit sphere of `L` that does not meet `B`. -/
theorem exists_submodule_net_notMem {B : Set (sphere (0 : E) 1)} (hB : MeasurableSet B)
    (hk : k ≤ finrank ℝ E) {η : ℝ} (hη : 0 < η)
    (h : (1 + 2 / η) ^ k * (uniformSphereMeasure E).real B < 1) :
    ∃ (L : Submodule ℝ E) (N : Finset L), finrank ℝ L = k ∧ (∀ y ∈ N, ‖y‖ = 1) ∧
      (∀ x : L, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ η) ∧
        ∀ u : sphere (0 : E) 1, ∀ y ∈ N, (y : E) = u → u ∉ B := by
  classical
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_finrank hk
  set L₀ := Submodule.span ℝ (Set.range w) with hL₀
  have hdim : finrank ℝ L₀ = k := by rw [hL₀, finrank_span_eq_card hw, Fintype.card_fin]
  obtain ⟨N₀, hN1, hN2, hN3⟩ := exists_finset_net_sphere L₀ hη
  let j : {y // y ∈ N₀} → sphere (0 : E) 1 := fun y =>
    ⟨y.1, mem_sphere_zero_iff_norm.2 (hN1 y.1 y.2)⟩
  have hcard : ((N₀.attach.image j).card : ℝ) ≤ (1 + 2 / η) ^ k := by
    refine le_trans (Nat.cast_le.2 (Finset.card_image_le.trans Finset.card_attach.le)) ?_
    rwa [hdim] at hN3
  obtain ⟨e, he⟩ := exists_linearIsometryEquiv_avoiding (N₀.attach.image j) hB
    ((mul_le_mul_of_nonneg_right hcard measureReal_nonneg).trans_lt h)
  refine ⟨L₀.map (e : E →ₗ[ℝ] E), N₀.image (e.submoduleMap L₀), ?_, ?_, ?_, ?_⟩
  · rw [← hdim]
    exact (e.submoduleMap L₀).toLinearEquiv.finrank_eq.symm
  · simp only [Finset.mem_image]
    rintro _ ⟨y, hy, rfl⟩
    rw [LinearIsometryEquiv.norm_map, hN1 y hy]
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hN2 ((e.submoduleMap L₀).symm x) (by
      rw [LinearIsometryEquiv.norm_map, hx])
    refine ⟨_, Finset.mem_image_of_mem _ hy, ?_⟩
    rw [← (e.submoduleMap L₀).symm.norm_map, map_sub, LinearIsometryEquiv.symm_apply_apply]
    exact hxy
  · simp only [Finset.mem_image]
    rintro u _ ⟨y, hy, rfl⟩ hu
    have h1 := he (j ⟨y, hy⟩) (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))
    have h2 : isometrySphereMap e (j ⟨y, hy⟩) = u :=
      Subtype.ext ((coe_isometrySphereMap e _).trans hu)
    rwa [h2] at h1

/-- **Lipschitz functions are almost constant on subspaces** (J. Matoušek, *Lectures on Discrete
Geometry*, Proposition 14.3.4). Let `f` be a function on the unit sphere of the `n`-dimensional
space `E` with the Lipschitz constant `1` and a median `M`, and let `0 < δ ≤ 1`. There is a subspace
`L` of dimension at least `δ² n / (8 log (8 / δ)) - 1` such that `|f - M| ≤ δ` on the unit sphere of
`L`. The proof uses a net with the distance `δ / 4` on which `|f - M| < 3 δ / 4`. -/
theorem exists_submodule_abs_sub_le_exp (hf : LipschitzWith 1 f)
    (hM : 1 / 2 ≤ (uniformSphereMeasure E).real {x | f x ≤ M})
    (hM' : 1 / 2 ≤ (uniformSphereMeasure E).real {x | M ≤ f x}) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∃ L : Submodule ℝ E, δ ^ 2 * finrank ℝ E / (8 * Real.log (8 / δ)) - 1 ≤ finrank ℝ L ∧
      ∀ u : sphere (0 : E) 1, (u : E) ∈ L → |f u - M| ≤ δ := by
  set n := finrank ℝ E with hn
  have hlog : 1 ≤ Real.log (8 / δ) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hδ]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  set X := δ ^ 2 * n / (8 * Real.log (8 / δ)) with hX
  have hX0 : 0 ≤ X := by positivity
  rcases le_or_gt X 1 with hX1 | hX1
  · refine ⟨⊥, by rw [finrank_bot]; push_cast; linarith, fun u hu => ?_⟩
    have h1 := mem_sphere_zero_iff_norm.1 u.2
    rw [(Submodule.mem_bot ℝ).1 hu, norm_zero] at h1
    exact absurd h1 (by norm_num)
  obtain ⟨k, hk⟩ : ∃ k, ⌈X⌉₊ = k + 1 := Nat.exists_eq_succ_of_ne_zero
    (Nat.ceil_pos.2 (by linarith)).ne'
  have hk1 : (k : ℝ) < X := Nat.lt_ceil.1 (by omega)
  have hk2 : X - 1 ≤ k := by
    have h1 := Nat.le_ceil X
    rw [hk] at h1
    push_cast at h1
    linarith
  have hk0 : 1 ≤ k := by
    have h1 := Nat.lt_ceil.2 (show ((1 : ℕ) : ℝ) < X by simpa using hX1)
    omega
  have hδn : δ ^ 2 * n ≤ n := by
    have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hn2 : 2 ≤ n := by
    have h1 : (2 : ℝ) ≤ n := by
      rw [hX, lt_div_iff₀ (by positivity)] at hX1
      linarith
    exact_mod_cast h1
  have hkey : k * Real.log (8 / δ) < δ ^ 2 * n / 8 := by
    rw [hX, lt_div_iff₀ (by positivity)] at hk1
    linarith
  have hkn : k ≤ n := by
    have h1 : (k : ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact_mod_cast h1
  have hB : MeasurableSet {x | 3 / 4 * δ ≤ |f x - M|} :=
    measurableSet_le measurable_const (hf.continuous.sub continuous_const).abs.measurable
  obtain ⟨L, N, hL, hN1, hN2, hN3⟩ := exists_submodule_net_notMem hB hkn
    (show 0 < δ / 4 by positivity) (by
      have h1 : 4 * (1 + 2 / (δ / 4)) ^ k ≤ Real.exp (2 * (k * Real.log (8 / δ))) := by
        rw [two_mul, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity), ← mul_pow]
        have h2 : 1 + 2 / (δ / 4) ≤ 9 / δ := by
          rw [show 2 / (δ / 4) = 8 / δ by field_simp; norm_num, show 9 / δ = 1 / δ + 8 / δ by ring]
          linarith [(one_le_div hδ).2 hδ1]
        calc 4 * (1 + 2 / (δ / 4)) ^ k ≤ 4 ^ k * (9 / δ) ^ k :=
              mul_le_mul (le_self_pow₀ (by norm_num) (by omega))
                (pow_le_pow_left₀ (by positivity) h2 k) (by positivity) (by positivity)
          _ = (4 * (9 / δ)) ^ k := (mul_pow _ _ _).symm
          _ ≤ (8 / δ * (8 / δ)) ^ k := by
              refine pow_le_pow_left₀ (by positivity) ?_ k
              rw [div_mul_div_comm, mul_div_assoc', div_le_div_iff₀ hδ (by positivity)]
              nlinarith [mul_pos hδ hδ]
      have h3 := uniformSphereMeasure_le_abs_sub_exp hn2 hf one_pos hM hM'
        (t := 3 / 4 * δ) (by positivity)
      rw [NNReal.coe_one, ← hn] at h3
      calc _ ≤ (1 + 2 / (δ / 4)) ^ k *
              (4 * Real.exp (-(3 / 4 * δ) ^ 2 * n / (2 * 1 ^ 2))) := by gcongr
        _ = 4 * (1 + 2 / (δ / 4)) ^ k * Real.exp (-(9 / 32 * (δ ^ 2 * n))) := by
            rw [show -(3 / 4 * δ) ^ 2 * (n : ℝ) / (2 * 1 ^ 2) = -(9 / 32 * (δ ^ 2 * n)) by ring]
            ring
        _ ≤ Real.exp (2 * (k * Real.log (8 / δ))) * Real.exp (-(9 / 32 * (δ ^ 2 * n))) := by
            gcongr
        _ < 1 := by
            rw [← Real.exp_add, Real.exp_lt_one_iff]
            have : 0 ≤ δ ^ 2 * n := by positivity
            linarith)
  refine ⟨L, by rwa [hL], fun u hu => ?_⟩
  obtain ⟨y, hy, huy⟩ := hN2 ⟨u, hu⟩ (mem_sphere_zero_iff_norm.1 u.2)
  let v : sphere (0 : E) 1 := ⟨y, mem_sphere_zero_iff_norm.2 (hN1 y hy)⟩
  have h1 : |f u - f v| ≤ δ / 4 := by
    have h2 := hf.dist_le_mul u v
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm (u : E), Real.dist_eq] at h2
    exact h2.trans huy
  have h2 : |f v - M| < 3 / 4 * δ := not_le.1 (hN3 v y hy rfl)
  linarith [abs_sub_le (f u) (f v) M]

end TopComb
