module

public import TopComb.AlmostSphericalSections.Basic
public import TopComb.AlmostSphericalSections.Nets
public import TopComb.AlmostSphericalSections.RandomRotations
public import TopComb.MeasureConcentration.Sphere
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Subspaces on which a Lipschitz function is almost constant

Let `f` be a function on the unit sphere of `ℝⁿ` with Lipschitz constant `1`, and let `M` be a
median of `f`. By measure concentration `f` is close to `M` at all points of a finite set `ρ N`,
where `N` is a net on the unit sphere of a `k`-dimensional subspace and `ρ` is a suitable rotation,
provided that `N` is not too large. Hence `f` is close to `M` on the whole unit sphere of a
`k`-dimensional subspace. If `f` is the restriction of a norm, then a net with a fixed distance
suffices, and the norm is within a factor `2` on the unit sphere of a subspace of dimension at least
`n M² / 7000`.

* `TopComb.exists_submodule_net_abs_sub_lt`: a rotated net.
* `TopComb.exists_submodule_abs_sub_le`: Lipschitz functions.
* `TopComb.exists_submodule_seminorm_bounds`: norms.
* `TopComb.IsSymmetricBody.exists_section_ge_median_sq`: sections of symmetric convex bodies.

## References

* V. D. Milman, *New proof of the theorem of A. Dvoretzky on intersections of convex bodies*,
  Funct. Anal. Appl. 5 (1971), 288–295.
* T. Figiel, J. Lindenstrauss, V. D. Milman, *The dimension of almost spherical sections of convex
  bodies*, Acta Math. 139 (1977), 53–94.
* J. Matoušek, *Lectures on Discrete Geometry*, Proposition 14.3.4 and Theorem 14.4.5.
-/

public section

open MeasureTheory Metric Module TauCeti.Probability

open scoped NNReal

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : sphere (0 : E) 1 → ℝ} {M : ℝ} {k : ℕ}

/-- **A rotated net.** Let `f` be a function on the unit sphere of `E` with the Lipschitz constant
`K` and a median `M`. If `4 (1 + 2 / η)^k exp (-s² n / (4 K²)) < 1`, where `n` is the dimension of
`E` and `k ≤ n`, then there are a `k`-dimensional subspace `L` and an `η`-net on the unit sphere of
`L` such that `|f - M| < s` at the points of the net. -/
theorem exists_submodule_net_abs_sub_lt {K : ℝ≥0} (hf : LipschitzWith K f)
    (hM : 1 / 2 ≤ (uniformSphereMeasure E).real {x | f x ≤ M})
    (hM' : 1 / 2 ≤ (uniformSphereMeasure E).real {x | M ≤ f x}) (hk : k ≤ finrank ℝ E) {η s : ℝ}
    (hη : 0 < η) (hs : 0 ≤ s)
    (h : 4 * (1 + 2 / η) ^ k * Real.exp (-s ^ 2 * finrank ℝ E / (4 * K ^ 2)) < 1) :
    ∃ (L : Submodule ℝ E) (N : Finset L), finrank ℝ L = k ∧ (∀ y ∈ N, ‖y‖ = 1) ∧
      (∀ x : L, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ η) ∧
        ∀ u : sphere (0 : E) 1, ∀ y ∈ N, (y : E) = u → |f u - M| < s := by
  classical
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_finrank hk
  set L₀ := Submodule.span ℝ (Set.range w) with hL₀
  have hdim : finrank ℝ L₀ = k := by rw [hL₀, finrank_span_eq_card hw, Fintype.card_fin]
  obtain ⟨N₀, hN1, hN2, hN3⟩ := exists_finset_net_sphere L₀ hη
  let j : {y // y ∈ N₀} → sphere (0 : E) 1 := fun y =>
    ⟨y.1, mem_sphere_zero_iff_norm.2 (hN1 y.1 y.2)⟩
  have hB : MeasurableSet {x | s ≤ |f x - M|} :=
    measurableSet_le measurable_const (hf.continuous.sub continuous_const).abs.measurable
  have hcard : ((N₀.attach.image j).card : ℝ) ≤ (1 + 2 / η) ^ k := by
    refine le_trans (Nat.cast_le.2 (Finset.card_image_le.trans Finset.card_attach.le)) ?_
    rwa [hdim] at hN3
  obtain ⟨e, he⟩ := exists_linearIsometryEquiv_avoiding (N₀.attach.image j) hB (by
    calc ((N₀.attach.image j).card : ℝ) * (uniformSphereMeasure E).real {x | s ≤ |f x - M|}
        ≤ (1 + 2 / η) ^ k * (4 * Real.exp (-s ^ 2 * finrank ℝ E / (4 * K ^ 2))) :=
          mul_le_mul hcard (uniformSphereMeasure_le_abs_sub hf hM hM' hs) measureReal_nonneg
            (by positivity)
      _ < 1 := by linarith)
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
    rw [h2] at h1
    exact not_le.1 h1

/-- **Lipschitz functions are almost constant on subspaces** (J. Matoušek, *Lectures on Discrete
Geometry*, Proposition 14.3.4). Let `f` be a function on the unit sphere of the `n`-dimensional
space `E` with the Lipschitz constant `1` and a median `M`, and let `0 < δ ≤ 1`. There is a subspace
`L` of dimension at least `δ² n / (16 log (20 / δ)) - 1` such that `|f - M| ≤ δ` on the unit sphere
of `L`. -/
theorem exists_submodule_abs_sub_le (hf : LipschitzWith 1 f)
    (hM : 1 / 2 ≤ (uniformSphereMeasure E).real {x | f x ≤ M})
    (hM' : 1 / 2 ≤ (uniformSphereMeasure E).real {x | M ≤ f x}) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∃ L : Submodule ℝ E, δ ^ 2 * finrank ℝ E / (16 * Real.log (20 / δ)) - 1 ≤ finrank ℝ L ∧
      ∀ u : sphere (0 : E) 1, (u : E) ∈ L → |f u - M| ≤ δ := by
  set n := finrank ℝ E with hn
  have hlog : 1 ≤ Real.log (20 / δ) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hδ]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  set X := δ ^ 2 * n / (16 * Real.log (20 / δ)) with hX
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
  have hkey : k * Real.log (20 / δ) < δ ^ 2 * n / 16 := by
    rw [hX, lt_div_iff₀ (by positivity)] at hk1
    linarith
  have hkn : k ≤ n := by
    have h1 : (k : ℝ) ≤ n := by
      have h2 : δ ^ 2 * n / 16 ≤ n := by
        have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact_mod_cast h1
  obtain ⟨L, N, hL, hN1, hN2, hN3⟩ := exists_submodule_net_abs_sub_lt hf hM hM' hkn
    (half_pos hδ) (half_pos hδ).le (by
      have h1 : 4 * (1 + 2 / (δ / 2)) ^ k ≤ Real.exp (k * Real.log (20 / δ)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
        have h2 : 1 + 2 / (δ / 2) ≤ 5 / δ := by
          rw [show 2 / (δ / 2) = 4 / δ by field_simp; norm_num, show 5 / δ = 1 / δ + 4 / δ by ring]
          linarith [(one_le_div hδ).2 hδ1]
        calc 4 * (1 + 2 / (δ / 2)) ^ k ≤ 4 ^ k * (5 / δ) ^ k :=
              mul_le_mul (le_self_pow₀ (by norm_num) (by omega))
                (pow_le_pow_left₀ (by positivity) h2 k) (by positivity) (by positivity)
          _ = (20 / δ) ^ k := by rw [← mul_pow]; congr 1; ring
      calc 4 * (1 + 2 / (δ / 2)) ^ k * Real.exp (-(δ / 2) ^ 2 * n / (4 * ((1 : ℝ≥0) : ℝ) ^ 2))
          ≤ Real.exp (k * Real.log (20 / δ)) * Real.exp (-(δ ^ 2 * n / 16)) := by
            refine mul_le_mul h1 (le_of_eq ?_) (Real.exp_pos _).le (Real.exp_pos _).le
            rw [NNReal.coe_one]
            congr 1
            ring
        _ < 1 := by
            rw [← Real.exp_add, Real.exp_lt_one_iff]
            linarith)
  refine ⟨L, by rwa [hL], fun u hu => ?_⟩
  have hu1 := mem_sphere_zero_iff_norm.1 u.2
  obtain ⟨y, hy, huy⟩ := hN2 ⟨u, hu⟩ hu1
  let v : sphere (0 : E) 1 := ⟨y, mem_sphere_zero_iff_norm.2 (hN1 y hy)⟩
  have h1 : |f u - f v| ≤ δ / 2 := by
    have h2 := hf.dist_le_mul u v
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm (u : E), Real.dist_eq] at h2
    exact h2.trans huy
  have h2 := hN3 v y hy rfl
  linarith [abs_sub_le (f u) (f v) M]

/-- **Almost constant norms** (J. Matoušek, *Lectures on Discrete Geometry*, Theorem 14.4.5). Let
`p` be a seminorm on the `n`-dimensional space `E` with `p x ≤ ‖x‖`, and let `M > 0` be a median of
`p` on the unit sphere. There is a subspace `L` of dimension at least `n M² / 7000`, and of
dimension at least `1`, such that the values of `p` on the unit sphere of `L` lie between `a` and
`2 a` for a number `a > 0`. -/
theorem exists_submodule_seminorm_bounds (p : Seminorm ℝ E) (hp : ∀ x, p x ≤ ‖x‖) (hM0 : 0 < M)
    (hM : 1 / 2 ≤ (uniformSphereMeasure E).real {x : sphere (0 : E) 1 | p x ≤ M})
    (hM' : 1 / 2 ≤ (uniformSphereMeasure E).real {x : sphere (0 : E) 1 | M ≤ p x}) :
    ∃ L : Submodule ℝ E, finrank ℝ E * M ^ 2 / 7000 ≤ finrank ℝ L ∧ 1 ≤ finrank ℝ L ∧
      ∃ a : ℝ, 0 < a ∧ ∀ x ∈ L, ‖x‖ = 1 → a ≤ p x ∧ p x ≤ 2 * a := by
  set n := finrank ℝ E with hn
  obtain ⟨u, hu⟩ : {x : sphere (0 : E) 1 | M ≤ p x}.Nonempty := by
    refine Set.nonempty_iff_ne_empty.2 fun h => ?_
    rw [h, measureReal_empty] at hM'
    norm_num at hM'
  have hu1 : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  have hu0 : (u : E) ≠ 0 := fun h => by simp [h] at hu1
  have hM1 : M ≤ 1 := (show M ≤ p u from hu).trans ((hp u).trans hu1.le)
  rcases le_or_gt (n * M ^ 2 / 7000 : ℝ) 1 with hX | hX
  · refine ⟨ℝ ∙ (u : E), ?_, (finrank_span_singleton hu0).ge, p u, hM0.trans_le hu,
      fun x hx hx1 => ?_⟩
    · rw [finrank_span_singleton hu0, Nat.cast_one]
      exact hX
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [norm_smul, hu1, mul_one] at hx1
      have h1 : 0 ≤ p u := apply_nonneg p _
      rw [map_smul_eq_mul, hx1, one_mul]
      exact ⟨le_rfl, by linarith⟩
  set k := ⌈(n * M ^ 2 / 7000 : ℝ)⌉₊ with hk
  have hk1 : (n * M ^ 2 / 7000 : ℝ) ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < n * M ^ 2 / 7000 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hk3 : (2 : ℝ) ≤ k := by
    have h1 : 1 < k := Nat.lt_ceil.2 (by simpa using hX)
    exact_mod_cast h1
  have hkn : k ≤ n := by
    have h1 : (k : ℝ) ≤ n := by
      have h2 : M ^ 2 ≤ 1 := pow_le_one₀ hM0.le hM1
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast h1
  have hf : LipschitzWith 1 fun x : sphere (0 : E) 1 => p x := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
    exact (abs_sub_map_le_sub p _ _).trans (hp _)
  obtain ⟨L, N, hL, hN1, hN2, hN3⟩ := exists_submodule_net_abs_sub_lt hf hM hM' hkn
    (show (0 : ℝ) < 1 / 5 by norm_num) (show 0 ≤ M / 15 by positivity) (by
      have h4 : (4 : ℝ) ≤ Real.exp (7 / 5) := by
        have h1 : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num)]
          norm_num
        rw [h1]
        exact Real.exp_le_exp.2 (by linarith [Real.log_two_lt_d9])
      have h11 : (11 : ℝ) ≤ Real.exp (5 / 2) := by
        have h1 : (11 : ℝ) ^ 2 ≤ Real.exp (5 / 2) ^ 2 := by
          rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (5 / 2) = ((5 : ℕ) : ℝ) * 1 by norm_num,
            Real.exp_nat_mul]
          calc (11 : ℝ) ^ 2 ≤ 2.7 ^ 5 := by norm_num
            _ ≤ Real.exp 1 ^ 5 :=
              pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
        exact le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le h1
      calc 4 * (1 + 2 / (1 / 5 : ℝ)) ^ k *
            Real.exp (-(M / 15) ^ 2 * n / (4 * ((1 : ℝ≥0) : ℝ) ^ 2))
          ≤ Real.exp (7 / 5) * Real.exp (5 / 2) ^ k * Real.exp (-(n * M ^ 2 / 900)) := by
            refine mul_le_mul (mul_le_mul h4 (pow_le_pow_left₀ (by norm_num) ?_ k)
              (by positivity) (Real.exp_pos _).le) (le_of_eq ?_) (Real.exp_pos _).le
              (by positivity)
            · norm_num
              exact h11
            · rw [NNReal.coe_one]
              congr 1
              ring
        _ < 1 := by
            rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_lt_one_iff]
            linarith)
  refine ⟨L, by rwa [hL], by rw [hL]; exact_mod_cast (by linarith : (1 : ℝ) ≤ k), 2 * M / 3,
    by positivity, fun x hx hx1 => ?_⟩
  -- the values at the points of the net
  have h1 : ∀ y ∈ N, |p y - M| < M / 15 := fun y hy =>
    hN3 ⟨y, mem_sphere_zero_iff_norm.2 (hN1 y hy)⟩ y hy rfl
  have h2 : ∀ y ∈ N, p.comp L.subtype y ≤ 16 * M / 15 := fun y hy => by
    have h3 := (abs_lt.1 (h1 y hy)).2
    change p y ≤ _
    linarith
  have h3 : ∀ y ∈ N, 14 * M / 15 ≤ p.comp L.subtype y := fun y hy => by
    have h3 := (abs_lt.1 (h1 y hy)).1
    change _ ≤ p y
    linarith
  have h4 := seminorm_le_of_net (p.comp L.subtype) (by norm_num) hN2 h2 (x := ⟨x, hx⟩) hx1
  have h5 := le_seminorm_of_net (p.comp L.subtype) (by norm_num) hN2 h2 h3 (x := ⟨x, hx⟩) hx1
  change p x ≤ _ at h4
  change _ ≤ p x at h5
  rw [show 16 * M / 15 / (1 - 1 / 5) = 4 * M / 3 by ring] at h4 h5
  constructor <;> linarith

namespace IsSymmetricBody

variable {K : Set E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The gauge of a symmetric body that contains the unit ball is `1`-Lipschitz on the sphere. -/
private theorem lipschitz_gauge_sphere (hK : IsSymmetricBody K) (h : closedBall 0 1 ⊆ K) :
    LipschitzWith 1 fun x : sphere (0 : E) 1 => gauge K x := by
  have h1 : ball (0 : E) ((1 : ℝ≥0) : ℝ) ⊆ K := ball_subset_closedBall.trans h
  have h2 := hK.convex.lipschitzWith_gauge one_pos h1
  rw [inv_one] at h2
  exact LipschitzWith.of_dist_le_mul fun x y => h2.dist_le_mul (x : E) y

/-- A median of the norm of a symmetric body on the sphere is positive. -/
private theorem median_pos (hK : IsSymmetricBody K)
    (hM : 1 / 2 ≤ (uniformSphereMeasure E).real {x : sphere (0 : E) 1 | gauge K x ≤ M}) :
    0 < M := by
  obtain ⟨u, hu⟩ : {x : sphere (0 : E) 1 | gauge K x ≤ M}.Nonempty := by
    refine Set.nonempty_iff_ne_empty.2 fun h => ?_
    rw [h, measureReal_empty] at hM
    norm_num at hM
  have hu1 : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  refine lt_of_lt_of_le (lt_of_le_of_ne (gauge_nonneg _) fun h => ?_) hu
  have h1 := (hK.gauge_eq_zero_iff).1 h.symm
  simp [h1] at hu1

/-- **Sections of symmetric bodies, first bound** (J. Matoušek, *Lectures on Discrete Geometry*,
Theorem 14.4.4). Let `K` be a symmetric convex body in the `n`-dimensional space `E` that contains
the unit ball, and let `M` be a median of the norm of `K` on the unit sphere. Then `K` has a
`2`-almost spherical section of dimension at least `n M² / (144 log (60 / M)) - 1`. -/
theorem exists_section_ge_median_sq_div_log (hK : IsSymmetricBody K) (h : closedBall 0 1 ⊆ K)
    (hM : 1 / 2 ≤ (uniformSphereMeasure E).real {x : sphere (0 : E) 1 | gauge K x ≤ M})
    (hM' : 1 / 2 ≤ (uniformSphereMeasure E).real {x : sphere (0 : E) 1 | M ≤ gauge K x}) :
    ∃ L : Submodule ℝ E, finrank ℝ E * M ^ 2 / (144 * Real.log (60 / M)) - 1 ≤ finrank ℝ L ∧
      IsAlmostSpherical 2 ((↑) ⁻¹' K : Set L) := by
  have hM0 := hK.median_pos hM
  have hle : ∀ x : E, gauge K x ≤ ‖x‖ := fun x => by
    simpa using (hK.closedBall_subset_iff one_pos).1 h x
  have hM1 : M ≤ 1 := by
    obtain ⟨u, hu⟩ : {x : sphere (0 : E) 1 | M ≤ gauge K x}.Nonempty := by
      refine Set.nonempty_iff_ne_empty.2 fun h => ?_
      rw [h, measureReal_empty] at hM'
      norm_num at hM'
    exact (show M ≤ gauge K u from hu).trans
      ((hle u).trans (mem_sphere_zero_iff_norm.1 u.2).le)
  obtain ⟨L, hL, hf⟩ := exists_submodule_abs_sub_le (hK.lipschitz_gauge_sphere h) hM hM'
    (show 0 < M / 3 by positivity) (by linarith)
  refine ⟨L, le_trans (le_of_eq ?_) hL, (hK.isAlmostSpherical_section_iff two_pos L).2
    ⟨2 * M / 3, by positivity, fun x hx hx1 => ?_⟩⟩
  · rw [show 20 / (M / 3) = 60 / M by field_simp; norm_num]
    have h1 : Real.log (60 / M) ≠ 0 := by
      refine (Real.log_pos ?_).ne'
      rw [lt_div_iff₀ hM0]
      linarith
    field_simp
    ring
  · have h1 := abs_le.1 (hf ⟨x, mem_sphere_zero_iff_norm.2 hx1⟩ hx)
    constructor <;> linarith [h1.1, h1.2]

/-- **Sections of symmetric bodies** (J. Matoušek, *Lectures on Discrete Geometry*,
Theorem 14.4.5). Let `K` be a symmetric convex body in the `n`-dimensional space `E` that contains
the unit ball, and let `M` be a median of the norm of `K` on the unit sphere. Then `K` has a
`2`-almost spherical section of dimension at least `n M² / 7000`, and of dimension at least `1`. -/
theorem exists_section_ge_median_sq (hK : IsSymmetricBody K) (h : closedBall 0 1 ⊆ K)
    (hM : 1 / 2 ≤ (uniformSphereMeasure E).real {x : sphere (0 : E) 1 | gauge K x ≤ M})
    (hM' : 1 / 2 ≤ (uniformSphereMeasure E).real {x : sphere (0 : E) 1 | M ≤ gauge K x}) :
    ∃ L : Submodule ℝ E, finrank ℝ E * M ^ 2 / 7000 ≤ finrank ℝ L ∧ 1 ≤ finrank ℝ L ∧
      IsAlmostSpherical 2 ((↑) ⁻¹' K : Set L) := by
  obtain ⟨L, hL, hL1, a, ha, hf⟩ := exists_submodule_seminorm_bounds hK.seminorm
    (fun x => by simpa using (hK.closedBall_subset_iff one_pos).1 h x) (hK.median_pos hM) hM hM'
  exact ⟨L, hL, hL1, (hK.isAlmostSpherical_section_iff two_pos L).2 ⟨a, ha, hf⟩⟩

end IsSymmetricBody

end TopComb
