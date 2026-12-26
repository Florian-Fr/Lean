module

public import TopComb.PeriodicMetrics.RiemannianMetrics
public import TopComb.PeriodicMetrics.IntegerLattice
public import TauCeti.Geometry.Manifold.Riemannian.Induced
import TopComb.MetricVolume.LipschitzImage
import TopComb.MetricVolume.Besikovitch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Periodic Riemannian metrics with large volume growth

There is no upper bound for the asymptotic volume of periodic Riemannian metrics on `ℝⁿ` if `n ≥ 2`:
`exists_lt_riemannian_asymptoticVolume` gives smooth `ℤⁿ`-periodic Riemannian metrics with
arbitrarily large asymptotic volume. This is Exercise 8.5.22 of D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry* (2001).

The metric is that of the graph of the function `K ∏ⱼ sin² (π xⱼ)` for a large number `K`. The
function vanishes on the coordinate axes, so that the stable norms of the unit vectors are at most
one. The volume of the unit cube grows linearly with `K`.
-/

@[expose] public section

open Bundle Manifold MeasureTheory Set Module TauCeti TopComb.PeriodicMetrics TopComb.MetricVolume
open scoped ENNReal NNReal Manifold Topology ContDiff

namespace TopComb.SystolicGeometry

namespace LargeVolumeGrowth

variable {n : ℕ}

/-- The function `∏ⱼ sin² (π xⱼ)`. It is periodic and vanishes on the hyperplanes with integral
coordinates. -/
noncomputable def bump (x : Fin n → ℝ) : ℝ := ∏ j, Real.sin (Real.pi * x j) ^ 2

/-- The graph of the function `K ∏ⱼ sin² (π xⱼ)`. -/
noncomputable def graph (K : ℝ) (x : Fin n → ℝ) : EuclideanSpace ℝ (Option (Fin n)) :=
  WithLp.toLp 2 fun o ↦ o.elim (K * bump x) fun j ↦ x j

theorem bump_eq_zero {x : Fin n → ℝ} {i : Fin n} (h : x i = 0) : bump x = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])

theorem bump_add {g : Fin n → ℝ} (hg : g ∈ integerLattice n) (x : Fin n → ℝ) :
    bump (x + g) = bump x := by
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  obtain ⟨m, hm⟩ := mem_integerLattice_iff.1 hg j
  rw [Pi.add_apply, ← hm, mul_add, mul_comm Real.pi (m : ℝ), Real.sin_add_int_mul_pi, mul_pow]
  rcases Int.even_or_odd m with h | h
  · simp [h.neg_one_zpow]
  · simp [h.neg_one_zpow]

theorem contDiff_bump : ContDiff ℝ ω (bump : (Fin n → ℝ) → ℝ) := by
  unfold bump
  fun_prop

theorem contDiff_graph (K : ℝ) : ContDiff ℝ ω (graph K : (Fin n → ℝ) → _) := by
  have h : ContDiff ℝ ω fun (x : Fin n → ℝ) (o : Option (Fin n)) ↦
      o.elim (K * bump x) fun j ↦ x j := by
    refine contDiff_pi.2 ?_
    rintro (_ | j)
    · exact contDiff_const.mul contDiff_bump
    · exact contDiff_apply ℝ (fun _ ↦ ℝ) j
  exact (EuclideanSpace.equiv (Option (Fin n)) ℝ).symm.contDiff.comp h

theorem differentiableAt_graph (K : ℝ) (x : Fin n → ℝ) : DifferentiableAt ℝ (graph K) x :=
  ((contDiff_graph K).differentiable (by simp)).differentiableAt

theorem fderiv_graph_some (K : ℝ) (x v : Fin n → ℝ) (j : Fin n) :
    fderiv ℝ (graph K) x v (some j) = v j := by
  let P : EuclideanSpace ℝ (Option (Fin n)) →L[ℝ] ℝ := EuclideanSpace.proj (some j)
  have h : fderiv ℝ (P ∘ graph K) x = P.comp (fderiv ℝ (graph K) x) := by
    rw [fderiv_comp x P.differentiableAt (differentiableAt_graph K x), P.fderiv]
  have h1 : (P ∘ graph K : (Fin n → ℝ) → ℝ) = ContinuousLinearMap.proj (R := ℝ) j := rfl
  rw [h1, ContinuousLinearMap.fderiv] at h
  exact (DFunLike.congr_fun h v).symm

theorem injective_mvfderiv_graph (K : ℝ) (x : Fin n → ℝ) :
    Function.Injective (mvfderiv 𝓘(ℝ, Fin n → ℝ) (graph K) x) := by
  rw [mvfderiv_eq_fderiv]
  intro v w h
  funext j
  have := congrArg (fun u : EuclideanSpace ℝ (Option (Fin n)) ↦ u (some j)) h
  exact (fderiv_graph_some K x v j).symm.trans (this.trans (fderiv_graph_some K x w j))

/-- The metric induced on `ℝⁿ` by the graph. -/
noncomputable def metric (K : ℝ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ)
      (fun x : Fin n → ℝ ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :=
  inducedRiemannianMetric (graph K) ((contDiff_graph K).contMDiff.of_le le_top)
    (injective_mvfderiv_graph K)

section

variable (K : ℝ)

/-- The metric of the graph as an instance. -/
@[reducible] noncomputable def bundle :
    RiemannianBundle (fun x : Fin n → ℝ ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :=
  ⟨(metric K).toContinuousRiemannianMetric.toRiemannianMetric⟩

theorem norm_eq (x : Fin n → ℝ) (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    letI := bundle (n := n) K
    ‖v‖ = ‖fderiv ℝ (graph K) x v‖ := by
  let := bundle (n := n) K
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  change √((metric K).inner x v v) = _
  rw [metric, inducedRiemannianMetric_inner, mvfderiv_eq_fderiv]
  rfl

theorem isPeriodicRiemannian :
    letI := bundle (n := n) K
    IsPeriodicRiemannian (integerLattice n) := by
  let := bundle (n := n) K
  intro g hg x v
  rw [norm_eq, norm_eq]
  have h : (fun y : Fin n → ℝ ↦ graph K (y + g)) =
      fun y ↦ graph K y + WithLp.toLp 2 fun o ↦ o.elim 0 g := by
    funext y
    ext (_ | j)
    · simp [graph, bump_add hg]
    · simp [graph]
  have h1 : fderiv ℝ (graph K) (x + g) = fderiv ℝ (graph K) x := by
    rw [← fderiv_comp_add_right, h, fderiv_add_const]
  exact congrArg (fun A : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Option (Fin n)) ↦ ‖A v‖) h1

/-- The unit segment on a coordinate axis has length one. -/
theorem riemannianEDist_single_le (hn : 2 ≤ n) (i : Fin n) :
    letI := bundle (n := n) K
    riemannianEDist 𝓘(ℝ, Fin n → ℝ) (0 : Fin n → ℝ) (Pi.single i 1) ≤ 1 := by
  let := bundle (n := n) K
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨j, hj⟩ := exists_ne i
  let γ : ℝ → Fin n → ℝ := fun t ↦ t • Pi.single i 1
  have hγ : ContDiff ℝ 1 γ := by fun_prop
  have hγ' (t : ℝ) : HasDerivAt γ (Pi.single i 1) t := by
    simpa using (hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ) : Fin n → ℝ)
  have hG : graph K ∘ γ = fun t ↦ t • EuclideanSpace.single (some i) (1 : ℝ) := by
    funext t
    ext (_ | k)
    · simp [graph, bump_eq_zero (x := γ t) (i := j) (by simp [γ, hj])]
    · rcases eq_or_ne k i with rfl | hk
      · simp [graph, γ]
      · simp [graph, γ, hk]
  have hnorm (t : ℝ) : ‖fderiv ℝ (graph K) (γ t) (Pi.single i 1)‖ = 1 := by
    have h1 := (differentiableAt_graph K (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ' t)
    have h2 : HasDerivAt (graph K ∘ γ) (EuclideanSpace.single (some i) (1 : ℝ)) t := by
      rw [hG]
      simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single (some i) (1 : ℝ))
    rw [h1.unique h2]
    simp
  calc riemannianEDist 𝓘(ℝ, Fin n → ℝ) (0 : Fin n → ℝ) (Pi.single i 1)
      ≤ pathELength 𝓘(ℝ, Fin n → ℝ) γ 0 1 :=
        riemannianEDist_le_pathELength hγ.contMDiff.contMDiffOn (by simp [γ]) (by simp [γ])
          zero_le_one
    _ = ∫⁻ _ in Icc (0 : ℝ) 1, 1 := by
        rw [pathELength_eq_lintegral_mfderiv_Icc]
        refine lintegral_congr fun t ↦ ?_
        rw [← ofReal_norm, norm_eq, mfderiv_eq_fderiv]
        have : fderiv ℝ γ t (1 : ℝ) = Pi.single i 1 := (hγ' t).hasFDerivAt.fderiv ▸ by simp
        change ENNReal.ofReal ‖fderiv ℝ (graph K) (γ t) (fderiv ℝ γ t (1 : ℝ))‖ = 1
        rw [this, hnorm, ENNReal.ofReal_one]
    _ = 1 := by simp

theorem half_le_sin_sq {x : ℝ} (h₁ : 1 / 4 ≤ x) (h₂ : x ≤ 3 / 4) :
    1 / 2 ≤ Real.sin (Real.pi * x) ^ 2 := by
  have hpi := Real.pi_pos
  have h : Real.cos (2 * (Real.pi * x)) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
  rw [Real.sin_sq_eq_half_sub]
  linarith

/-- A box that is covered by the graph over the unit cube, projected along the coordinate `i`. -/
theorem box_subset (hK : 0 ≤ K) (i : Fin n) :
    Icc (fun j ↦ if j = i then 0 else 1 / 4)
        (fun j ↦ if j = i then K * (1 / 2) ^ n else 3 / 4) ⊆
      (fun (x : Fin n → ℝ) (j : Fin n) ↦ graph K x (if j = i then none else some j)) ''
        univ.pi fun _ ↦ Ico (0 : ℝ) 1 := by
  intro y hy
  have hy₁ (j : Fin n) (hj : j ≠ i) : 1 / 4 ≤ y j := by simpa [hj] using hy.1 j
  have hy₂ (j : Fin n) (hj : j ≠ i) : y j ≤ 3 / 4 := by simpa [hj] using hy.2 j
  have hyi₁ : 0 ≤ y i := by simpa using hy.1 i
  have hyi₂ : y i ≤ K * (1 / 2) ^ n := by simpa using hy.2 i
  let φ : ℝ → ℝ := fun s ↦ K * bump (Function.update y i s)
  have hφ : Continuous φ :=
    continuous_const.mul (contDiff_bump.continuous.comp (continuous_const.update i continuous_id))
  have h0 : φ 0 = 0 := by
    simp only [φ]
    rw [bump_eq_zero (i := i) (by simp), mul_zero]
  have h1 : y i ≤ φ (1 / 2) := by
    refine hyi₂.trans (mul_le_mul_of_nonneg_left ?_ hK)
    unfold bump
    calc ((1 : ℝ) / 2) ^ n = ∏ _j : Fin n, (1 / 2 : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j _ ↦ ?_
        rcases eq_or_ne j i with rfl | hj
        · rw [Function.update_self]
          exact half_le_sin_sq (by norm_num) (by norm_num)
        · rw [Function.update_of_ne hj]
          exact half_le_sin_sq (hy₁ j hj) (hy₂ j hj)
  obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num) hφ.continuousOn
    ⟨h0.trans_le hyi₁, h1⟩
  refine ⟨Function.update y i s, fun j _ ↦ ?_, funext fun j ↦ ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      exact ⟨hs.1, hs.2.trans_lt (by norm_num)⟩
    · rw [Function.update_of_ne hj]
      exact ⟨le_trans (by norm_num) (hy₁ j hj), (hy₂ j hj).trans_lt (by norm_num)⟩
  · rcases eq_or_ne j i with rfl | hj
    · simpa [graph] using hsy
    · simp [graph, hj]

theorem norm_mfderiv_graph_apply_le (o : Option (Fin n)) (x : Fin n → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    letI := bundle (n := n) K
    norm (E := ℝ) (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) (fun x ↦ graph K x o) x v) ≤ ‖v‖ := by
  let := bundle (n := n) K
  let P : EuclideanSpace ℝ (Option (Fin n)) →L[ℝ] ℝ := EuclideanSpace.proj o
  have h : fderiv ℝ (P ∘ graph K) x v = P (fderiv ℝ (graph K) x v) := by
    rw [fderiv_comp x P.differentiableAt (differentiableAt_graph K x), P.fderiv]
    rfl
  rw [norm_eq K x v, mfderiv_eq_fderiv]
  exact (congrArg (fun w : ℝ ↦ ‖w‖) h).trans_le (PiLp.norm_apply_le _ o)

/-- The volume of the unit cube is at least `K / 2 ^ (2 n - 1)`. -/
theorem le_riemannianVolume (hK : 0 ≤ K) (i : Fin n) :
    letI := bundle (n := n) K
    ENNReal.ofReal (K * (1 / 2) ^ n) * ENNReal.ofReal (1 / 2) ^ (n - 1) ≤
      riemannianVolume 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) (univ.pi fun _ ↦ Ico (0 : ℝ) 1) := by
  let := bundle (n := n) K
  let f : (Fin n → ℝ) → Fin n → ℝ := fun x j ↦ graph K x (if j = i then none else some j)
  have hf (j : Fin n) : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) 1 fun x ↦ f x j :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (if j = i then none else some j)).contDiff.comp
      (contDiff_graph K)).contMDiff).of_le le_top
  calc ENNReal.ofReal (K * (1 / 2) ^ n) * ENNReal.ofReal (1 / 2) ^ (n - 1)
      = volume (Icc (fun j : Fin n ↦ if j = i then (0 : ℝ) else 1 / 4)
          (fun j ↦ if j = i then K * (1 / 2) ^ n else 3 / 4)) := by
        rw [Real.volume_Icc_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        congr 1
        · simp
        · rw [Finset.prod_congr rfl (g := fun _ ↦ ENNReal.ofReal (1 / 2)) fun j hj ↦ ?_]
          · simp
          · rw [ite_eq_right (Finset.ne_of_mem_erase hj), ite_eq_right (Finset.ne_of_mem_erase hj)]
            norm_num
    _ ≤ volume (f '' univ.pi fun _ ↦ Ico (0 : ℝ) 1) := measure_mono (box_subset K hK i)
    _ = volume ((fun x ↦ WithLp.toLp 2 (f x) : _ → EuclideanSpace ℝ (Fin n)) ''
          univ.pi fun _ ↦ Ico (0 : ℝ) 1) := by
        rw [← volume_image_toLp, ← image_comp]
        rfl
    _ ≤ riemannianVolume 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) (univ.pi fun _ ↦ Ico (0 : ℝ) 1) :=
        volume_image_le_of_norm_mfderiv_le (finrank_fin_fun ℝ) hf
          (fun j x v ↦ norm_mfderiv_graph_apply_le K _ x v)
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)

end

end LargeVolumeGrowth

/-- If the stable norms of the unit vectors are at most one, then the unit ball of the stable norm
has volume at least `(2 / n)ⁿ`. -/
theorem two_div_pow_le_volume_of_single_le {n : ℕ} (hn : n ≠ 0) (N : Seminorm ℝ (Fin n → ℝ))
    (hN0 : ∀ x, N x = 0 → x = 0) (hN : ∀ i, N (Pi.single i 1) ≤ 1) :
    (2 / n : ℝ) ^ n ≤ volume.real {v | N v ≤ 1} := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h : Icc (fun _ : Fin n ↦ -(1 / n : ℝ)) (fun _ ↦ 1 / n) ⊆ {v | N v ≤ 1} := by
    intro v hv
    have h1 : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
      simpa using (pi_eq_sum_univ' v)
    rw [mem_ofPred_eq, h1]
    calc N (∑ i, v i • Pi.single i (1 : ℝ)) ≤ ∑ i, N (v i • Pi.single i (1 : ℝ)) :=
          Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _
      _ ≤ ∑ _i : Fin n, (1 / n : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [map_smul_eq_mul, Real.norm_eq_abs]
          have h2 : |v i| ≤ 1 / n := abs_le.2 ⟨hv.1 i, hv.2 i⟩
          nlinarith [hN i, apply_nonneg N (Pi.single i (1 : ℝ) : Fin n → ℝ), abs_nonneg (v i)]
      _ = 1 := by simp [hn'.ne']
  have hfin : volume {v | N v ≤ 1} ≠ ⊤ := by
    intro h2
    have := measureReal_seminorm_le_one_pos hN0 volume
    rw [measureReal_def, h2] at this
    exact lt_irrefl _ this
  refine le_trans (le_of_eq ?_) (measureReal_mono h hfin)
  rw [measureReal_def, Real.volume_Icc_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by rw [sub_neg_eq_add]; positivity)]
  ring

open LargeVolumeGrowth in
/-- **There is no upper bound for the asymptotic volume of periodic Riemannian metrics** on `ℝⁿ` if
`n ≥ 2`: for every number `C` there is a smooth `ℤⁿ`-periodic Riemannian metric on `ℝⁿ` with
asymptotic volume larger than `C`. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Exercise 8.5.22.) -/
theorem exists_lt_riemannian_asymptoticVolume {n : ℕ} (hn : 2 ≤ n) (C : ℝ) :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ)
        (fun x : Fin n → ℝ ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) x),
      letI : RiemannianBundle (fun x : Fin n → ℝ ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :=
        ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
      ∃ h : IsPeriodicRiemannian (integerLattice n),
        C < (riemannianPeriodicMetric h).asymptoticVolume
          (riemannianVolume 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)) := by
  have hn0 : n ≠ 0 := by lia
  let c : ℝ := (1 / 2) ^ n * (1 / 2) ^ (n - 1)
  have hc : 0 < c := by positivity
  let b : ℝ := (2 / n) ^ n
  have hb : 0 < b := by positivity
  let K : ℝ := (|C| + 1) / (c * b)
  have hK : 0 ≤ K := by positivity
  refine ⟨metric K, isPeriodicRiemannian K, ?_⟩
  let := bundle (n := n) K
  let d := riemannianPeriodicMetric (isPeriodicRiemannian (n := n) K)
  have hN (i : Fin n) : d.stableNorm (Pi.single i 1) ≤ 1 := by
    have hi : (Pi.single i 1 : Fin n → ℝ) ∈ integerLattice n :=
      mem_integerLattice_iff.2 fun j ↦ by
        rcases eq_or_ne j i with rfl | hj
        · exact ⟨1, by simp⟩
        · exact ⟨0, by simp [hj]⟩
    refine (d.stableNorm_le_dist 0 hi).trans ?_
    rw [zero_add]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      ((riemannianEDist_single_le K hn i).trans_eq ENNReal.ofReal_one.symm)
  have hD := two_div_pow_le_volume_of_single_le hn0 d.stableNorm
    (fun x ↦ d.eq_zero_of_stableNorm_eq_zero) hN
  let : MetricSpace (Fin n → ℝ) := MetricSpace.ofRiemannianMetric 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)
  have hfin : riemannianVolume 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) (univ.pi fun _ ↦ Ico (0 : ℝ) 1) ≠ ⊤ :=
    isBounded_cube.measure_lt_top.ne
  have hF : K * c ≤ (riemannianVolume 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)).real
      (univ.pi fun _ ↦ Ico (0 : ℝ) 1) := by
    have h := le_riemannianVolume (n := n) K hK ⟨0, by lia⟩
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity), mul_assoc,
      ENNReal.ofReal_le_iff_le_toReal hfin] at h
    exact h
  rw [riemannian_asymptoticVolume_eq _ (isAddFundamentalDomain_cube _) isBounded_cube volume,
    covolume_integerLattice, div_one]
  calc C < |C| + 1 := (le_abs_self C).trans_lt (lt_add_one _)
    _ = K * c * b := by
        rw [mul_assoc, div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := mul_le_mul hF hD hb.le measureReal_nonneg

end TopComb.SystolicGeometry
