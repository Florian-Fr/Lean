module

public import TopComb.MetricVolume.CubeMetric
public import TauCeti.Geometry.Manifold.Riemannian.Induced
import TauCeti.Geometry.Manifold.MFDeriv.Pi
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Cubes with close faces and large volume

There is no upper bound for the volume of a Riemannian cube in terms of the distances of its
opposite faces, if the dimension is at least two: `exists_cubeMetric_lt_riemannianVolume` gives
smooth Riemannian metrics on `[0, 1]ⁿ` with arbitrarily large volume, for which every point of a
face has distance at most `1/2` from the opposite face. This is Exercise 5.6.16 of D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001).

The metric is that of the graph of the function `K ∏ⱼ xⱼ (1 - xⱼ)` over a cube with sides `1/4` for
a large number `K`. The function vanishes on the boundary, so that two segments of length at most
`1/4` in the boundary join a point of a face to the opposite face.
-/

@[expose] public section

open Bundle Manifold MeasureTheory Set Module TauCeti
open scoped ENNReal NNReal Manifold Topology unitInterval ContDiff

namespace TopComb.MetricVolume

namespace CubeLargeVolume

variable {n : ℕ}

/-- The function `∏ⱼ xⱼ (1 - xⱼ)` on the cube. It vanishes on the boundary. -/
noncomputable def bump (x : Fin n → I) : ℝ := ∏ j, (x j : ℝ) * (1 - x j)

/-- The graph of the function `K ∏ⱼ xⱼ (1 - xⱼ)` over the cube with sides `1/4`. -/
noncomputable def graph (K : ℝ) (x : Fin n → I) : EuclideanSpace ℝ (Option (Fin n)) :=
  WithLp.toLp 2 fun o ↦ o.elim (K * bump x) fun j ↦ 4⁻¹ * (x j : ℝ)

theorem bump_eq_zero {x : Fin n → I} {i : Fin n} (h : x i = 0 ∨ x i = 1) : bump x = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (by rcases h with h | h <;> simp [h])

theorem contMDiff_coord (j : Fin n) :
    ContMDiff (cubeModel n) 𝓘(ℝ, ℝ) ω (fun x : Fin n → I ↦ (x j : ℝ)) :=
  contMDiff_subtypeVal_Icc.comp (contMDiff_pi_iff.1 contMDiff_id j)

theorem contMDiff_bump : ContMDiff (cubeModel n) 𝓘(ℝ, ℝ) ω (bump : (Fin n → I) → ℝ) := by
  unfold bump
  exact contMDiff_finsetProd fun j _ ↦
    (contMDiff_coord j).mul (contMDiff_const.sub (contMDiff_coord j))

theorem contMDiff_graph (K : ℝ) :
    ContMDiff (cubeModel n) 𝓘(ℝ, EuclideanSpace ℝ (Option (Fin n))) ω
      (graph K : (Fin n → I) → _) := by
  have h : ContMDiff (cubeModel n) 𝓘(ℝ, Option (Fin n) → ℝ) ω
      fun (x : Fin n → I) (o : Option (Fin n)) ↦
        o.elim (K * bump x) fun j ↦ 4⁻¹ * (x j : ℝ) := by
    refine contMDiff_pi_module_iff.2 fun o ↦ ?_
    rcases o with _ | j
    · exact contMDiff_const.mul contMDiff_bump
    · exact contMDiff_const.mul (contMDiff_coord j)
  exact (EuclideanSpace.equiv (Option (Fin n)) ℝ).symm.contDiff.contMDiff.comp h

theorem injective_mfderiv_subtypeVal (z : I) :
    Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : I → ℝ) z) := by
  let L : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
    (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : I → ℝ) z).toLinearMap
  have h1 : L (1 : TangentSpace (𝓡∂ 1) z) = 1 := mfderiv_subtypeVal_Icc_one z
  have hs : Function.Surjective L := fun c ↦
    ⟨c • (show EuclideanSpace ℝ (Fin 1) from (1 : TangentSpace (𝓡∂ 1) z)), by
      rw [map_smul]
      exact (congrArg (c • ·) h1).trans (by simp)⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_euclideanSpace_fin.trans (finrank_self ℝ).symm)).2 hs

theorem mdifferentiableAt_graph (K : ℝ) (x : Fin n → I) :
    MDifferentiableAt (cubeModel n) 𝓘(ℝ, EuclideanSpace ℝ (Option (Fin n))) (graph K) x :=
  (contMDiff_graph K).contMDiffAt.mdifferentiableAt (by simp)

theorem injective_mvfderiv_graph (K : ℝ) (x : Fin n → I) :
    Function.Injective (mvfderiv (cubeModel n) (graph K) x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ funext fun j ↦ ?_
  let Q : EuclideanSpace ℝ (Option (Fin n)) →L[ℝ] ℝ := (4 : ℝ) • EuclideanSpace.proj (some j)
  have hQ : Subtype.val ∘ (fun y : Fin n → I ↦ y j) = Q ∘ graph K := by
    ext y
    simp [Q, graph]
  have hd : mfderiv (cubeModel n) 𝓘(ℝ, ℝ) (Subtype.val ∘ (fun y : Fin n → I ↦ y j)) x v = 0 := by
    rw [hQ, mfderiv_comp x Q.mdifferentiableAt (mdifferentiableAt_graph K x),
      ContinuousLinearMap.mfderiv_eq]
    exact (congrArg Q hv).trans (map_zero Q)
  rw [mfderiv_comp x ((contMDiff_subtypeVal_Icc (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero)
    (hasMFDerivAt_apply j x).mdifferentiableAt, mfderiv_apply] at hd
  exact injective_mfderiv_subtypeVal (x j) (hd.trans (map_zero _).symm)

/-- The metric induced on the cube by the graph. -/
noncomputable def metric (K : ℝ) :
    ContMDiffRiemannianMetric (cubeModel n) ∞ (Fin n → EuclideanSpace ℝ (Fin 1))
      (fun x : Fin n → I ↦ TangentSpace (cubeModel n) x) :=
  inducedRiemannianMetric (graph K) ((contMDiff_graph K).of_le le_top) (injective_mvfderiv_graph K)

section

variable (K : ℝ)

/-- The metric of the graph as an instance. -/
@[reducible] noncomputable def bundle :
    RiemannianBundle (fun x : Fin n → I ↦ TangentSpace (cubeModel n) x) :=
  ⟨(metric K).toContinuousRiemannianMetric.toRiemannianMetric⟩

theorem norm_eq (x : Fin n → I) (v : TangentSpace (cubeModel n) x) :
    letI := bundle (n := n) K
    ‖v‖ = ‖mvfderiv (cubeModel n) (graph K) x v‖ := by
  let := bundle (n := n) K
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  change √((metric K).inner x v v) = _
  rw [metric, inducedRiemannianMetric_inner]

theorem norm_mfderiv_update {x : Fin n → I} {i j : Fin n} (hij : i ≠ j)
    (hx : x i = 0 ∨ x i = 1) (t : I) :
    letI := bundle (n := n) K
    ‖mfderiv (𝓡∂ 1) (cubeModel n) (Function.update x j) t (1 : TangentSpace (𝓡∂ 1) t)‖ = 4⁻¹ := by
  let := bundle (n := n) K
  let A : ℝ → EuclideanSpace ℝ (Option (Fin n)) := fun τ ↦
    graph K (Function.update x j 0) + τ • EuclideanSpace.single (some j) (4⁻¹ : ℝ)
  have hA : HasFDerivAt A (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single (some j) (4⁻¹ : ℝ))) (t : ℝ) := by
    have h := ((hasDerivAt_id (t : ℝ)).smul_const
      (EuclideanSpace.single (some j) (4⁻¹ : ℝ))).const_add (graph K (Function.update x j 0))
    rw [one_smul] at h
    exact h.hasFDerivAt
  have hb (s : I) : bump (Function.update x j s) = 0 :=
    bump_eq_zero (i := i) (by rwa [Function.update_of_ne hij])
  have hAu : graph K ∘ Function.update x j = A ∘ (Subtype.val : I → ℝ) := by
    ext s o
    rcases o with _ | k
    · simp [A, graph, hb]
    · rcases eq_or_ne k j with rfl | hk
      · simp [A, graph, mul_comm]
      · simp [A, graph, hk]
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : I → ℝ) t :=
    (contMDiff_subtypeVal_Icc (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero
  have h : mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Option (Fin n))) (graph K ∘ Function.update x j)
      t (1 : TangentSpace (𝓡∂ 1) t) = EuclideanSpace.single (some j) (4⁻¹ : ℝ) := by
    rw [hAu, mfderiv_comp t hA.differentiableAt.mdifferentiableAt hval, mfderiv_eq_fderiv,
      hA.fderiv, ContinuousLinearMap.comp_apply, mfderiv_subtypeVal_Icc_one]
    exact one_smul ℝ _
  rw [mfderiv_comp t (mdifferentiableAt_graph K _)
    (hasMFDerivAt_update x j t).mdifferentiableAt] at h
  rw [norm_eq]
  refine (congrArg (fun w : EuclideanSpace ℝ (Option (Fin n)) ↦ ‖w‖) h).trans ?_
  simp

/-- Moving one coordinate inside the boundary costs at most `1/4`. -/
theorem riemannianEDist_update_le {x : Fin n → I} {i j : Fin n} (hij : i ≠ j)
    (hx : x i = 0 ∨ x i = 1) (s t : I) :
    letI := bundle (n := n) K
    riemannianEDist (cubeModel n) (Function.update x j s) (Function.update x j t) ≤ 4⁻¹ := by
  let := bundle (n := n) K
  wlog hst : (s : ℝ) ≤ t generalizing s t
  · rw [riemannianEDist_comm]
    exact this t s (not_le.1 hst).le
  let γ : ℝ → Fin n → I := Function.update x j ∘ projIcc 0 1 zero_le_one
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (cubeModel n) 1 γ (Icc 0 1) :=
    (contMDiff_update x j).comp_contMDiffOn contMDiffOn_projIcc
  have hsub : Icc (s : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc s.2.1 t.2.2
  calc riemannianEDist (cubeModel n) (Function.update x j s) (Function.update x j t)
      ≤ pathELength (cubeModel n) γ s t :=
        riemannianEDist_le_pathELength (hγ.mono hsub) (by simp [γ]) (by simp [γ]) hst
    _ ≤ pathELength (cubeModel n) γ 0 1 := pathELength_mono s.2.1 t.2.2
    _ = ∫⁻ τ : I, ‖mfderiv (𝓡∂ 1) (cubeModel n) (Function.update x j) τ
          (1 : TangentSpace (𝓡∂ 1) τ)‖ₑ :=
        lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc.symm
    _ = ∫⁻ _ : I, 4⁻¹ := by
        refine lintegral_congr fun τ ↦ ?_
        rw [← ofReal_norm, norm_mfderiv_update K hij hx, ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
    _ = 4⁻¹ := by simp

/-- Every point of a face is joined to every parallel section by two segments in the boundary. -/
theorem exists_riemannianEDist_le (hn : 2 ≤ n) {x : Fin n → I} {i : Fin n}
    (hx : x i = 0 ∨ x i = 1) (t : I) :
    letI := bundle (n := n) K
    ∃ y : Fin n → I, y i = t ∧ riemannianEDist (cubeModel n) x y ≤ 2⁻¹ := by
  let := bundle (n := n) K
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨j, hj⟩ := exists_ne i
  let z := Function.update x j 0
  refine ⟨Function.update z i t, by simp, ?_⟩
  have h₁ : riemannianEDist (cubeModel n) x z ≤ 4⁻¹ := by
    simpa using riemannianEDist_update_le K hj.symm hx (x j) 0
  have h₂ : riemannianEDist (cubeModel n) z (Function.update z i t) ≤ 4⁻¹ := by
    simpa using riemannianEDist_update_le K hj (x := z) (Or.inl (by simp [z])) (z i) t
  refine riemannianEDist_triangle.trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
  norm_num

/-- A box that is covered by the graph, projected along the coordinate `i`. -/
theorem box_subset (hK : 0 ≤ K) (i : Fin n) :
    Icc (fun j ↦ if j = i then 0 else 4⁻¹ * 4⁻¹)
        (fun j ↦ if j = i then K * (3 / 16) ^ n else 4⁻¹ * (3 / 4)) ⊆
      range fun (x : Fin n → I) (j : Fin n) ↦ graph K x (if j = i then none else some j) := by
  intro y hy
  have hy₁ (j : Fin n) (hj : j ≠ i) : 4⁻¹ * 4⁻¹ ≤ y j := by simpa [hj] using hy.1 j
  have hy₂ (j : Fin n) (hj : j ≠ i) : y j ≤ 4⁻¹ * (3 / 4) := by simpa [hj] using hy.2 j
  have hyi₁ : 0 ≤ y i := by simpa using hy.1 i
  have hyi₂ : y i ≤ K * (3 / 16) ^ n := by simpa using hy.2 i
  let x : Fin n → I := fun j ↦ if hj : j = i then 0 else
    ⟨4 * y j, by have := hy₁ j hj; constructor <;> linarith [hy₂ j hj]⟩
  let h : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let φ : I → ℝ := fun s ↦ K * bump (Function.update x i s)
  have hφ : Continuous φ :=
    continuous_const.mul (contMDiff_bump.continuous.comp (continuous_const.update i continuous_id))
  have h0 : φ 0 = 0 := by
    simp only [φ]
    rw [bump_eq_zero (i := i) (by simp), mul_zero]
  have h1 : y i ≤ φ h := by
    refine hyi₂.trans (mul_le_mul_of_nonneg_left ?_ hK)
    unfold bump
    calc ((3 : ℝ) / 16) ^ n = ∏ _j : Fin n, (3 / 16 : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j _ ↦ ?_
        rcases eq_or_ne j i with rfl | hj
        · simp only [Function.update_self, h]
          norm_num
        · rw [Function.update_of_ne hj]
          simp only [x, dite_eq_right hj]
          nlinarith [hy₁ j hj, hy₂ j hj]
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (show (0 : I) ≤ h from h.2.1) hφ.continuousOn
    ⟨h0.trans_le hyi₁, h1⟩
  refine ⟨Function.update x i s, funext fun j ↦ ?_⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa [graph] using hs
  · simp [graph, hj, x]

theorem norm_mfderiv_graph_apply_le (o : Option (Fin n)) (x : Fin n → I)
    (v : TangentSpace (cubeModel n) x) :
    letI := bundle (n := n) K
    norm (E := ℝ) (mfderiv (cubeModel n) 𝓘(ℝ, ℝ) (fun x ↦ graph K x o) x v) ≤ ‖v‖ := by
  let := bundle (n := n) K
  let P : EuclideanSpace ℝ (Option (Fin n)) →L[ℝ] ℝ := EuclideanSpace.proj o
  have h : mfderiv (cubeModel n) 𝓘(ℝ, ℝ) (P ∘ graph K) x v =
      P (mvfderiv (cubeModel n) (graph K) x v) := by
    rw [mfderiv_comp x P.mdifferentiableAt (mdifferentiableAt_graph K x),
      ContinuousLinearMap.mfderiv_eq]
    rfl
  rw [norm_eq K x v]
  exact (congrArg (fun w : ℝ ↦ ‖w‖) h).trans_le (PiLp.norm_apply_le _ o)

theorem le_riemannianVolume (hK : 0 ≤ K) (i : Fin n) :
    letI := bundle (n := n) K
    ENNReal.ofReal (K * (3 / 16) ^ n) * ENNReal.ofReal (1 / 8) ^ (n - 1) ≤
      riemannianVolume (cubeModel n) (Fin n → I) univ := by
  let := bundle (n := n) K
  let f : (Fin n → I) → Fin n → ℝ := fun x j ↦ graph K x (if j = i then none else some j)
  have hf (j : Fin n) : ContMDiff (cubeModel n) 𝓘(ℝ, ℝ) 1 fun x ↦ f x j :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (if j = i then none else some j)).contDiff.contMDiff.comp
      (contMDiff_graph K)).of_le le_top
  calc ENNReal.ofReal (K * (3 / 16) ^ n) * ENNReal.ofReal (1 / 8) ^ (n - 1)
      = volume (Icc (fun j : Fin n ↦ if j = i then (0 : ℝ) else 4⁻¹ * 4⁻¹)
          (fun j ↦ if j = i then K * (3 / 16) ^ n else 4⁻¹ * (3 / 4))) := by
        rw [Real.volume_Icc_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        congr 1
        · simp
        · rw [Finset.prod_congr rfl (g := fun _ ↦ ENNReal.ofReal (1 / 8)) fun j hj ↦ ?_]
          · simp
          · rw [ite_eq_right (Finset.ne_of_mem_erase hj), ite_eq_right (Finset.ne_of_mem_erase hj)]
            norm_num
    _ ≤ volume (range f) := measure_mono (box_subset K hK i)
    _ = volume ((fun x ↦ WithLp.toLp 2 (f x) : _ → EuclideanSpace ℝ (Fin n)) '' univ) := by
        rw [← volume_image_toLp, ← range_comp, image_univ]
        rfl
    _ ≤ riemannianVolume (cubeModel n) (Fin n → I) univ :=
        volume_image_le_of_norm_mfderiv_le (finrank_cubeModel (n := n)) hf
          (fun j x v ↦ norm_mfderiv_graph_apply_le K _ x v) .univ

end

end CubeLargeVolume

open CubeLargeVolume in
/-- For every `n ≥ 2` there are smooth Riemannian metrics on the cube `[0, 1]ⁿ` with arbitrarily
large volume, such that every point of a face has distance at most `1/2` from the opposite face.
Hence the volume of a cube has no upper bound in terms of the distances of the opposite faces.
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 5.6.16.) -/
theorem exists_cubeMetric_lt_riemannianVolume {n : ℕ} (hn : 2 ≤ n) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    ∃ g : ContMDiffRiemannianMetric (cubeModel n) ∞ (Fin n → EuclideanSpace ℝ (Fin 1))
        (fun x : Fin n → I ↦ TangentSpace (cubeModel n) x),
      letI : RiemannianBundle (fun x : Fin n → I ↦ TangentSpace (cubeModel n) x) :=
        ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
      (∀ i, (∀ x : Fin n → I, x i = 0 → ∃ y : Fin n → I, y i = 1 ∧
          riemannianEDist (cubeModel n) x y ≤ 2⁻¹) ∧
        ∀ y : Fin n → I, y i = 1 → ∃ x : Fin n → I, x i = 0 ∧
          riemannianEDist (cubeModel n) y x ≤ 2⁻¹) ∧
      C < riemannianVolume (cubeModel n) (Fin n → I) univ := by
  let c : ℝ := (3 / 16) ^ n * (1 / 8) ^ (n - 1)
  have hc : 0 < c := by positivity
  let K : ℝ := (C.toReal + 1) / c
  have hK : 0 ≤ K := by positivity
  refine ⟨metric K, fun i ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, ?_⟩
  · exact exists_riemannianEDist_le K hn (Or.inl hx) 1
  · exact exists_riemannianEDist_le K hn (Or.inr hy) 0
  · refine lt_of_lt_of_le ?_ (le_riemannianVolume K hK ⟨0, by lia⟩)
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity), mul_assoc,
      div_mul_cancel₀ _ hc.ne', ENNReal.lt_ofReal_iff_toReal_lt hC]
    exact lt_add_one _

end TopComb.MetricVolume
