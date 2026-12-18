module

public import TopComb.Manifold.StrongWhitney.Defs
public import TopComb.Manifold.StrongWhitney.Charts
public import TopComb.Manifold.StrongWhitney.KinkLocal

@[expose] public section

/-!
# Kinks on a self-transverse immersion

Let `f : M → ℝ^{2p}` be a self-transverse immersion of a compact manifold and `φ` a chart. Signs
of double points are read in `φ`: for two chart points `a`, `b`, `chartPair f x₀ a b` is the
linear map `(s, t) ↦ D(f ∘ φ⁻¹)(a) s + D(f ∘ φ⁻¹)(b) t : ℝ^p × ℝ^p → ℝ^{2p}`, and `chartDet` its
determinant against a fixed isomorphism `ℝ^{2p} ≅ ℝ^p × ℝ^p`; it is nonzero at a transverse
double point.

`exists_kink`: near a chart point `q` whose ball misses the preimages of the double points, for
any two distinct chart points `a`, `b` close enough to `q` and any prescribed sign, `f` can be
changed on a compact set inside the ball (by Whitney's kink, `exists_localKink`) to a
self-transverse immersion with exactly one new double point `(φ⁻¹ a, φ⁻¹ b)`, of that sign.
-/

noncomputable section

open Set Function Metric Module Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace

namespace TopComb.StrongWhitney

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- The set of double points `f x = f y`, `x ≠ y`, as ordered pairs. -/
def doublePoints {M F : Type*} (f : M → F) : Set (M × M) := {q | q.1 ≠ q.2 ∧ f q.1 = f q.2}

theorem mem_doublePoints {M F : Type*} {f : M → F} {x y : M} :
    (x, y) ∈ doublePoints f ↔ x ≠ y ∧ f x = f y := Iff.rfl

theorem swap_mem_doublePoints {M F : Type*} {f : M → F} {x y : M} (h : (x, y) ∈ doublePoints f) :
    (y, x) ∈ doublePoints f := ⟨h.1.symm, h.2.symm⟩

/-- A fixed isomorphism `ℝ^{2p} ≅ ℝ^p × ℝ^p`: the reference orientation for signs. -/
def refEquiv (p : ℕ) : E (2 * p) ≃L[ℝ] (E p × E p) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp only [finrank_prod, finrank_euclideanSpace_fin]; ring)

theorem det_ne_zero_of_bijective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (A : V →L[ℝ] V) (hA : Bijective A) : A.det ≠ 0 := by
  have h := LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (A : V →ₗ[ℝ] V) hA)
  exact h.ne_zero

variable {p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E p) M]

/-- `(s, t) ↦ D(f ∘ φ⁻¹)(a) s + D(f ∘ φ⁻¹)(b) t`, for the chart `φ` at `x₀`. -/
def chartPair (f : M → E (2 * p)) (x₀ : M) (a b : E p) : (E p × E p) →L[ℝ] E (2 * p) :=
  (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E p) x₀).symm) a).coprod
    (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E p) x₀).symm) b)

/-- The determinant of `chartPair` against `refEquiv`: its sign is the sign of the double point
`(φ⁻¹ a, φ⁻¹ b)` in the chart. -/
def chartDet (f : M → E (2 * p)) (x₀ : M) (a b : E p) : ℝ :=
  ((refEquiv p : E (2 * p) →L[ℝ] (E p × E p)) ∘L chartPair f x₀ a b).det

/-- Two double points with opposite chart signs have chart pairs that differ by a map of
negative determinant. -/
theorem exists_det_neg_of_chartDet {f : M → E (2 * p)} {x₀ : M} {a b c d : E p}
    (h : chartDet f x₀ a b * chartDet f x₀ c d < 0) :
    ∃ S : (E p × E p) →L[ℝ] (E p × E p), LinearMap.det (S : (E p × E p) →ₗ[ℝ] (E p × E p)) < 0 ∧
      chartPair f x₀ c d = (chartPair f x₀ a b).comp S := by
  set A := (refEquiv p : E (2 * p) →L[ℝ] (E p × E p)) ∘L chartPair f x₀ a b
  set B := (refEquiv p : E (2 * p) →L[ℝ] (E p × E p)) ∘L chartPair f x₀ c d
  have hA : A.det ≠ 0 := fun h0 => by
    rw [chartDet, ← show A.det = _ from rfl, h0, zero_mul] at h; exact lt_irrefl _ h
  let eA : (E p × E p) ≃L[ℝ] (E p × E p) := A.toContinuousLinearEquivOfDetNeZero hA
  set S := (eA.symm : (E p × E p) →L[ℝ] (E p × E p)) ∘L B
  have hAS : A ∘L S = B := by
    refine ContinuousLinearMap.ext fun x => ?_
    change A (eA.symm (B x)) = B x
    rw [← ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply A hA,
      ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨S, ?_, ?_⟩
  · have hdet : B.det = A.det * S.det := by
      rw [← hAS]
      show LinearMap.det ((A : (E p × E p) →ₗ[ℝ] (E p × E p)) ∘ₗ
        (S : (E p × E p) →ₗ[ℝ] (E p × E p))) = _
      rw [LinearMap.det_comp]
    have hB : chartDet f x₀ c d = B.det := rfl
    have hA' : chartDet f x₀ a b = A.det := rfl
    rw [hA', hB, hdet] at h
    have := mul_self_nonneg A.det
    by_contra hS
    have hS' := not_lt.1 hS
    nlinarith [mul_nonneg this hS']
  · refine ContinuousLinearMap.ext fun x => ?_
    apply (refEquiv p).injective
    have h1 := congrArg (fun T : (E p × E p) →L[ℝ] (E p × E p) => T x) hAS
    exact h1.symm

variable [IsManifold 𝓘(ℝ, E p) ∞ M]

omit [IsManifold 𝓘(ℝ, E p) ∞ M] in
theorem mvfderiv_congr {f f' : M → E (2 * p)} {x : M} (h : f' =ᶠ[𝓝 x] f) :
    mvfderiv 𝓘(ℝ, E p) f' x = mvfderiv 𝓘(ℝ, E p) f x := by
  unfold mvfderiv
  rw [h.mfderiv_eq, h.eq_of_nhds]
  rfl

/-- Chart expressions of a smooth map are smooth on the chart target. -/
theorem contDiffOn_comp_extChartAt_symm {f : M → E (2 * p)}
    (hf : ContMDiff 𝓘(ℝ, E p) 𝓘(ℝ, E (2 * p)) ∞ f) (x₀ : M) :
    ContDiffOn ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, E p) x₀).symm) (extChartAt 𝓘(ℝ, E p) x₀).target :=
  contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))

omit [IsManifold 𝓘(ℝ, E p) ∞ M] in
/-- `chartPair` only depends on `f` near the two points. -/
theorem chartPair_congr {f f' : M → E (2 * p)} {x₀ : M} {a b : E p}
    (ha : a ∈ (extChartAt 𝓘(ℝ, E p) x₀).target) (hb : b ∈ (extChartAt 𝓘(ℝ, E p) x₀).target)
    (hfa : f' =ᶠ[𝓝 ((extChartAt 𝓘(ℝ, E p) x₀).symm a)] f)
    (hfb : f' =ᶠ[𝓝 ((extChartAt 𝓘(ℝ, E p) x₀).symm b)] f) :
    chartPair f' x₀ a b = chartPair f x₀ a b := by
  unfold chartPair
  rw [((hfa.comp_tendsto (continuousAt_extChartAt_symm'' ha)).fderiv_eq),
    ((hfb.comp_tendsto (continuousAt_extChartAt_symm'' hb)).fderiv_eq)]

omit [IsManifold 𝓘(ℝ, E p) ∞ M] in
theorem chartDet_congr {f f' : M → E (2 * p)} {x₀ : M} {a b : E p}
    (ha : a ∈ (extChartAt 𝓘(ℝ, E p) x₀).target) (hb : b ∈ (extChartAt 𝓘(ℝ, E p) x₀).target)
    (hfa : f' =ᶠ[𝓝 ((extChartAt 𝓘(ℝ, E p) x₀).symm a)] f)
    (hfb : f' =ᶠ[𝓝 ((extChartAt 𝓘(ℝ, E p) x₀).symm b)] f) :
    chartDet f' x₀ a b = chartDet f x₀ a b := by
  unfold chartDet
  rw [chartPair_congr ha hb hfa hfb]

/-- At a transverse double point, `chartPair` is bijective, so `chartDet ≠ 0`. -/
theorem chartDet_ne_zero {f : M → E (2 * p)} (hf : IsSelfTransverseImmersion p f) {x₀ : M}
    {a b : E p} (ha : a ∈ (extChartAt 𝓘(ℝ, E p) x₀).target)
    (hb : b ∈ (extChartAt 𝓘(ℝ, E p) x₀).target)
    (hd : ((extChartAt 𝓘(ℝ, E p) x₀).symm a, (extChartAt 𝓘(ℝ, E p) x₀).symm b) ∈
      doublePoints f) : chartDet f x₀ a b ≠ 0 := by
  set φ := extChartAt 𝓘(ℝ, E p) x₀
  have hmd : ∀ x, MDifferentiableAt 𝓘(ℝ, E p) 𝓘(ℝ, E (2 * p)) f x :=
    fun x => hf.contMDiff.mdifferentiableAt (by simp)
  have hsurj : Surjective (chartPair f x₀ a b) := by
    intro v
    obtain ⟨s, t, hst⟩ := hf.transverse _ _ hd.1 hd.2 v
    have hra := range_fderiv_comp_extChartAt_symm ha (hmd (φ.symm a))
    have hrb := range_fderiv_comp_extChartAt_symm hb (hmd (φ.symm b))
    obtain ⟨s', hs'⟩ : mvfderiv 𝓘(ℝ, E p) f (φ.symm a) s ∈
        range (fderiv ℝ (f ∘ φ.symm) a) := hra ▸ ⟨s, rfl⟩
    obtain ⟨t', ht'⟩ : mvfderiv 𝓘(ℝ, E p) f (φ.symm b) t ∈
        range (fderiv ℝ (f ∘ φ.symm) b) := hrb ▸ ⟨t, rfl⟩
    refine ⟨(s', t'), ?_⟩
    simp only [chartPair, ContinuousLinearMap.coprod_apply]
    rw [hs', ht', hst]
  have hbij : Bijective ((refEquiv p : E (2 * p) →L[ℝ] (E p × E p)) ∘L chartPair f x₀ a b) := by
    have hs : Surjective ((refEquiv p : E (2 * p) →L[ℝ] (E p × E p)) ∘L chartPair f x₀ a b) := by
      rw [ContinuousLinearMap.coe_comp]
      exact (refEquiv p).surjective.comp hsurj
    exact ⟨(LinearMap.injective_iff_surjective (f := ((refEquiv p : E (2 * p) →L[ℝ]
      (E p × E p)) ∘L chartPair f x₀ a b : (E p × E p) →ₗ[ℝ] (E p × E p)))).2 hs, hs⟩
  exact det_ne_zero_of_bijective _ hbij

/-- A surjective `chartPair` gives the transversality condition at `(φ⁻¹ a, φ⁻¹ b)`. -/
theorem transverse_of_surjective_chartPair {f : M → E (2 * p)} {x₀ : M} {a b : E p}
    (ha : a ∈ (extChartAt 𝓘(ℝ, E p) x₀).target) (hb : b ∈ (extChartAt 𝓘(ℝ, E p) x₀).target)
    (hfa : MDifferentiableAt 𝓘(ℝ, E p) 𝓘(ℝ, E (2 * p)) f ((extChartAt 𝓘(ℝ, E p) x₀).symm a))
    (hfb : MDifferentiableAt 𝓘(ℝ, E p) 𝓘(ℝ, E (2 * p)) f ((extChartAt 𝓘(ℝ, E p) x₀).symm b))
    (hs : Surjective (chartPair f x₀ a b)) (v : E (2 * p)) :
    ∃ (s : TangentSpace 𝓘(ℝ, E p) ((extChartAt 𝓘(ℝ, E p) x₀).symm a))
      (t : TangentSpace 𝓘(ℝ, E p) ((extChartAt 𝓘(ℝ, E p) x₀).symm b)),
      mvfderiv 𝓘(ℝ, E p) f ((extChartAt 𝓘(ℝ, E p) x₀).symm a) s +
        mvfderiv 𝓘(ℝ, E p) f ((extChartAt 𝓘(ℝ, E p) x₀).symm b) t = v := by
  obtain ⟨⟨s', t'⟩, hst⟩ := hs v
  simp only [chartPair, ContinuousLinearMap.coprod_apply] at hst
  have hra := range_fderiv_comp_extChartAt_symm ha hfa
  have hrb := range_fderiv_comp_extChartAt_symm hb hfb
  obtain ⟨s, hs⟩ : fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E p) x₀).symm) a s' ∈
      range (mvfderiv 𝓘(ℝ, E p) f ((extChartAt 𝓘(ℝ, E p) x₀).symm a)) := hra ▸ ⟨s', rfl⟩
  obtain ⟨t, ht⟩ : fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E p) x₀).symm) b t' ∈
      range (mvfderiv 𝓘(ℝ, E p) f ((extChartAt 𝓘(ℝ, E p) x₀).symm b)) := hrb ▸ ⟨t', rfl⟩
  exact ⟨s, t, by rw [hs, ht, hst]⟩

theorem det_prodMap_id (R : E p ≃ₗᵢ[ℝ] E p) :
    ((ContinuousLinearMap.id ℝ (E p)).prodMap (R : E p →L[ℝ] E p)).det =
      LinearMap.det ((R : E p →L[ℝ] E p) : E p →ₗ[ℝ] E p) := by
  show LinearMap.det (LinearMap.prodMap (LinearMap.id : E p →ₗ[ℝ] E p)
    ((R : E p →L[ℝ] E p) : E p →ₗ[ℝ] E p)) = _
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]

/-- **Kinks.** Let `f` be a self-transverse immersion of a compact manifold, and `q` a point of
the chart `φ` at `x₀` whose closed `r`-ball lies in the chart and contains no preimage of a double
point. For all `a ≠ b` close enough to `q` and every sign `σ`, some self-transverse immersion `f'`
agrees with `f` off a compact subset of `φ⁻¹ (ball q r)`, has exactly the double points of `f`
and the new one `(φ⁻¹ a, φ⁻¹ b)`, and the chart sign of the new one is the sign of `σ`. -/
theorem exists_kink [T2Space M] [CompactSpace M] {f : M → E (2 * p)}
    (hf : IsSelfTransverseImmersion p f) (x₀ : M) {q : E p} {r : ℝ} (hr : 0 < r)
    (hball : closedBall q r ⊆ (extChartAt 𝓘(ℝ, E p) x₀).target)
    (hnd : ∀ u ∈ closedBall q r, ∀ y, (extChartAt 𝓘(ℝ, E p) x₀).symm u ≠ y →
      f ((extChartAt 𝓘(ℝ, E p) x₀).symm u) ≠ f y) :
    ∃ δ > 0, ∀ a ∈ ball q δ, ∀ b ∈ ball q δ, a ≠ b → ∀ σ : ℝ, σ ≠ 0 →
      ∃ f' : M → E (2 * p), IsSelfTransverseImmersion p f' ∧
        (∃ K : Set M, IsCompact K ∧ K ⊆ (extChartAt 𝓘(ℝ, E p) x₀).symm '' ball q r ∧
          EqOn f' f Kᶜ) ∧
        doublePoints f' = doublePoints f ∪
          {((extChartAt 𝓘(ℝ, E p) x₀).symm a, (extChartAt 𝓘(ℝ, E p) x₀).symm b),
           ((extChartAt 𝓘(ℝ, E p) x₀).symm b, (extChartAt 𝓘(ℝ, E p) x₀).symm a)} ∧
        0 < σ * chartDet f' x₀ a b := by
  classical
  set φ := extChartAt 𝓘(ℝ, E p) x₀ with hφ
  have hΩ : IsOpen φ.target := isOpen_extChartAt_target x₀
  have hg : ContDiffOn ℝ ∞ (f ∘ φ.symm) φ.target :=
    contDiffOn_comp_extChartAt_symm hf.contMDiff x₀
  have hq : q ∈ φ.target := hball (mem_closedBall_self hr.le)
  have hmd : ∀ x, MDifferentiableAt 𝓘(ℝ, E p) 𝓘(ℝ, E (2 * p)) f x :=
    fun x => hf.contMDiff.mdifferentiableAt (by simp)
  have hN : Injective (fderiv ℝ (f ∘ φ.symm) q) :=
    (injective_fderiv_comp_extChartAt_symm_iff hq (hmd _)).2 (hf.injective_mfderiv _)
  obtain ⟨O, hO, hqO, hOsub, hdd⟩ := exists_localKink hΩ hg hq hN hr
  set U := φ.source ∩ φ ⁻¹' O with hUdef
  have hU : IsOpen U := isOpen_extChartAt_preimage' x₀ hO
  have hOt : ∀ {u}, u ∈ O → u ∈ φ.target := fun hu => (hOsub hu).1
  have hsymmU : ∀ {u}, u ∈ O → φ.symm u ∈ U := fun {u} hu =>
    ⟨φ.map_target (hOt hu), by rw [mem_preimage, φ.right_inv (hOt hu)]; exact hu⟩
  have hOnd : ∀ {u}, u ∈ O → ∀ y, φ.symm u ≠ y → f (φ.symm u) ≠ f y := fun {u} hu =>
    hnd u (ball_subset_closedBall (hOsub hu).2)
  -- distance from the rest of the image
  have hK₀ : IsCompact (f '' Uᶜ) := hU.isClosed_compl.isCompact.image hf.contMDiff.continuous
  have hfq : f (φ.symm q) ∉ f '' Uᶜ := by
    rintro ⟨y, hy, hfy⟩
    exact hOnd hqO y (fun h => hy (h ▸ hsymmU hqO)) hfy.symm
  obtain ⟨dd, hdd0, hddK⟩ := Metric.isOpen_iff.1 hK₀.isClosed.isOpen_compl _ hfq
  obtain ⟨δ, hδ, hδO, hab⟩ := hdd dd hdd0
  refine ⟨δ, hδ, fun a ha b hb hne σ hσ => ?_⟩
  have haO : a ∈ O := hδO ha
  have hbO : b ∈ O := hδO hb
  obtain ⟨P, L, hP, hL, hR⟩ := hab a ha b hb hne
  -- the sign
  have hRP : Bijective ((refEquiv p : E (2 * p) →L[ℝ] (E p × E p)) ∘L P) := by
    rw [ContinuousLinearMap.coe_comp]
    exact (refEquiv p).bijective.comp hP
  have hD₀ : ((refEquiv p : E (2 * p) →L[ℝ] (E p × E p)) ∘L P).det * L.det ≠ 0 :=
    mul_ne_zero (det_ne_zero_of_bijective _ hRP) (det_ne_zero_of_bijective _ hL)
  obtain ⟨R, hRsign⟩ : ∃ R : E p ≃ₗᵢ[ℝ] E p, 0 < σ * (((refEquiv p : E (2 * p) →L[ℝ]
      (E p × E p)) ∘L P).det * LinearMap.det ((R : E p →L[ℝ] E p) : E p →ₗ[ℝ] E p) * L.det) := by
    rcases lt_or_gt_of_ne (mul_ne_zero hσ hD₀) with h | h
    · have hv : b - a ≠ 0 := sub_ne_zero.2 hne.symm
      refine ⟨(ℝ ∙ (b - a))ᗮ.reflection, ?_⟩
      have hdet : LinearMap.det (((ℝ ∙ (b - a))ᗮ.reflection : E p →L[ℝ] E p) : E p →ₗ[ℝ] E p) =
          -1 := by
        have := Submodule.det_reflection (ℝ ∙ (b - a))ᗮ
        rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at this
        exact this
      rw [hdet]
      nlinarith
    · refine ⟨LinearIsometryEquiv.refl ℝ (E p), ?_⟩
      have hdet : LinearMap.det (((LinearIsometryEquiv.refl ℝ (E p)) : E p →L[ℝ] E p) :
          E p →ₗ[ℝ] E p) = 1 := LinearMap.det_id
      rw [hdet]
      linarith
  obtain ⟨G, C, hC, hCO, hGs, hGeq, hGdd, hGinj, hGab, hGimm, hGpair⟩ := hR R
  -- the new map
  set f' : M → E (2 * p) := fun x => if x ∈ U then G (φ x) else f x with hf'def
  have hf'U : ∀ x ∈ U, f' x = G (φ x) := fun x hx => by simp only [f', hx, ↓reduceIte]
  have hf'nU : ∀ x ∉ U, f' x = f x := fun x hx => by simp only [f', hx, ↓reduceIte]
  set K := φ.symm '' C
  have hKc : IsCompact K := hC.image_of_continuousOn
    ((continuousOn_extChartAt_symm x₀).mono fun u hu => hOt (hCO hu))
  have hKU : K ⊆ U := by rintro _ ⟨u, hu, rfl⟩; exact hsymmU (hCO hu)
  have hφK : ∀ {x}, x ∈ K → φ x ∈ C := by
    rintro _ ⟨u, hu, rfl⟩; rw [φ.right_inv (hOt (hCO hu))]; exact hu
  have hEq : EqOn f' f Kᶜ := by
    intro x hx
    by_cases hxU : x ∈ U
    · rw [hf'U x hxU]
      have hxC : φ x ∉ C := fun h => hx ⟨φ x, h, φ.left_inv hxU.1⟩
      rw [hGeq ⟨hxU.2, hxC⟩]
      simp only [Function.comp_apply, φ.left_inv hxU.1]
    · exact hf'nU x hxU
  have hloc : ∀ x ∉ K, f' =ᶠ[𝓝 x] f := fun x hx =>
    Filter.eventuallyEq_of_mem (hKc.isClosed.isOpen_compl.mem_nhds hx) hEq
  have hlocU : ∀ x ∈ U, f' =ᶠ[𝓝 x] G ∘ φ := fun x hx =>
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => hf'U y hy
  have hchart : ∀ u ∈ O, f' ∘ φ.symm =ᶠ[𝓝 u] G := fun u hu =>
    Filter.eventuallyEq_of_mem (hO.mem_nhds hu) fun v hv => by
      simp only [Function.comp_apply, hf'U _ (hsymmU hv), φ.right_inv (hOt hv)]
  have hDK : ∀ x y, (x, y) ∈ doublePoints f → x ∉ K := by
    rintro x y hd ⟨u, hu, rfl⟩
    exact hOnd (hCO hu) y hd.1 hd.2
  -- the double points
  set A := φ.symm a
  set B := φ.symm b
  have hAB : A ≠ B := fun h => hne (φ.symm.injOn (hOt haO) (hOt hbO) h)
  have hGU : ∀ x ∈ U, ∀ y ∈ U, f' x = f' y → x = y ∨ (x = A ∧ y = B) ∨ (x = B ∧ y = A) := by
    intro x hx y hy h
    rw [hf'U x hx, hf'U y hy] at h
    have hx' : x = φ.symm (φ x) := (φ.left_inv hx.1).symm
    have hy' : y = φ.symm (φ y) := (φ.left_inv hy.1).symm
    rcases hGinj _ hx.2 _ hy.2 h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (by rw [hx', hy', h1])
    · exact Or.inr (Or.inl ⟨by rw [hx', h1], by rw [hy', h2]⟩)
    · exact Or.inr (Or.inr ⟨by rw [hx', h1], by rw [hy', h2]⟩)
  have hKout : ∀ x ∈ K, ∀ y ∉ U, f' x ≠ f' y := by
    intro x hx y hy h
    rw [hf'U x (hKU hx), hf'nU y hy] at h
    have h1 := hGdd _ (hφK hx)
    rw [h] at h1
    exact hddK h1 ⟨y, hy, rfl⟩
  have hdp : doublePoints f' = doublePoints f ∪ {(A, B), (B, A)} := by
    ext ⟨x, y⟩
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hxy, hfe⟩
      by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
      · rcases hGU x hx y hy hfe with h | h | h
        · exact absurd h hxy
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · by_cases hxK : x ∈ K
        · exact absurd hfe (hKout x hxK y hy)
        · exact Or.inl ⟨hxy, by rw [← hEq hxK, ← hf'nU y hy]; exact hfe⟩
      · by_cases hyK : y ∈ K
        · exact absurd hfe.symm (hKout y hyK x hx)
        · exact Or.inl ⟨hxy, by rw [← hf'nU x hx, ← hEq hyK]; exact hfe⟩
      · exact Or.inl ⟨hxy, by rw [← hf'nU x hx, ← hf'nU y hy]; exact hfe⟩
    · rintro (hd | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨hd.1, ?_⟩
        rw [hEq (hDK x y hd), hEq (hDK y x (swap_mem_doublePoints hd))]
        exact hd.2
      · refine ⟨hAB, ?_⟩
        rw [hf'U _ (hsymmU haO), hf'U _ (hsymmU hbO), φ.right_inv (hOt haO),
          φ.right_inv (hOt hbO)]
        exact hGab
      · refine ⟨hAB.symm, ?_⟩
        rw [hf'U _ (hsymmU haO), hf'U _ (hsymmU hbO), φ.right_inv (hOt haO),
          φ.right_inv (hOt hbO)]
        exact hGab.symm
  -- smoothness
  have hsm : ContMDiff 𝓘(ℝ, E p) 𝓘(ℝ, E (2 * p)) ∞ f' := by
    intro x
    by_cases hxK : x ∈ K
    · have hxU := hKU hxK
      have hφx : ContMDiffAt 𝓘(ℝ, E p) 𝓘(ℝ, E p) ∞ φ x :=
        contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E p)]; exact hxU.1)
      have hGx : ContMDiffAt 𝓘(ℝ, E p) 𝓘(ℝ, E (2 * p)) ∞ G (φ x) :=
        (hGs.contDiffAt (hO.mem_nhds hxU.2)).contMDiffAt
      exact (hGx.comp x hφx).congr_of_eventuallyEq (hlocU x hxU)
    · exact (hf.contMDiff x).congr_of_eventuallyEq (hloc x hxK)
  have hmd' : ∀ x, MDifferentiableAt 𝓘(ℝ, E p) 𝓘(ℝ, E (2 * p)) f' x :=
    fun x => hsm.mdifferentiableAt (by simp)
  have hpair : chartPair f' x₀ a b = P ∘L ((ContinuousLinearMap.id ℝ (E p)).prodMap
      (R : E p →L[ℝ] E p)) ∘L L := by
    unfold chartPair
    rw [(hchart a haO).fderiv_eq, (hchart b hbO).fderiv_eq]
    exact hGpair
  have hsurj : Surjective (chartPair f' x₀ a b) := by
    rw [hpair, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    refine hP.2.comp (Surjective.comp ?_ hL.2)
    intro w
    exact ⟨(w.1, R.symm w.2), Prod.ext rfl (R.apply_symm_apply w.2)⟩
  refine ⟨f', ⟨hsm, fun x => ?_, ?_, fun x y hxy hfe v => ?_, fun x y z hxy hxz hyz h1 h2 => ?_⟩,
    ⟨K, hKc, image_mono fun u hu => (hOsub (hCO hu)).2, hEq⟩, hdp, ?_⟩
  · -- immersion
    by_cases hxU : x ∈ U
    · have h1 := (injective_fderiv_comp_extChartAt_symm_iff (hOt hxU.2)
        (hmd' (φ.symm (φ x)))).1 (by rw [(hchart _ hxU.2).fderiv_eq]; exact hGimm _ hxU.2)
      rwa [φ.left_inv hxU.1] at h1
    · have hxK : x ∉ K := fun h => hxU (hKU h)
      rw [(hloc x hxK).mfderiv_eq]
      exact hf.injective_mfderiv x
  · -- finitely many double points
    have : doublePoints f' = {q : M × M | q.1 ≠ q.2 ∧ f' q.1 = f' q.2} := rfl
    rw [← this, hdp]
    exact hf.finite_doublePoints.union (toFinite _)
  · -- transversality
    have hd : (x, y) ∈ doublePoints f' := ⟨hxy, hfe⟩
    rw [hdp] at hd
    rcases hd with hd | hd
    · have hxK := hDK x y hd
      have hyK := hDK y x (swap_mem_doublePoints hd)
      rw [mvfderiv_congr (hloc x hxK), mvfderiv_congr (hloc y hyK)]
      exact hf.transverse x y hd.1 hd.2 v
    · simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact transverse_of_surjective_chartPair (hOt haO) (hOt hbO) (hmd' _) (hmd' _) hsurj v
      · obtain ⟨s, t, hst⟩ := transverse_of_surjective_chartPair (hOt haO) (hOt hbO) (hmd' _)
          (hmd' _) hsurj v
        exact ⟨t, s, by rw [add_comm]; exact hst⟩
  · -- no triple points
    have hA : ∀ y, A ≠ y → f A ≠ f y := hOnd haO
    have hB : ∀ y, B ≠ y → f B ≠ f y := hOnd hbO
    have hxy' : (x, y) ∈ doublePoints f' := ⟨hxy, h1⟩
    have hxz' : (x, z) ∈ doublePoints f' := ⟨hxz, h2⟩
    rw [hdp] at hxy' hxz'
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hxy' hxz'
    have hnotAB : ∀ w, (x, w) ∈ doublePoints f → x ≠ A ∧ x ≠ B := fun w hw =>
      ⟨fun h => hA w (h ▸ hw.1) (h ▸ hw.2), fun h => hB w (h ▸ hw.1) (h ▸ hw.2)⟩
    rcases hxy' with hd1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hxz' with hd2 | ⟨h3, -⟩ | ⟨h3, -⟩
      · have hxK := hDK x y hd1
        have hyK := hDK y x (swap_mem_doublePoints hd1)
        have hzK := hDK z x (swap_mem_doublePoints hd2)
        rw [hEq hxK, hEq hyK] at h1
        rw [hEq hxK, hEq hzK] at h2
        exact hf.no_triplePoints x y z hxy hxz hyz h1 h2
      · exact (hnotAB y hd1).1 h3
      · exact (hnotAB y hd1).2 h3
    · rcases hxz' with hd2 | ⟨-, h4⟩ | ⟨h3, -⟩
      · exact (hnotAB z hd2).1 rfl
      · exact hyz h4.symm
      · exact hAB h3
    · rcases hxz' with hd2 | ⟨h3, -⟩ | ⟨-, h4⟩
      · exact (hnotAB z hd2).2 rfl
      · exact hAB h3.symm
      · exact hyz h4.symm
  · -- the sign
    have hdet : chartDet f' x₀ a b = ((refEquiv p : E (2 * p) →L[ℝ] (E p × E p)) ∘L P).det *
        LinearMap.det ((R : E p →L[ℝ] E p) : E p →ₗ[ℝ] E p) * L.det := by
      unfold chartDet
      rw [hpair, ← det_prodMap_id]
      show LinearMap.det (((refEquiv p : E (2 * p) →L[ℝ] (E p × E p)) ∘L P :
          (E p × E p) →ₗ[ℝ] (E p × E p)) ∘ₗ
        ((((ContinuousLinearMap.id ℝ (E p)).prodMap (R : E p →L[ℝ] E p)) :
          (E p × E p) →ₗ[ℝ] (E p × E p)) ∘ₗ (L : (E p × E p) →ₗ[ℝ] (E p × E p)))) = _
      rw [LinearMap.det_comp, LinearMap.det_comp, mul_assoc]
    rw [hdet]
    exact hRsign

end TopComb.StrongWhitney
