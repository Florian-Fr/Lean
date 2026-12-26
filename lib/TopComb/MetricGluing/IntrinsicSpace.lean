module

public import TopComb.LengthStructures.InducedLength
public import TopComb.MetricGluing.MetricQuotient
public import TopComb.MetricGluing.PointwiseLipschitz

/-!
# Intrinsic metrics as quotients

For an extended metric space `K`, for example a surface in `ℝ³`, let `IntrinsicSpace K` be the same
set with the intrinsic distance, the infimum of the lengths of curves. It is a length space.

A map `f : X → K` from a length space onto `K` that does not increase distances, and that is almost
isometric near each point, presents `IntrinsicSpace K` as a quotient of `X`: the intrinsic distance
of `f x` and `f y` is the gluing distance for the relation `f x = f y`
(`intrinsicEDist_eq_gluingEDist`, `quotientIsometryEquivIntrinsicSpace`). For instance, the cone and
the cylinder are quotients of the plane.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Sections 2.3 and 3.3.
-/

@[expose] public section

noncomputable section

open Set Filter TauCeti TopComb.LengthStructures
open scoped ENNReal NNReal Topology

namespace TopComb.MetricGluing

/-- The set `K` with the **intrinsic distance** of the extended metric space `K`. -/
def IntrinsicSpace (K : Type*) : Type _ := K

/-- The identity from `K` to `K` with the intrinsic distance. -/
def toIntrinsicSpace {K : Type*} : K ≃ IntrinsicSpace K := Equiv.refl K

section Basic

variable {X K : Type*} [PseudoEMetricSpace X] [EMetricSpace K]

instance instEMetricSpaceIntrinsicSpace : EMetricSpace (IntrinsicSpace K) :=
  intrinsicEMetricSpace (X := K)

@[simp]
theorem edist_toIntrinsicSpace (x y : K) :
    edist (toIntrinsicSpace x) (toIntrinsicSpace y) = intrinsicEDist x y :=
  intrinsicEMetricSpace_edist x y

theorem lipschitzWith_toIntrinsicSpace_symm :
    LipschitzWith 1 (toIntrinsicSpace (K := K)).symm := fun x y => by
  obtain ⟨x, rfl⟩ := toIntrinsicSpace.surjective x
  obtain ⟨y, rfl⟩ := toIntrinsicSpace.surjective y
  rw [ENNReal.coe_one, one_mul, edist_toIntrinsicSpace]
  exact edist_le_intrinsicEDist x y

/-- The space with the intrinsic distance is a length space. -/
instance instIsLengthSpaceIntrinsicSpace : IsLengthSpace (IntrinsicSpace K) := by
  refine isLengthSpace_of_isometryEquiv (Y := (ofMetric K).Space) ?_
  refine ⟨toIntrinsicSpace.symm.trans (ofMetric K).toSpace, fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := toIntrinsicSpace.surjective x
  obtain ⟨y, rfl⟩ := toIntrinsicSpace.surjective y
  rw [edist_toIntrinsicSpace]
  exact pathEDist_ofMetric x y

/-- **Lipschitz maps of length spaces are Lipschitz for the intrinsic distance**, with the same
constant. -/
theorem lipschitzWith_toIntrinsicSpace_comp [IsLengthSpace X] {C : ℝ≥0} (hC : C ≠ 0) {f : X → K}
    (hf : LipschitzWith C f) : LipschitzWith C (toIntrinsicSpace ∘ f) := by
  intro x y
  have hC' : (C : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hC
  rw [IsLengthSpace.edist_eq_iInf x y, ENNReal.mul_iInf_of_ne hC' ENNReal.coe_ne_top]
  refine le_iInf fun γ => ?_
  rw [ENNReal.mul_iInf_of_ne hC' ENNReal.coe_ne_top]
  refine le_iInf fun hγ => ?_
  have h1 := isCurveJoining_comp hf.continuous hγ
  have h2 := intrinsicEDist_le_eVariationOn_Icc zero_le_one h1.continuousOn
  rw [h1.source, h1.target] at h2
  rw [Function.comp_apply, Function.comp_apply, edist_toIntrinsicSpace]
  exact h2.trans (hf.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ γ _))

/-- An isometry preserves the intrinsic distance. -/
def intrinsicSpaceCongr {K K' : Type*} [EMetricSpace K] [EMetricSpace K'] (e : K ≃ᵢ K') :
    IntrinsicSpace K ≃ᵢ IntrinsicSpace K' where
  toEquiv := (toIntrinsicSpace.symm.trans e.toEquiv).trans toIntrinsicSpace
  isometry_toFun x y := by
    obtain ⟨x, rfl⟩ := toIntrinsicSpace.surjective x
    obtain ⟨y, rfl⟩ := toIntrinsicSpace.surjective y
    change edist (toIntrinsicSpace (e x)) (toIntrinsicSpace (e y)) = _
    rw [edist_toIntrinsicSpace, edist_toIntrinsicSpace]
    refine le_antisymm (intrinsicEDist_le_of_lipschitzWith_one e.isometry.lipschitzWith x y) ?_
    simpa using intrinsicEDist_le_of_lipschitzWith_one e.symm.isometry.lipschitzWith (e x) (e y)

@[simp]
theorem intrinsicSpaceCongr_apply {K K' : Type*} [EMetricSpace K] [EMetricSpace K'] (e : K ≃ᵢ K')
    (x : K) : intrinsicSpaceCongr e (toIntrinsicSpace x) = toIntrinsicSpace (e x) := rfl

end Basic

/-! ### Almost isometric maps -/

section Quotient

variable {X K : Type*} [PseudoEMetricSpace X] [IsLengthSpace X] [EMetricSpace K] {f : X → K}

/-- **Intrinsic distances as gluing distances.** Let `f` be a map from a length space `X` onto `K`
that does not increase distances. For each `x` and each `C > 1` let every point `q` near `f x` be
the image of a point `y` with `edist x y ≤ C * edist (f x) q`. Then the intrinsic distance of `f x`
and `f y` in `K` is the gluing distance in `X` for the relation `f x = f y`. -/
theorem intrinsicEDist_eq_gluingEDist (hf : LipschitzWith 1 f) (hs : Function.Surjective f)
    (h : ∀ x, ∀ C : ℝ≥0, 1 < C → ∀ᶠ q in 𝓝 (f x), ∃ y, f y = q ∧ edist x y ≤ C * edist (f x) q)
    (x y : X) : intrinsicEDist (f x) (f y) = gluingEDist (fun a b => f a = f b) x y := by
  refine le_antisymm ?_ ?_
  · rw [← edist_toIntrinsicSpace]
    exact edist_le_gluingEDist (f := toIntrinsicSpace ∘ f)
      (lipschitzWith_toIntrinsicSpace_comp one_ne_zero hf) (fun a b hab => by simp [hab]) x y
  · -- The inverse map from `K` to the quotient is almost `1`-Lipschitz near each point.
    let g : K → MetricQuotient (fun a b => f a = f b) := fun q =>
      .mk _ (Function.surjInv hs q)
    have hg (x : X) : g (f x) = .mk _ x :=
      MetricQuotient.mk_eq_of_rel (Function.surjInv_eq hs (f x))
    have key (C : ℝ≥0) (hC : 1 < C) :
        gluingEDist (fun a b => f a = f b) x y ≤ C * intrinsicEDist (f x) (f y) := by
      have hC0 : C ≠ 0 := (zero_lt_one.trans hC).ne'
      rw [← MetricQuotient.edist_mk, ← hg, ← hg, intrinsicEDist_eq_iInf_isCurveJoining,
        ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.2 hC0) ENNReal.coe_ne_top]
      refine le_iInf fun γ => ?_
      rw [ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.2 hC0) ENNReal.coe_ne_top]
      refine le_iInf fun hγ => ?_
      have h1 := edist_le_mul_eVariationOn_of_eventually (f := g) hC0 zero_le_one
        hγ.continuousOn fun t _ => ?_
      · rwa [hγ.source, hγ.target] at h1
      · obtain ⟨z, hz⟩ := hs (γ t)
        rw [← hz, hg]
        filter_upwards [h z C hC] with q ⟨w, hw, hle⟩
        rw [← hw, hg, MetricQuotient.edist_mk, hw]
        exact (gluingEDist_le_edist _ z w).trans hle
    rcases eq_or_ne (intrinsicEDist (f x) (f y)) ∞ with htop | htop
    · exact htop ▸ le_top
    have hlim : Tendsto (fun C : ℝ≥0 => (C : ℝ≥0∞) * intrinsicEDist (f x) (f y)) (𝓝[>] 1)
        (𝓝 (intrinsicEDist (f x) (f y))) := by
      have h1 : Tendsto (fun C : ℝ≥0 => (C : ℝ≥0∞)) (𝓝[>] 1) (𝓝 1) :=
        (ENNReal.continuous_coe.tendsto 1).mono_left nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.mul_const h1 (.inr htop)
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun C hC => key C hC)

/-- **The space with the intrinsic metric as a quotient.** Under the assumptions of
`intrinsicEDist_eq_gluingEDist` let `r` be a relation on `X` such that `f` is constant on related
points and points with the same image have gluing distance `0`. Then `f` defines an isometry from
the metric quotient of `X` by `r` to `K` with the intrinsic distance. -/
def quotientIsometryEquivIntrinsicSpace {r : X → X → Prop} (hf : LipschitzWith 1 f)
    (hs : Function.Surjective f)
    (h : ∀ x, ∀ C : ℝ≥0, 1 < C → ∀ᶠ q in 𝓝 (f x), ∃ y, f y = q ∧ edist x y ≤ C * edist (f x) q)
    (hr : ∀ x y, r x y → f x = f y) (hr' : ∀ x y, f x = f y → gluingEDist r x y = 0) :
    MetricQuotient r ≃ᵢ IntrinsicSpace K :=
  MetricQuotient.isometryEquivOfMap (toIntrinsicSpace ∘ f)
    (lipschitzWith_toIntrinsicSpace_comp one_ne_zero hf)
    (fun x y hxy => congrArg toIntrinsicSpace (hr x y hxy)) (toIntrinsicSpace.surjective.comp hs)
    fun x y => by
      rw [Function.comp_apply, Function.comp_apply, edist_toIntrinsicSpace,
        intrinsicEDist_eq_gluingEDist hf hs h]
      exact le_gluingEDist (gluingEDist_self r) (gluingEDist_comm r) (gluingEDist_triangle r)
        (gluingEDist_le_edist r) hr' x y

@[simp]
theorem quotientIsometryEquivIntrinsicSpace_mk {r : X → X → Prop} (hf : LipschitzWith 1 f)
    (hs : Function.Surjective f)
    (h : ∀ x, ∀ C : ℝ≥0, 1 < C → ∀ᶠ q in 𝓝 (f x), ∃ y, f y = q ∧ edist x y ≤ C * edist (f x) q)
    (hr : ∀ x y, r x y → f x = f y) (hr' : ∀ x y, f x = f y → gluingEDist r x y = 0) (x : X) :
    quotientIsometryEquivIntrinsicSpace hf hs h hr hr' (.mk r x) = toIntrinsicSpace (f x) := rfl

end Quotient

end TopComb.MetricGluing
