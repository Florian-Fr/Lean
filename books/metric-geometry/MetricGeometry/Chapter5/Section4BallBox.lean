module

public import MetricGeometry.Chapter5.Section4Examples
public import TopComb.BallBox.Dimension
public import TopComb.BallBox.HigherDepth
public import TopComb.HeisenbergGroup.Distance
import TopComb.BallBox.LinearCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Chapter 5, Section 4: the ball-box theorem

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.4.2, pp. 182–187: the Lie
bracket as the second-order term of a quadrilateral of integral curves, the ball-box theorem in
dimension three, and the Hausdorff dimension of a Carnot–Carathéodory metric.

The assumption of the ball-box theorem on the brackets is the one of Theorem 5.4.6: the vectors
`V₁`, `V₂` and `[V₁, V₂]` form a basis. It is used at the origin only. The example `example_5_4_10`
shows that the first inclusion does not hold for fields that need two brackets, and `example_5_4_11`
shows that the Hausdorff dimension can be larger than `4` if several brackets are needed.

The distance is `horizontalDistance H Ω`, the infimum of the Euclidean lengths of the admissible
paths. The theorems hold in any dimension, see `TopComb.BallBox`.
-/

@[expose] public section

open Set Filter VectorField TopComb.CarnotCaratheodory TopComb.LengthStructures TopComb.BallBox
  LengthStructure
open scoped Topology ENNReal

namespace MetricGeometry

/-! ### Definition 5.4.4 -/

section Quadrilateral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V W : E → E}
  {p : E} {φ ψ : ℝ → E → E}

/-- **Definition 5.4.4** (p. 182): let `φ` and `ψ` be the flows near `p` of the fields `V` and `W`
of class `C¹`. The bracket `[V, W](p)` is the derivative from the right at `t = 0` of the end point
of the quadrilateral `ψ^√t φ^√t ψ^{-√t} φ^{-√t}(p)`, and the limit of
`(ψᵗ φᵗ ψ⁻ᵗ φ⁻ᵗ(p) - p) / t²` for `t → 0`. The order of the flows fits the sign of
Definition 5.4.3. -/
theorem definition_5_4_4 (hV : ContDiffAt ℝ 1 V p) (hW : ContDiffAt ℝ 1 W p)
    (hφ : IsFlowNear V p φ) (hψ : IsFlowNear W p ψ) :
    HasDerivWithinAt (fun t : ℝ => ψ (√t) (φ (√t) (ψ (-√t) (φ (-√t) p)))) (lieBracket ℝ V W p)
        (Ici 0) 0 ∧
      Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (ψ t (φ t (ψ (-t) (φ (-t) p))) - p)) (𝓝[≠] 0)
        (𝓝 (lieBracket ℝ V W p)) :=
  ⟨hφ.hasDerivWithinAt_quadrilateral hψ (hV.hasStrictFDerivAt_fderiv one_ne_zero)
      (hW.hasStrictFDerivAt_fderiv one_ne_zero),
    hφ.tendsto_quadrilateral hψ (hV.hasStrictFDerivAt_fderiv one_ne_zero)
      (hW.hasStrictFDerivAt_fderiv one_ne_zero)⟩

/-- **Definition 5.4.4** (p. 182): a field of class `C¹` near `p` has a flow near `p`. -/
theorem definition_5_4_4_flow [CompleteSpace E] (hV : ContDiffAt ℝ 1 V p) : ∃ φ, IsFlowNear V p φ :=
  exists_isFlowNear hV

end Quadrilateral

/-! ### Theorem 5.4.10 -/

section BallBox

variable {V₁ V₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {Ω : Set (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace ℝ (Fin 3)}

/-- The box `[-c r, c r] × [-c r, c r] × [-c r², c r²]` (p. 185). -/
def box_5_4_10 (c r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0| ≤ c * r ∧ |p 1| ≤ c * r ∧ |p 2| ≤ c * r ^ 2}

/-- The distribution spanned by two fields. -/
theorem range_fields (V₁ V₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) : (range fun i => (![V₁, V₂] : Fin 2 → _) i p) =
      {V₁ p, V₂ p} := by
  ext v
  simp [or_comm]

/-- If the vectors `V₁`, `V₂` and `[V₁, V₂]` form a basis at `p`, then the fields are bracket
generating of step two at `p`. -/
theorem isStepTwoAt_of_linearIndependent
    (h : LinearIndependent ℝ ![V₁ p, V₂ p, lieBracket ℝ V₁ V₂ p]) :
    IsStepTwoAt ![V₁, V₂] p := by
  refine top_le_iff.1 ((h.span_eq_top_of_card_eq_finrank (by simp)).ge.trans
    (Submodule.span_mono ?_))
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ⟨.inl 0, rfl⟩
  · exact ⟨.inl 1, rfl⟩
  · exact ⟨.inr (0, 1), rfl⟩

/-- The first two of three linearly independent vectors are linearly independent. -/
theorem linearIndependent_fields
    (h : LinearIndependent ℝ ![V₁ p, V₂ p, lieBracket ℝ V₁ V₂ p]) :
    LinearIndependent ℝ fun i => (![V₁, V₂] : Fin 2 → _) i p := by
  convert h.comp Fin.castSucc (Fin.castSucc_injective 2) using 1
  funext i
  fin_cases i <;> rfl

/-- **Theorem 5.4.10** (p. 185), the ball-box theorem: let `V₁`, `V₂` be vector fields of class `C²`
in a neighborhood `Ω` of the origin in `ℝ³` that span the plane `z = 0` at the origin, and let the
vectors `V₁`, `V₂`, `[V₁, V₂]` form a basis at the origin. Then there are constants `0 < c < C` such
that for all small `r > 0` the open and the closed ball of radius `r` about the origin for the
Carnot–Carathéodory distance lie between the boxes `[-c r, c r]² × [-c r², c r²]` and
`[-C r, C r]² × [-C r², C r²]`. -/
theorem theorem_5_4_10 (hΩ : Ω ∈ 𝓝 0) (hV₁ : ContDiffAt ℝ 2 V₁ 0) (hV₂ : ContDiffAt ℝ 2 V₂ 0)
    (hplane : ∀ v, v ∈ Submodule.span ℝ {V₁ 0, V₂ 0} ↔ v 2 = 0)
    (h : LinearIndependent ℝ ![V₁ 0, V₂ 0, lieBracket ℝ V₁ V₂ 0]) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      box_5_4_10 c r ⊆ Subtype.val '' {p | horizontalDistance
        (fun p => Submodule.span ℝ {V₁ p, V₂ p}) Ω ⟨0, mem_of_mem_nhds hΩ⟩ p < .ofReal r} ∧
      Subtype.val '' {p | horizontalDistance
        (fun p => Submodule.span ℝ {V₁ p, V₂ p}) Ω ⟨0, mem_of_mem_nhds hΩ⟩ p ≤ .ofReal r} ⊆
          box_5_4_10 C r := by
  set H := Submodule.span ℝ {V₁ 0, V₂ 0}
  obtain ⟨c, C, hc, hcC, h1⟩ := exists_flagBox_subset_horizontalDistance (V := ![V₁, V₂])
    (D := fun p => Submodule.span ℝ {V₁ p, V₂ p}) hΩ
    (fun i => by fin_cases i; exacts [hV₁, hV₂]) (linearIndependent_fields h)
    (.of_forall fun x => by rw [range_fields]) (isStepTwoAt_of_linearIndependent h)
  -- The distance from the plane `z = 0` is `|z|`.
  have hd (p : EuclideanSpace ℝ (Fin 3)) : Metric.infDist p (H : Set _) = |p 2| := by
    refine le_antisymm ?_ ((Metric.le_infDist ⟨0, H.zero_mem⟩).2 fun q hq => ?_)
    · refine (Metric.infDist_le_dist_of_mem ((hplane !₂[p 0, p 1, 0]).2 (by simp))).trans_eq ?_
      simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.sqrt_sq_eq_abs, Real.dist_eq]
    · have h2 := PiLp.norm_apply_le (p - q) 2
      rw [PiLp.sub_apply, (hplane q).1 hq, sub_zero] at h2
      rwa [dist_eq_norm]
  have hC : 0 < C := hc.trans hcC
  refine ⟨min (c / 3) (c ^ 2), max C (C ^ 2), by positivity,
    (min_le_left _ _).trans_lt ((by linarith : c / 3 < C).trans_le (le_max_left _ _)), ?_⟩
  filter_upwards [h1, Ioo_mem_nhdsGT one_pos] with r h2 hr
  have hr0 : 0 < r := hr.1
  have hr2 : r ^ 2 ≤ r := by nlinarith [hr.2]
  constructor
  · rintro p ⟨h3, h4, h5⟩
    refine h2.1 (mem_flagBox.2 ?_)
    rw [sub_zero, hd]
    have h6 : min (c / 3) (c ^ 2) * r ≤ c / 3 * r := by
      gcongr
      exact min_le_left _ _
    have h7 : min (c / 3) (c ^ 2) * r ^ 2 ≤ c / 3 * r ^ 2 := by
      gcongr
      exact min_le_left _ _
    have h8 : min (c / 3) (c ^ 2) * r ^ 2 ≤ c ^ 2 * r ^ 2 := by
      gcongr
      exact min_le_right _ _
    constructor
    · have h9 : ‖p‖ ≤ |p 0| + |p 1| + |p 2| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        simp only [Real.norm_eq_abs]
        nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2),
          mul_nonneg (abs_nonneg (p 0)) (abs_nonneg (p 1)),
          mul_nonneg (abs_nonneg (p 0)) (abs_nonneg (p 2)),
          mul_nonneg (abs_nonneg (p 1)) (abs_nonneg (p 2))]
      nlinarith
    · rw [mul_pow]
      exact h5.trans h8
  · intro p hp
    have h3 := mem_flagBox.1 (h2.2 hp)
    rw [sub_zero, hd, mul_pow] at h3
    have h4 (i : Fin 3) : |p i| ≤ max C (C ^ 2) * r :=
      (PiLp.norm_apply_le p i).trans (h3.1.trans (by gcongr; exact le_max_left _ _))
    exact ⟨h4 0, h4 1, h3.2.trans (by gcongr; exact le_max_right _ _)⟩

/-- **Theorem 5.4.10** (p. 185), the assumption on the brackets: the smooth fields `(1, 0, 0)` and
`(0, 1, x²)` span the plane `z = 0` at the origin, their iterated brackets span `ℝ³` at each point,
and the distances of their distribution are finite. For no `c > 0` the balls of small radius `r`
about the origin contain the boxes `[-c r, c r]² × [-c r², c r²]`. The bracket of the two fields is
`(0, 0, 2 x)`, so that `V₁`, `V₂`, `[V₁, V₂]` is no basis at the origin. -/
theorem example_5_4_10 :
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (depthFields 2 i)) ∧ (∀ v, v ∈ depthPlane 2 0 ↔ v 2 = 0) ∧
      lieBracket ℝ (depthFields 2 0) (depthFields 2 1) 0 = 0 ∧
      IsBracketGenerating (depthFields 2) univ ∧
      (∀ p q, horizontalDistance (depthPlane 2) univ p q ≠ ∞) ∧
      ∀ c : ℝ, 0 < c → ¬∀ᶠ r in 𝓝[>] (0 : ℝ), box_5_4_10 c r ⊆ Subtype.val ''
        {p | horizontalDistance (depthPlane 2) univ ⟨0, mem_univ 0⟩ p < .ofReal r} := by
  have hd (i : Fin 2) : Differentiable ℝ (depthFields 2 i) :=
    (contDiff_depthFields 2 i).differentiable (by simp)
  have hb : lieBracket ℝ (depthFields 2 0) (depthFields 2 1) 0 = 0 := by
    ext j
    rw [lieBracket, PiLp.sub_apply, fderiv_euclideanSpace_apply (hd 1 0),
      fderiv_euclideanSpace_apply (hd 0 0)]
    have h2 : fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) => q 0 ^ 2) 0 = 0 := by
      rw [fderiv_fun_pow 2 ((contDiff_coordinate 0).differentiable (by simp) 0)]
      simp
    fin_cases j <;> simp [depthFields, h2]
  exact ⟨contDiff_depthFields 2, fun v => by simp [mem_depthPlane], hb,
    isBracketGenerating_depthFields two_ne_zero, depthDistance_ne_top two_ne_zero,
    fun _ hc => not_eventually_box_subset le_rfl hc⟩

/-! ### Exercise 5.4.11 -/

/-- **Exercise 5.4.11** (p. 187): let `H` be a distribution of planes on a nonempty connected open
subset `Ω` of `ℝ³` that is spanned near each point `p` by two fields `V₁`, `V₂` of class `C²` such
that `V₁(p)`, `V₂(p)`, `[V₁, V₂](p)` is a basis. Then the Carnot–Carathéodory metric of `H` is
finite, and its Hausdorff dimension is `4`. -/
theorem exercise_5_4_11 {H : EuclideanSpace ℝ (Fin 3) → Submodule ℝ (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (h : ∀ p ∈ Ω, ∃ V₁ V₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiffAt ℝ 2 V₁ p ∧ ContDiffAt ℝ 2 V₂ p ∧
      (∀ᶠ x in 𝓝 p, H x = Submodule.span ℝ {V₁ x, V₂ x}) ∧
      LinearIndependent ℝ ![V₁ p, V₂ p, lieBracket ℝ V₁ V₂ p]) :
    (∀ p q, horizontalDistance H Ω p q ≠ ∞) ∧
      @dimH _ (emetricSpace isCompatible_horizontalStructure)
        (univ : Set (horizontalStructure H Ω).Space) = 4 := by
  have h1 : ∀ p ∈ Ω, ∃ V : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      (∀ i, ContDiffAt ℝ 2 (V i) p) ∧ LinearIndependent ℝ (fun i => V i p) ∧
      (∀ᶠ x in 𝓝 p, H x = Submodule.span ℝ (range fun i => V i x)) ∧ IsStepTwoAt V p := by
    intro p hp
    obtain ⟨V₁, V₂, h1, h2, h3, h4⟩ := h p hp
    refine ⟨![V₁, V₂], fun i => by fin_cases i; exacts [h1, h2], linearIndependent_fields h4, ?_,
      isStepTwoAt_of_linearIndependent h4⟩
    filter_upwards [h3] with x hx
    rw [hx, range_fields]
  refine ⟨horizontalDistance_ne_top_of_isStepTwoAt hΩ hconn.isPreconnected h1, ?_⟩
  rw [dimH_horizontalStructure hΩ hconn.nonempty h1]
  simp

/-- **Exercise 5.4.11** (p. 187), the assumption on the brackets: the smooth fields `(1, 0, 0)` and
`(0, 1, x⁴)` span planes, their iterated brackets span `ℝ³` at each point, and the distances of
their distribution are finite. The Hausdorff dimension is at least `5`. -/
theorem example_5_4_11 :
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (depthFields 4 i)) ∧ IsBracketGenerating (depthFields 4) univ ∧
      (∀ p q, horizontalDistance (depthPlane 4) univ p q ≠ ∞) ∧
      5 ≤ @dimH _ (emetricSpace isCompatible_horizontalStructure)
        (univ : Set (horizontalStructure (depthPlane 4) univ).Space) :=
  ⟨contDiff_depthFields 4, isBracketGenerating_depthFields four_ne_zero,
    depthDistance_ne_top four_ne_zero, by simpa using le_dimH_depth 4⟩

end BallBox

/-! ### The model example -/

/-- The Carnot–Carathéodory distance of the fields `(1, 0, 0)` and `(0, 1, x)` of Exercises 5.4.2
and 5.4.8 (2) is the distance of the Heisenberg group (p. 188) in the coordinates `(x, y, z)`. -/
theorem controlDistance_fields_5_4_2 (p q : EuclideanSpace ℝ (Fin 3)) :
    controlDistance fields_5_4_2 univ ⟨p, mem_univ _⟩ ⟨q, mem_univ _⟩ =
      edist (TopComb.HeisenbergGroup.Heis.coords.symm (p 0, p 1, p 2))
        (TopComb.HeisenbergGroup.Heis.coords.symm (q 0, q 1, q 2)) := by
  let L : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] ℝ × ℝ × ℝ :=
    { toFun := fun p => (p 0, p 1, p 2)
      invFun := fun v => !₂[v.1, v.2.1, v.2.2]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun p => by ext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  rw [TopComb.HeisenbergGroup.Heis.edist_eq_controlDistance]
  simp only [Equiv.apply_symm_apply]
  refine (controlDistance_map L.toContinuousLinearEquiv (fun i x => ?_) p q).symm
  fin_cases i <;> rfl

end MetricGeometry
