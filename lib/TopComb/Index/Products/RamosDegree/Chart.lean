module

public import TopComb.Index.Antipodal
public import TopComb.Obstruction.RadialCollar
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# Coordinates on a product of upper hemispheres

The product of upper hemispheres in arXiv:1902.00935 is a closed unit ball for the supremum
norm on the product of its Euclidean coordinate spaces. Its graph parametrization extends
continuously to the whole coordinate space by clipping each factor to its closed unit ball
(`RadialCollar.retract`).
Factors of dimension zero give the positive point of the zero-dimensional sphere.
-/

noncomputable section

namespace TopComb.Products

open Set Metric RadialCollar

/-- Coordinate space for a product of hemispheres, with the product supremum norm. -/
abbrev DegreeSpace {k : ℕ} (n : Fin k → ℕ) :=
  ∀ i, EuclideanSpace ℝ (Fin (n i))

/-- Product of spheres with the dimensions used in arXiv:1902.00935. -/
abbrev SphereProduct {k : ℕ} (n : Fin k → ℕ) := ∀ i, Examples.Sphere (n i)

/-- The product of closed upper hemispheres. -/
def closedBset {k : ℕ} (n : Fin k → ℕ) : Set (SphereProduct n) :=
  {x | ∀ i, 0 ≤ (x i).val (Fin.last (n i))}

/-- The product of open upper hemispheres. -/
def Bset {k : ℕ} (n : Fin k → ℕ) : Set (SphereProduct n) :=
  {x | ∀ i, 0 < (x i).val (Fin.last (n i))}

/-- The boundary of the product of upper hemispheres. -/
def boundaryBset {k : ℕ} (n : Fin k → ℕ) : Set (SphereProduct n) :=
  {x | x ∈ closedBset n ∧ ∃ i, (x i).val (Fin.last (n i)) = 0}

/-- The graph parametrization of one upper hemisphere, extended by radial clipping. -/
def hemisphereChart (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) : Examples.Sphere d :=
  ⟨WithLp.toLp 2 (Fin.snoc (fun j : Fin d => retract v j)
    (Real.sqrt (1 - ‖retract v‖ ^ 2))), by
    rw [mem_sphere_zero_iff_norm]
    have hv := norm_retract_le v
    have hn : 0 ≤ 1 - ‖retract v‖ ^ 2 := by
      nlinarith [norm_nonneg (retract v)]
    have hs : ‖(WithLp.toLp 2 (Fin.snoc (fun j : Fin d => retract v j)
        (Real.sqrt (1 - ‖retract v‖ ^ 2))) : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [← EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt hn]
      ring
    nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.snoc (fun j : Fin d => retract v j)
      (Real.sqrt (1 - ‖retract v‖ ^ 2))) : EuclideanSpace ℝ (Fin (d + 1)))]⟩

@[simp] theorem hemisphereChart_castSucc (d : ℕ) (v : EuclideanSpace ℝ (Fin d))
    (j : Fin d) : (hemisphereChart d v).val j.castSucc = retract v j := by
  simp [hemisphereChart]

@[simp] theorem hemisphereChart_last (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    (hemisphereChart d v).val (Fin.last d) = Real.sqrt (1 - ‖retract v‖ ^ 2) := by
  simp [hemisphereChart]

theorem continuous_hemisphereChart (d : ℕ) : Continuous (hemisphereChart d) := by
  unfold hemisphereChart
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  refine Fin.lastCases ?_ (fun l => ?_) j
  · simpa only [Fin.snoc_last, Function.comp_def, Pi.sub_apply, Pi.pow_apply] using
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_retract.norm.pow 2)))
  · simpa only [Fin.snoc_castSucc, Function.comp_def] using
      (PiLp.continuous_apply 2 _ l).comp continuous_retract

/-- The graph chart of the product of upper hemispheres in arXiv:1902.00935. -/
def chartB {k : ℕ} (n : Fin k → ℕ) (w : DegreeSpace n) : SphereProduct n :=
  fun i => hemisphereChart (n i) (w i)

theorem continuous_chartB {k : ℕ} (n : Fin k → ℕ) : Continuous (chartB n) :=
  continuous_pi fun i => (continuous_hemisphereChart (n i)).comp (continuous_apply i)

/-- Projection to the first coordinates in each sphere factor. -/
def projectionB {k : ℕ} (n : Fin k → ℕ) (x : SphereProduct n) : DegreeSpace n :=
  fun i => WithLp.toLp 2 (fun j => (x i).val j.castSucc)

theorem continuous_projectionB {k : ℕ} (n : Fin k → ℕ) : Continuous (projectionB n) := by
  apply continuous_pi
  intro i
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  exact (PiLp.continuous_apply 2 _ j.castSucc).comp
    (continuous_subtype_val.comp (continuous_apply i))

@[simp] theorem chartB_mem_closedBset {k : ℕ} (n : Fin k → ℕ) (w : DegreeSpace n) :
    chartB n w ∈ closedBset n := by
  intro i
  change 0 ≤ (hemisphereChart (n i) (w i)).val (Fin.last (n i))
  rw [hemisphereChart_last]
  exact Real.sqrt_nonneg _

theorem projectionB_chartB {k : ℕ} (n : Fin k → ℕ) {w : DegreeSpace n}
    (hw : ‖w‖ ≤ 1) : projectionB n (chartB n w) = w := by
  funext i
  ext j
  simp only [projectionB, chartB, PiLp.toLp_apply, hemisphereChart_castSucc]
  rw [retract_eq_self ((norm_le_pi_norm w i).trans hw)]

/-- A unit-norm factor is on its equator under the hemisphere chart. -/
theorem chartB_last_eq_zero {k : ℕ} (n : Fin k → ℕ) {w : DegreeSpace n} (i : Fin k)
    (hi : ‖w i‖ = 1) : (chartB n w i).val (Fin.last (n i)) = 0 := by
  simp [chartB, hi]

/-- On an equatorial facet the chart intertwines a coordinate sign change with the
antipodal action on the corresponding sphere. -/
theorem chartB_update_neg_of_norm_eq_one {k : ℕ} (n : Fin k → ℕ)
    {w : DegreeSpace n} (i : Fin k) (hi : ‖w i‖ = 1) :
    chartB n (Function.update w i (-w i)) = Function.update (chartB n w) i (-chartB n w i) := by
  classical
  funext j
  by_cases hji : j = i
  · subst j
    simp only [chartB, Function.update_self]
    apply Subtype.ext
    ext l
    refine Fin.lastCases ?_ (fun p => ?_) l
    · simp [hi]
    · simp
  · simp [chartB, Function.update_of_ne hji]

theorem projectionB_norm_sq_add_last_sq {k : ℕ} (n : Fin k → ℕ)
    (x : SphereProduct n) (i : Fin k) :
    ‖projectionB n x i‖ ^ 2 + ((x i).val (Fin.last (n i))) ^ 2 = 1 := by
  have hx : ‖(x i).val‖ = 1 := mem_sphere_zero_iff_norm.mp (x i).property
  have hs := EuclideanSpace.real_norm_sq_eq (x i).val
  rw [hx, Fin.sum_univ_castSucc] at hs
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa only [projectionB, PiLp.toLp_apply, one_pow] using hs.symm

theorem norm_projectionB_le {k : ℕ} (n : Fin k → ℕ) (x : SphereProduct n) :
    ‖projectionB n x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have hs := projectionB_norm_sq_add_last_sq n x i
  nlinarith [sq_nonneg ((x i).val (Fin.last (n i))), norm_nonneg (projectionB n x i)]

theorem chartB_projectionB {k : ℕ} (n : Fin k → ℕ) {x : SphereProduct n}
    (hx : x ∈ closedBset n) : chartB n (projectionB n x) = x := by
  funext i
  apply Subtype.ext
  ext j
  have hi : ‖projectionB n x i‖ ≤ 1 :=
    (norm_le_pi_norm (projectionB n x) i).trans (norm_projectionB_le n x)
  refine Fin.lastCases ?_ (fun l => ?_) j
  · change (hemisphereChart (n i) (projectionB n x i)).val (Fin.last (n i)) = _
    rw [hemisphereChart_last, retract_eq_self hi]
    have hs := projectionB_norm_sq_add_last_sq n x i
    rw [show 1 - ‖projectionB n x i‖ ^ 2 = ((x i).val (Fin.last (n i))) ^ 2 by linarith,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (hx i)]
  · change (hemisphereChart (n i) (projectionB n x i)).val l.castSucc = _
    rw [hemisphereChart_castSucc, retract_eq_self hi]
    rfl

theorem chartB_mem_Bset_iff {k : ℕ} (n : Fin k → ℕ) {w : DegreeSpace n}
    (hw : ‖w‖ ≤ 1) : chartB n w ∈ Bset n ↔ ‖w‖ < 1 := by
  rw [pi_norm_lt_iff zero_lt_one]
  change (∀ i, 0 < (hemisphereChart (n i) (w i)).val (Fin.last (n i))) ↔ _
  apply forall_congr'
  intro i
  rw [hemisphereChart_last, retract_eq_self ((norm_le_pi_norm w i).trans hw), Real.sqrt_pos]
  constructor <;> intro h <;> nlinarith [norm_nonneg (w i)]

theorem projectionB_norm_lt_iff {k : ℕ} (n : Fin k → ℕ) {x : SphereProduct n}
    (hx : x ∈ closedBset n) : ‖projectionB n x‖ < 1 ↔ x ∈ Bset n := by
  rw [← chartB_mem_Bset_iff n (norm_projectionB_le n x), chartB_projectionB n hx]

theorem chartB_mem_boundaryBset_iff {k : ℕ} (n : Fin k → ℕ) {w : DegreeSpace n}
    (hw : ‖w‖ ≤ 1) : chartB n w ∈ boundaryBset n ↔ ‖w‖ = 1 := by
  constructor
  · rintro ⟨_, i, hi⟩
    by_contra hne
    have hlt := (chartB_mem_Bset_iff n hw).mpr (lt_of_le_of_ne hw hne)
    exact (hlt i).ne' hi
  · intro heq
    refine ⟨chartB_mem_closedBset n w, ?_⟩
    have hn : ¬∀ i, ‖w i‖ < 1 := by
      intro h
      have := (pi_norm_lt_iff zero_lt_one).mpr h
      simp [heq] at this
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    exact ⟨i, chartB_last_eq_zero n i (le_antisymm ((norm_le_pi_norm w i).trans hw) hi)⟩

/-- The closed product of upper hemispheres is the closed unit ball of its coordinate
space, including zero-dimensional factors. -/
def closedBallHomeomorphB {k : ℕ} (n : Fin k → ℕ) :
    ↥(closedBall (0 : DegreeSpace n) 1) ≃ₜ ↥(closedBset n) where
  toFun w := ⟨chartB n w, chartB_mem_closedBset n w⟩
  invFun x := ⟨projectionB n x, mem_closedBall_zero_iff.mpr (norm_projectionB_le n x)⟩
  left_inv w := Subtype.ext (projectionB_chartB n (mem_closedBall_zero_iff.mp w.property))
  right_inv x := Subtype.ext (chartB_projectionB n x.property)
  continuous_toFun := ((continuous_chartB n).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_projectionB n).comp continuous_subtype_val).subtype_mk _

/-- The open product of upper hemispheres is the open unit ball of its coordinate space. -/
def ballHomeomorphB {k : ℕ} (n : Fin k → ℕ) :
    ↥(ball (0 : DegreeSpace n) 1) ≃ₜ ↥(Bset n) where
  toFun w := ⟨chartB n w,
    (chartB_mem_Bset_iff n (mem_ball_zero_iff.mp w.property).le).mpr
      (mem_ball_zero_iff.mp w.property)⟩
  invFun x := ⟨projectionB n x,
    mem_ball_zero_iff.mpr ((projectionB_norm_lt_iff n (fun i => (x.property i).le)).mpr
      x.property)⟩
  left_inv w := Subtype.ext (projectionB_chartB n (mem_ball_zero_iff.mp w.property).le)
  right_inv x := Subtype.ext (chartB_projectionB n (fun i => (x.property i).le))
  continuous_toFun := ((continuous_chartB n).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_projectionB n).comp continuous_subtype_val).subtype_mk _

/-- The hemisphere graph chart is smooth at every point of the open unit ball. -/
theorem contDiffOn_hemisphereChart (d : ℕ) (r : WithTop ℕ∞) :
    ContDiffOn ℝ r (fun v => (hemisphereChart d v).val)
      (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hgraph : ContDiffOn ℝ r
      (fun v : EuclideanSpace ℝ (Fin d) =>
        (WithLp.toLp 2 (Fin.snoc (fun j => v j) (Real.sqrt (1 - ‖v‖ ^ 2))) :
          EuclideanSpace ℝ (Fin (d + 1)))) (ball 0 1) := by
    apply contDiffOn_euclidean.mpr
    intro j
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp only [Fin.snoc_last]
      refine (contDiffOn_const.sub (contDiff_norm_sq ℝ).contDiffOn).sqrt ?_
      intro v hv
      have hlt := mem_ball_zero_iff.mp hv
      have hp : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
      exact hp.ne'
    · simpa only [PiLp.toLp_apply, Fin.snoc_castSucc, id_eq] using
        (contDiff_euclidean.mp (contDiff_id (𝕜 := ℝ)) l).contDiffOn
  apply hgraph.congr
  intro v hv
  ext j
  refine Fin.lastCases ?_ (fun l => ?_) j <;>
    simp [retract_eq_self (mem_ball_zero_iff.mp hv).le]

/-- Each ambient sphere factor of the product chart is smooth on the open product ball. -/
theorem contDiffOn_chartB {k : ℕ} (n : Fin k → ℕ) (i : Fin k) (r : WithTop ℕ∞) :
    ContDiffOn ℝ r (fun w => (chartB n w i).val) (ball (0 : DegreeSpace n) 1) := by
  exact (contDiffOn_hemisphereChart (n i) r).comp
    (contDiff_pi.mp (contDiff_id (𝕜 := ℝ)) i).contDiffOn
    fun w hw => mem_ball_zero_iff.mpr
      ((norm_le_pi_norm w i).trans_lt (mem_ball_zero_iff.mp hw))

end TopComb.Products
