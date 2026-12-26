module

public import TopComb.AlexandrovSpaces.Conditions
public import TopComb.MetricConvergence.ApproxIsometry
public import TopComb.PointedConvergence.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Calculus.DSlope

/-!
# The quadruple condition in limits of metric spaces

A family of metric spaces `X i` *approximates the finite subsets* of a space `Y` along a filter if
every finite family of points of `Y` has, for almost all `i`, counterparts in `X i` with almost the
same distances (`ApproximatesFiniteSets`). This holds for limits in the sense of Gromov and
Hausdorff and for limits of pointed spaces. The quadruple condition for curvature at least `κ`
concerns four points and is closed, so it passes to such limits, also if the bounds `k i` of the
spaces `X i` converge to `κ`.

## Main results

* `continuous_uncurry_curvatureSine`: `curvatureSine κ t` is continuous in `κ` and `t` together, and
  `tendsto_compAngle_of_tendsto_curvature`: so are comparison angles.
* `ApproximatesFiniteSets`, `approximatesFiniteSets_of_tendsto`,
  `approximatesFiniteSets_of_tendstoPointed`.
* `ApproximatesFiniteSets.quadrupleOn_univ`: the quadruple condition in the limit.
* `ApproximatesFiniteSets.isAlexandrov`: a complete geodesic space whose finite subsets are
  approximated by Alexandrov spaces is an Alexandrov space.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces
  TopComb.MetricConvergence TopComb.PointedConvergence
open scoped Topology

namespace TopComb.AlexandrovLimits

/-! ### Comparison angles as functions of the curvature -/

/-- The function `sn_κ t` as a product of functions that are continuous in `κ` and `t`. -/
private theorem curvatureSine_eq_mul (κ t : ℝ) :
    curvatureSine κ t = t * sinc (√κ * t) * dslope sinh 0 (√(-κ) * t) := by
  have h0 : dslope sinh 0 0 = 1 := by simp [dslope_same]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · have h1 : √(-κ) ≠ 0 := (sqrt_pos.2 (neg_pos.2 hκ)).ne'
    rw [curvatureSine_of_neg hκ, sqrt_eq_zero_of_nonpos hκ.le, zero_mul, sinc_zero,
      dslope_of_ne _ (mul_ne_zero h1 ht), slope_def_field, sinh_zero, sub_zero, sub_zero]
    field_simp
  · simp
  · have h1 : √κ ≠ 0 := (sqrt_pos.2 hκ).ne'
    rw [curvatureSine_of_pos hκ, sqrt_eq_zero_of_nonpos (neg_nonpos.2 hκ.le), zero_mul, h0,
      sinc_of_ne_zero (mul_ne_zero h1 ht)]
    field_simp

/-- **The generalized sine `curvatureSine κ t` is a continuous function of `κ` and `t`.** -/
theorem continuous_uncurry_curvatureSine : Continuous fun q : ℝ × ℝ => curvatureSine q.1 q.2 := by
  have h : Continuous (dslope sinh 0) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · exact continuousAt_dslope_same.2 differentiable_sinh.differentiableAt
    · exact (continuousAt_dslope_of_ne hx).2 continuous_sinh.continuousAt
  simp_rw [curvatureSine_eq_mul]
  have h1 : Continuous fun q : ℝ × ℝ => sinc (√q.1 * q.2) := continuous_sinc.comp (by fun_prop)
  have h2 : Continuous fun q : ℝ × ℝ => dslope sinh 0 (√(-q.1) * q.2) := h.comp (by fun_prop)
  exact (continuous_snd.mul h1).mul h2

variable {ι : Type*} {l : Filter ι}

/-- Comparison angles are continuous functions of the curvature and the sides, where the two
adjacent sides are not zeros of the generalized sine. -/
theorem tendsto_compAngle_of_tendsto_curvature {k u v w : ι → ℝ} {κ a b c : ℝ}
    (hk : Tendsto k l (𝓝 κ)) (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (hw : Tendsto w l (𝓝 c)) (ha : curvatureSine κ a ≠ 0) (hb : curvatureSine κ b ≠ 0) :
    Tendsto (fun i => compAngle (k i) (u i) (v i) (w i)) l (𝓝 (compAngle κ a b c)) := by
  have hs {x : ι → ℝ} {y : ℝ} (hx : Tendsto x l (𝓝 y)) :
      Tendsto (fun i => curvatureSine (k i) (x i)) l (𝓝 (curvatureSine κ y)) :=
    (continuous_uncurry_curvatureSine.tendsto (κ, y)).comp (hk.prodMk_nhds hx)
  refine (continuous_arccos.tendsto _).comp (tendsto_const_nhds.sub (tendsto_const_nhds.mul ?_))
  exact ((hs (((hw.add hu).sub hv).div_const 2)).mul (hs (((hw.sub hu).add hv).div_const 2))).div
    ((hs hu).mul (hs hv)) (mul_ne_zero ha hb)

/-! ### Approximation of finite sets -/

/-- **The spaces `X i` approximate the finite subsets of `Y`** along the filter `l`: for every
finite family of points of `Y` and every `ε > 0`, almost all `X i` contain a family of points whose
distances differ from those in `Y` by at most `ε`. Limits in the sense of Gromov and Hausdorff
(`approximatesFiniteSets_of_tendsto`) and pointed limits
(`approximatesFiniteSets_of_tendstoPointed`) have this property. -/
def ApproximatesFiniteSets (X : ι → Type*) [∀ i, PseudoMetricSpace (X i)] (l : Filter ι)
    (Y : Type*) [PseudoMetricSpace Y] : Prop :=
  ∀ (F : Type) [Finite F] (y : F → Y), ∀ ε > 0, ∀ᶠ i in l, ∃ x : F → X i,
    ∀ a b, |dist (x a) (x b) - dist (y a) (y b)| ≤ ε

variable {X : ι → Type*}

section Pseudo

variable [∀ i, PseudoMetricSpace (X i)] {Y : Type*} [PseudoMetricSpace Y]

/-- A Gromov–Hausdorff limit has almost isometric copies of its finite subsets in the spaces of the
family. -/
theorem approximatesFiniteSets_of_tendsto
    (h : Tendsto (fun i => Metric.correspondenceEGHDist (X i) Y) l (𝓝 0)) :
    ApproximatesFiniteSets X l Y := fun _ _ y ε hε =>
  (tendsto_correspondenceEGHDist_iff'.1 h ε hε).mono fun _ ⟨f, hf⟩ =>
    ⟨f ∘ y, fun a b => hf.abs_dist_sub_le (y a) (y b)⟩

/-- A limit of pointed spaces has almost isometric copies of its finite subsets in the spaces of the
family. -/
theorem approximatesFiniteSets_of_tendstoPointed {p : ∀ i, X i} {q : Y}
    (h : TendstoPointed p l q) : ApproximatesFiniteSets X l Y := fun _ _ y _ hε =>
  (h.eventually_exists_points y hε).mono fun _ ⟨x, _, hx⟩ => ⟨x, hx⟩

theorem ApproximatesFiniteSets.mono_filter {l' : Filter ι} (h : ApproximatesFiniteSets X l Y)
    (hl : l' ≤ l) : ApproximatesFiniteSets X l' Y := fun F _ y ε hε => (h F y ε hε).filter_mono hl

/-- The copies of one finite family form a sequence whose distances converge. The indices can be
chosen in every set that meets all sets of the filter. -/
theorem ApproximatesFiniteSets.exists_seq (h : ApproximatesFiniteSets X l Y) {P : ι → Prop}
    (hP : ∃ᶠ i in l, P i) {k : ι → ℝ} {κ : ℝ} (hk : Tendsto k l (𝓝 κ)) {F : Type} [Finite F]
    (y : F → Y) : ∃ (u : ℕ → ι) (x : ∀ n, F → X (u n)), (∀ n, P (u n)) ∧
      Tendsto (fun n => k (u n)) atTop (𝓝 κ) ∧
      ∀ a b, Tendsto (fun n => dist (x n a) (x n b)) atTop (𝓝 (dist (y a) (y b))) := by
  have h1 (n : ℕ) : ∃ i, P i ∧ dist (k i) κ < 1 / ((n : ℝ) + 1) ∧ ∃ x : F → X i,
      ∀ a b, |dist (x a) (x b) - dist (y a) (y b)| ≤ 1 / ((n : ℝ) + 1) :=
    (hP.and_eventually ((Metric.tendsto_nhds.1 hk _ Nat.one_div_pos_of_nat).and
      (h F y _ Nat.one_div_pos_of_nat))).exists
  choose u hu hu' x hx using h1
  refine ⟨u, x, hu, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => (hu' n).le) tendsto_one_div_add_atTop_nhds_zero_nat), fun a b => ?_⟩
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [Real.dist_eq]
  exact hx n a b

/-- **The quadruple condition passes to limits**: if the spaces `X i` approximate the finite subsets
of `Y` and satisfy the quadruple condition with constants `k i` that converge to `κ`, then `Y`
satisfies it with the constant `κ`. -/
theorem ApproximatesFiniteSets.quadrupleOn_univ (h : ApproximatesFiniteSets X l Y) {k : ι → ℝ}
    {κ : ℝ} (hk : Tendsto k l (𝓝 κ)) (hX : ∃ᶠ i in l, QuadrupleOn (k i) (univ : Set (X i))) :
    QuadrupleOn κ (univ : Set Y) := by
  intro p _ a _ b _ c _ hpa hpb hpc h1 h2 h3
  obtain ⟨u, x, hu, hku, hx⟩ := h.exists_seq hX hk ![p, a, b, c]
  have hd (i j : Fin 4) := hx i j
  have hpa' := hd 0 1
  have hpb' := hd 0 2
  have hpc' := hd 0 3
  have hab' := hd 1 2
  have hbc' := hd 2 3
  have hca' := hd 3 1
  have hbp' := hd 2 0
  have hcp' := hd 3 0
  have hap' := hd 1 0
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at hpa' hpb' hpc' hab' hbc' hca' hbp' hcp' hap'
  have hs := (continuous_sqrt.tendsto κ).comp hku
  have hsn {r s t : ℝ} (hr : 0 < r) (ht : r ≤ s + t) (hp : √κ * (r + s + t) < 2 * π) :
      curvatureSine κ r ≠ 0 := by
    refine (sn_pos hr ?_).ne'
    have := mul_le_mul_of_nonneg_left ht (sqrt_nonneg κ)
    linarith
  have sa : curvatureSine κ (dist p a) ≠ 0 :=
    hsn hpa (by linarith [dist_triangle p b a, dist_comm a b, dist_comm b p]) h1
  have sb : curvatureSine κ (dist p b) ≠ 0 :=
    hsn hpb (by linarith [dist_triangle p c b, dist_comm c b, dist_comm c p]) h2
  have sc : curvatureSine κ (dist p c) ≠ 0 :=
    hsn hpc (by linarith [dist_triangle p a c, dist_comm c a, dist_comm a p]) h3
  refine le_of_tendsto (((tendsto_compAngle_of_tendsto_curvature hku hpa' hpb' hab' sa sb).add
    (tendsto_compAngle_of_tendsto_curvature hku hpb' hpc' hbc' sb sc)).add
    (tendsto_compAngle_of_tendsto_curvature hku hpc' hpa' hca' sc sa)) ?_
  filter_upwards [hpa'.eventually_const_lt hpa, hpb'.eventually_const_lt hpb,
    hpc'.eventually_const_lt hpc, (hs.mul ((hpa'.add hab').add hbp')).eventually_lt_const h1,
    (hs.mul ((hpb'.add hbc').add hcp')).eventually_lt_const h2,
    (hs.mul ((hpc'.add hca').add hap')).eventually_lt_const h3] with n g1 g2 g3 g4 g5 g6
  exact hu n _ (mem_univ _) _ (mem_univ _) _ (mem_univ _) _ (mem_univ _) g1 g2 g3 g4 g5 g6

/-- The bound `π / √κ` for the distances passes to limits. -/
theorem ApproximatesFiniteSets.sqrt_mul_dist_le (h : ApproximatesFiniteSets X l Y) {k : ι → ℝ}
    {κ : ℝ} (hk : Tendsto k l (𝓝 κ)) (hX : ∃ᶠ i in l, ∀ x y : X i, √(k i) * dist x y ≤ π)
    (x y : Y) : √κ * dist x y ≤ π := by
  obtain ⟨u, z, hu, hku, hz⟩ := h.exists_seq hX hk ![x, y]
  have := hz 0 1
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  exact le_of_tendsto (((continuous_sqrt.tendsto κ).comp hku).mul this)
    (.of_forall fun n => hu n _ _)

end Pseudo

/-- **Limits of Alexandrov spaces, the general form**: let `Y` be a complete space with shortest
paths whose finite subsets are approximated by the spaces `X i`. If `X i` is an Alexandrov space of
curvature at least `k i`, for `i` in a set that meets all sets of the filter, and `k i` converges to
`κ`, then `Y` is an Alexandrov space of curvature at least `κ`. -/
theorem ApproximatesFiniteSets.isAlexandrov [∀ i, MetricSpace (X i)] {Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] [IsGeodesicSpace Y] (h : ApproximatesFiniteSets X l Y) {k : ι → ℝ} {κ : ℝ}
    (hk : Tendsto k l (𝓝 κ)) (hX : ∃ᶠ i in l, IsAlexandrov (k i) (X i)) : IsAlexandrov κ Y :=
  (isAlexandrov_iff_quadrupleOn (h.sqrt_mul_dist_le hk (hX.mono fun _ H => H.sqrt_mul_dist_le))).2
    (h.quadrupleOn_univ hk (hX.mono fun i H p _ a _ b _ c _ _ _ _ _ _ _ =>
      H.quadruple (k i) p a b c))

end TopComb.AlexandrovLimits
