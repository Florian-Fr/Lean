module

public import TopComb.HadamardSpaces.DistanceFunctions
public import TopComb.LengthSpaces.Barycenters
import Mathlib.Tactic.Ring

/-!
# Continuity of barycenters and circumcenters

Let `X` be a CAT(0) space.

* `IsWeightedBarycenter w p b`: the point `b` minimizes `z ↦ ∑ i, w i * d(z, p i)²`. For a complete
  space `weightedBarycenter w p` is this point, for weights `w i ≥ 0` that are not all zero.
* `IsWeightedBarycenter.dist_le_of_points`: for fixed weights the barycenter is Lipschitz in the
  points, `(∑ w i) d(b, c) ≤ ∑ w i d(p i, q i)`.
* `IsWeightedBarycenter.dist_le_of_weights`: a Lipschitz estimate for the dependence on the weights.
* `continuousOn_weightedBarycenter`: the barycenter is a continuous function of weights and points.
* `dist_sq_le_of_isCircumcenter`: if `A` and `B` have Hausdorff distance `δ`, then their
  circumcenters satisfy `d(a, b)² ≤ δ (r(A) + r(B) + δ)`, where `r` is the circumradius.
* `tendsto_of_isCircumcenter`: the circumcenter is continuous for the Hausdorff distance.

These are Exercises 9.2.22 and 9.2.25 in D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry* (2001).
-/

@[expose] public section

open Set Filter Metric TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.HadamardSpaces

/-! ### Barycenters -/

section Barycenter

variable {ι : Type*} [Fintype ι] {X : Type*} [MetricSpace X]

/-- The point `b` is a **barycenter** of the points `p i` with the weights `w i`: a minimum point of
the function `z ↦ ∑ i, w i * d(z, p i)²` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Definition 9.2.21). -/
def IsWeightedBarycenter (w : ι → ℝ) (p : ι → X) (b : X) : Prop :=
  ∀ z, ∑ i, w i * dist b (p i) ^ 2 ≤ ∑ i, w i * dist z (p i) ^ 2

open scoped Classical in
/-- The barycenter of the points `p i` with the weights `w i`. The value is arbitrary if there is no
barycenter. -/
noncomputable def weightedBarycenter [Nonempty X] (w : ι → ℝ) (p : ι → X) : X :=
  if h : ∃ b, IsWeightedBarycenter w p b then h.choose else Classical.arbitrary X

variable [IsCATZeroSpace X] {w w' : ι → ℝ} {p q : ι → X} {b c : X}

/-- Existence and uniqueness of barycenters in complete CAT(0) spaces. -/
theorem existsUnique_isWeightedBarycenter [CompleteSpace X] (hw : ∀ i, 0 ≤ w i)
    (hpos : 0 < ∑ i, w i) (p : ι → X) : ∃! b, IsWeightedBarycenter w p b :=
  existsUnique_forall_sum_dist_sq_le (fun i _ => hw i) hpos p

theorem isWeightedBarycenter_weightedBarycenter [CompleteSpace X] [Nonempty X] (hw : ∀ i, 0 ≤ w i)
    (hpos : 0 < ∑ i, w i) (p : ι → X) :
    IsWeightedBarycenter w p (weightedBarycenter w p) := by
  have h := (existsUnique_isWeightedBarycenter hw hpos p).exists
  rw [weightedBarycenter, dite_eq_left h]
  exact h.choose_spec

/-- The variance inequality. -/
theorem IsWeightedBarycenter.add_le (hb : IsWeightedBarycenter w p b) (hw : ∀ i, 0 ≤ w i) (z : X) :
    ∑ i, w i * dist b (p i) ^ 2 + (∑ i, w i) * dist b z ^ 2 ≤ ∑ i, w i * dist z (p i) ^ 2 :=
  sum_dist_sq_add_dist_sq_le (fun i _ => hw i) hb z

/-- **The barycenter is Lipschitz in the points**: for barycenters `b` of `p i` and `c` of `q i`
with the same weights, `d(b, c)` is at most the weighted mean of the distances `d(p i, q i)`. -/
theorem IsWeightedBarycenter.dist_le_of_points (hb : IsWeightedBarycenter w p b)
    (hc : IsWeightedBarycenter w q c) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i) * dist b c ≤ ∑ i, w i * dist (p i) (q i) := by
  rcases (dist_nonneg (x := b) (y := c)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) dist_nonneg
  have h1 := hb.add_le hw c
  have h2 := hc.add_le hw b
  rw [dist_comm c b] at h2
  -- the inequality for the quadrilaterals `b, c, q i, p i`
  have h3 : ∑ i, w i * dist c (p i) ^ 2 + ∑ i, w i * dist b (q i) ^ 2 ≤
      ∑ i, w i * dist b (p i) ^ 2 + ∑ i, w i * dist c (q i) ^ 2 +
        2 * dist b c * ∑ i, w i * dist (p i) (q i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (catZero_quadrilateral_inequality b c (p i) (q i)) (hw i)
    linarith
  refine le_of_mul_le_mul_left ?_ h0
  linarith

/-- The barycenter is at most as far from each point as this point is from the farthest one. -/
theorem IsWeightedBarycenter.dist_apply_le (hb : IsWeightedBarycenter w p b) (hw : ∀ i, 0 ≤ w i)
    (hpos : 0 < ∑ i, w i) {D : ℝ} {j : ι} (hD : ∀ i, dist (p j) (p i) ≤ D) :
    dist b (p j) ≤ D := by
  have hD0 : 0 ≤ D := dist_nonneg.trans (hD j)
  have h1 := hb.add_le hw (p j)
  have h2 : 0 ≤ ∑ i, w i * dist b (p i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have h3 : ∑ i, w i * dist (p j) (p i) ^ 2 ≤ (∑ i, w i) * D ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hD i) 2) (hw i)
  exact le_of_sq_le_sq (le_of_mul_le_mul_left (by linarith) hpos) hD0

/-- **The dependence of the barycenter on the weights**: if the points `p i` have distances at most
`D`, then the barycenters `b` and `c` for the weights `w` and `w'` satisfy
`(∑ w i + ∑ w' i) d(b, c) ≤ 2 D ∑ |w i - w' i|`. -/
theorem IsWeightedBarycenter.dist_le_of_weights (hb : IsWeightedBarycenter w p b)
    (hc : IsWeightedBarycenter w' p c) (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i)
    (hpos : 0 < ∑ i, w i) (hpos' : 0 < ∑ i, w' i) {D : ℝ} (hD : ∀ i j, dist (p i) (p j) ≤ D) :
    (∑ i, w i + ∑ i, w' i) * dist b c ≤ 2 * D * ∑ i, |w i - w' i| := by
  have hbD (i) : dist b (p i) ≤ D := hb.dist_apply_le hw hpos (hD i)
  have hcD (i) : dist c (p i) ≤ D := hc.dist_apply_le hw' hpos' (hD i)
  obtain ⟨j⟩ : Nonempty ι := by
    by_contra h
    have := not_nonempty_iff.1 h
    simp at hpos
  have hD0 : 0 ≤ D := dist_nonneg.trans (hD j j)
  rcases (dist_nonneg (x := b) (y := c)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have h1 := hb.add_le hw c
  have h2 := hc.add_le hw' b
  rw [dist_comm c b] at h2
  have h3 : ∑ i, w i * dist c (p i) ^ 2 + ∑ i, w' i * dist b (p i) ^ 2 ≤
      ∑ i, w i * dist b (p i) ^ 2 + ∑ i, w' i * dist c (p i) ^ 2 +
        dist b c * (2 * D * ∑ i, |w i - w' i|) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have e1 : |dist c (p i) - dist b (p i)| ≤ dist b c := by
      rw [dist_comm b c]
      exact abs_dist_sub_le c b (p i)
    have e2 : |dist c (p i) + dist b (p i)| ≤ 2 * D := by
      rw [abs_of_nonneg (by positivity)]
      linarith [hbD i, hcD i]
    have e3 : (w i - w' i) * (dist c (p i) ^ 2 - dist b (p i) ^ 2) ≤
        |w i - w' i| * (dist b c * (2 * D)) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, show dist c (p i) ^ 2 - dist b (p i) ^ 2 =
        (dist c (p i) - dist b (p i)) * (dist c (p i) + dist b (p i)) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul e1 e2 (abs_nonneg _) dist_nonneg) (abs_nonneg _)
    linarith
  refine le_of_mul_le_mul_left ?_ h0
  linarith

/-- **The barycenter is a contraction in the points**, for the maximum of the distances. -/
theorem lipschitzWith_weightedBarycenter [CompleteSpace X] [Nonempty X] (hw : ∀ i, 0 ≤ w i)
    (hpos : 0 < ∑ i, w i) :
    LipschitzWith 1 fun p : ι → X => weightedBarycenter w p :=
  LipschitzWith.of_dist_le_mul fun p q => by
    have h := (isWeightedBarycenter_weightedBarycenter hw hpos p).dist_le_of_points
      (isWeightedBarycenter_weightedBarycenter hw hpos q) hw
    have h1 : ∑ i, w i * dist (p i) (q i) ≤ (∑ i, w i) * dist p q := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (dist_le_pi_dist p q i) (hw i)
    rw [NNReal.coe_one, one_mul]
    exact le_of_mul_le_mul_left (h.trans h1) hpos

/-- **The barycenter depends continuously on weights and points** together, for weights `w i ≥ 0`
that are not all zero. -/
theorem continuousOn_weightedBarycenter [CompleteSpace X] [Nonempty X] :
    ContinuousOn (fun z : (ι → ℝ) × (ι → X) => weightedBarycenter z.1 z.2)
      {z | (∀ i, 0 ≤ z.1 i) ∧ 0 < ∑ i, z.1 i} := by
  rintro ⟨w, p⟩ ⟨hw, hpos⟩
  obtain ⟨D, hD⟩ : ∃ D, ∀ i j, dist (p i) (p j) ≤ D := by
    obtain ⟨D, hD⟩ := (finite_range p).isBounded.subset_closedBall_lt 0 (weightedBarycenter w p)
      |>.imp fun _ h => h.2
    refine ⟨D + D, fun i j => (dist_triangle_right _ _ (weightedBarycenter w p)).trans
      (add_le_add (hD (mem_range_self i)) (hD (mem_range_self j)))⟩
  have hc : Tendsto (fun z : (ι → ℝ) × (ι → X) =>
      dist z.2 p + 2 * D * (∑ i, |z.1 i - w i|) / ∑ i, w i) (𝓝 (w, p)) (𝓝 0) := by
    have : Continuous fun z : (ι → ℝ) × (ι → X) =>
        dist z.2 p + 2 * D * (∑ i, |z.1 i - w i|) / ∑ i, w i := by fun_prop
    simpa using this.tendsto (w, p)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (hc.mono_left nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin] with z hz
  obtain ⟨hz, hzpos⟩ := hz
  have h1 : dist (weightedBarycenter z.1 z.2) (weightedBarycenter z.1 p) ≤ dist z.2 p := by
    simpa using (lipschitzWith_weightedBarycenter hz hzpos).dist_le_mul z.2 p
  have h2 := (isWeightedBarycenter_weightedBarycenter hz hzpos p).dist_le_of_weights
    (isWeightedBarycenter_weightedBarycenter hw hpos p) hz hw hzpos hpos hD
  have h3 : dist (weightedBarycenter z.1 p) (weightedBarycenter w p) ≤
      2 * D * (∑ i, |z.1 i - w i|) / ∑ i, w i := by
    rw [le_div_iff₀ hpos]
    linarith [mul_nonneg hzpos.le
      (dist_nonneg (x := weightedBarycenter z.1 p) (y := weightedBarycenter w p))]
  exact (dist_triangle _ _ _).trans (add_le_add h1 h3)

end Barycenter

/-! ### Circumcenters -/

section Circumcenter

variable {X : Type*} [MetricSpace X] {A B : Set X} {a b : X}

/-- The radius of a ball about `x` that contains `A` is `1`-Lipschitz in `A` for the Hausdorff
distance. -/
theorem radiusAt_le_radiusAt_add_hausdorffDist (hA : Bornology.IsBounded A) (hA' : A.Nonempty)
    (hB : Bornology.IsBounded B) (hB' : B.Nonempty) (x : X) :
    radiusAt A x ≤ radiusAt B x + hausdorffDist A B := by
  refine radiusAt_le (add_nonneg (radiusAt_nonneg _ _) hausdorffDist_nonneg) fun y hy => ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨z, hz, hyz⟩ := exists_dist_lt_of_hausdorffDist_lt hy
    (lt_add_of_pos_right (hausdorffDist A B) hε)
    (hausdorffEDist_ne_top_of_nonempty_of_bounded hA' hB' hA hB)
  linarith [dist_triangle y z x, dist_le_radiusAt hB hz x]

/-- The circumradius is `1`-Lipschitz for the Hausdorff distance. -/
theorem circumradius_le_circumradius_add_hausdorffDist (hA : Bornology.IsBounded A)
    (hA' : A.Nonempty) (hB : Bornology.IsBounded B) (hB' : B.Nonempty) :
    circumradius A ≤ circumradius B + hausdorffDist A B := by
  have : Nonempty X := ⟨hA'.some⟩
  rw [← sub_le_iff_le_add]
  exact le_ciInf fun x => sub_le_iff_le_add.2 ((circumradius_le_radiusAt A x).trans
    (radiusAt_le_radiusAt_add_hausdorffDist hA hA' hB hB' x))

variable [IsCATZeroSpace X]

/-- **The distance of two circumcenters**: for bounded nonempty sets `A` and `B` with Hausdorff
distance `δ`, the circumcenters `a` and `b` satisfy `d(a, b)² ≤ δ (r(A) + r(B) + δ)`. -/
theorem dist_sq_le_of_isCircumcenter (hA : Bornology.IsBounded A) (hA' : A.Nonempty)
    (hB : Bornology.IsBounded B) (hB' : B.Nonempty) (ha : IsCircumcenter A a)
    (hb : IsCircumcenter B b) :
    dist a b ^ 2 ≤ hausdorffDist A B * (circumradius A + circumradius B + hausdorffDist A B) := by
  have ha' : radiusAt A a = circumradius A := ha
  have hb' : radiusAt B b = circumradius B := hb
  have h1 := ha.radiusAt_sq_add_dist_sq_le hA hA' b
  have h2 := hb.radiusAt_sq_add_dist_sq_le hB hB' a
  have h3 := radiusAt_le_radiusAt_add_hausdorffDist hA hA' hB hB' b
  have h4 := radiusAt_le_radiusAt_add_hausdorffDist hB hB' hA hA' a
  rw [hausdorffDist_comm] at h4
  rw [dist_comm b a] at h2
  rw [ha'] at h1 h4
  rw [hb'] at h2 h3
  have h5 := pow_le_pow_left₀ (radiusAt_nonneg A b) h3 2
  have h6 := pow_le_pow_left₀ (radiusAt_nonneg B a) h4 2
  linarith

/-- **The circumcenter is continuous for the Hausdorff distance**: if the bounded nonempty sets
`B i` converge to the bounded nonempty set `A`, then their circumcenters converge to the
circumcenter of `A`. -/
theorem tendsto_of_isCircumcenter {ι : Type*} {l : Filter ι} {B : ι → Set X} {b : ι → X}
    (hA : Bornology.IsBounded A) (hA' : A.Nonempty) (hB : ∀ i, Bornology.IsBounded (B i))
    (hB' : ∀ i, (B i).Nonempty) (ha : IsCircumcenter A a) (hb : ∀ i, IsCircumcenter (B i) (b i))
    (h : Tendsto (fun i => hausdorffDist (B i) A) l (𝓝 0)) : Tendsto b l (𝓝 a) := by
  have h1 : Tendsto (fun i => √(hausdorffDist (B i) A *
      (2 * circumradius A + 2 * hausdorffDist (B i) A))) l (𝓝 0) := by
    simpa using (h.mul ((h.const_mul 2).const_add (2 * circumradius A))).sqrt
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h1)
  refine Real.le_sqrt_of_sq_le
    ((dist_sq_le_of_isCircumcenter (hB i) (hB' i) hA hA' (hb i) ha).trans ?_)
  have := circumradius_le_circumradius_add_hausdorffDist (hB i) (hB' i) hA hA'
  exact mul_le_mul_of_nonneg_left (by linarith) hausdorffDist_nonneg

end Circumcenter

end TopComb.HadamardSpaces
