module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Retraction onto a union of linear subspheres

For finitely many linear maps `T i`, measure proximity to their kernel union by
`m(x) = min i, ‖T i x‖`. Interpolate orthogonal projections to intersections of
kernels using weights supported on index sets containing all minimizers and
only indices with `‖T i x‖ < 2 m(x)`. In particular the average belongs to
every minimizing kernel. Near any point of the union, all active projections
fix that point, which gives continuity across the union.

On small sublevels of the unit sphere the normalized straight-line homotopy
to this average cannot increase `m`. This works for arbitrary intersections
and commutes with isometries permuting the defining norms.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Submodule NormedSpace Metric
open scoped Classical unitInterval

namespace TopComb.ArrangementTube

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (T : ι → E →L[ℝ] E)

/-- Minimum of the defining norms. -/
def gauge (x : E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => ‖T i x‖

theorem gauge_le (x : E) (i : ι) : gauge T x ≤ ‖T i x‖ :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem exists_min (x : E) : ∃ i, gauge T x = ‖T i x‖ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => ‖T i x‖)
  exact ⟨i, hi⟩

theorem gauge_nonneg (x : E) : 0 ≤ gauge T x := by
  obtain ⟨i, hi⟩ := exists_min T x
  exact hi.ge.trans' (norm_nonneg _)

theorem gauge_eq_zero_iff (x : E) : gauge T x = 0 ↔ ∃ i, T i x = 0 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_min T x
    exact ⟨i, norm_eq_zero.mp (hi.symm.trans h)⟩
  · rintro ⟨i, hi⟩
    exact le_antisymm ((gauge_le T x i).trans_eq (norm_eq_zero.mpr hi)) (gauge_nonneg T x)

theorem continuous_gauge : Continuous (gauge T) :=
  Continuous.finset_inf'_apply _ fun i _ => (T i).continuous.norm

/-- The intersection for a subfamily, with the empty intersection equal to the
whole space. -/
def flat (s : Set ι) : Submodule ℝ E where
  carrier := {x | ∀ i ∈ s, T i x = 0}
  zero_mem' i _ := map_zero _
  add_mem' hx hy i hi := by rw [map_add, hx i hi, hy i hi, zero_add]
  smul_mem' a x hx i hi := by rw [map_smul, hx i hi, smul_zero]

/-- The unnormalized weight of an intersection. -/
def weight (x : E) (s : Set ι) : ℝ :=
  ∏ i, if i ∈ s then max 0 (2 * gauge T x - ‖T i x‖) else ‖T i x‖ - gauge T x

theorem continuous_weight (s : Set ι) : Continuous (fun x => weight T x s) := by
  apply continuous_finsetProd
  intro i _
  by_cases hi : i ∈ s
  · simp only [ite_eq_left hi]
    exact continuous_const.max ((continuous_const.mul (continuous_gauge T)).sub
      (T i).continuous.norm)
  · simp only [ite_eq_right hi]
    exact (T i).continuous.norm.sub (continuous_gauge T)

theorem weight_nonneg (x : E) (s : Set ι) : 0 ≤ weight T x s :=
  Finset.prod_nonneg fun i _ => by
    split
    · exact le_max_left _ _
    · exact sub_nonneg.mpr (gauge_le T x i)

variable {T} {x : E} {s : Set ι}

private theorem mem_of_weight_ne_zero (hs : weight T x s ≠ 0) {i : ι}
    (hi : gauge T x = ‖T i x‖) : i ∈ s := by
  by_contra h
  exact hs (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h, hi]))

private theorem lt_of_weight_ne_zero (hs : weight T x s ≠ 0) {i : ι} (hi : i ∈ s) :
    ‖T i x‖ < 2 * gauge T x := by
  by_contra! h
  exact hs (Finset.prod_eq_zero (Finset.mem_univ i)
    (by simp [hi, max_eq_left (sub_nonpos.mpr h)]))

theorem sum_weight_pos (hx : 0 < gauge T x) : 0 < ∑ s, weight T x s := by
  let s := {i | gauge T x = ‖T i x‖}
  refine Finset.sum_pos' (fun s _ => weight_nonneg T x s) ⟨s, Finset.mem_univ _, ?_⟩
  refine Finset.prod_pos fun i _ => ?_
  split
  · next h =>
      change gauge T x = ‖T i x‖ at h
      exact lt_max_of_lt_right (by linarith)
  · next h => exact sub_pos.mpr ((gauge_le T x i).lt_of_ne h)

/-- Normalized weight used off the kernel union. -/
def coeff (T : ι → E →L[ℝ] E) (x : E) (s : Set ι) : ℝ :=
  weight T x s / ∑ u, weight T x u

private theorem sum_coeff (hx : 0 < gauge T x) : ∑ s, coeff T x s = 1 := by
  unfold coeff
  rw [← Finset.sum_div, div_self (sum_weight_pos hx).ne']

variable (T) [FiniteDimensional ℝ E]

/-- Projection to the union, before normalization to the sphere. -/
def project (x : E) : E :=
  if gauge T x = 0 then x else ∑ s, coeff T x s • (flat T s).starProjection x

theorem project_eq_self (hx : gauge T x = 0) : project T x = x := ite_eq_left hx

/-- Every active intersection lies in each minimizing kernel. -/
theorem project_mem {i : ι} (hi : gauge T x = ‖T i x‖) : T i (project T x) = 0 := by
  by_cases hx : gauge T x = 0
  · rw [project_eq_self T hx]
    exact norm_eq_zero.mp (hi.symm.trans hx)
  rw [project, ite_eq_right hx, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : weight T x s = 0
  · simp [coeff, hs]
  have h : T i ((flat T s).starProjection x) = 0 :=
    (flat T s).starProjection_apply_mem x i (mem_of_weight_ne_zero hs hi)
  rw [map_smul, h, smul_zero]

private theorem continuousAt_project_off (hx : 0 < gauge T x) : ContinuousAt (project T) x := by
  have hw : Continuous (fun y => ∑ s, weight T y s) :=
    continuous_finsetSum _ (fun s _ => continuous_weight T s)
  have hu : Continuous (fun y => ∑ s, weight T y s • (flat T s).starProjection y) :=
    continuous_finsetSum _ fun s _ =>
      (continuous_weight T s).smul (flat T s).starProjection.continuous
  refine ((hw.continuousAt.inv₀ (sum_weight_pos hx).ne').smul
    hu.continuousAt).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_gauge T).continuousAt.eventually_ne hx.ne'] with y hy
  change project T y = (∑ s, weight T y s)⁻¹ •
    ∑ s, weight T y s • (flat T s).starProjection y
  simp only [project, ite_eq_right hy, Finset.smul_sum, coeff, div_eq_inv_mul, mul_smul]

/-- At points of the union every nearby active projection fixes the original
point, so taking the weighted average does not enlarge the distance to it. -/
theorem continuous_project : Continuous (project T) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  rcases (gauge_nonneg T z).eq_or_lt with hz | hz
  · have hnear : ∀ᶠ y in 𝓝 z, ∀ i, ‖T i y‖ < 2 * gauge T y → T i z = 0 := by
      refine eventually_all.mpr fun i => ?_
      by_cases hi : T i z = 0
      · exact Eventually.of_forall fun _ _ => hi
      have hlt : 2 * gauge T z < ‖T i z‖ := by
        rw [← hz, mul_zero]
        exact norm_pos_iff.mpr hi
      filter_upwards [(isOpen_lt (continuous_const.mul (continuous_gauge T))
        (T i).continuous.norm).mem_nhds hlt] with y hy
      exact fun h => (not_lt_of_ge h.le hy).elim
    rw [ContinuousAt, project_eq_self T hz.symm]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hnear, ball_mem_nhds z hε] with y hy hball
    refine lt_of_le_of_lt ?_ (mem_ball.mp hball)
    rcases (gauge_nonneg T y).eq_or_lt with h | h
    · rw [project_eq_self T h.symm]
    rw [dist_eq_norm, dist_eq_norm]
    have he : project T y - z =
        ∑ s, coeff T y s • ((flat T s).starProjection y - z) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_coeff h, one_smul,
        project, ite_eq_right h.ne']
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ s, coeff T y s * ‖y - z‖ := by
        refine Finset.sum_le_sum fun s _ => ?_
        by_cases hs : weight T y s = 0
        · simp [coeff, hs]
        have hm : z ∈ flat T s := fun i hi => hy i (lt_of_weight_ne_zero hs hi)
        have hc : 0 ≤ coeff T y s := div_nonneg (weight_nonneg _ _ _) (sum_weight_pos h).le
        rw [norm_smul, Real.norm_of_nonneg hc]
        apply mul_le_mul_of_nonneg_left _ hc
        simpa only [map_sub, starProjection_eq_self_iff.mpr hm] using
          (flat T s).norm_starProjection_apply_le (y - z)
      _ = ‖y - z‖ := by rw [← Finset.sum_mul, sum_coeff h, one_mul]
  · exact continuousAt_project_off T hz

section Symmetry

variable {T} (e : ι ≃ ι) (u : E ≃ₗᵢ[ℝ] E)
  (hu : ∀ i x, ‖T (e i) (u x)‖ = ‖T i x‖)

include hu

omit [FiniteDimensional ℝ E] in
theorem gauge_map (x : E) : gauge T (u x) = gauge T x := by
  obtain ⟨i, hi⟩ := exists_min T x
  obtain ⟨j, hj⟩ := exists_min T (u x)
  obtain ⟨k, rfl⟩ := e.surjective j
  exact le_antisymm ((gauge_le T _ (e i)).trans_eq ((hu i x).trans hi.symm))
    ((gauge_le T _ k).trans_eq ((hu k x).symm.trans hj.symm))

omit [Fintype ι] [Nonempty ι] [FiniteDimensional ℝ E] in
private theorem flat_map (s : Set ι) :
    flat T (e.setCongr s) = (flat T s).map u.toLinearEquiv.toLinearMap := by
  ext y
  obtain ⟨x, rfl⟩ := u.surjective y
  constructor
  · intro h
    refine ⟨x, fun i hi => norm_eq_zero.mp ?_, rfl⟩
    rw [← hu]
    exact norm_eq_zero.mpr (h (e i) (by simpa using hi))
  · rintro ⟨x', hx', he⟩
    obtain rfl := u.injective (show u x' = u x from he)
    intro i hi
    obtain ⟨j, hj, rfl⟩ := (show i ∈ e '' s from hi)
    exact norm_eq_zero.mp ((hu j _).trans (norm_eq_zero.mpr (hx' j hj)))

omit [FiniteDimensional ℝ E] in
private theorem weight_map (x : E) (s : Set ι) :
    weight T (u x) (e.setCongr s) = weight T x s := by
  unfold weight
  rw [← e.prod_comp]
  simp [Equiv.setCongr_apply, gauge_map e u hu, hu]

/-- The projection commutes with linear isometries permuting the defining norms. -/
theorem project_map (x : E) : project T (u x) = u (project T x) := by
  have hw : (∑ s, weight T (u x) s) = ∑ s, weight T x s := by
    rw [← e.setCongr.sum_comp (weight T (u x))]
    simp only [weight_map e u hu]
  rw [project, project, gauge_map e u hu]
  split
  · rfl
  rw [← e.setCongr.sum_comp, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hp := congrArg (fun p : Submodule ℝ E => p.starProjection (u x)) (flat_map e u hu s)
  rw [coeff, coeff, hw, weight_map e u hu, hp, starProjection_map_apply,
    u.symm_apply_apply, map_smul]

end Symmetry

/-- The interpolation in the ambient vector space. -/
def segment (t : I) (x : E) : E := (1 - (t : ℝ)) • x + (t : ℝ) • project T x

/-- Normalize the interpolation back to the unit sphere. -/
def deform (t : I) (x : E) : E := NormedSpace.normalize (segment T t x)

theorem continuous_segment : Continuous (Function.uncurry (segment T)) :=
  ((continuous_const.sub continuous_fst.subtype_val).smul continuous_snd).add
    (continuous_fst.subtype_val.smul ((continuous_project T).comp continuous_snd))

variable {T}

/-- On the neighborhood where the projection moves points less than one unit,
all interpolants have norm at least `1 - t`, and strictly larger for `t > 0`. -/
theorem segment_bound (t : I) (hx : ‖x‖ = 1) (hp : ‖x - project T x‖ < 1) :
    0 < ‖segment T t x‖ ∧ 1 - (t : ℝ) ≤ ‖segment T t x‖ := by
  have he : x - segment T t x = (t : ℝ) • (x - project T x) := by
    rw [segment, sub_smul, one_smul, smul_sub]
    abel
  have h := norm_sub_norm_le x (segment T t x)
  rw [hx, he, norm_smul, Real.norm_of_nonneg t.property.1] at h
  have hlt := (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt hp
  have hle := mul_le_of_le_one_right t.property.1 hp.le
  constructor <;> linarith

theorem deform_norm (t : I) (hx : ‖x‖ = 1) (hp : ‖x - project T x‖ < 1) :
    ‖deform T t x‖ = 1 :=
  norm_normalize (norm_pos_iff.mp (segment_bound t hx hp).1)

theorem continuousAt_deform (t : I) (hx : ‖x‖ = 1) (hp : ‖x - project T x‖ < 1) :
    ContinuousAt (Function.uncurry (deform T)) (t, x) :=
  (((continuous_segment T).norm.continuousAt (x := (t, x))).inv₀
    (segment_bound t hx hp).1.ne').smul (continuous_segment T).continuousAt

/-- The same minimizing kernel at the starting point witnesses that the
entire deformation stays in the original sublevel. -/
theorem gauge_deform_le (t : I) (hx : ‖x‖ = 1) (hp : ‖x - project T x‖ < 1) :
    gauge T (deform T t x) ≤ gauge T x := by
  obtain ⟨i, hi⟩ := exists_min T x
  obtain ⟨hpos, hle⟩ := segment_bound t hx hp
  refine (gauge_le T _ i).trans ?_
  rw [deform, NormedSpace.normalize, map_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_iff₀ hpos]
  conv_lhs =>
    rw [segment, map_add, map_smul, map_smul, project_mem T hi, smul_zero, add_zero,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.property.2), ← hi]
  exact mul_le_mul_of_nonneg_right hle (gauge_nonneg T x)

theorem deform_zero (T : ι → E →L[ℝ] E) (hx : ‖x‖ = 1) : deform T 0 x = x := by
  simp [deform, segment, normalize_eq_self_of_norm_eq_one hx]

theorem gauge_deform_one (T : ι → E →L[ℝ] E) (x : E) : gauge T (deform T 1 x) = 0 := by
  obtain ⟨i, hi⟩ := exists_min T x
  refine (gauge_eq_zero_iff _ _).mpr ⟨i, ?_⟩
  simp [deform, segment, NormedSpace.normalize, map_smul, project_mem T hi]

theorem deform_fixed (t : I) (hx : ‖x‖ = 1) (h : gauge T x = 0) :
    deform T t x = x := by
  rw [deform, segment, project_eq_self T h, ← add_smul, sub_add_cancel, one_smul,
    normalize_eq_self_of_norm_eq_one hx]

theorem deform_map (e : ι ≃ ι) (u : E ≃ₗᵢ[ℝ] E)
    (hu : ∀ i x, ‖T (e i) (u x)‖ = ‖T i x‖) (t : I) (x : E) :
    deform T t (u x) = u (deform T t x) := by
  have h : segment T t (u x) = u (segment T t x) := by
    simp only [segment, project_map e u hu, map_add, map_smul]
  rw [deform, deform, h, NormedSpace.normalize, NormedSpace.normalize,
    LinearIsometryEquiv.norm_map, map_smul]

local notation "S" => sphere (0 : E) 1

variable (T)

/-- Open sublevel of the minimum defining norm on the sphere. -/
def neighborhood (r : ℝ) : Set S := {x | gauge T x < r}

omit [FiniteDimensional ℝ E] in
theorem isOpen_neighborhood (r : ℝ) : IsOpen (neighborhood T r) :=
  isOpen_lt ((continuous_gauge T).comp continuous_subtype_val) continuous_const

/-- Choose a closed sublevel inside any prescribed open neighborhood of the
kernel union on which the projection moves points less than one unit. -/
theorem exists_small_radius {W : Set S} (ho : IsOpen W)
    (hw : ∀ x : S, gauge T x = 0 → x ∈ W) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : S, gauge T x ≤ r →
      x ∈ W ∧ ‖x.val - project T x‖ < 1 := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let U := W ∩ {x : S | ‖x.val - project T x‖ < 1}
  have hu : IsOpen U := ho.inter (isOpen_lt
    (continuous_subtype_val.sub ((continuous_project T).comp continuous_subtype_val)).norm
    continuous_const)
  have hzero (x : S) (hx : gauge T x = 0) : x ∈ U := by
    refine ⟨hw x hx, ?_⟩
    change ‖x.val - project T x‖ < 1
    rw [project_eq_self T hx, sub_self, norm_zero]
    exact one_pos
  rcases Uᶜ.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun x _ => show x ∈ U from ?_⟩
    by_contra hx
    exact notMem_empty x (h.le hx)
  obtain ⟨z, hz, hmin⟩ := hu.isClosed_compl.isCompact.exists_isMinOn h
    ((continuous_gauge T).comp continuous_subtype_val).continuousOn
  have hp := (gauge_nonneg T z).lt_of_ne fun he => hz (hzero z he.symm)
  refine ⟨_, half_pos hp, fun x hx => show x ∈ U from ?_⟩
  by_contra hn
  exact hx.not_gt ((half_lt_self hp).trans_le (hmin hn))


variable {T} {r : ℝ}

/-- At positive times the gauge decreases strictly away from the kernel union. -/
theorem gauge_deform_lt {t : I} (ht : 0 < t) (hx : ‖x‖ = 1)
    (hp : ‖x - project T x‖ < 1) (hg : 0 < gauge T x) :
    gauge T (deform T t x) < gauge T x := by
  have ht' : 0 < (t : ℝ) := ht
  have hlt : 1 - (t : ℝ) < ‖segment T t x‖ := by
    have he : x - segment T t x = (t : ℝ) • (x - project T x) := by
      rw [segment, sub_smul, one_smul, smul_sub]
      abel
    have h := norm_sub_norm_le x (segment T t x)
    rw [hx, he, norm_smul, Real.norm_of_nonneg t.property.1] at h
    linarith [mul_lt_mul_of_pos_left hp ht']
  have hpos := (segment_bound t hx hp).1
  obtain ⟨i, hi⟩ := exists_min T x
  refine (gauge_le T _ i).trans_lt ?_
  rw [deform, NormedSpace.normalize, map_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_lt_iff₀ hpos]
  conv_lhs =>
    rw [segment, map_add, map_smul, map_smul, project_mem T hi, smul_zero, add_zero,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.property.2), ← hi]
  exact mul_lt_mul_of_pos_right hlt hg

/-- The closed sublevel is exactly the closure of the open neighborhood.
Every point on the level is approached by the deformation at positive times. -/
theorem mem_closure_neighborhood (hr : 0 < r)
    (hp : ∀ z : S, gauge T z ≤ r → ‖z.val - project T z‖ < 1) (x : S) :
    x ∈ closure (neighborhood T r) ↔ gauge T x ≤ r := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have h : closure (neighborhood T r) ⊆ {z : S | gauge T z ≤ r} :=
      closure_minimal (fun z (hz : gauge T z < r) => show gauge T z ≤ r from hz.le)
        (isClosed_le ((continuous_gauge T).comp continuous_subtype_val) continuous_const)
    exact h hx
  rcases hx.eq_or_lt with he | hlt
  · let f (t : I) : S := ⟨deform T t x, mem_sphere_zero_iff_norm.mpr
      (deform_norm t (norm_eq_of_mem_sphere x) (hp x he.le))⟩
    have hf : Continuous f := by
      apply Continuous.subtype_mk
      exact continuous_iff_continuousAt.mpr fun t =>
        (continuousAt_deform t (norm_eq_of_mem_sphere x) (hp x he.le)).comp
          (f := fun u : I => (u, x.val)) (continuous_id.prodMk continuous_const).continuousAt
    have hs : MapsTo f (Ioi (0 : I)) (neighborhood T r) := fun _ ht =>
      (gauge_deform_lt ht (norm_eq_of_mem_sphere x) (hp x he.le)
        (hr.trans_eq he.symm)).trans_eq he
    have hz : (0 : I) ∈ closure (Ioi (0 : I)) := by
      rw [closure_Ioi' ⟨1, zero_lt_one⟩]
      exact le_rfl
    have h0 : f 0 = x := Subtype.ext (deform_zero T (norm_eq_of_mem_sphere x))
    exact h0 ▸ hs.closure hf hz
  · exact subset_closure (show x ∈ neighborhood T r from hlt)

/-- Explicit homotopy on the closed neighborhood. It starts at the identity
and ends in the kernel union, fixing that union pointwise throughout. -/
def homotopy (hr : 0 < r) (hp : ∀ z : S, gauge T z ≤ r → ‖z.val - project T z‖ < 1) :
    C(I × ↥(closure (neighborhood T r)), ↥(closure (neighborhood T r))) := by
  let D := closure (neighborhood T r)
  have hb (x : D) := (mem_closure_neighborhood hr hp x.val).mp x.property
  let v (p : I × ↥D) := deform T p.1 p.2.val
  have hv : Continuous v := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    exact (continuousAt_deform p.1 (norm_eq_of_mem_sphere p.2.val) (hp _ (hb p.2))).comp
      (f := fun q : I × ↥D => (q.1, q.2.val.val))
      (continuous_fst.prodMk continuous_snd.subtype_val.subtype_val).continuousAt
  exact ⟨fun p => ⟨⟨v p, mem_sphere_zero_iff_norm.mpr (deform_norm p.1
    (norm_eq_of_mem_sphere p.2.val) (hp _ (hb p.2)))⟩,
    (mem_closure_neighborhood hr hp _).mpr
      ((gauge_deform_le p.1 (norm_eq_of_mem_sphere p.2.val) (hp _ (hb p.2))).trans (hb p.2))⟩,
    (hv.subtype_mk _).subtype_mk _⟩

theorem homotopy_apply (hr : 0 < r)
    (hp : ∀ z : S, gauge T z ≤ r → ‖z.val - project T z‖ < 1)
    (t : I) (x : closure (neighborhood T r)) :
    (homotopy hr hp (t, x)).val.val = deform T t x.val := rfl

end TopComb.ArrangementTube
