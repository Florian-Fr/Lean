module

public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# The metric of hyperbolic space in the hyperboloid model

For a real inner product space `E` the upper unit hyperboloid
`{(t, x) ∈ ℝ × E | t > 0, t² - ‖x‖² = 1}` (`TauCeti.hyperboloid E`) carries the hyperbolic metric
`d(p, q) = arcosh(-L(p, q))` with the Lorentz form `L((t, x), (s, y)) = ⟪x, y⟫ - ts`. For `E` of
dimension `n` this is hyperbolic space `Hⁿ` of curvature `-1` (J. Ratcliffe, *Foundations of
Hyperbolic Manifolds*, third edition, Section 3.2).

## Main definitions and results

* `TopComb.lorentz`: the Lorentz form as a bilinear map.
* `TopComb.HyperbolicSpace E`: the hyperboloid with the metric space structure given by `d`.
* `TopComb.HyperbolicSpace.cosh_dist`: `cosh d(p, q) = -L(p, q)`.
* `TopComb.HyperbolicSpace.continuous_coe` and `TopComb.HyperbolicSpace.continuous_ofHyperboloid`:
  the metric induces the topology of the hyperboloid.
* The instance `ProperSpace (HyperbolicSpace E)` for finite-dimensional `E`.
-/

@[expose] public section

open Set Filter Metric Real TauCeti
open scoped InnerProductSpace RealInnerProductSpace Topology

noncomputable section

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (E) in
/-- The Lorentz form `L((t, x), (s, y)) = ⟪x, y⟫ - ts` on `ℝ × E`. -/
def lorentz : (ℝ × E) →ₗ[ℝ] (ℝ × E) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q ↦ ⟪p.2, q.2⟫ - p.1 * q.1)
    (fun p p' q ↦ by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring)
    (fun c p q ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]; ring)
    (fun p q q' ↦ by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
    (fun c p q ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, smul_eq_mul]; ring)

theorem lorentz_apply (p q : ℝ × E) : lorentz E p q = ⟪p.2, q.2⟫ - p.1 * q.1 := rfl

theorem lorentz_comm (p q : ℝ × E) : lorentz E p q = lorentz E q p := by
  rw [lorentz_apply, lorentz_apply, real_inner_comm, mul_comm]

theorem lorentz_self (p : ℝ × E) : lorentz E p p = ‖p.2‖ ^ 2 - p.1 ^ 2 := by
  rw [lorentz_apply, real_inner_self_eq_norm_sq, sq p.1]

theorem continuous_lorentz (p : ℝ × E) : Continuous (lorentz E p) := by
  change Continuous fun q : ℝ × E ↦ ⟪p.2, q.2⟫ - p.1 * q.1
  fun_prop

theorem lorentz_self_of_mem {p : ℝ × E} (hp : p ∈ hyperboloid E) : lorentz E p p = -1 := by
  have h := (mem_hyperboloid.1 hp).2
  rw [minkowskiNormSq_def] at h
  rw [lorentz_self]; linarith

/-- The Lorentz form is positive on nonzero vectors orthogonal to a point of the hyperboloid. -/
theorem lorentz_self_pos {p v : ℝ × E} (hp : p ∈ hyperboloid E) (hv : lorentz E p v = 0)
    (hv0 : v ≠ 0) : 0 < lorentz E v v := by
  have hv' : v ∈ Hyperboloid.tangent ⟨p, hp⟩ := by
    rw [Hyperboloid.mem_tangent]
    rw [lorentz_apply] at hv
    linarith
  have h := Hyperboloid.lorentzForm_self_pos ⟨p, hp⟩ ⟨v, hv'⟩ fun h ↦ hv0 (congrArg Subtype.val h)
  rwa [lorentzForm_apply] at h

theorem lorentz_self_nonneg {p v : ℝ × E} (hp : p ∈ hyperboloid E) (hv : lorentz E p v = 0) :
    0 ≤ lorentz E v v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · exact (lorentz_self_pos hp hv hv0).le

/-- The Cauchy–Schwarz inequality for vectors orthogonal to a point of the hyperboloid. -/
theorem lorentz_sq_le {p v w : ℝ × E} (hp : p ∈ hyperboloid E) (hv : lorentz E p v = 0)
    (hw : lorentz E p w = 0) : lorentz E v w ^ 2 ≤ lorentz E v v * lorentz E w w := by
  have h (t : ℝ) : 0 ≤ lorentz E w w * (t * t) + 2 * lorentz E v w * t + lorentz E v v := by
    have h1 := lorentz_self_nonneg (v := v + t • w) hp (by simp [hv, hw])
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      lorentz_comm w v] at h1
    linarith
  have h2 := discrim_le_zero h
  rw [discrim] at h2
  linarith

theorem lorentz_neg_of_mem {p q : ℝ × E} (hp : p ∈ hyperboloid E) (hq : q ∈ hyperboloid E) :
    lorentz E p q < 0 := by
  have h1 := hyperboloid_subset_futureCone hp
  have h2 := hyperboloid_subset_futureCone hq
  rw [mem_futureCone] at h1 h2
  have h3 := real_inner_le_norm p.2 q.2
  have h4 : ‖p.2‖ * ‖q.2‖ < p.1 * q.1 :=
    mul_lt_mul'' h1 h2 (norm_nonneg _) (norm_nonneg _)
  rw [lorentz_apply]; linarith

/-- The component of `x` orthogonal to the point `p` of the hyperboloid. -/
private theorem lorentz_proj {p : ℝ × E} (hp : p ∈ hyperboloid E) (x : ℝ × E) :
    lorentz E p (x + lorentz E p x • p) = 0 := by
  rw [map_add, map_smul, lorentz_self_of_mem hp]; simp

private theorem lorentz_proj_proj {p : ℝ × E} (hp : p ∈ hyperboloid E) (x y : ℝ × E) :
    lorentz E (x + lorentz E p x • p) (y + lorentz E p y • p) =
      lorentz E x y + lorentz E p x * lorentz E p y := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    lorentz_self_of_mem hp, lorentz_comm x p]
  ring

theorem one_le_neg_lorentz {p q : ℝ × E} (hp : p ∈ hyperboloid E) (hq : q ∈ hyperboloid E) :
    1 ≤ -lorentz E p q := by
  have h := lorentz_self_nonneg hp (lorentz_proj hp q)
  rw [lorentz_proj_proj hp, lorentz_self_of_mem hq] at h
  nlinarith [lorentz_neg_of_mem hp hq]

variable (E) in
/-- **Hyperbolic space** in the hyperboloid model, with the metric `d(p, q) = arcosh(-L(p, q))`. -/
def HyperbolicSpace : Type _ := hyperboloid E

namespace HyperbolicSpace

instance : CoeOut (HyperbolicSpace E) (ℝ × E) := ⟨fun p ↦ p.val⟩

/-- Regard a point of the hyperboloid as a point of hyperbolic space. -/
def ofHyperboloid (p : hyperboloid E) : HyperbolicSpace E := p

omit [InnerProductSpace ℝ E] in
theorem coe_mem (p : HyperbolicSpace E) : (p : ℝ × E) ∈ hyperboloid E := p.property

omit [InnerProductSpace ℝ E] in
theorem coe_injective : Function.Injective fun p : HyperbolicSpace E ↦ (p : ℝ × E) :=
  Subtype.val_injective

/-- The point `(1, 0)`. -/
def origin : HyperbolicSpace E := ofHyperboloid ⟨(1, 0), by simp [minkowskiNormSq_def]⟩

omit [InnerProductSpace ℝ E] in
@[simp] theorem coe_origin : ((origin : HyperbolicSpace E) : ℝ × E) = (1, 0) := rfl

instance : Nonempty (HyperbolicSpace E) := ⟨origin⟩

/-- The triangle inequality for `arcosh(-L)`. -/
theorem arcosh_neg_lorentz_triangle {x y z : ℝ × E} (hx : x ∈ hyperboloid E)
    (hy : y ∈ hyperboloid E)
    (hz : z ∈ hyperboloid E) :
    arcosh (-lorentz E x z) ≤ arcosh (-lorentz E x y) + arcosh (-lorentz E y z) := by
  have hxy := one_le_neg_lorentz hx hy
  have hyz := one_le_neg_lorentz hy hz
  have hxz := one_le_neg_lorentz hx hz
  have h0 : 0 ≤ arcosh (-lorentz E x y) + arcosh (-lorentz E y z) :=
    add_nonneg (arcosh_nonneg hxy) (arcosh_nonneg hyz)
  rw [← arcosh_cosh h0, arcosh_le_arcosh (by linarith) (cosh_pos _), cosh_add, cosh_arcosh hxy,
    cosh_arcosh hyz, sinh_arcosh hxy, sinh_arcosh hyz, ← sqrt_mul (by nlinarith)]
  have h1 := lorentz_sq_le hy (lorentz_proj hy x) (lorentz_proj hy z)
  rw [lorentz_proj_proj hy, lorentz_proj_proj hy, lorentz_proj_proj hy, lorentz_self_of_mem hx,
    lorentz_self_of_mem hz, lorentz_comm y x] at h1
  have h2 : -√(((-lorentz E x y) ^ 2 - 1) * ((-lorentz E y z) ^ 2 - 1)) ≤
      lorentz E x z + lorentz E x y * lorentz E y z :=
    Real.neg_sqrt_le_of_sq_le (by linarith)
  linarith

instance : MetricSpace (HyperbolicSpace E) where
  dist p q := arcosh (-lorentz E p q)
  dist_self p := by rw [lorentz_self_of_mem p.coe_mem, neg_neg, arcosh_zero]
  dist_comm p q := by rw [lorentz_comm]
  dist_triangle p q r := arcosh_neg_lorentz_triangle p.coe_mem q.coe_mem r.coe_mem
  eq_of_dist_eq_zero {p q} h := by
    have h1 : -lorentz E p q = 1 :=
      (arcosh_eq_zero_iff (one_le_neg_lorentz p.coe_mem q.coe_mem)).1 h
    by_contra hne
    have h2 := lorentz_self_pos p.coe_mem (v := (q : ℝ × E) + lorentz E p q • (p : ℝ × E))
      (lorentz_proj p.coe_mem _) (fun h3 ↦ hne (coe_injective (by
        rw [show lorentz E p q = -1 by linarith, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h3
        exact h3.symm)))
    rw [lorentz_proj_proj p.coe_mem, lorentz_self_of_mem q.coe_mem] at h2
    nlinarith

theorem dist_eq (p q : HyperbolicSpace E) : dist p q = arcosh (-lorentz E p q) := rfl

/-- The hyperbolic cosine of the distance is minus the Lorentz form. -/
theorem cosh_dist (p q : HyperbolicSpace E) : cosh (dist p q) = -lorentz E p q :=
  cosh_arcosh (one_le_neg_lorentz p.coe_mem q.coe_mem)

/-- The metric is continuous for the topology of the hyperboloid. -/
theorem continuous_ofHyperboloid :
    Continuous (ofHyperboloid : hyperboloid E → HyperbolicSpace E) := by
  refine continuous_iff_continuousAt.2 fun p ↦ tendsto_iff_dist_tendsto_zero.2 ?_
  have h1 : Tendsto (fun q : hyperboloid E ↦ -lorentz E (p : ℝ × E) q) (𝓝 p) (𝓝[Ici 1] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun q ↦ one_le_neg_lorentz p.2 q.2⟩
    have h2 := (((continuous_lorentz (p : ℝ × E)).comp continuous_subtype_val).neg).tendsto p
    rw [Pi.neg_apply, Function.comp_apply, lorentz_self_of_mem p.2, neg_neg] at h2
    exact h2
  have h2 := (continuousOn_arcosh 1 self_mem_Ici).tendsto.comp h1
  rw [arcosh_zero] at h2
  refine h2.congr fun q ↦ ?_
  rw [dist_comm]
  rfl

/-- The first coordinate is the hyperbolic cosine of the distance from `(1, 0)`. -/
theorem fst_eq_cosh_dist (p : HyperbolicSpace E) :
    (p : ℝ × E).1 = cosh (dist origin p) := by
  rw [cosh_dist, coe_origin, lorentz_apply]; simp

/-- The inclusion of hyperbolic space into `ℝ × E` is continuous. -/
theorem continuous_coe : Continuous fun p : HyperbolicSpace E ↦ (p : ℝ × E) := by
  have h1 : Continuous fun p : HyperbolicSpace E ↦ (p : ℝ × E).1 := by
    simp only [fst_eq_cosh_dist]
    exact continuous_cosh.comp (continuous_const.dist continuous_id)
  refine h1.prodMk (continuous_iff_continuousAt.2 fun p ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_)
  have h2 (q : HyperbolicSpace E) : ‖(q : ℝ × E).2 - (p : ℝ × E).2‖ =
      √(2 * (cosh (dist q p) - 1) + ((q : ℝ × E).1 - (p : ℝ × E).1) ^ 2) := by
    have h3 := lorentz_self_of_mem q.coe_mem
    have h4 := lorentz_self_of_mem p.coe_mem
    rw [lorentz_self] at h3 h4
    rw [← sqrt_sq (norm_nonneg ((q : ℝ × E).2 - (p : ℝ × E).2)), cosh_dist, lorentz_apply,
      norm_sub_sq_real]
    congr 1
    linarith
  simp only [h2]
  have h3 : Continuous fun q : HyperbolicSpace E ↦
      √(2 * (cosh (dist q p) - 1) + ((q : ℝ × E).1 - (p : ℝ × E).1) ^ 2) :=
    continuous_sqrt.comp (((((continuous_cosh.comp (continuous_id.dist continuous_const)).sub
      continuous_const).const_mul 2)).add ((h1.sub continuous_const).pow 2))
  simpa using h3.tendsto p

/-- Hyperbolic space of finite dimension is proper. -/
instance [FiniteDimensional ℝ E] : ProperSpace (HyperbolicSpace E) := by
  refine ProperSpace.of_seq_closedBall (β := ℕ) (l := atTop) (x := origin) (r := fun n ↦ n)
    tendsto_natCast_atTop_atTop (.of_forall fun n ↦ ?_)
  -- the ball is the image of a closed and bounded subset of `ℝ × E`
  have hclosed : IsClosed (hyperboloid E) := by
    have h : hyperboloid E = {v : ℝ × E | 0 ≤ v.1 ∧ minkowskiNormSq v = 1} := by
      ext v
      refine ⟨fun h ↦ ⟨(mem_hyperboloid.1 h).1.le, (mem_hyperboloid.1 h).2⟩, fun h ↦
        mem_hyperboloid.2 ⟨h.1.lt_of_ne fun h0 ↦ ?_, h.2⟩⟩
      have h1 := h.2
      rw [minkowskiNormSq_def, ← h0] at h1
      nlinarith [sq_nonneg ‖v.2‖]
    rw [h]
    exact (isClosed_le continuous_const continuous_fst).inter
      (isClosed_eq continuous_minkowskiNormSq continuous_const)
  have hK : IsCompact (hyperboloid E ∩ closedBall (0 : ℝ × E) (cosh n)) :=
    (isCompact_closedBall _ _).inter_left hclosed
  have hK' : IsCompact {p : hyperboloid E | (p : ℝ × E) ∈ closedBall (0 : ℝ × E) (cosh n)} := by
    rw [Subtype.isCompact_iff]
    convert hK using 1
    ext v
    simp [and_comm]
  convert hK'.image continuous_ofHyperboloid using 1
  ext p
  have h1 : dist p origin ≤ n ↔ (p : ℝ × E).1 ≤ cosh n := by
    rw [fst_eq_cosh_dist, cosh_le_cosh, abs_of_nonneg dist_nonneg,
      abs_of_nonneg (Nat.cast_nonneg n), dist_comm]
  have h2 := hyperboloid_subset_futureCone p.coe_mem
  rw [mem_futureCone] at h2
  have h3 : (p : ℝ × E) ∈ closedBall (0 : ℝ × E) (cosh n) ↔ (p : ℝ × E).1 ≤ cosh n := by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      abs_of_pos (mem_hyperboloid.1 p.coe_mem).1]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h2.le.trans h⟩⟩
  rw [mem_closedBall, h1, ← h3]
  exact ⟨fun h ↦ ⟨p, h, rfl⟩, fun ⟨q, hq, hqp⟩ ↦ hqp ▸ hq⟩

end HyperbolicSpace

end TopComb
