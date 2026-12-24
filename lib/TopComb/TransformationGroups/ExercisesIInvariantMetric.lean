module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Invariant metrics for compact groups: Exercise I.13

Exercise 13 of Chapter I of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 69.

* `TopComb.invariantMetric`: for a compact group `G` acting on a metric space `X`, the metric
  `d'(x, y) = sup_g d(g x, g y)`, the metric induced by the embedding `x ↦ (g ↦ g x)` of `X` into
  `C(G, X)` with the sup metric; it is invariant (`TopComb.dist_invariantMetric_smul`) and defines
  the topology of `X` (`TopComb.invariantMetric_topology_eq`).
* `TopComb.InversionSpace`: the positive reals with the metric of `ℝ` and the action of
  `ℤˣ = {±1}` by `x ↦ x^{±1}`; no invariant metric on it defines the same uniform structure
  (`TopComb.invariantMetric_uniformSpace_ne`), since `x ↦ x⁻¹` is not uniformly continuous.
-/

@[expose] public section

noncomputable section

open Set Topology Function

namespace TopComb

/-! ### The invariant metric `sup_g d(g x, g y)` -/

section InvariantMetric

variable (G : Type*) {X : Type*} [Group G] [TopologicalSpace G] [MetricSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- The orbit function `g ↦ g x` of a point `x`. -/
def orbitMapOfPoint (x : X) : C(G, X) :=
  ⟨fun g => g • x, continuous_id.smul continuous_const⟩

@[simp]
theorem orbitMapOfPoint_apply (x : X) (g : G) : orbitMapOfPoint G x g = g • x :=
  rfl

theorem continuous_orbitMapOfPoint : Continuous (orbitMapOfPoint G (X := X)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_snd.smul continuous_fst)

theorem orbitMapOfPoint_injective : Injective (orbitMapOfPoint G (X := X)) := fun x y h =>
  (one_smul G x).symm.trans ((DFunLike.congr_fun h 1).trans (one_smul G y))

theorem isInducing_orbitMapOfPoint : IsInducing (orbitMapOfPoint G (X := X)) := by
  refine IsInducing.of_comp (continuous_orbitMapOfPoint G) (continuous_eval_const (1 : G)) ?_
  convert IsInducing.id
  ext x
  exact one_smul G x

variable [CompactSpace G]

/-- **The invariant metric** `d'(x, y) = sup_g d(g x, g y)` of a compact group acting on a metric
space: the metric induced by the injective map `x ↦ (g ↦ g x)` into `C(G, X)` with the sup
metric. -/
@[instance_reducible]
def invariantMetric : MetricSpace X :=
  MetricSpace.induced (orbitMapOfPoint G) (orbitMapOfPoint_injective G) inferInstance

theorem dist_invariantMetric (x y : X) :
    @dist X (invariantMetric G).toDist x y = dist (orbitMapOfPoint G x) (orbitMapOfPoint G y) :=
  rfl

/-- The metric `invariantMetric G` defines the topology of `X`. -/
theorem invariantMetric_topology_eq :
    (invariantMetric G).toUniformSpace.toTopologicalSpace =
      ‹MetricSpace X›.toUniformSpace.toTopologicalSpace :=
  (isInducing_orbitMapOfPoint G).eq_induced.symm

omit [ContinuousSMul G X] in
theorem dist_comp_mul_right [IsTopologicalGroup G] [ContinuousSMul G X] (f f' : C(G, X))
    (h : G) :
    dist (f.comp ⟨(· * h), continuous_mul_const h⟩) (f'.comp ⟨(· * h), continuous_mul_const h⟩) =
      dist f f' := by
  refine le_antisymm ((ContinuousMap.dist_le dist_nonneg).2 fun g =>
    ContinuousMap.dist_apply_le_dist (g * h)) ((ContinuousMap.dist_le dist_nonneg).2 fun g => ?_)
  have := ContinuousMap.dist_apply_le_dist
    (f := f.comp ⟨(· * h), continuous_mul_const h⟩)
    (g := f'.comp ⟨(· * h), continuous_mul_const h⟩) (g * h⁻¹)
  simpa using this

/-- **Invariance of `invariantMetric G`**: `d'(h x, h y) = d'(x, y)`. -/
theorem dist_invariantMetric_smul [IsTopologicalGroup G] (h : G) (x y : X) :
    @dist X (invariantMetric G).toDist (h • x) (h • y) =
      @dist X (invariantMetric G).toDist x y := by
  rw [dist_invariantMetric, dist_invariantMetric,
    ← dist_comp_mul_right G (orbitMapOfPoint G x) (orbitMapOfPoint G y) h]
  congr 1
  · ext g; exact (mul_smul g h x).symm
  · ext g; exact (mul_smul g h y).symm

end InvariantMetric

/-! ### No uniformly equivalent invariant metric on `(0, ∞)` with `x ↦ x⁻¹` -/

/-- The positive reals, with the metric of `ℝ` and the action of `ℤˣ = {±1}` by `x ↦ x^{±1}`. -/
def InversionSpace : Type :=
  {x : ℝ // 0 < x}

namespace InversionSpace

instance instMetricSpace : MetricSpace InversionSpace :=
  inferInstanceAs (MetricSpace {x : ℝ // 0 < x})

/-- The point `x` of `InversionSpace` for `x > 0`. -/
def mk (x : ℝ) (hx : 0 < x) : InversionSpace :=
  ⟨x, hx⟩

/-- The coordinate of a point of `InversionSpace`. -/
def val (x : InversionSpace) : ℝ :=
  Subtype.val (p := fun x : ℝ => 0 < x) x

theorem val_pos (x : InversionSpace) : 0 < x.val :=
  Subtype.prop (p := fun x : ℝ => 0 < x) x

theorem dist_eq (x y : InversionSpace) : dist x y = |x.val - y.val| :=
  rfl

theorem ext {x y : InversionSpace} (h : x.val = y.val) : x = y :=
  Subtype.ext (p := fun x : ℝ => 0 < x) h

instance : MulAction ℤˣ InversionSpace where
  smul u x := mk (x.val ^ (u : ℤ)) (zpow_pos x.val_pos _)
  one_smul x := ext (zpow_one x.val)
  mul_smul u v x := ext (show x.val ^ ((u * v : ℤˣ) : ℤ) = (x.val ^ (v : ℤ)) ^ (u : ℤ) by
    rw [Units.val_mul, mul_comm, zpow_mul])

theorem val_smul (u : ℤˣ) (x : InversionSpace) : (u • x).val = x.val ^ (u : ℤ) :=
  rfl

theorem continuous_val : Continuous val :=
  continuous_subtype_val (p := fun x : ℝ => 0 < x)

instance : ContinuousSMul ℤˣ InversionSpace := by
  refine ⟨continuous_prod_of_discrete_left.2 fun u => ?_⟩
  change Continuous fun x : InversionSpace => mk (x.val ^ (u : ℤ)) (zpow_pos x.val_pos _)
  exact (continuous_val.zpow₀ (u : ℤ) fun x => Or.inl x.val_pos.ne').subtype_mk _

/-- The inversion `x ↦ x⁻¹`, the action of `-1 ∈ ℤˣ`, is not uniformly continuous. -/
theorem not_uniformContinuous_smul_neg_one :
    ¬ UniformContinuous fun x : InversionSpace => (-1 : ℤˣ) • x := by
  rw [Metric.uniformContinuous_iff]
  push Not
  refine ⟨1, one_pos, fun δ hδ => ?_⟩
  set t := min (δ / 2) (1 / 2) with ht
  have ht0 : 0 < t := lt_min (half_pos hδ) one_half_pos
  have ht1 : t ≤ 1 / 2 := min_le_right _ _
  refine ⟨mk t ht0, mk (t / 2) (half_pos ht0), ?_, ?_⟩
  · rw [dist_eq]
    change |t - t / 2| < δ
    rw [show t - t / 2 = t / 2 by ring, abs_of_pos (half_pos ht0)]
    linarith [min_le_left (δ / 2) (1 / 2)]
  · rw [dist_eq, val_smul, val_smul]
    change 1 ≤ |t ^ ((-1 : ℤˣ) : ℤ) - (t / 2) ^ ((-1 : ℤˣ) : ℤ)|
    rw [Units.val_neg, Units.val_one, zpow_neg_one, zpow_neg_one,
      show t⁻¹ - (t / 2)⁻¹ = -t⁻¹ by field_simp; ring, abs_neg, abs_of_pos (inv_pos.2 ht0)]
    exact (one_le_inv₀ ht0).2 (ht1.trans (by norm_num))

end InversionSpace

/-- **No invariant metric with the same uniform structure** (Bredon, *Introduction to Compact
Transformation Groups*, Chapter I, Exercise 13 (p. 69), second part). On the positive reals with
the metric of `ℝ` and the action of the compact group `ℤˣ = {±1}` by `x ↦ x^{±1}`, no invariant
metric defines the same uniform structure as the given metric. -/
theorem invariantMetric_uniformSpace_ne (m : MetricSpace InversionSpace)
    (hm : ∀ (u : ℤˣ) (x y : InversionSpace),
      @dist _ m.toDist (u • x) (u • y) = @dist _ m.toDist x y) :
    m.toUniformSpace ≠ InversionSpace.instMetricSpace.toUniformSpace := by
  intro h
  apply InversionSpace.not_uniformContinuous_smul_neg_one
  have hu : @UniformContinuous _ _ m.toUniformSpace m.toUniformSpace
      fun x : InversionSpace => (-1 : ℤˣ) • x := by
    let := m
    exact Metric.uniformContinuous_iff.2 fun ε hε => ⟨ε, hε, fun {a b} hab => by rwa [hm]⟩
  rw [h] at hu
  exact hu

end TopComb
