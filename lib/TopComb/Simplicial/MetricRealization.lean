module

public import TopComb.Simplicial.StraightLine
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.PartitionOfUnity

/-!
# The metric topology of a simplicial complex

Let `K` be an abstract simplicial complex, finite or infinite. The points of the realization `|K|`
are finitely supported functions with nonnegative values and sum `1`, the barycentric coordinates.
Besides the weak topology the set `|K|` carries the metric `d(x, y) = ∑ᵥ |x v - y v|`.

* `TopComb.MetricRealization K`: the realization with this metric.
* `TopComb.MetricRealization.continuous_iff`: a map into it is continuous exactly when each
  barycentric coordinate is continuous. So the topology is the coarsest one for which the
  barycentric coordinates are continuous, and any metric with this property gives the same
  topology.
* `TopComb.MetricRealization.starPartition`: a partition of unity on the metric realization with
  locally finite supports, the `v`-th one inside the open star `{x | x v ≠ 0}`.
* `TopComb.MetricRealization.homotopyEquiv`: **Dowker's theorem.** The identity map from the
  realization with the weak topology to the metric realization is a homotopy equivalence.
* `TopComb.MetricRealization.homotopicRel`, `TopComb.Simplicial.homotopic_of_common_face`: two maps
  from an arbitrary space into a realization, with either topology, are homotopic if their values
  at each point lie in a common closed simplex.
* `TopComb.exists_partitionOfUnity_of_pointFinite`: if continuous functions `φ v ≥ 0` have sum `1`
  and at every point only finitely many of them do not vanish, there is a partition of unity with
  locally finite supports, the `v`-th one inside `{x | φ v x ≠ 0}`.

The homotopy equivalence is C. H. Dowker, *Topology of metric complexes*, Amer. J. Math. 74 (1952),
555-577. The inverse map sends `x` to the point with coordinates proportional to
`max 0 (x v - m x / 2)`, where `m x` is the largest coordinate of `x`. Near a point `x₀` the only
nonzero coordinates of the image are those at vertices of the carrier of `x₀`, so that this map is
continuous for the weak topology. A point and its image lie in a common simplex, and the
straight-line homotopies are continuous for both topologies.
-/

@[expose] public section

noncomputable section

open Set Topology Filter AbstractSimplicialComplex TauCeti.SetLike
open scoped unitInterval

namespace TopComb

variable {ι : Type*} {K : AbstractSimplicialComplex ι} {Z : Type*} [TopologicalSpace Z]

/-- The realization of a simplicial complex, with the metric `d(x, y) = ∑ᵥ |x v - y v|`. -/
def MetricRealization (K : AbstractSimplicialComplex ι) : Type _ := K.Realization

namespace MetricRealization

/-- The identity map from the realization to the metric realization. -/
def ofRealization : K.Realization ≃ MetricRealization K := Equiv.refl _

/-- The barycentric coordinates of a point. -/
def coord (x : MetricRealization K) : ι →₀ ℝ := (ofRealization.symm x).1

@[simp]
theorem coord_ofRealization (x : K.Realization) : (ofRealization x).coord = x.1 := rfl

theorem coord_injective : Function.Injective (coord (K := K)) := fun _ _ h => Subtype.ext h

theorem coord_nonneg (x : MetricRealization K) (v : ι) : 0 ≤ x.coord v :=
  Realization.nonneg K (ofRealization.symm x) v

theorem coord_le_one (x : MetricRealization K) (v : ι) : x.coord v ≤ 1 :=
  Realization.le_one K (ofRealization.symm x) v

theorem sum_coord (x : MetricRealization K) {τ : Finset ι} (h : x.coord.support ⊆ τ) :
    ∑ v ∈ τ, x.coord v = 1 :=
  (Finsupp.sum_of_support_subset _ h _ fun _ _ => rfl).symm.trans
    (Realization.sum_eq_one K (ofRealization.symm x))

instance : Dist (MetricRealization K) where
  dist x y := (x.coord - y.coord).sum fun _ r => |r|

/-- The distance as a sum over any finite set of vertices that contains both carriers. -/
theorem dist_eq_sum (x y : MetricRealization K) {τ : Finset ι} (hx : x.coord.support ⊆ τ)
    (hy : y.coord.support ⊆ τ) : dist x y = ∑ v ∈ τ, |x.coord v - y.coord v| := by
  classical
  refine Finsupp.sum_of_support_subset _ ?_ _ fun _ _ => abs_zero
  exact Finsupp.support_sub.trans (Finset.union_subset hx hy)

instance : MetricSpace (MetricRealization K) where
  dist_self x := by rw [dist_eq_sum x x subset_rfl subset_rfl]; simp
  dist_comm x y := by
    classical
    rw [dist_eq_sum x y Finset.subset_union_left Finset.subset_union_right,
      dist_eq_sum y x Finset.subset_union_right Finset.subset_union_left]
    exact Finset.sum_congr rfl fun v _ => abs_sub_comm _ _
  dist_triangle x y z := by
    classical
    have hx : x.coord.support ⊆ x.coord.support ∪ y.coord.support ∪ z.coord.support :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have hy : y.coord.support ⊆ x.coord.support ∪ y.coord.support ∪ z.coord.support :=
      Finset.subset_union_right.trans Finset.subset_union_left
    have hz : z.coord.support ⊆ x.coord.support ∪ y.coord.support ∪ z.coord.support :=
      Finset.subset_union_right
    rw [dist_eq_sum x z hx hz, dist_eq_sum x y hx hy, dist_eq_sum y z hy hz,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => abs_sub_le _ _ _
  eq_of_dist_eq_zero {x y} h := by
    classical
    rw [dist_eq_sum x y Finset.subset_union_left Finset.subset_union_right,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _] at h
    refine coord_injective (Finsupp.ext fun v => ?_)
    by_cases hv : v ∈ x.coord.support ∪ y.coord.support
    · exact sub_eq_zero.mp (abs_eq_zero.mp (h v hv))
    · rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hv
      rw [hv.1, hv.2]

theorem abs_coord_sub_le_dist (x y : MetricRealization K) (v : ι) :
    |x.coord v - y.coord v| ≤ dist x y := by
  classical
  rw [dist_eq_sum x y (Finset.subset_union_left.trans (Finset.subset_insert v _))
    (Finset.subset_union_right.trans (Finset.subset_insert v _))]
  exact Finset.single_le_sum (f := fun v => |x.coord v - y.coord v|) (fun _ _ => abs_nonneg _)
    (Finset.mem_insert_self v _)

/-- The coordinates at the vertices of the carrier of `x` control the distance from `x`. -/
theorem dist_le_two_mul_sum (x y : MetricRealization K) :
    dist x y ≤ 2 * ∑ v ∈ x.coord.support, |x.coord v - y.coord v| := by
  classical
  let τ := x.coord.support ∪ y.coord.support
  have hx : x.coord.support ⊆ τ := Finset.subset_union_left
  have hy : y.coord.support ⊆ τ := Finset.subset_union_right
  have hy1 := sum_coord y hy
  have hx1 := sum_coord x (subset_refl _)
  rw [dist_eq_sum x y hx hy, ← Finset.sum_sdiff hx]
  rw [← Finset.sum_sdiff hx] at hy1
  have h1 : ∑ v ∈ τ \ x.coord.support, |x.coord v - y.coord v| =
      ∑ v ∈ τ \ x.coord.support, y.coord v := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hv).2, zero_sub, abs_neg,
      abs_of_nonneg (coord_nonneg y v)]
  have h2 : ∑ v ∈ x.coord.support, x.coord v - ∑ v ∈ x.coord.support, y.coord v ≤
      ∑ v ∈ x.coord.support, |x.coord v - y.coord v| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun v _ => le_abs_self _
  linarith

/-! ### Continuity -/

theorem continuous_coord (v : ι) : Continuous fun x : MetricRealization K => x.coord v :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact abs_coord_sub_le_dist x y v).continuous

/-- Convergence in the metric realization is convergence of every barycentric coordinate. -/
theorem tendsto_nhds_iff {α : Type*} {l : Filter α} {f : α → MetricRealization K}
    {x : MetricRealization K} :
    Tendsto f l (𝓝 x) ↔ ∀ v, Tendsto (fun a => (f a).coord v) l (𝓝 (x.coord v)) := by
  refine ⟨fun hf v => ((continuous_coord v).tendsto x).comp hf, fun hf =>
    tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have h : Tendsto (fun a => 2 * ∑ v ∈ x.coord.support, |x.coord v - (f a).coord v|) l
      (𝓝 (2 * ∑ v ∈ x.coord.support, |x.coord v - x.coord v|)) :=
    (tendsto_finsetSum _ fun v _ => (tendsto_const_nhds.sub (hf v)).abs).const_mul 2
  simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero] at h
  refine squeeze_zero (fun _ => dist_nonneg) (fun a => ?_) h
  rw [dist_comm]
  exact dist_le_two_mul_sum _ _

/-- **The metric topology is the topology of the barycentric coordinates.** A map into the metric
realization is continuous exactly when every barycentric coordinate is continuous. -/
theorem continuous_iff {f : Z → MetricRealization K} :
    Continuous f ↔ ∀ v, Continuous fun z => (f z).coord v := by
  simp only [continuous_iff_continuousAt, ContinuousAt, tendsto_nhds_iff]
  exact forall_comm

/-- The barycentric coordinates embed the metric realization into the product `ι → ℝ`. -/
theorem isEmbedding_coord :
    IsEmbedding fun x : MetricRealization K => (x.coord : ι → ℝ) := by
  refine ⟨isInducing_iff_nhds.mpr fun x => le_antisymm ?_ ?_,
    fun x y h => coord_injective (DFunLike.coe_injective h)⟩
  · exact ((continuous_pi continuous_coord).tendsto x).le_comap
  · refine tendsto_id'.mp (tendsto_nhds_iff.mpr fun v => ?_)
    exact ((continuous_apply v).tendsto _).comp tendsto_comap

/-- The weak topology is finer than the metric topology. -/
theorem continuous_ofRealization : Continuous (ofRealization (K := K)) :=
  continuous_iff.mpr fun v => (continuous_apply v).comp K.continuous_realization_coe

/-- The point `(1 - t) x + t y`, for two points `x`, `y` whose carriers lie in a common face. -/
def segment (t : I) (x y : MetricRealization K)
    (h : ∃ s ∈ K, x.coord.support ⊆ s ∧ y.coord.support ⊆ s) : MetricRealization K :=
  ofRealization (Simplicial.realizationSegment t (ofRealization.symm x) (ofRealization.symm y) h)

theorem coord_segment (t : I) (x y : MetricRealization K)
    (h : ∃ s ∈ K, x.coord.support ⊆ s ∧ y.coord.support ⊆ s) (v : ι) :
    (segment t x y h).coord v = (1 - (t : ℝ)) * x.coord v + (t : ℝ) * y.coord v :=
  Simplicial.realizationSegment_apply t (ofRealization.symm x) (ofRealization.symm y) h v

/-- **Straight-line homotopies in the metric realization.** Two maps from an arbitrary space whose
values at each point lie in a common closed simplex are homotopic, relative to every set on which
they agree. -/
theorem homotopicRel (f₀ f₁ : C(Z, MetricRealization K))
    (h : ∀ z, ∃ s ∈ K, (f₀ z).coord.support ⊆ s ∧ (f₁ z).coord.support ⊆ s) (S : Set Z)
    (hS : ∀ z ∈ S, f₀ z = f₁ z) : f₀.HomotopicRel f₁ S := by
  refine ⟨⟨⟨⟨fun p => segment p.1 (f₀ p.2) (f₁ p.2) (h p.2), ?_⟩, fun z => ?_, fun z => ?_⟩, ?_⟩⟩
  · refine continuous_iff.mpr fun v => ?_
    have h₀ : Continuous fun z => (f₀ z).coord v := (continuous_coord v).comp f₀.continuous
    have h₁ : Continuous fun z => (f₁ z).coord v := (continuous_coord v).comp f₁.continuous
    simp only [coord_segment]
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (h₀.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul (h₁.comp continuous_snd))
  · exact coord_injective (Finsupp.ext fun v => by simp [coord_segment])
  · exact coord_injective (Finsupp.ext fun v => by simp [coord_segment])
  · intro t z hz
    refine coord_injective (Finsupp.ext fun v => ?_)
    change (segment t (f₀ z) (f₁ z) (h z)).coord v = (f₀ z).coord v
    rw [coord_segment, ← hS z hz]
    ring

/-! ### The inverse map -/

/-- The largest barycentric coordinate of a point. -/
def maxCoord (x : MetricRealization K) : ℝ := ⨆ v, x.coord v

theorem coord_le_maxCoord (x : MetricRealization K) (v : ι) : x.coord v ≤ x.maxCoord :=
  le_ciSup (f := fun v => x.coord v) ⟨1, by rintro _ ⟨w, rfl⟩; exact x.coord_le_one w⟩ v

theorem exists_coord_pos (x : MetricRealization K) : ∃ v, 0 < x.coord v := by
  by_contra! h
  have h1 := x.sum_coord (subset_refl _)
  rw [Finset.sum_eq_zero fun v _ => le_antisymm (h v) (x.coord_nonneg v)] at h1
  exact zero_ne_one h1

theorem maxCoord_pos (x : MetricRealization K) : 0 < x.maxCoord := by
  obtain ⟨v, hv⟩ := x.exists_coord_pos
  exact hv.trans_le (x.coord_le_maxCoord v)

theorem continuous_maxCoord : Continuous (maxCoord (K := K)) := by
  refine (LipschitzWith.of_le_add fun x y => ?_).continuous
  have : Nonempty ι := ⟨x.exists_coord_pos.choose⟩
  refine ciSup_le fun v => ?_
  have h1 := (le_abs_self _).trans (abs_coord_sub_le_dist x y v)
  have h2 := y.coord_le_maxCoord v
  linarith

/-- The coordinate at `v`, diminished by half of the largest coordinate and cut off at `0`. -/
def cut (v : ι) (x : MetricRealization K) : ℝ := max 0 (x.coord v - x.maxCoord / 2)

theorem cut_nonneg (v : ι) (x : MetricRealization K) : 0 ≤ cut v x := le_max_left _ _

theorem continuous_cut (v : ι) : Continuous (cut (K := K) v) :=
  continuous_const.max ((continuous_coord v).sub (continuous_maxCoord.div_const 2))

theorem maxCoord_div_two_lt_of_cut_ne_zero {v : ι} {x : MetricRealization K} (h : cut v x ≠ 0) :
    x.maxCoord / 2 < x.coord v := by
  by_contra hle
  exact h (max_eq_left (by linarith))

/-- Near a point the functions `cut v` vanish for all vertices `v` outside its carrier. -/
theorem eventually_cut_eq_zero (x₀ : MetricRealization K) :
    ∀ᶠ x in 𝓝 x₀, ∀ v, cut v x ≠ 0 → v ∈ x₀.coord.support := by
  have h1 : ∀ᶠ x in 𝓝 x₀, x₀.maxCoord / 2 < x.maxCoord :=
    continuous_maxCoord.continuousAt.eventually (lt_mem_nhds (half_lt_self x₀.maxCoord_pos))
  have h2 : ∀ᶠ x in 𝓝 x₀, dist x x₀ < x₀.maxCoord / 4 :=
    Metric.ball_mem_nhds x₀ (by linarith [x₀.maxCoord_pos])
  filter_upwards [h1, h2] with x hx1 hx2 v hv
  by_contra hvs
  have h3 := maxCoord_div_two_lt_of_cut_ne_zero hv
  have h4 := (le_abs_self _).trans (abs_coord_sub_le_dist x x₀ v)
  rw [Finsupp.notMem_support_iff.mp hvs] at h4
  linarith

theorem support_cut_subset (x : MetricRealization K) : (Function.support fun v => cut v x) ⊆
    x.coord.support := fun _ hv =>
  Finset.mem_coe.mpr ((eventually_cut_eq_zero x).self_of_nhds _ hv)

/-- The sum of the numbers `cut v x`. -/
def cutSum (x : MetricRealization K) : ℝ := ∑ v ∈ x.coord.support, cut v x

theorem cutSum_eq (x : MetricRealization K) {τ : Finset ι} (h : ∀ v, cut v x ≠ 0 → v ∈ τ) :
    x.cutSum = ∑ v ∈ τ, cut v x := by
  rw [cutSum, ← finsum_eq_sum_of_support_subset _ x.support_cut_subset,
    finsum_eq_sum_of_support_subset _ fun v hv => Finset.mem_coe.mpr (h v hv)]

theorem cutSum_pos (x : MetricRealization K) : 0 < x.cutSum := by
  have : Nonempty ι := ⟨x.exists_coord_pos.choose⟩
  obtain ⟨v, hv⟩ := exists_lt_of_lt_ciSup (half_lt_self x.maxCoord_pos)
  have h1 : 0 < cut v x := lt_max_of_lt_right (sub_pos.mpr hv)
  exact Finset.sum_pos' (fun v _ => cut_nonneg v x) ⟨v, x.support_cut_subset h1.ne', h1⟩

theorem continuous_cutSum : Continuous (cutSum (K := K)) := by
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  have h : Continuous fun x : MetricRealization K => ∑ v ∈ x₀.coord.support, cut v x :=
    continuous_finsetSum _ fun v _ => continuous_cut v
  exact h.continuousAt.congr
    ((eventually_cut_eq_zero x₀).mono fun x hx => (cutSum_eq x hx).symm)

variable (K) in
/-- **A locally finite partition of unity on the metric realization.** The function of the vertex
`v` is proportional to `cut v`. -/
def starPartition : PartitionOfUnity ι (MetricRealization K) where
  toFun v := ⟨fun x => cut v x / x.cutSum,
    (continuous_cut v).div continuous_cutSum fun x => x.cutSum_pos.ne'⟩
  locallyFinite' x₀ := by
    refine ⟨_, eventually_cut_eq_zero x₀, x₀.coord.support.finite_toSet.subset ?_⟩
    rintro v ⟨x, hx, hx'⟩
    exact hx' v fun h => hx (by simp [h])
  nonneg' v x := div_nonneg (cut_nonneg v x) x.cutSum_pos.le
  sum_eq_one' x _ := by
    change ∑ᶠ v, cut v x / x.cutSum = 1
    rw [finsum_eq_sum_of_support_subset (s := x.coord.support) _ fun v hv =>
      x.support_cut_subset fun h => hv (by simp [h]), ← Finset.sum_div]
    exact div_self x.cutSum_pos.ne'
  sum_le_one' x := by
    rw [finsum_eq_sum_of_support_subset (s := x.coord.support) _ fun v hv =>
      x.support_cut_subset fun h => hv (by simp [h])]
    change ∑ v ∈ x.coord.support, cut v x / x.cutSum ≤ 1
    rw [← Finset.sum_div]
    exact (div_self x.cutSum_pos.ne').le

theorem starPartition_apply (v : ι) (x : MetricRealization K) :
    starPartition K v x = cut v x / x.cutSum := rfl

theorem cut_ne_zero_of_starPartition {v : ι} {x : MetricRealization K}
    (h : starPartition K v x ≠ 0) : cut v x ≠ 0 := fun h0 => h (by simp [starPartition_apply, h0])

/-- The function of the vertex `v` in the partition of unity has its support in the open star
of `v`. -/
theorem isSubordinate_starPartition :
    (starPartition K).IsSubordinate fun v => {x | x.coord v ≠ 0} := by
  intro v x hx
  have hcl : IsClosed {x : MetricRealization K | x.maxCoord / 2 ≤ x.coord v} :=
    isClosed_le (continuous_maxCoord.div_const 2) (continuous_coord v)
  have h1 : x.maxCoord / 2 ≤ x.coord v := closure_minimal (fun y hy =>
    (maxCoord_div_two_lt_of_cut_ne_zero (cut_ne_zero_of_starPartition hy)).le) hcl hx
  exact (lt_of_lt_of_le (half_pos x.maxCoord_pos) h1).ne'

/-- The barycentric coordinates given by the partition of unity `starPartition K`. -/
def shrinkCoord (x : MetricRealization K) : ι →₀ ℝ :=
  Finsupp.onFinset x.coord.support (fun v => starPartition K v x) fun _ hv =>
    x.support_cut_subset (cut_ne_zero_of_starPartition hv)

@[simp]
theorem shrinkCoord_apply (x : MetricRealization K) (v : ι) :
    x.shrinkCoord v = starPartition K v x := rfl

theorem support_shrinkCoord_subset (x : MetricRealization K) :
    x.shrinkCoord.support ⊆ x.coord.support := Finsupp.support_onFinset_subset

/-- The point of the realization with coordinates given by `starPartition K`. -/
def shrink (x : MetricRealization K) : K.Realization :=
  ⟨x.shrinkCoord, by
    classical
    refine mem_realization_iff.2 ⟨x.coord.support, support_mem K (ofRealization.symm x), ?_⟩
    rw [Finset.coe_image]
    refine mem_standardSimplex_iff.2 ⟨fun v => (starPartition K).nonneg v x, ?_,
      x.support_shrinkCoord_subset⟩
    rw [Finsupp.sum_of_support_subset _ x.support_shrinkCoord_subset _ fun _ _ => rfl]
    simp only [shrinkCoord_apply, starPartition_apply]
    rw [← Finset.sum_div]
    exact div_self x.cutSum_pos.ne'⟩

theorem support_shrink_subset (x : MetricRealization K) :
    (shrink x).1.support ⊆ x.coord.support := x.support_shrinkCoord_subset

/-- The map `shrink` is continuous from the metric topology to the weak topology. -/
theorem continuous_shrink : Continuous (shrink (K := K)) :=
  Simplicial.continuous_realization_of_eventually_support_subset
    (fun v => (starPartition K v).continuous) fun x₀ => ⟨x₀.coord.support,
      (eventually_cut_eq_zero x₀).mono fun _ hx v hv =>
        hx v (cut_ne_zero_of_starPartition (Finsupp.mem_support_iff.mp hv))⟩

/-- **Dowker's theorem on metric complexes.** The identity map from the realization of a simplicial
complex with the weak topology to the realization with the metric topology is a homotopy
equivalence (C. H. Dowker, *Topology of metric complexes*, Amer. J. Math. 74 (1952), 555-577). -/
def homotopyEquiv (K : AbstractSimplicialComplex ι) :
    ContinuousMap.HomotopyEquiv K.Realization (MetricRealization K) where
  toFun := ⟨ofRealization, continuous_ofRealization⟩
  invFun := ⟨shrink, continuous_shrink⟩
  left_inv := by
    have h : ∀ x : K.Realization, ∃ s ∈ K, (shrink (ofRealization x)).1.support ⊆ s ∧
        x.1.support ⊆ s := fun x =>
      ⟨x.1.support, support_mem K x, support_shrink_subset _, subset_rfl⟩
    refine ⟨⟨⟨fun p => Simplicial.realizationSegment p.1 (shrink (ofRealization p.2)) p.2 (h p.2),
      ?_⟩, fun x => Simplicial.realizationSegment_zero _ _ (h x),
      fun x => Simplicial.realizationSegment_one _ _ (h x)⟩⟩
    refine continuous_prod_iff_faceInclusion.mpr fun s => ?_
    refine Simplicial.continuous_realization_of_eventually_support_subset (fun v => ?_) fun p =>
      ⟨s.1, Eventually.of_forall fun q => ?_⟩
    · simp only [Simplicial.realizationSegment_apply]
      have h1 : Continuous fun q : I × StandardSimplex s.1 => faceInclusion K s q.2 :=
        (continuous_faceInclusion K s).comp continuous_snd
      have h2 : Continuous fun q : I × StandardSimplex s.1 => (faceInclusion K s q.2).1 v :=
        (continuous_apply v).comp (K.continuous_realization_coe.comp h1)
      have h3 : Continuous fun q : I × StandardSimplex s.1 =>
          (shrink (ofRealization (faceInclusion K s q.2))).1 v :=
        (continuous_apply v).comp (K.continuous_realization_coe.comp
          (continuous_shrink.comp (continuous_ofRealization.comp h1)))
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul h3).add
        ((continuous_subtype_val.comp continuous_fst).mul h2)
    · have h1 : (faceInclusion K s q.2).1.support ⊆ s.1 :=
        (Simplicial.mem_range_faceInclusion_iff s _).mp (mem_range_self _)
      exact Simplicial.support_realizationSegment_subset _ _ _ _
        ((support_shrink_subset _).trans h1) h1
  right_inv := by
    have h := homotopicRel (K := K) (⟨fun x => ofRealization (shrink x),
      continuous_ofRealization.comp continuous_shrink⟩ : C(_, _)) (ContinuousMap.id _)
      (fun x => ⟨x.coord.support, support_mem K (ofRealization.symm x),
        support_shrink_subset x, subset_rfl⟩) ∅ fun _ h => h.elim
    exact h.homotopic

/-- The homotopy equivalence of Dowker's theorem is the identity on points. -/
@[simp]
theorem homotopyEquiv_apply (x : K.Realization) : homotopyEquiv K x = ofRealization x := rfl

end MetricRealization

/-- **Maps with values in common simplices.** Two maps from an arbitrary space into the realization
of a simplicial complex, with the weak topology, are homotopic if their values at each point lie in
a common closed simplex. -/
theorem Simplicial.homotopic_of_common_face (f₀ f₁ : C(Z, K.Realization))
    (h : ∀ z, ∃ s ∈ K, (f₀ z).1.support ⊆ s ∧ (f₁ z).1.support ⊆ s) : f₀.Homotopic f₁ := by
  let e := MetricRealization.homotopyEquiv K
  have h1 : (e.toFun.comp f₀).Homotopic (e.toFun.comp f₁) :=
    (MetricRealization.homotopicRel (e.toFun.comp f₀) (e.toFun.comp f₁) h ∅
      fun _ h => h.elim).homotopic
  have h2 : ∀ f : C(Z, K.Realization), ((e.invFun.comp e.toFun).comp f).Homotopic f := fun f =>
    e.left_inv.comp (.refl f)
  exact (h2 f₀).symm.trans (((ContinuousMap.Homotopic.refl e.invFun).comp h1).trans (h2 f₁))

/-- **Point-finite partitions of unity can be replaced by locally finite ones.** Let `φ v` be
continuous nonnegative functions on a space `Z` such that at every point only finitely many of them
do not vanish and their sum is `1`. Then there is a partition of unity on `Z` with locally finite
supports, the `v`-th one inside the open set where `φ v` does not vanish. -/
theorem exists_partitionOfUnity_of_pointFinite (φ : ι → C(Z, ℝ)) (h0 : ∀ v z, 0 ≤ φ v z)
    (hfin : ∀ z, (Function.support fun v => φ v z).Finite) (h1 : ∀ z, ∑ᶠ v, φ v z = 1) :
    ∃ ρ : PartitionOfUnity ι Z, ρ.IsSubordinate fun v => {z | φ v z ≠ 0} := by
  classical
  let L : AbstractSimplicialComplex ι := {
    faces := {s | s.Nonempty}
    isRelLowerSet_faces := fun {_} hs => ⟨hs, fun _ _ ht => ht⟩
    singleton_mem := fun v => Finset.singleton_nonempty v }
  have hsum : ∀ z, ∑ v ∈ (hfin z).toFinset, φ v z = 1 := fun z => by
    rw [← finsum_eq_sum_of_support_subset _ (hfin z).coe_toFinset.ge, h1 z]
  let c : Z → ι →₀ ℝ := fun z => Finsupp.onFinset (hfin z).toFinset (fun v => φ v z)
    fun v hv => (hfin z).mem_toFinset.mpr hv
  have hc : ∀ z, c z ∈ (standardGeometricComplex L).space := fun z => by
    refine mem_realization_iff.2 ⟨(hfin z).toFinset, ?_, ?_⟩
    · exact Finset.nonempty_of_sum_ne_zero (by rw [hsum z]; exact one_ne_zero)
    · rw [Finset.coe_image]
      refine mem_standardSimplex_iff.2 ⟨fun v => h0 v z, ?_, Finsupp.support_onFinset_subset⟩
      rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ fun _ _ => rfl]
      exact hsum z
  let g : C(Z, MetricRealization L) := ⟨fun z => MetricRealization.ofRealization ⟨c z, hc z⟩,
    MetricRealization.continuous_iff.mpr fun v => (φ v).continuous⟩
  let ρ := MetricRealization.starPartition L
  refine ⟨{ toFun := fun v => (ρ v).comp g
            locallyFinite' := ρ.locallyFinite.preimage_continuous g.continuous
            nonneg' := fun v z => ρ.nonneg v (g z)
            sum_eq_one' := fun z _ => ρ.sum_eq_one (mem_univ (g z))
            sum_le_one' := fun z => ρ.sum_le_one (g z) }, fun v z hz => ?_⟩
  exact MetricRealization.isSubordinate_starPartition v
    (g.continuous.closure_preimage_subset _ hz)

end TopComb
