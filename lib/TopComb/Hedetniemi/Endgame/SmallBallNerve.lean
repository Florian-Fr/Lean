module

public import TopComb.Nerve.LevelN
public import TopComb.Index.JoinAction
public import TopComb.Index.Spaces
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Finite equivariant small-ball nerves

A finite invariant family of centers in a metric `C₂`-space yields a finite simplicial complex with
a free simplicial involution, and distance weights give a continuous equivariant map to its
realization. In spaces of based sphere nullhomotopies, simplicial points also admit a normalized
barycenter map back to the space.
-/

@[expose] public section

noncomputable section
open Set Topology Metric Finset AbstractSimplicialComplex
open TopComb

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.continuousConstSMul_realization
namespace TopComb.Hedetniemi.Endgame

/-- A compact metric space with a continuous involutive action has a finite
invariant epsilon-net. This is a subtype of actual centers, not an abstract
choice of a simplicial complex. -/
theorem finite_invariant_centers {X : Type} [MetricSpace X] [CompactSpace X]
    [MulAction ℤˣ X] (ε : ℝ) (hε : 0<ε) :
    ∃ A : SubMulAction ℤˣ X, Finite A ∧
      ∀ x : X, ∃ v : A, dist x v.val < ε := by
  classical
  let U (x : X) := Metric.ball x ε
  have hc : (Set.univ : Set X) ⊆ ⋃ x, U x := fun x _ =>
    Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self hε⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) hc
  let t := s ∪ s.image (fun x => (-1:ℤˣ) • x)
  have ht : ∀ g : ℤˣ, ∀ x ∈ t, g • x ∈ t := by
    intro g x hx
    rcases Int.units_eq_one_or g with rfl | rfl
    · simpa using hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
        rw [Z2.neg_one_smul_neg_one_smul]
        exact Finset.mem_union_left _ hy
  let A : SubMulAction ℤˣ X := {carrier := (t : Set X), smul_mem' := ht}
  refine ⟨A, inferInstanceAs (Finite ↥t),?_⟩
  intro x
  obtain ⟨v,hv⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨hvs,hxv⟩ := Set.mem_iUnion.mp hv
  exact ⟨⟨v,Finset.mem_union_left _ hvs⟩,hxv⟩

section BallNerve
variable {X V : Type} [MetricSpace X] [Fintype V]
    [MulAction ℤˣ X] [MulAction ℤˣ V]
    (c : V → X) (ε : ℝ) (hε : 0 < ε)

/-- A face consists of centers in a common open epsilon-ball, with
center in X. The empty face is excluded in the TopComb convention. -/
def ballNerve : AbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∃ x : X, ∀ v ∈ s, dist x (c v) < ε}
  isRelLowerSet_faces := by
    intro s hs
    obtain ⟨hsne,x,hx⟩ := hs
    exact ⟨hsne,fun t hts ht => ⟨ht,x,fun v hv => hx v (hts hv)⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty _,c v,fun w hw => by
    rw [Finset.mem_singleton.mp hw,dist_self]; exact hε⟩

omit [Fintype V] [MulAction ℤˣ X] [MulAction ℤˣ V] in
theorem ballNerve_mem (s : Finset V) : s ∈ ballNerve c ε hε ↔
    s.Nonempty ∧ ∃ x : X, ∀ v ∈ s, dist x (c v) < ε := Iff.rfl

variable (hc : ∀ g : ℤˣ, ∀ v, c (g • v) = g • c v)
  (hi : ∀ g : ℤˣ, Isometry (fun x : X => g • x))

include hc hi in
omit [Fintype V] in
theorem ballNerve_simplicialAction : (ballNerve c ε hε).IsSimplicialAction ℤˣ where
  smul_mem g s hs := by
    obtain ⟨hsne,x,hx⟩ := (ballNerve_mem c ε hε s).mp hs
    apply (ballNerve_mem c ε hε _).mpr
    refine ⟨hsne.map,g • x,?_⟩
    intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hv
    change dist (g • x) (c (g • w)) < ε
    rw [hc,(hi g).dist_eq]
    exact hx w hw

/-- The weight `max 0 (ε - dist x (c v))` of the center `c v` at the point `x`. -/
def rawWeight (x : X) (v : V) : ℝ := max 0 (ε-dist x (c v))
/-- The sum of the weights of all centers at a point. -/
def totalWeight (x : X) : ℝ := ∑ v, rawWeight c ε x v

omit [Fintype V] [MulAction ℤˣ X] [MulAction ℤˣ V] in
theorem rawWeight_nonneg (x : X) (v : V) : 0 ≤ rawWeight c ε x v := le_max_left _ _

omit [Fintype V] [MulAction ℤˣ X] [MulAction ℤˣ V] in
theorem rawWeight_pos_iff (x : X) (v : V) : 0 < rawWeight c ε x v ↔ dist x (c v)<ε := by
  unfold rawWeight
  rw [lt_max_iff]
  simp

omit [MulAction ℤˣ X] [MulAction ℤˣ V] in
theorem totalWeight_pos (cover : ∀ x, ∃ v, dist x (c v)<ε) (x : X) :
    0 < totalWeight c ε x := by
  obtain ⟨v,hv⟩ := cover x
  exact Finset.sum_pos' (fun i _ => rawWeight_nonneg c ε x i)
    ⟨v,Finset.mem_univ _,(rawWeight_pos_iff c ε x v).mpr hv⟩

/-- The normalized weights of the centers at a point, as a finitely supported function. -/
def weights (x : X) : V →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm (fun v => rawWeight c ε x v / totalWeight c ε x)

omit [MulAction ℤˣ X] [MulAction ℤˣ V] in
theorem weights_apply (x : X) (v : V) :
    weights c ε x v = rawWeight c ε x v / totalWeight c ε x :=
  Finsupp.equivFunOnFinite_symm_apply_apply _ _

omit [MulAction ℤˣ X] [MulAction ℤˣ V] in
theorem weights_nonneg (cover : ∀ x, ∃ v, dist x (c v)<ε) (x : X) (v : V) :
    0 ≤ weights c ε x v := by
  rw [weights_apply]
  exact div_nonneg (rawWeight_nonneg c ε x v) (totalWeight_pos c ε cover x).le

omit [MulAction ℤˣ X] [MulAction ℤˣ V] in
theorem weights_sum (cover : ∀ x, ∃ v, dist x (c v)<ε) (x : X) :
    (weights c ε x).sum (fun _ r => r) = 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp_rw [weights_apply]
  rw [← Finset.sum_div, ← totalWeight, div_self (totalWeight_pos c ε cover x).ne']

omit [MulAction ℤˣ X] [MulAction ℤˣ V] in
theorem weights_support (cover : ∀ x, ∃ v, dist x (c v)<ε) (x : X) :
    (weights c ε x).support ∈ ballNerve c ε hε := by
  apply (ballNerve_mem c ε hε _).mpr
  have hne : (weights c ε x).support.Nonempty := by
    by_contra! hz
    have hh := weights_sum c ε cover x
    rw [Finsupp.sum,hz,Finset.sum_empty] at hh
    norm_num at hh
  refine ⟨hne,x,fun v hv => ?_⟩
  have hv' : weights c ε x v ≠ 0 := Finsupp.mem_support_iff.mp hv
  apply (rawWeight_pos_iff c ε x v).mp
  apply lt_of_le_of_ne (rawWeight_nonneg c ε x v)
  intro he
  exact hv' (by rw [weights_apply,← he,zero_div])

/-- The explicit normalized distance-weight map into the nerve. -/
def ballNerveMap (cover : ∀ x, ∃ v, dist x (c v)<ε) :
    C(X,(ballNerve c ε hε).Realization) := by
  refine ⟨fun x => TopComb.Nerve.realizationMk (weights c ε x) _
    (weights_support c ε hε cover x) (weights_nonneg c ε cover x)
    (weights_sum c ε cover x) (by rfl),?_⟩
  apply TopComb.Nerve.continuous_realization_of_support_subset Finset.univ
    (fun _ => Finset.subset_univ _)
  intro v
  change Continuous (fun x => weights c ε x v)
  simp_rw [weights_apply]
  have hw : ∀ i, Continuous (fun x => rawWeight c ε x i) := fun i =>
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  apply (hw v).div
  · exact continuous_finsetSum _ (fun i _ => hw i)
  · exact fun x => (totalWeight_pos c ε cover x).ne'

include hc hi in
omit [Fintype V] in
theorem rawWeight_smul (g : ℤˣ) (x : X) (v : V) :
    rawWeight c ε (g • x) (g • v) = rawWeight c ε x v := by
  unfold rawWeight
  rw [hc,(hi g).dist_eq]

include hc hi in
theorem totalWeight_smul (g : ℤˣ) (x : X) :
    totalWeight c ε (g • x) = totalWeight c ε x := by
  unfold totalWeight
  calc ∑ v, rawWeight c ε (g • x) v = ∑ v, rawWeight c ε (g • x) (g • v) :=
      (Equiv.sum_comp (MulAction.toPerm g) (rawWeight c ε (g • x))).symm
    _ = ∑ v, rawWeight c ε x v := by
      apply Finset.sum_congr rfl
      intro v _
      exact rawWeight_smul c ε hc hi g x v

/-- The finite nerve map is equivariant for the actual simplicial action. -/
theorem ballNerveMap_smul (cover : ∀ x, ∃ v, dist x (c v)<ε) (g : ℤˣ) (x : X) :
    letI := ballNerve_simplicialAction c ε hε hc hi
    ballNerveMap c ε hε cover (g • x) = g • ballNerveMap c ε hε cover x := by
  let := ballNerve_simplicialAction c ε hε hc hi
  apply Subtype.ext
  ext v
  rw [TopComb.SimplicialJoin.realization_smul_apply]
  change weights c ε (g • x) v = weights c ε x (g⁻¹ • v)
  simp only [weights_apply,totalWeight_smul c ε hc hi]
  rw [← rawWeight_smul c ε hc hi g x (g⁻¹ • v),smul_inv_smul]

end BallNerve

section Barycenter
variable {X V D E : Type} [MetricSpace X] [Fintype V]
    [MulAction ℤˣ X] [MulAction ℤˣ V] [TopologicalSpace D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : V → X) (ε : ℝ) (hε : 0<ε)
    (F : C(X × D,E))

/-- Weighted linear combination of maps at the vertices of an epsilon-face. -/
def rawBarycenter (z : (ballNerve c ε hε).Realization) (d : D) : E :=
  ∑ i, z.val i • F (c i,d)

omit [MulAction ℤˣ X] [MulAction ℤˣ V] in
theorem rawBarycenter_continuous : Continuous
    (fun q : (ballNerve c ε hε).Realization × D =>
      rawBarycenter c ε hε F q.1 q.2) := by
  unfold rawBarycenter
  apply continuous_finsetSum
  intro i _
  apply Continuous.smul
  · exact (continuous_apply i).comp
      ((continuous_realization_coe _).comp continuous_fst)
  · exact F.continuous.comp (continuous_const.prodMk continuous_snd)

omit [MulAction ℤˣ X] [MulAction ℤˣ V] in
theorem realization_sum_univ (z : (ballNerve c ε hε).Realization) :
    ∑ i, z.val i = 1 := by
  have h := Realization.sum_eq_one _ z
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h

omit [Fintype V] [MulAction ℤˣ X] [MulAction ℤˣ V] in
theorem realization_support_witness (z : (ballNerve c ε hε).Realization) :
    ∃ x : X, ∀ i ∈ z.val.support, dist x (c i)<ε := by
  obtain ⟨s,hs,hz⟩ := mem_realization_iff.mp z.property
  obtain ⟨_,x,hx⟩ := (ballNerve_mem c ε hε s).mp hs
  have hz' := (mem_standardSimplex_iff (σ := s)).mp
    (by simpa only [Finset.coe_image] using hz)
  exact ⟨x,fun i hi => hx i (hz'.2.2 hi)⟩

omit [MulAction ℤˣ X] [MulAction ℤˣ V] in
/-- If evaluations are 1-Lipschitz in the parameter and unit-valued,
then convex combinations over nonempty epsilon-faces (epsilon<1)
cannot meet zero. -/
theorem rawBarycenter_nonzero (hε' : ε<1) (hunit : ∀ x d, ‖F (x,d)‖=1)
    (hlip : ∀ x y d, dist (F (x,d)) (F (y,d)) ≤ dist x y)
    (z : (ballNerve c ε hε).Realization) (d : D) :
    rawBarycenter c ε hε F z d ≠ 0 := by
  obtain ⟨x,hx⟩ := realization_support_witness c ε hε z
  have hsum := realization_sum_univ c ε hε z
  have hdiff : rawBarycenter c ε hε F z d - F (x,d) =
      ∑ i, z.val i • (F (c i,d)-F (x,d)) := by
    unfold rawBarycenter
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_smul,hsum,one_smul]
  have hest : ‖rawBarycenter c ε hε F z d - F (x,d)‖ ≤ ε := by
    rw [hdiff]
    calc ‖∑ i,z.val i • (F (c i,d)-F (x,d))‖ ≤
        ∑ i, ‖z.val i • (F (c i,d)-F (x,d))‖ := norm_sum_le _ _
      _ ≤ ∑ i,z.val i*ε := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : i ∈ z.val.support
        · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Realization.nonneg _ z i)]
          apply mul_le_mul_of_nonneg_left _ (Realization.nonneg _ z i)
          rw [← dist_eq_norm,dist_comm]
          exact (hlip x (c i) d).trans (hx i h).le
        · have hz : z.val i=0 := Finsupp.notMem_support_iff.mp h
          simp only [hz,zero_smul,norm_zero,zero_mul,le_refl]
      _ = ε := by rw [← Finset.sum_mul,hsum,one_mul]
  intro he
  rw [he,zero_sub,norm_neg,hunit] at hest
  linarith

/-- Normalized barycenter, yielding an actual continuous sphere-valued family
on the realization. -/
def sphereFamily (hε' : ε<1) (hunit : ∀ x d, ‖F (x,d)‖=1)
    (hlip : ∀ x y d, dist (F (x,d)) (F (y,d)) ≤ dist x y) :
    C((ballNerve c ε hε).Realization × D, Metric.sphere (0:E) 1) :=
  ⟨fun q => ⟨NormedSpace.normalize (rawBarycenter c ε hε F q.1 q.2),
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize_eq_one_iff.mpr
        (rawBarycenter_nonzero c ε hε F hε' hunit hlip q.1 q.2))⟩,
    ((rawBarycenter_continuous c ε hε F).norm.inv₀
      (fun q => norm_ne_zero_iff.mpr (rawBarycenter_nonzero c ε hε F hε' hunit hlip q.1 q.2))).smul
      (rawBarycenter_continuous c ε hε F) |>.subtype_mk _⟩

omit [MulAction ℤˣ X] [MulAction ℤˣ V] in
/-- Any common value of all parameter maps at one point is preserved.
This simultaneously imposes the entire based-nullhomotopy boundary. -/
theorem sphereFamily_fixedValue (hε' : ε<1) (hunit : ∀ x d, ‖F (x,d)‖=1)
    (hlip : ∀ x y d, dist (F (x,d)) (F (y,d)) ≤ dist x y)
    (z : (ballNerve c ε hε).Realization) (d : D) (e : Metric.sphere (0:E) 1)
    (he : ∀ x, F (x,d)=e.val) :
    sphereFamily c ε hε F hε' hunit hlip (z,d) = e := by
  apply Subtype.ext
  change NormedSpace.normalize (rawBarycenter c ε hε F z d) = e.val
  unfold rawBarycenter
  simp_rw [he]
  rw [← Finset.sum_smul,realization_sum_univ c ε hε z,one_smul]
  have hu := mem_sphere_zero_iff_norm.mp e.property
  simp [NormedSpace.normalize,hu]

variable (hc : ∀ g : ℤˣ, ∀ v, c (g • v) = g • c v)
  (hi : ∀ g : ℤˣ, Isometry (fun x : X => g • x))
  (ρ : ℤˣ → (E ≃ₗᵢ[ℝ] E))

include hc hi in
theorem rawBarycenter_smul
    (hF : ∀ g x d, F (g • x,d)=ρ g (F (x,d))) (g : ℤˣ)
    (z : (ballNerve c ε hε).Realization) (d : D) :
    letI := ballNerve_simplicialAction c ε hε hc hi
    rawBarycenter c ε hε F (g • z) d = ρ g (rawBarycenter c ε hε F z d) := by
  let := ballNerve_simplicialAction c ε hε hc hi
  unfold rawBarycenter
  simp_rw [TopComb.SimplicialJoin.realization_smul_apply,map_sum,map_smul]
  calc ∑ i, z.val (g⁻¹ • i) • F (c i,d) =
      ∑ i, z.val (g⁻¹ • (g • i)) • F (c (g • i),d) :=
        (Equiv.sum_comp (MulAction.toPerm g) _).symm
    _ = ∑ i, z.val i • ρ g (F (c i,d)) := by
      simp_rw [inv_smul_smul,hc,hF]

include hc hi in
theorem sphereFamily_smul (hε' : ε<1) (hunit : ∀ x d, ‖F (x,d)‖=1)
    (hlip : ∀ x y d, dist (F (x,d)) (F (y,d)) ≤ dist x y)
    (hF : ∀ g x d, F (g • x,d)=ρ g (F (x,d))) (g : ℤˣ)
    (z : (ballNerve c ε hε).Realization) (d : D) :
    letI := ballNerve_simplicialAction c ε hε hc hi
    (sphereFamily c ε hε F hε' hunit hlip (g • z,d)).val =
      ρ g (sphereFamily c ε hε F hε' hunit hlip (z,d)).val := by
  let := ballNerve_simplicialAction c ε hε hc hi
  change NormedSpace.normalize (rawBarycenter c ε hε F (g • z) d) =
    ρ g (NormedSpace.normalize (rawBarycenter c ε hε F z d))
  rw [rawBarycenter_smul c ε hε F hc hi ρ hF]
  simp [NormedSpace.normalize]

end Barycenter
end TopComb.Hedetniemi.Endgame
