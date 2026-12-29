module

public import TopComb.GraphDistortion.Attach
public import TopComb.GromovHyperbolic.RealTrees

/-! # The finite star used in the small-ratio example -/

@[expose] public section
namespace TopComb.GraphDistortion
open Set Metric TauCeti GromovHyperbolic ENNReal

/-- Finite metric trees are real trees covered by finitely many segments. -/
def FiniteTree (T : Type*) [MetricSpace T] :=
  IsRealTree T ∧ ∃ E : Set (Set T), E.Finite ∧ ⋃₀ E = univ ∧ ∀ e ∈ E, ∃ x y, IsSegment e x y

/-- Arm lengths in the scaled construction, from n+2 through 2(n+1). -/
noncomputable def arm {n : ℕ} (i : Fin (n+1)) : ℝ := n + 2 + i.val

/-- Wedge of closed intervals with a unique label for the common endpoint. -/
@[ext] structure Star (n : ℕ) where
  /-- Index of the arm containing the point, using zero at the origin. -/
  label : Fin (n+1)
  /-- Distance from the common endpoint. -/
  radius : ℝ
  bounds : radius ∈ Icc 0 (arm label)
  center : radius = 0 → label = 0

namespace Star

variable {n : ℕ} {i j : Fin (n+1)} {s t : ℝ}

private theorem nonneg (x : Star n) : 0 ≤ x.radius := x.bounds.1

noncomputable instance : MetricSpace (Star n) where
  dist x y := if x.label = y.label then |x.radius - y.radius| else x.radius + y.radius
  dist_self x := by simp
  dist_comm x y := by
    by_cases h : x.label = y.label
    · simp [h,abs_sub_comm]
    simp [h,Ne.symm h,add_comm]
  dist_triangle x y z := by
    have hx := nonneg x
    have hy := nonneg y
    have hz := nonneg z
    split_ifs
    · exact abs_sub_le _ _ _
    all_goals grind
  eq_of_dist_eq_zero := by
    intro x y h
    split at h
    · exact Star.ext (by assumption) (sub_eq_zero.mp (abs_eq_zero.mp h))
    have hx : x.radius = 0 := by linarith [nonneg x,nonneg y]
    have hy : y.radius = 0 := by linarith [nonneg x,nonneg y]
    exact Star.ext ((x.center hx).trans (y.center hy).symm) (hx.trans hy.symm)

theorem formula (x y : Star n) :
    dist x y = if x.label = y.label then |x.radius - y.radius| else x.radius + y.radius := rfl

theorem arm_one (i : Fin (n+1)) : 1 ≤ arm i := by
  unfold arm
  linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) i.val]

theorem arm_zero (i : Fin (n+1)) : 0 ≤ arm i := zero_le_one.trans (arm_one i)

/-- The common endpoint of the arms. -/
noncomputable def origin (n : ℕ) : Star n :=
  ⟨0,0,⟨le_rfl,arm_zero _⟩,fun _ => rfl⟩

theorem zero_iff (x : Star n) : x.radius = 0 → x = origin n :=
  fun h => Star.ext (x.center h) h

theorem dist_origin (x : Star n) : dist (origin n) x = x.radius := by
  rw [formula]
  simp [origin,abs_of_nonneg x.nonneg]

/-- Arclength parametrization of an arm, extended by the origin outside it. -/
noncomputable def ray (i : Fin (n+1)) (t : ℝ) : Star n :=
  if h : 0 < t ∧ t ≤ arm i then ⟨i,t,⟨h.1.le,h.2⟩,fun e => (h.1.ne' e).elim⟩
  else origin n

theorem ray_of_zero (i : Fin (n+1)) : ray i 0 = origin n := by simp [ray]

theorem ray_radius (hs : s ∈ Icc 0 (arm i)) : (ray i s).radius = s := by
  rcases hs.1.eq_or_lt with h|h
  · rw [← h,ray_of_zero]; rfl
  simp [ray,h,hs.2]

theorem ray_label (hs : s ∈ Icc 0 (arm i)) (h : s ≠ 0) : (ray i s).label = i := by
  simp [ray,lt_of_le_of_ne hs.1 (Ne.symm h),hs.2]

theorem ray_self (x : Star n) : ray x.label x.radius = x := by
  by_cases h : x.radius = 0
  · rw [h,ray_of_zero,x.zero_iff h]
  exact Star.ext (ray_label x.bounds h) (ray_radius x.bounds)

theorem ray_dist (hs : s ∈ Icc 0 (arm i)) (ht : t ∈ Icc 0 (arm j)) :
    dist (ray i s) (ray j t) = if i = j then |s-t| else s+t := by
  by_cases h : s = 0
  · rw [h,ray_of_zero,dist_origin,ray_radius ht]
    simp [abs_of_nonneg ht.1]
  by_cases h' : t = 0
  · rw [h',ray_of_zero,dist_comm,dist_origin,ray_radius hs]
    simp [abs_of_nonneg hs.1]
  rw [formula,ray_label hs h,ray_label ht h',ray_radius hs,ray_radius ht]

theorem ray_continuous (i : Fin (n+1)) : ContinuousOn (ray i) (Icc 0 (arm i)) :=
  edge_continuous fun s hs t ht => by rw [ray_dist hs ht,ite_eq_left rfl,Real.dist_eq]

/-- Closed arm of the star. -/
noncomputable def spoke (i : Fin (n+1)) := ray i '' Icc 0 (arm i)

theorem spoke_zero (i : Fin (n+1)) : origin n ∈ spoke i :=
  ⟨0,⟨le_rfl,arm_zero i⟩,ray_of_zero i⟩

theorem spoke_mem (x : Star n) : x ∈ spoke x.label := ⟨_,x.bounds,x.ray_self⟩

theorem spoke_segment (i : Fin (n+1)) : IsSegment (spoke i) (origin n) (ray i (arm i)) := by
  have he : arm i ∈ Icc 0 (arm i) := ⟨arm_zero i,le_rfl⟩
  rw [isSegment_iff,dist_origin,ray_radius he]
  refine ⟨?_,?_,spoke_zero i,mem_image_of_mem _ he,fun t ht => ?_⟩
  · rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
    rw [dist_origin,dist_origin,ray_radius hs,ray_radius ht,ray_dist hs ht,ite_eq_left rfl]
  · rintro _ ⟨s,hs,rfl⟩
    rw [dist_origin,ray_radius hs]
    exact hs.2
  exact ⟨_,mem_image_of_mem _ ht,by rw [dist_origin,ray_radius ht]⟩

theorem spokes (n : ℕ) : ⋃ i : Fin (n+1), spoke i = univ :=
  eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x.label,x.spoke_mem⟩

instance : CompactSpace (Star n) where
  isCompact_univ := by
    rw [← spokes]
    exact isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn (ray_continuous i)

theorem product (x y : Star n) :
    gromovProduct (origin n) x y =
      if x.label = y.label then min x.radius y.radius else 0 := by
  rw [gromovProduct_eq,dist_origin,dist_origin,formula]
  split
  · rcases le_total x.radius y.radius with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  ring

theorem finite_tree (n : ℕ) : FiniteTree (Star n) := by
  refine ⟨(isRealTree_iff_preconnectedSpace _).mpr ⟨⟨?_⟩,?_⟩,
    range spoke,finite_range _,by rw [sUnion_range,spokes],?_⟩
  · refine isPreconnected_of_forall_pair fun x _ y _ => ⟨_,subset_univ _,
      Set.mem_union_left _ x.spoke_mem,Set.mem_union_right _ y.spoke_mem,?_⟩
    exact IsPreconnected.union (origin n) (spoke_zero _) (spoke_zero _)
      (spoke_segment _).isPreconnected (spoke_segment _).isPreconnected
  · rw [← mul_zero (2 : ℝ)]
    refine IsGromovHyperbolicWith.of_basepoint le_rfl (origin n) fun x y z => ?_
    rw [product,product,product,sub_zero]
    have hx := nonneg x
    have hy := nonneg y
    have hz := nonneg z
    grind
  rintro _ ⟨i,rfl⟩
  exact ⟨_,_,spoke_segment i⟩

end Star

end TopComb.GraphDistortion
