module

public import TopComb.LengthSpaces.AngleBounds
public import TopComb.NormalBalls.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The angle of a triangle at a vertex

For three points `a`, `b`, `c` of a metric space `vertexAngle a b c` is the upper angle at `a`
between the shortest paths from `a` to `b` and from `a` to `c`. The definition uses only the points
between `a` and `b`, and between `a` and `c`. If the shortest paths are unique, for instance in a
normal region or in a CAT(κ) space for triangles of perimeter less than `2π / √κ`, it is the upper
angle of the two paths (`IsCATSpace.vertexAngle_eq_upperAngle`,
`IsNormalRegion.vertexAngle_eq_upperAngle`).
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.NormalBalls

variable {X : Type*} [MetricSpace X] {κ : ℝ} {a b c x y m : X} {γ η : ℝ → X} {L : ℝ}

/-- The **angle at `a` of the triangle** with the vertices `a`, `b`, `c`: the upper limit of the
Euclidean comparison angles at `a` of the triangles `a`, `b'`, `c'`, where `b'` is between `a` and
`b`, `c'` is between `a` and `c`, and both tend to `a`. -/
noncomputable def vertexAngle (a b c : X) : ℝ :=
  limsup (fun q : X × X => compAngle 0 (dist a q.1) (dist a q.2) (dist q.1 q.2))
    (𝓝[{m | m ≠ a ∧ dist a m + dist m b = dist a b}] a ×ˢ
      𝓝[{m | m ≠ a ∧ dist a m + dist m c = dist a c}] a)

/-- The end of a shortest path determines its length. -/
theorem IsShortestOn.length_eq (hγ : IsShortestOn γ (Icc 0 L)) (hL : 0 ≤ L) (h0 : γ 0 = a)
    (h1 : γ L = b) : L = dist a b := by
  rw [← h0, ← h1, hγ.dist_zero (right_mem_Icc.2 hL)]

/-- The points of a shortest path from `a` to `b` are between `a` and `b`. -/
theorem IsShortestOn.dist_add_dist_eq (hγ : IsShortestOn γ (Icc 0 L)) (h0 : γ 0 = a)
    (h1 : γ L = b) {t : ℝ} (ht : t ∈ Icc 0 L) :
    dist a (γ t) + dist (γ t) b = dist a b := by
  rw [← h0, ← h1]
  exact hγ.dist_add_dist_zero ht ⟨ht.1.trans ht.2, le_rfl⟩ ht.2

/-- The points near `a` of the segment from `a` to `b` are the points `γ t` for small `t`, if points
between `a` and `b` are determined by their distance from `a`. -/
private theorem map_nhdsGT (hγ : IsShortestOn γ (Icc 0 L)) (hL : 0 < L) (h0 : γ 0 = a)
    (h1 : γ L = b) (hu : ∀ m m', dist a m + dist m b = dist a b → dist a m' + dist m' b = dist a b →
      dist a m = dist a m' → m = m') :
    map γ (𝓝[>] 0) = 𝓝[{m | m ≠ a ∧ dist a m + dist m b = dist a b}] a := by
  have hd {t : ℝ} (ht : t ∈ Icc 0 L) : dist a (γ t) = t := by rw [← h0]; exact hγ.dist_zero ht
  refine le_antisymm ?_ fun V hV => ?_
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc := hγ.isLocalGeodesicOn.continuousOn 0 (left_mem_Icc.2 hL.le)
      rw [ContinuousWithinAt, h0] at hc
      exact hc.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioc_mem_nhdsGT hL)
        Ioc_subset_Icc_self))
    · filter_upwards [Ioc_mem_nhdsGT hL] with t ht
      refine ⟨fun h => ?_, IsShortestOn.dist_add_dist_eq hγ h0 h1 (Ioc_subset_Icc_self ht)⟩
      have := hd (Ioc_subset_Icc_self ht)
      rw [h, dist_self] at this
      exact ht.1.ne this
  · obtain ⟨ε, hε, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (mem_map.1 hV)
    refine mem_nhdsWithin.2 ⟨Metric.ball a (min ε L), Metric.isOpen_ball,
      Metric.mem_ball_self (lt_min hε hL), ?_⟩
    rintro m ⟨hm, hma, hmb⟩
    rw [Metric.mem_ball', lt_min_iff] at hm
    have ht : dist a m ∈ Icc 0 L := ⟨dist_nonneg, hm.2.le⟩
    have : γ (dist a m) = m := hu _ _ (IsShortestOn.dist_add_dist_eq hγ h0 h1 ht) hmb (hd ht)
    rw [← this]
    exact h ⟨dist_pos.2 hma.symm, hm.1⟩

/-- The angle at a vertex is the upper angle of the two sides, if the points between `a` and `b`,
and between `a` and `c`, are determined by their distances from `a`. -/
theorem vertexAngle_eq_upperAngle_of_unique {M : ℝ} (hγ : IsShortestOn γ (Icc 0 L)) (hL : 0 < L)
    (h0 : γ 0 = a) (h1 : γ L = b) (hη : IsShortestOn η (Icc 0 M)) (hM : 0 < M) (h0' : η 0 = a)
    (h1' : η M = c)
    (hu : ∀ m m', dist a m + dist m b = dist a b → dist a m' + dist m' b = dist a b →
      dist a m = dist a m' → m = m')
    (hu' : ∀ m m', dist a m + dist m c = dist a c → dist a m' + dist m' c = dist a c →
      dist a m = dist a m' → m = m') : vertexAngle a b c = upperAngle γ η := by
  rw [vertexAngle, ← map_nhdsGT hγ hL h0 h1 hu, ← map_nhdsGT hη hM h0' h1' hu', prod_map_map_eq,
    upperAngle, limsup, limsup, map_map]
  congr 1
  refine congrFun (congrArg map (funext fun q => ?_)) _
  simp only [Function.comp_apply, compAngleAt, h0, h0']

/-- In a CAT(κ) space points between `x` and `y` are determined by their distance from `x`, if the
distance of `x` and `y` is less than `π / √κ`. -/
theorem IsCATSpace.eq_of_between [IsCATSpace κ X] (hd : √κ * dist x y < π) {m m' : X}
    (h : dist x m + dist m y = dist x y) (h' : dist x m' + dist m' y = dist x y)
    (e : dist x m = dist x m') : m = m' :=
  (dist_eq_zero.1 ((IsCATSpace.isCATOn (κ := κ) univ).dist_eq_zero_of_between (mem_univ _)
    (mem_univ _) (mem_univ _) hd h h' e)).symm

/-- **The angle at a vertex in a CAT(κ) space** is the upper angle of the two sides. -/
theorem IsCATSpace.vertexAngle_eq_upperAngle (κ : ℝ) [IsCATSpace κ X] {M : ℝ}
    (hγ : IsShortestOn γ (Icc 0 L)) (hL : 0 < L) (hL' : √κ * L < π) (h0 : γ 0 = a) (h1 : γ L = b)
    (hη : IsShortestOn η (Icc 0 M)) (hM : 0 < M) (hM' : √κ * M < π) (h0' : η 0 = a)
    (h1' : η M = c) : vertexAngle a b c = upperAngle γ η := by
  rw [IsShortestOn.length_eq hγ hL.le h0 h1] at hL'
  rw [IsShortestOn.length_eq hη hM.le h0' h1'] at hM'
  exact vertexAngle_eq_upperAngle_of_unique hγ hL h0 h1 hη hM h0' h1'
    (fun _ _ => IsCATSpace.eq_of_between hL') fun _ _ => IsCATSpace.eq_of_between hM'

/-- **The angle at a vertex in a normal region** is the upper angle of the two sides. -/
theorem IsNormalRegion.vertexAngle_eq_upperAngle {U : Set X} (hU : IsNormalRegion κ U) {M : ℝ}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hγ : IsShortestOn γ (Icc 0 L)) (hL : 0 < L) (h0 : γ 0 = a) (h1 : γ L = b)
    (hη : IsShortestOn η (Icc 0 M)) (hM : 0 < M) (h0' : η 0 = a) (h1' : η M = c) :
    vertexAngle a b c = upperAngle γ η := by
  have key {b m m' : X} (hb : b ∈ U) (h : dist a m + dist m b = dist a b)
      (h' : dist a m' + dist m' b = dist a b) (e : dist a m = dist a m') : m = m' :=
    (dist_eq_zero.1 (hU.isCATOn.dist_eq_zero_of_between ha hb (hU.isGeodConvex ha hb h')
      (hU.sqrt_mul_dist_lt ha hb) h h' e)).symm
  exact vertexAngle_eq_upperAngle_of_unique hγ hL h0 h1 hη hM h0' h1' (fun _ _ => key hb)
    fun _ _ => key hc

theorem vertexAngle_comm (a b c : X) : vertexAngle a b c = vertexAngle a c b := by
  rw [vertexAngle, vertexAngle, prod_comm, limsup, limsup, map_map]
  congr 1
  refine congrFun (congrArg map (funext fun q => ?_)) _
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
  rw [compAngle_comm, dist_comm q.2]

/-- The angle of a triangle of a normal region is the same in the region, with the restricted
distance, and in the space. -/
theorem IsNormalRegion.vertexAngle_coe {U : Set X} (hU : IsNormalRegion κ U) {a b c : U}
    (hab : a ≠ b) (hac : a ≠ c) : vertexAngle (a : X) b c = vertexAngle a b c := by
  have := hU.isCATSpace
  have := hU.isGeodesicSpace
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment a b
  obtain ⟨η, hη⟩ := IsGeodesicSpace.exists_isGeodesicSegment a c
  obtain ⟨γ, h1, h2, h3, -⟩ := exists_isShortestOn hγ
  obtain ⟨η, h4, h5, h6, -⟩ := exists_isShortestOn hη
  rw [IsCATSpace.vertexAngle_eq_upperAngle κ h1 (dist_pos.2 hab) (hU.sqrt_mul_dist_lt a.2 b.2) h2
    h3 h4 (dist_pos.2 hac) (hU.sqrt_mul_dist_lt a.2 c.2) h5 h6,
    hU.vertexAngle_eq_upperAngle a.2 b.2 c.2 (γ := fun t => (γ t : X)) (η := fun t => (η t : X)) h1
      (dist_pos.2 hab) (congrArg _ h2) (congrArg _ h3) h4 (dist_pos.2 hac) (congrArg _ h5)
      (congrArg _ h6)]
  rfl

end TopComb.NormalBalls
