module

public import TopComb.PointedConvergence.Cones
public import TopComb.LengthStructures.InducedLength
public import TopComb.LengthStructures.LocalProperties
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The asymptotic cone of the grid

The grid is the union of the horizontal and vertical lines in the Euclidean plane through the points
with integral coordinates. Its intrinsic distance is the infimum of the lengths of curves in the
grid. It differs from the distance `|x₀ - y₀| + |x₁ - y₁|` by at most `4`. So the asymptotic cone of
the grid is the plane with the norm `|x₀| + |x₁|`, and not the Euclidean plane.

For the lower bound, a short curve in the grid that joins a point of a horizontal line to a point of
a vertical line contains the point of intersection of the lines, so its length is at least
`|x₀ - y₀| + |x₁ - y₁|`. Hence the identity map from the grid to the plane with the norm
`|x₀| + |x₁|` is locally Lipschitz with constant `1`, and thus Lipschitz with constant `1`.

## Main definitions and results

* `grid`, `GridSpace`: the grid, and the grid with its intrinsic distance.
* `GridSpace.sum_abs_le_dist`, `GridSpace.dist_le_sum_abs_add`: the estimates.
* `isAsymptoticCone_gridSpace`: the asymptotic cone.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 7.1.3 and
  Exercise 8.2.11
-/

@[expose] public section

open Filter Metric Set Topology TauCeti TopComb.LengthStructures TopComb.MetricConvergence
open scoped ENNReal

namespace TopComb.PointedConvergence

/-- The grid: the points of the Euclidean plane with at least one integral coordinate. -/
def grid : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∃ (i : Fin 2) (n : ℤ), x i = n}

private theorem abs_sub_le_dist (x y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (x - y) i

private theorem dist_eq_abs {x y : EuclideanSpace ℝ (Fin 2)} {i j : Fin 2} (hij : i ≠ j)
    (h : x i = y i) : dist x y = |x j - y j| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp_all [Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- Points of a line of the grid. -/
private theorem intrinsicEDist_grid_le {x y : grid} {i j : Fin 2} (hij : i ≠ j) {n : ℤ}
    (hx : (x : EuclideanSpace ℝ (Fin 2)) i = n) (hy : (y : EuclideanSpace ℝ (Fin 2)) i = n) :
    intrinsicEDist x y ≤ ENNReal.ofReal |x.1 j - y.1 j| := by
  have hseg := isGeodesicSegment_lineMap (x : EuclideanSpace ℝ (Fin 2)) y
  have hγ : IsCurveJoining (AffineMap.lineMap (x : EuclideanSpace ℝ (Fin 2)) y : ℝ → _)
      (x : EuclideanSpace ℝ (Fin 2)) y :=
    ⟨AffineMap.lineMap_continuous.continuousOn, hseg.source, hseg.target⟩
  obtain ⟨δ, hδ, -, hvar⟩ := exists_isCurveJoining_subtype hγ fun t _ ↦ ⟨i, n, by
    simp [AffineMap.lineMap_apply, hx, hy]⟩
  rw [intrinsicEDist_eq_iInf_isCurveJoining]
  refine (iInf₂_le δ hδ).trans ?_
  rw [hvar, hseg.eVariationOn_eq, edist_dist, dist_eq_abs hij (hx.trans hy.symm)]

/-- A curve in the grid of length less than `1`. -/
private theorem ofReal_le_eVariationOn_grid {γ : ℝ → grid} {x y : grid} (hγ : IsCurveJoining γ x y)
    (hlen : eVariationOn γ (Icc 0 1) < 1) :
    ENNReal.ofReal (|x.1 0 - y.1 0| + |x.1 1 - y.1 1|) ≤ eVariationOn γ (Icc 0 1) := by
  have hed (a b : grid) (k : Fin 2) : ENNReal.ofReal |a.1 k - b.1 k| ≤ edist a b := by
    rw [Subtype.edist_eq, edist_dist]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le_dist _ _ k)
  have hclose (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (k : Fin 2) :
      |(γ s).1 k - (γ t).1 k| < 1 := by
    have h := ((hed (γ s) (γ t) k).trans (eVariationOn.edist_le γ hs ht)).trans_lt hlen
    exact ENNReal.ofReal_lt_one.1 h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hint {m n : ℤ} (h : |(m : ℝ) - n| < 1) : (m : ℝ) = n := by
    have h' : |m - n| < 1 := by exact_mod_cast h
    exact_mod_cast sub_eq_zero.1 (Int.abs_lt_one_iff.1 h')
  have hx0 := hγ.source
  have hy1 := hγ.target
  -- two points on different lines
  have key {i j : Fin 2} (hij : i ≠ j) {m n : ℤ} (hx : x.1 i = m) (hy : y.1 j = n) :
      ENNReal.ofReal |x.1 j - y.1 j| + ENNReal.ofReal |x.1 i - y.1 i| ≤
        eVariationOn γ (Icc 0 1) := by
    have hcont (k : Fin 2) : ContinuousOn (fun t ↦ (γ t).1 k) (Icc 0 1) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_subtype_val).comp_continuousOn
        hγ.continuousOn
    have hg : ContinuousOn (fun t ↦ |(γ t).1 i - m| - |(γ t).1 j - n|) (Icc 0 1) :=
      ((hcont i).sub continuousOn_const).abs.sub ((hcont j).sub continuousOn_const).abs
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one hg
      (show (0 : ℝ) ∈ Icc _ _ by simp [hx0, hy1, hx, hy])
    have hgt : |(γ t).1 i - m| = |(γ t).1 j - n| := sub_eq_zero.1 hgt
    have hnode : (γ t).1 i = m ∧ (γ t).1 j = n := by
      have hi := hclose t 0 ht h0 i
      have hj := hclose t 1 ht h1 j
      rw [hx0, hx] at hi
      rw [hy1, hy] at hj
      have hor : (γ t).1 i = m ∨ (γ t).1 j = n := by
        obtain ⟨k, l, hk⟩ := (γ t).2
        obtain rfl | rfl : k = i ∨ k = j := by omega
        · rw [hk] at hi ⊢
          exact .inl (hint hi)
        · rw [hk] at hj ⊢
          exact .inr (hint hj)
      rcases hor with h | h
      · rw [h, sub_self, abs_zero, eq_comm, abs_eq_zero, sub_eq_zero] at hgt
        exact ⟨h, hgt⟩
      · rw [h, sub_self, abs_zero, abs_eq_zero, sub_eq_zero] at hgt
        exact ⟨hgt, h⟩
    refine le_trans ?_ (edist_add_edist_le_eVariationOn ht)
    rw [hx0, hy1]
    refine add_le_add ?_ ?_
    · rw [hy, ← hnode.2]
      exact hed _ _ j
    · rw [hx, ← hnode.1]
      exact hed _ _ i
  -- two points on one line
  have key' {i j : Fin 2} {m n : ℤ} (hx : x.1 i = m) (hy : y.1 i = n) :
      |x.1 i - y.1 i| = 0 ∧ ENNReal.ofReal |x.1 j - y.1 j| ≤ eVariationOn γ (Icc 0 1) := by
    have h := hclose 0 1 h0 h1 i
    rw [hx0, hy1, hx, hy] at h
    refine ⟨by rw [hx, hy, hint h, sub_self, abs_zero], (hed x y j).trans ?_⟩
    have h2 := eVariationOn.edist_le γ h0 h1
    rwa [hx0, hy1] at h2
  obtain ⟨i, m, hx⟩ := x.2
  obtain ⟨j, n, hy⟩ := y.2
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  fin_cases i <;> fin_cases j
  · obtain ⟨h2, h3⟩ := key' (j := 1) hx hy
    simp only [Fin.zero_eta] at h2
    rwa [h2, ENNReal.ofReal_zero, zero_add]
  · rw [add_comm]
    exact key (by decide) hx hy
  · exact key (by decide) hx hy
  · obtain ⟨h2, h3⟩ := key' (j := 0) hx hy
    simp only [Fin.mk_one] at h2
    rwa [h2, ENNReal.ofReal_zero, add_zero]

/-- The node of the grid with the coordinates `⌊x 0⌋` and `⌊x 1⌋`. -/
private noncomputable def node (a b : ℤ) : grid := ⟨!₂[(a : ℝ), (b : ℝ)], 0, a, by simp⟩

private theorem intrinsicEDist_node_le (x : grid) :
    intrinsicEDist x (node ⌊x.1 0⌋ ⌊x.1 1⌋) ≤ 1 := by
  have h (r : ℝ) : ENNReal.ofReal |r - ⌊r⌋| ≤ 1 := by
    rw [ENNReal.ofReal_le_one, abs_of_nonneg (sub_nonneg.2 (Int.floor_le r))]
    linarith [Int.lt_floor_add_one r]
  obtain ⟨i, n, hx⟩ := x.2
  fin_cases i
  · exact (intrinsicEDist_grid_le (i := 0) (j := 1) (by decide) (n := n) hx
      (by simp at hx; simp [node, hx])).trans (h _)
  · exact (intrinsicEDist_grid_le (i := 1) (j := 0) (by decide) (n := n) hx
      (by simp at hx; simp [node, hx])).trans (h _)

private theorem intrinsicEDist_node_node_le (a b a' b' : ℤ) :
    intrinsicEDist (node a b) (node a' b') ≤ ENNReal.ofReal (|(a : ℝ) - a'| + |(b : ℝ) - b'|) := by
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  refine (intrinsicEDist_triangle _ (node a' b) _).trans (add_le_add ?_ ?_)
  · exact intrinsicEDist_grid_le (i := 1) (j := 0) (by decide) (n := b) (by simp [node])
      (by simp [node])
  · exact intrinsicEDist_grid_le (i := 0) (j := 1) (by decide) (n := a') (by simp [node])
      (by simp [node])

/-- An upper bound for the intrinsic distance of the grid. -/
theorem intrinsicEDist_grid_le_add (x y : grid) :
    intrinsicEDist x y ≤ ENNReal.ofReal (|x.1 0 - y.1 0| + |x.1 1 - y.1 1| + 4) := by
  have h1 := (intrinsicEDist_triangle x (node ⌊x.1 0⌋ ⌊x.1 1⌋) y).trans (add_le_add
    (intrinsicEDist_node_le x) (intrinsicEDist_triangle _ (node ⌊y.1 0⌋ ⌊y.1 1⌋) y))
  have h2 (r s : ℝ) : |(⌊r⌋ : ℝ) - ⌊s⌋| ≤ |r - s| + 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le r, Int.floor_le s, Int.lt_floor_add_one r,
      Int.lt_floor_add_one s, le_abs_self (r - s), neg_abs_le (r - s)]
  have h3 := (intrinsicEDist_node_node_le ⌊x.1 0⌋ ⌊x.1 1⌋ ⌊y.1 0⌋ ⌊y.1 1⌋).trans
    (ENNReal.ofReal_le_ofReal (add_le_add (h2 _ _) (h2 _ _)))
  have h4 := intrinsicEDist_node_le y
  rw [intrinsicEDist_comm] at h4
  refine (h1.trans (add_le_add_right (add_le_add h3 h4) _)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity)]
  congr 1
  ring

/-- The grid with its intrinsic distance: the infimum of the lengths of curves in the grid. -/
def GridSpace : Type := grid

namespace GridSpace

/-- The coordinates of a point of the grid. -/
def coord (x : GridSpace) (i : Fin 2) : ℝ := x.1 i

noncomputable instance : MetricSpace GridSpace :=
  @EMetricSpace.toMetricSpace GridSpace (intrinsicEMetricSpace (X := grid)) fun x y ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((intrinsicEMetricSpace_edist (X := grid) x y).trans_le (intrinsicEDist_grid_le_add x y))

/-- The distance is the intrinsic distance. -/
theorem edist_eq (x y : GridSpace) : edist x y = intrinsicEDist (X := grid) x y :=
  intrinsicEMetricSpace_edist (X := grid) x y

instance : IsLengthSpace GridSpace :=
  isLengthSpace_of_edist_eq_intrinsicEDist (X := grid) (Equiv.refl grid) edist_eq

/-- The upper bound for the distances in the grid. -/
theorem dist_le_sum_abs_add (x y : GridSpace) :
    dist x y ≤ |x.coord 0 - y.coord 0| + |x.coord 1 - y.coord 1| + 4 := by
  have h := (edist_eq x y).trans_le (intrinsicEDist_grid_le_add x y)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← edist_dist]
  exact h

/-- The point of the plane with the norm `|x₀| + |x₁|` with the coordinates of a point of the
grid. -/
def toPlane (x : GridSpace) : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := !₁[x.coord 0, x.coord 1]

theorem dist_toPlane (x y : GridSpace) : dist x.toPlane y.toPlane =
    |x.coord 0 - y.coord 0| + |x.coord 1 - y.coord 1| := by
  simp [toPlane, PiLp.dist_eq_of_L1, Fin.sum_univ_two, Real.dist_eq]

/-- The lower bound for the distances in the grid. -/
theorem sum_abs_le_dist (x y : GridSpace) :
    |x.coord 0 - y.coord 0| + |x.coord 1 - y.coord 1| ≤ dist x y := by
  have h := edist_le_mul_of_locally (f := toPlane) (C := 1) (fun x ↦
    ⟨eball x (1 / 2), eball_mem_nhds x (by simp), fun y hy z hz ↦ ?_⟩) (edist_ne_top x y)
  · rwa [ENNReal.coe_one, one_mul, edist_dist, edist_dist,
      ENNReal.ofReal_le_ofReal_iff dist_nonneg, dist_toPlane] at h
  · rw [ENNReal.coe_one, one_mul]
    have hyz : edist y z < 1 := by
      refine (edist_triangle_right y z x).trans_lt ?_
      rw [← ENNReal.add_halves 1]
      exact ENNReal.add_lt_add hy hz
    by_contra! hlt
    have h1 := (edist_eq y z).symm.trans_lt (lt_min hlt hyz)
    obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 ((intrinsicEDist_eq_iInf_isCurveJoining _ _).symm.trans_lt h1)
    obtain ⟨hγ, h2⟩ := iInf_lt_iff.1 hγ
    refine (h2.trans_le (min_le_left _ _)).not_ge ?_
    rw [edist_dist, dist_toPlane]
    exact ofReal_le_eVariationOn_grid hγ (h2.trans_le (min_le_right _ _))

end GridSpace

/-- **The asymptotic cone of the grid** is the plane with the norm `|x₀| + |x₁|` (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 8.2.11). -/
theorem isAsymptoticCone_gridSpace (x : GridSpace) :
    IsAsymptoticCone x (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := by
  refine (isAsymptoticCone_normedSpace 0).of_isApproxIsometry (f := GridSpace.toPlane) (ε := 4)
    ⟨fun y z ↦ ?_, fun w ↦ ⟨node ⌊w 0⌋ ⌊w 1⌋, ?_⟩⟩ x
  · have h1 := y.sum_abs_le_dist z
    have h2 := y.dist_le_sum_abs_add z
    rw [GridSpace.dist_toPlane, abs_le]
    constructor <;> linarith
  · have h (r : ℝ) : |⌊r⌋ - r| ≤ 1 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Int.floor_le r))]
      linarith [Int.lt_floor_add_one r]
    have h3 : dist (GridSpace.toPlane (node ⌊w 0⌋ ⌊w 1⌋)) w = |⌊w 0⌋ - w 0| + |⌊w 1⌋ - w 1| := by
      simp [GridSpace.toPlane, GridSpace.coord, node, PiLp.dist_eq_of_L1, Fin.sum_univ_two,
        Real.dist_eq]
    rw [h3]
    linarith [h (w 0), h (w 1)]

end TopComb.PointedConvergence
