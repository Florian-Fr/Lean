module

public import TopComb.FiberPolytopes.CoherentSections
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Monotone path polytopes

Let `P` be a polytope and `a` a linear functional that is not constant on `P`. The fiber polytope of
the projection of `P` to the interval `a(P)` is the **monotone path polytope** of `P` and `a`.

A sequence `v 0, …, v n` of points of `P` with increasing values of `a`, from the minimum to the
maximum of `a` on `P`, gives a section of the projection: the polygonal path through these points.

* `TopComb.FiberPolytopes.IsIncreasingPath`, `TopComb.FiberPolytopes.pathSection`: the sequences and
  their sections; `TopComb.FiberPolytopes.pathSection_eq_lineMap`.
* `TopComb.FiberPolytopes.IsIncreasingPath.setAverage_pathSection`: **the average of the section of
  a path** is `(a (v n) - a (v 0))⁻¹ ∑ i, (a (v (i + 1)) - a (v i)) • (v i + v (i + 1)) / 2`.
* `TopComb.FiberPolytopes.IsMonotoneEdgePath`: the points are vertices of `P`, and consecutive
  points are joined by an edge of `P`.
* `TopComb.FiberPolytopes.IsCoherentPath`: the section of the path is coherent, that is, some linear
  functional has its unique minimum on every fiber at the point of the path.

The vertices of the monotone path polytope are described in
`TopComb.FiberPolytopes.MonotonePathVertices`.

## References

* L. Billera, B. Sturmfels, *Fiber polytopes* (1992).
* G. M. Ziegler, *Lectures on Polytopes*, Definition 9.7.
-/

@[expose] public section

open MeasureTheory Set Convex
open scoped Interval

namespace TopComb.FiberPolytopes

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a : V →ₗ[ℝ] ℝ} {P : Set V}

/-! ### Polygonal paths -/

/-- The part of the segment from `s` to `t` that precedes the point `x`, with values from `0` for
`x ≤ s` to `1` for `t ≤ x`. -/
noncomputable def segmentRamp (s t x : ℝ) : ℝ := max 0 (min 1 ((x - s) / (t - s)))

theorem segmentRamp_of_le {s t x : ℝ} (h : s < t) (hx : x ≤ s) : segmentRamp s t x = 0 := by
  have : (x - s) / (t - s) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [segmentRamp, min_eq_right (by linarith), max_eq_left this]

theorem segmentRamp_of_ge {s t x : ℝ} (h : s < t) (hx : t ≤ x) : segmentRamp s t x = 1 := by
  have : 1 ≤ (x - s) / (t - s) := (one_le_div (by linarith)).2 (by linarith)
  rw [segmentRamp, min_eq_left this, max_eq_right zero_le_one]

theorem segmentRamp_of_mem {s t x : ℝ} (h : s < t) (hx : x ∈ Icc s t) :
    segmentRamp s t x = (x - s) / (t - s) := by
  have h0 : 0 ≤ (x - s) / (t - s) := div_nonneg (by linarith [hx.1]) (by linarith)
  have h1 : (x - s) / (t - s) ≤ 1 := (div_le_one (by linarith)).2 (by linarith [hx.2])
  rw [segmentRamp, min_eq_right h1, max_eq_right h0]

theorem continuous_segmentRamp (s t : ℝ) : Continuous (segmentRamp s t) := by
  unfold segmentRamp
  fun_prop

/-- The polygonal path through the points `u 0, …, u n`, parametrized by the values of `a`. -/
noncomputable def polygonalPath (a : V →ₗ[ℝ] ℝ) (u : ℕ → V) (n : ℕ) (x : ℝ) : V :=
  u 0 + ∑ k ∈ Finset.range n, segmentRamp (a (u k)) (a (u (k + 1))) x • (u (k + 1) - u k)

theorem continuous_polygonalPath (a : V →ₗ[ℝ] ℝ) (u : ℕ → V) (n : ℕ) :
    Continuous (polygonalPath a u n) :=
  continuous_const.add (continuous_finsetSum _ fun _ _ =>
    (continuous_segmentRamp _ _).smul continuous_const)

section Polygonal

variable {u : ℕ → V} {n : ℕ}

theorem le_of_forall_lt (h : ∀ k < n, a (u k) < a (u (k + 1))) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ n) : a (u i) ≤ a (u j) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h j (by omega)).le

theorem polygonalPath_of_ge (h : ∀ k < n, a (u k) < a (u (k + 1))) {m : ℕ} (hm : m ≤ n) {x : ℝ}
    (hx : a (u m) ≤ x) : polygonalPath a u m x = u m := by
  have h1 : ∀ k ∈ Finset.range m, segmentRamp (a (u k)) (a (u (k + 1))) x • (u (k + 1) - u k) =
      u (k + 1) - u k := fun k hk => by
    have hk := Finset.mem_range.1 hk
    rw [segmentRamp_of_ge (h k (by omega))
      ((le_of_forall_lt h (by omega : k + 1 ≤ m) hm).trans hx), one_smul]
  rw [polygonalPath, Finset.sum_congr rfl h1, Finset.sum_range_sub, add_sub_cancel]

theorem polygonalPath_eq_of_le (h : ∀ k < n, a (u k) < a (u (k + 1))) {m : ℕ} (hm : m ≤ n) {x : ℝ}
    (hx : x ≤ a (u m)) : polygonalPath a u n x = polygonalPath a u m x := by
  rw [polygonalPath, polygonalPath, ← Finset.sum_range_add_sum_Ico _ hm]
  rw [Finset.sum_eq_zero (s := Finset.Ico m n), add_zero]
  intro k hk
  have hk := Finset.mem_Ico.1 hk
  rw [segmentRamp_of_le (h k hk.2) (hx.trans (le_of_forall_lt h hk.1 hk.2.le)), zero_smul]

/-- Between two consecutive points the polygonal path is the segment. -/
theorem polygonalPath_eq (h : ∀ k < n, a (u k) < a (u (k + 1))) {k : ℕ} (hk : k < n) {x : ℝ}
    (hx : x ∈ Icc (a (u k)) (a (u (k + 1)))) : polygonalPath a u n x =
      u k + ((x - a (u k)) / (a (u (k + 1)) - a (u k))) • (u (k + 1) - u k) := by
  rw [polygonalPath_eq_of_le h (by omega : k + 1 ≤ n) hx.2, polygonalPath, Finset.sum_range_succ,
    ← add_assoc, segmentRamp_of_mem (h k hk) hx]
  congr 1
  exact polygonalPath_of_ge h hk.le hx.1

theorem polygonalPath_apply (h : ∀ k < n, a (u k) < a (u (k + 1))) {k : ℕ} (hk : k ≤ n) :
    polygonalPath a u n (a (u k)) = u k := by
  rw [polygonalPath_eq_of_le h hk le_rfl, polygonalPath_of_ge h hk le_rfl]

/-- Every value of `a` between the first and the last point lies between two consecutive points. -/
theorem exists_mem_Icc (hn : 0 < n) {x : ℝ}
    (hx : x ∈ Icc (a (u 0)) (a (u n))) : ∃ k < n, x ∈ Icc (a (u k)) (a (u (k + 1))) := by
  classical
  have hex : ∃ k, k < n ∧ x ≤ a (u (k + 1)) := ⟨n - 1, by omega, by
    rw [Nat.sub_add_cancel hn]; exact hx.2⟩
  obtain ⟨hk, hle⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hk, ?_, hle⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0]
    exact hx.1
  · have := Nat.find_min hex (Nat.sub_lt h0 one_pos)
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0.ne')] at this
    by_contra! hlt
    exact this ⟨by omega, hlt.le⟩

theorem apply_polygonalPath_mem (h : ∀ k < n, a (u k) < a (u (k + 1))) {k : ℕ} (hk : k < n) {x : ℝ}
    (hx : x ∈ Icc (a (u k)) (a (u (k + 1)))) : a (polygonalPath a u n x) = x ∧
      polygonalPath a u n x ∈ segment ℝ (u k) (u (k + 1)) := by
  have h0 := h k hk
  have h1 : a (u (k + 1)) - a (u k) ≠ 0 := by linarith
  rw [polygonalPath_eq h hk hx]
  constructor
  · rw [map_add, map_smul, map_sub, smul_eq_mul, div_mul_cancel₀ _ h1, add_sub_cancel]
  · rw [segment_eq_image']
    exact ⟨_, ⟨div_nonneg (by linarith [hx.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hx.2])⟩, rfl⟩

theorem integral_segment [CompleteSpace V] (w z : V) {s t : ℝ} (h : s < t) :
    ∫ x in s..t, (w + ((x - s) / (t - s)) • z) = (t - s) • (w + (1 / 2 : ℝ) • z) := by
  have h1 : t - s ≠ 0 := by linarith
  have hi : IntervalIntegrable (fun x : ℝ => ((x - s) / (t - s)) • z) volume s t :=
    Continuous.intervalIntegrable (by fun_prop) s t
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_div, intervalIntegral.integral_sub (by simp) (by simp),
    integral_id, intervalIntegral.integral_const, smul_add, smul_smul, smul_eq_mul]
  congr 2
  field_simp
  ring

/-- **The integral over a polygonal path.** -/
theorem integral_polygonalPath [CompleteSpace V] (h : ∀ k < n, a (u k) < a (u (k + 1))) :
    ∫ x in a (u 0)..a (u n), polygonalPath a u n x =
      ∑ k ∈ Finset.range n, (a (u (k + 1)) - a (u k)) • (1 / 2 : ℝ) • (u k + u (k + 1)) := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals (a := fun k => a (u k))
    fun k _ => (continuous_polygonalPath a u n).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  have h1 : ∫ x in a (u k)..a (u (k + 1)), polygonalPath a u n x =
      ∫ x in a (u k)..a (u (k + 1)),
        (u k + ((x - a (u k)) / (a (u (k + 1)) - a (u k))) • (u (k + 1) - u k)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (h k hk).le] at hx
    exact polygonalPath_eq h hk hx
  rw [h1, integral_segment _ _ (h k hk)]
  congr 1
  module

end Polygonal

/-! ### Increasing paths and their sections -/

variable {n : ℕ} {v : Fin (n + 1) → V}

/-- A sequence `v 0, …, v n` of points of `P` on which `a` increases strictly from its minimum on
`P` to its maximum on `P`. -/
structure IsIncreasingPath (P : Set V) (a : V →ₗ[ℝ] ℝ) (v : Fin (n + 1) → V) : Prop where
  mem : ∀ i, v i ∈ P
  strictMono : StrictMono fun i => a (v i)
  isMinOn : IsMinOn a P (v 0)
  isMaxOn : IsMaxOn a P (v (Fin.last n))

/-- The section of a path: the polygonal path through its points, parametrized by the values of
`a`. -/
noncomputable def pathSection (a : V →ₗ[ℝ] ℝ) (v : Fin (n + 1) → V) : ℝ → V :=
  polygonalPath a (fun k => v (Fin.ofNat (n + 1) k)) n

theorem ofNat_castSucc (i : Fin n) : Fin.ofNat (n + 1) (i : ℕ) = i.castSucc :=
  Fin.ext (Nat.mod_eq_of_lt (by omega))

theorem ofNat_succ (i : Fin n) : Fin.ofNat (n + 1) ((i : ℕ) + 1) = i.succ :=
  Fin.ext (Nat.mod_eq_of_lt (by omega))

theorem ofNat_val (i : Fin (n + 1)) : Fin.ofNat (n + 1) (i : ℕ) = i :=
  Fin.ext (Nat.mod_eq_of_lt i.2)

theorem ofNat_last : Fin.ofNat (n + 1) n = Fin.last n := Fin.ext (Nat.mod_eq_of_lt (by omega))

theorem lt_succ_of_strictMono (h : StrictMono fun i => a (v i)) :
    ∀ k < n, a (v (Fin.ofNat (n + 1) k)) < a (v (Fin.ofNat (n + 1) (k + 1))) := fun k hk => by
  have h1 := ofNat_castSucc ⟨k, hk⟩
  have h2 := ofNat_succ ⟨k, hk⟩
  simp only at h1 h2
  rw [h1, h2]
  exact h Fin.castSucc_lt_succ

theorem continuous_pathSection (a : V →ₗ[ℝ] ℝ) (v : Fin (n + 1) → V) :
    Continuous (pathSection a v) := continuous_polygonalPath _ _ _

/-- **The section of a path on the segments**: for `x = (1 - t) a (v i) + t a (v (i + 1))` with
`0 ≤ t ≤ 1` its value is `(1 - t) v i + t v (i + 1)`. -/
theorem pathSection_eq_lineMap (h : StrictMono fun i => a (v i)) (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    pathSection a v (AffineMap.lineMap (a (v i.castSucc)) (a (v i.succ)) t) =
      AffineMap.lineMap (v i.castSucc) (v i.succ) t := by
  have h0 := lt_succ_of_strictMono h
  have h1 := polygonalPath_eq (u := fun k => v (Fin.ofNat (n + 1) k)) h0 i.2
    (x := AffineMap.lineMap (a (v i.castSucc)) (a (v i.succ)) t)
  simp only [ofNat_castSucc, ofNat_succ] at h1
  have hlt : a (v i.castSucc) < a (v i.succ) := h Fin.castSucc_lt_succ
  have hx : AffineMap.lineMap (a (v i.castSucc)) (a (v i.succ)) t ∈
      Icc (a (v i.castSucc)) (a (v i.succ)) := by
    rw [← segment_eq_Icc hlt.le, segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  rw [pathSection, h1 hx, AffineMap.lineMap_apply, AffineMap.lineMap_apply, vsub_eq_sub,
    vadd_eq_add, vadd_eq_add, vsub_eq_sub, smul_eq_mul, add_sub_cancel_right, mul_div_assoc,
    div_self (by linarith : a (v i.succ) - a (v i.castSucc) ≠ 0), mul_one, add_comm]

/-- The section of a path passes through its points. -/
theorem pathSection_apply (h : StrictMono fun i => a (v i)) (i : Fin (n + 1)) :
    pathSection a v (a (v i)) = v i := by
  have h1 := polygonalPath_apply (u := fun k => v (Fin.ofNat (n + 1) k)) (lt_succ_of_strictMono h)
    (Nat.lt_succ_iff.1 i.2)
  simp only [ofNat_val] at h1
  exact h1

/-- Every point of the section lies on a segment between consecutive points of the path. -/
theorem exists_pathSection_mem_segment (h : StrictMono fun i => a (v i)) {x : ℝ}
    (hx : x ∈ Icc (a (v 0)) (a (v (Fin.last n)))) :
    a (pathSection a v x) = x ∧ (pathSection a v x = v 0 ∨
      ∃ i : Fin n, pathSection a v x ∈ segment ℝ (v i.castSucc) (v i.succ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : x = a (v 0) := le_antisymm hx.2 hx.1
    subst h0
    rw [pathSection_apply h]
    exact ⟨rfl, Or.inl rfl⟩
  · have h0 : Fin.ofNat (n + 1) 0 = 0 := rfl
    have hx' : x ∈ Icc (a (v (Fin.ofNat (n + 1) 0))) (a (v (Fin.ofNat (n + 1) n))) := by
      rwa [ofNat_last, h0]
    obtain ⟨k, hk, hxk⟩ := exists_mem_Icc (a := a) (u := fun k => v (Fin.ofNat (n + 1) k)) hn hx'
    have h1 := apply_polygonalPath_mem (u := fun k => v (Fin.ofNat (n + 1) k))
      (lt_succ_of_strictMono h) hk hxk
    refine ⟨h1.1, Or.inr ⟨⟨k, hk⟩, ?_⟩⟩
    have h2 := ofNat_castSucc ⟨k, hk⟩
    have h3 := ofNat_succ ⟨k, hk⟩
    simp only at h2 h3
    rw [← h2, ← h3]
    exact h1.2

/-- The projection of `P` is the interval between the values at the ends of the path. -/
theorem IsIncreasingPath.image_eq (hP : Convex ℝ P) (h : IsIncreasingPath P a v) :
    a '' P = Icc (a (v 0)) (a (v (Fin.last n))) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨h.isMinOn hy, h.isMaxOn hy⟩
  · exact (hP.linear_image a).ordConnected.out ⟨_, h.mem 0, rfl⟩ ⟨_, h.mem _, rfl⟩

/-- **Every path gives a section** of the projection. -/
theorem IsIncreasingPath.isSection (hP : Convex ℝ P) (h : IsIncreasingPath P a v) :
    IsSection P a (pathSection a v) where
  continuousOn := (continuous_pathSection a v).continuousOn
  mem hx := by
    rw [h.image_eq hP] at hx
    rcases (exists_pathSection_mem_segment h.strictMono hx).2 with h1 | ⟨i, h1⟩
    · exact h1 ▸ h.mem 0
    · exact hP.segment_subset (h.mem _) (h.mem _) h1
  map_eq hx := by
    rw [h.image_eq hP] at hx
    exact (exists_pathSection_mem_segment h.strictMono hx).1

/-- The point of a path in the monotone path polytope. -/
noncomputable def pathPoint (a : V →ₗ[ℝ] ℝ) (v : Fin (n + 1) → V) : V :=
  (a (v (Fin.last n)) - a (v 0))⁻¹ •
    ∑ i : Fin n, (a (v i.succ) - a (v i.castSucc)) • (1 / 2 : ℝ) • (v i.castSucc + v i.succ)

/-- **The average of the section of a path** is the sum of the midpoints of the segments, weighted
by the lengths of their projections, divided by the length of the projection of `P`. -/
theorem IsIncreasingPath.setAverage_pathSection [CompleteSpace V] (hP : Convex ℝ P)
    (h : IsIncreasingPath P a v) :
    ⨍ x in a '' P, pathSection a v x = pathPoint a v := by
  have hle : a (v 0) ≤ a (v (Fin.last n)) := h.isMinOn (h.mem _)
  have h1 := integral_polygonalPath (u := fun k => v (Fin.ofNat (n + 1) k))
    (lt_succ_of_strictMono h.strictMono)
  have h0 : Fin.ofNat (n + 1) 0 = 0 := rfl
  rw [ofNat_last, h0, intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc] at h1
  rw [h.image_eq hP, setAverage_eq, Real.volume_real_Icc_of_le hle, pathPoint]
  congr 1
  rw [Finset.sum_range] at h1
  simp only [ofNat_castSucc, ofNat_succ] at h1
  exact h1

/-- The point of a path belongs to the monotone path polytope. -/
theorem IsIncreasingPath.pathPoint_mem [CompleteSpace V] (hP : Convex ℝ P)
    (h : IsIncreasingPath P a v) :
    pathPoint a v ∈ fiberPolytope volume P a :=
  ⟨_, h.isSection hP, h.setAverage_pathSection hP⟩

/-- A **monotone edge path** on `P`: the points are vertices of `P`, consecutive points are joined
by an edge of `P`, and `a` increases strictly from its minimum on `P` to its maximum on `P`. -/
structure IsMonotoneEdgePath (P : Set V) (a : V →ₗ[ℝ] ℝ) (v : Fin (n + 1) → V) : Prop extends
    IsIncreasingPath P a v where
  mem_extremePoints : ∀ i, v i ∈ P.extremePoints ℝ
  isFace_segment : ∀ i : Fin n, IsFace P (segment ℝ (v i.castSucc) (v i.succ))

/-- A path is **coherent** if some linear functional has its unique minimum on every fiber of the
projection at the point of the path. -/
def IsCoherentPath (P : Set V) (a : V →ₗ[ℝ] ℝ) (v : Fin (n + 1) → V) : Prop :=
  ∃ c : V →ₗ[ℝ] ℝ, ∀ y ∈ P, c y ≤ c (pathSection a v (a y)) → y = pathSection a v (a y)

theorem IsIncreasingPath.isCoherentSection (hP : Convex ℝ P) (h : IsIncreasingPath P a v)
    (hc : IsCoherentPath P a v) : IsCoherentSection P a (pathSection a v) :=
  ⟨h.isSection hP, hc⟩

end TopComb.FiberPolytopes
