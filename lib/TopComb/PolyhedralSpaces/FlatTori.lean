module

public import TopComb.MetricGluing.PointwiseLipschitz
public import TopComb.MetricGluing.Translations
public import TopComb.PolyhedralSpaces.Simplices

/-!
# Flat tori are polyhedral spaces

The flat torus `ℝⁿ / ℤⁿ` is glued from `3ⁿ` cubes with sides of length `1 / 3`. The intersection of
two cubes is empty or a common face. For fewer cubes in a row this does not hold.

* `gridAtlas ι`: the atlas of the `3ⁿ` cubes.
* `exists_isPolyhedral_gridAtlas`: the cubes intersect in faces.
* `isGlued_gridAtlas`: the metric of the flat torus is the glued metric.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercise 3.2.2.
-/

@[expose] public section

open Set Filter Real TauCeti TopComb.LengthStructures TopComb.MetricGluing
open scoped ENNReal Topology

namespace TopComb.PolyhedralSpaces

variable {ι : Type*} [Fintype ι]

variable (ι) in
/-- The cube `[0, 1 / 3]ⁿ`. -/
def gridCube : Set (EuclideanSpace ℝ ι) := {p | ∀ k, p k ∈ Icc (0 : ℝ) (1 / 3)}

/-- The vertex of the grid with the numbers `a k` in units of `1 / 3`. -/
noncomputable def gridVertex (a : ι → Fin 3) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun k => ((a k : ℕ) : ℝ) / 3

omit [Fintype ι] in
theorem gridVertex_apply (a : ι → Fin 3) (k : ι) : gridVertex a k = ((a k : ℕ) : ℝ) / 3 := rfl

omit [Fintype ι] in
theorem flatTorus_mk_eq_iff {x y : EuclideanSpace ℝ ι} :
    (x : FlatTorus ι) = y ↔ ∀ k, ∃ n : ℤ, (n : ℝ) = y k - x k := by
  rw [QuotientAddGroup.eq, mem_integerVectors]
  refine forall_congr' fun k => exists_congr fun n => ?_
  rw [PiLp.add_apply, PiLp.neg_apply, neg_add_eq_sub]

/-- Points of the grid cubes with the same image in the torus: in each coordinate the two cubes are
equal and the points are equal, or the cubes are neighbours and the points are opposite ends. -/
theorem grid_eq_iff {i j : Fin 3} {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) (1 / 3))
    (hq : q ∈ Icc (0 : ℝ) (1 / 3)) :
    (∃ n : ℤ, (n : ℝ) = (q + ((j : ℕ) : ℝ) / 3) - (p + ((i : ℕ) : ℝ) / 3)) ↔
      (i = j ∧ p = q) ∨ (j = i + 1 ∧ p = 1 / 3 ∧ q = 0) ∨ (i = j + 1 ∧ p = 0 ∧ q = 1 / 3) := by
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨hq0, hq1⟩ := hq
  constructor
  · rintro ⟨n, hn⟩
    have h1 : -2 < n := by
      have : (-2 : ℝ) < n := by
        fin_cases i <;> fin_cases j <;> norm_num at hn ⊢ <;> linarith
      exact_mod_cast this
    have h2 : n < 2 := by
      have : (n : ℝ) < 2 := by
        fin_cases i <;> fin_cases j <;> norm_num at hn ⊢ <;> linarith
      exact_mod_cast this
    obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by lia
    all_goals
      fin_cases i <;> fin_cases j <;> norm_num at hn ⊢ <;> first
        | linarith
        | (constructor <;> linarith)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨0, by simp⟩
    · fin_cases i
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
    · fin_cases j
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩

omit [Fintype ι] in
theorem mk_add_gridVertex_eq_iff {a b : ι → Fin 3} {p q : EuclideanSpace ℝ ι}
    (hp : p ∈ gridCube ι) (hq : q ∈ gridCube ι) :
    ((p + gridVertex a : EuclideanSpace ℝ ι) : FlatTorus ι) =
        ((q + gridVertex b : EuclideanSpace ℝ ι) : FlatTorus ι) ↔
      ∀ k, (a k = b k ∧ p k = q k) ∨ (b k = a k + 1 ∧ p k = 1 / 3 ∧ q k = 0) ∨
        (a k = b k + 1 ∧ p k = 0 ∧ q k = 1 / 3) := by
  rw [flatTorus_mk_eq_iff]
  exact forall_congr' fun k => grid_eq_iff (hp k) (hq k)

/-- Every real number has the form `m + i / 3 + s` with an integer `m`, `i ∈ {0, 1, 2}` and
`0 ≤ s ≤ 1 / 3`. All numbers near to it on one side have this form with the same `m` and `i`. -/
theorem exists_grid_of_floor (n : ℤ) :
    ∃ (m : ℤ) (i : Fin 3), (n : ℝ) / 3 = m + ((i : ℕ) : ℝ) / 3 := by
  have h1 := Int.emod_nonneg n (show (3 : ℤ) ≠ 0 by decide)
  have h2 := Int.emod_lt_of_pos n (show (0 : ℤ) < 3 by decide)
  refine ⟨n / 3, ⟨(n % 3).toNat, by lia⟩, ?_⟩
  have h3 : (n : ℝ) = 3 * ((n / 3 : ℤ) : ℝ) + ((n % 3 : ℤ) : ℝ) := by
    exact_mod_cast (Int.mul_ediv_add_emod n 3).symm
  have h4 : (((n % 3).toNat : ℕ) : ℝ) = ((n % 3 : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h1
  change (n : ℝ) / 3 = _ + (((n % 3).toNat : ℕ) : ℝ) / 3
  rw [h4, h3]
  ring

/-- If the coordinates of `x` and `y` lie in the same intervals `[n / 3, (n + 1) / 3]`, then the
images of `x` and `y` in the torus lie in the same cube, with the same distance. -/
theorem exists_gridCube {x y : EuclideanSpace ℝ ι}
    (h : ∀ k, ∃ n : ℤ, x k ∈ Icc ((n : ℝ) / 3) (n / 3 + 1 / 3) ∧
      y k ∈ Icc ((n : ℝ) / 3) (n / 3 + 1 / 3)) :
    ∃ (a : ι → Fin 3) (p q : EuclideanSpace ℝ ι), p ∈ gridCube ι ∧ q ∈ gridCube ι ∧
      ((p + gridVertex a : EuclideanSpace ℝ ι) : FlatTorus ι) = x ∧
      ((q + gridVertex a : EuclideanSpace ℝ ι) : FlatTorus ι) = y ∧ dist p q = dist x y := by
  choose n hx hy using h
  choose m a ha using fun k => exists_grid_of_floor (n k)
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 fun k => (n k : ℝ) / 3
  have hv (k : ι) : v k = (n k : ℝ) / 3 := rfl
  refine ⟨a, x - v, y - v, fun k => ?_, fun k => ?_, ?_, ?_, dist_sub_right x y v⟩
  · rw [PiLp.sub_apply, hv]
    constructor <;> linarith [(hx k).1, (hx k).2]
  · rw [PiLp.sub_apply, hv]
    constructor <;> linarith [(hy k).1, (hy k).2]
  · refine flatTorus_mk_eq_iff.2 fun k => ⟨m k, ?_⟩
    rw [PiLp.add_apply, PiLp.sub_apply, hv, gridVertex_apply, ha]
    ring
  · refine flatTorus_mk_eq_iff.2 fun k => ⟨m k, ?_⟩
    rw [PiLp.add_apply, PiLp.sub_apply, hv, gridVertex_apply, ha]
    ring

/-- Near each number `s` every number lies in an interval `[n / 3, (n + 1) / 3]` that contains
`s`. -/
theorem eventually_exists_mem_Icc (s : ℝ) : ∀ᶠ t in 𝓝 s, ∃ n : ℤ,
    s ∈ Icc ((n : ℝ) / 3) (n / 3 + 1 / 3) ∧ t ∈ Icc ((n : ℝ) / 3) (n / 3 + 1 / 3) := by
  have h1 := Int.floor_le (3 * s)
  have h2 := Int.lt_floor_add_one (3 * s)
  rcases h1.eq_or_lt with h | h
  · filter_upwards [Ioo_mem_nhds (show s - 1 / 3 < s by linarith)
      (show s < s + 1 / 3 by linarith)] with t ht
    rcases le_total s t with hst | hst
    · refine ⟨⌊3 * s⌋, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [ht.1, ht.2]
    · refine ⟨⌊3 * s⌋ - 1, ⟨?_, ?_⟩, ?_, ?_⟩ <;> push_cast <;> linarith [ht.1, ht.2]
  · filter_upwards [Ioo_mem_nhds (show (⌊3 * s⌋ : ℝ) / 3 < s by linarith)
      (show s < (⌊3 * s⌋ : ℝ) / 3 + 1 / 3 by linarith)] with t ht
    exact ⟨⌊3 * s⌋, ⟨by linarith, by linarith⟩, ht.1.le, ht.2.le⟩

variable (ι) in
/-- The **flat torus as a space glued from cubes**: the `3ⁿ` cubes with sides of length `1 / 3`. -/
noncomputable def gridAtlas : CellAtlas (FlatTorus ι) (fun _ : Unit => gridCube ι)
    (fun _ => ι → Fin 3) where
  chart a p := ((p.1 + gridVertex a : EuclideanSpace ℝ ι) : FlatTorus ι)
  exists_chart_eq x := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨a, p, -, hp, -, h, -⟩ := exists_gridCube (x := x) (y := x) fun k =>
      (eventually_exists_mem_Icc (x k)).self_of_nhds
    exact ⟨(), a, ⟨p, hp⟩, h⟩
  dist_eq {_ _ a b p p' q q'} h h' := by
    rw [mk_add_gridVertex_eq_iff p.2 q.2] at h
    rw [mk_add_gridVertex_eq_iff p'.2 q'.2] at h'
    change dist p.1 p'.1 = dist q.1 q'.1
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rcases h k with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      rcases h' k with ⟨h1', h2'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
    · rw [h2, h2']
    · exact absurd (h1' ▸ h1) (by simp)
    · exact absurd (h1' ▸ h1) (by simp)
    · exact absurd (h1' ▸ h1) (by simp)
    · rw [h2, h2', h3, h3', dist_self, dist_self]
    · exact absurd (h1' ▸ h1) (by generalize b k = z; revert z; decide)
    · exact absurd (h1' ▸ h1) (by simp)
    · exact absurd (h1' ▸ h1) (by generalize a k = z; revert z; decide)
    · rw [h2, h2', h3, h3', dist_self, dist_self]

theorem mem_overlap_gridAtlas_iff {a b : ι → Fin 3} {p : EuclideanSpace ℝ ι} :
    p ∈ (gridAtlas ι).overlap (s := ()) (t := ()) a b ↔ p ∈ gridCube ι ∧
      (∀ k, b k = a k + 1 → p k = 1 / 3) ∧ ∀ k, a k = b k + 1 → p k = 0 := by
  constructor
  · rintro ⟨x, ⟨hp, rfl⟩, q, ⟨hq, h⟩⟩
    have h := (mk_add_gridVertex_eq_iff hp hq).1 h.symm
    refine ⟨hp, fun k hk => ?_, fun k hk => ?_⟩ <;>
      rcases h k with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact absurd (h1 ▸ hk) (by simp)
    · exact h2
    · exact absurd (h1 ▸ hk) (by generalize b k = z; revert z; decide)
    · exact absurd (h1 ▸ hk) (by simp)
    · exact absurd (h1 ▸ hk) (by generalize a k = z; revert z; decide)
    · exact h2
  · rintro ⟨hp, h1, h2⟩
    have hcases (i j : Fin 3) : i = j ∨ j = i + 1 ∨ i = j + 1 := by revert i j; decide
    have hq (k : ι) : ∃ s ∈ Icc (0 : ℝ) (1 / 3), (a k = b k ∧ p k = s) ∨
        (b k = a k + 1 ∧ p k = 1 / 3 ∧ s = 0) ∨ (a k = b k + 1 ∧ p k = 0 ∧ s = 1 / 3) := by
      rcases hcases (a k) (b k) with h | h | h
      · exact ⟨p k, hp k, .inl ⟨h, rfl⟩⟩
      · exact ⟨0, by norm_num, .inr (.inl ⟨h, h1 k h, rfl⟩)⟩
      · exact ⟨1 / 3, by norm_num, .inr (.inr ⟨h, h2 k h, rfl⟩)⟩
    choose q hq hpq using hq
    have hq' : (WithLp.toLp 2 q : EuclideanSpace ℝ ι) ∈ gridCube ι := hq
    exact ⟨_, ⟨hp, rfl⟩, _, hq', ((mk_add_gridVertex_eq_iff hp hq').2 hpq).symm⟩

/-- **The flat torus is a polyhedral space** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 3.2.2): two of the cubes intersect in a common face or not at all. -/
theorem exists_isPolyhedral_gridAtlas : ∃ H, (gridAtlas ι).IsPolyhedral 0 H := by
  classical
  let f (k : ι) : EuclideanSpace ℝ ι →ᵃ[ℝ] ℝ :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ ι →L[ℝ] ℝ).toLinearMap.toAffineMap
  have hf (k : ι) (p : EuclideanSpace ℝ ι) : f k p = p k := rfl
  let g (k : ι) : EuclideanSpace ℝ ι →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ (1 / 3 : ℝ) - f k
  have hg (k : ι) (p : EuclideanSpace ℝ ι) : g k p = 1 / 3 - p k := rfl
  have hf0 (k : ι) : (f k).linear ≠ 0 := fun h => by
    have := LinearMap.congr_fun h (EuclideanSpace.single k 1)
    simp [f] at this
  have hg0 (k : ι) : (g k).linear ≠ 0 := fun h => by
    have := LinearMap.congr_fun h (EuclideanSpace.single k 1)
    simp [g, f] at this
  choose c d hcd using fun k => exists_halfSpace_eq (f k) (hf0 k)
  choose c' d' hcd' using fun k => exists_halfSpace_eq (g k) (hg0 k)
  let H : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    range (fun k => (c k, d k)) ∪ range fun k => (c' k, d' k)
  have hH : gridCube ι = polyhedron H := by
    ext p
    simp only [mem_polyhedron, H, mem_union, or_imp, forall_and, forall_mem_range]
    simp only [(hcd _ _).1, (hcd' _ _).1, hf, hg, sub_nonneg]
    exact ⟨fun h => ⟨fun k => (h k).1, fun k => (h k).2⟩, fun h k => ⟨h.1 k, h.2 k⟩⟩
  have hc : IsCompact (gridCube ι) := by
    have h : gridCube ι =
        (EuclideanSpace.equiv ι ℝ) ⁻¹' (Set.pi univ fun _ => Icc 0 (1 / 3)) := by
      ext p
      exact ⟨fun h k _ => h k, fun h k => h k (mem_univ k)⟩
    rw [h]
    exact (EuclideanSpace.equiv ι ℝ).toHomeomorph.isCompact_preimage.2
      (isCompact_univ_pi fun _ => isCompact_Icc)
  refine ⟨fun _ => H, fun _ => hH, fun _ => (finite_range _).union (finite_range _), fun _ => hc,
    fun _ p _ q _ => by simpa using pi_pos, fun {_ _} a b => .inr
      ⟨(fun k => (c' k, d' k)) '' {k | b k = a k + 1} ∪
        (fun k => (c k, d k)) '' {k | a k = b k + 1},
        ?_, ?_⟩⟩
  · exact union_subset ((image_subset_range _ _).trans subset_union_right)
      ((image_subset_range _ _).trans subset_union_left)
  · ext p
    refine mem_overlap_gridAtlas_iff.trans ?_
    rw [face, ← hH]
    refine and_congr_right fun _ => ?_
    simp only [mem_union, or_imp, forall_and, forall_mem_image]
    refine and_congr (forall₂_congr fun k _ => ?_) (forall₂_congr fun k _ => ?_)
    · rw [(hcd' k p).2, hg, sub_eq_zero, eq_comm]
    · rw [(hcd k p).2, hf]

/-- **The metric of the flat torus is the metric glued from the cubes.** -/
theorem isGlued_gridAtlas : (gridAtlas ι).IsGlued := by
  intro x y
  refine le_antisymm ?_ ?_
  · -- the images of the cubes under the projection to the torus are not larger
    refine le_familyEDist (d := fun x y => edist x y) (fun _ => edist_self _)
      (fun _ _ => edist_comm _ _) (fun _ _ _ => edist_triangle _ _ _) (fun i p q => ?_) x y
    change edist ((p.1 + gridVertex i.2 : EuclideanSpace ℝ ι) : FlatTorus ι)
      ((q.1 + gridVertex i.2 : EuclideanSpace ℝ ι) : FlatTorus ι) ≤ edist p.1 q.1
    rw [← edist_add_right p.1 q.1 (gridVertex i.2), edist_dist, edist_dist, dist_eq_norm,
      dist_eq_norm, ← QuotientAddGroup.mk_sub]
    exact ENNReal.ofReal_le_ofReal (QuotientAddGroup.norm_mk_le_norm)
  · -- the map from Euclidean space to the glued space does not increase distances
    let G : EuclideanSpace ℝ ι → (gridAtlas ι).Space := fun z =>
      toChainSpace _ (z : FlatTorus ι)
    have hG : LipschitzWith 1 G := by
      refine lipschitzWith_of_eventually one_ne_zero fun z => ?_
      have h1 : ∀ᶠ w in 𝓝 z, ∀ k, ∃ n : ℤ, z k ∈ Icc ((n : ℝ) / 3) (n / 3 + 1 / 3) ∧
          w k ∈ Icc ((n : ℝ) / 3) (n / 3 + 1 / 3) := by
        refine eventually_all.2 fun k => ?_
        have hk : Tendsto (fun w : EuclideanSpace ℝ ι => w k) (𝓝 z) (𝓝 (z k)) :=
          (by fun_prop : Continuous fun w : EuclideanSpace ℝ ι => w k).tendsto z
        exact hk.eventually (eventually_exists_mem_Icc (z k))
      filter_upwards [h1] with w hw
      obtain ⟨a, p, q, hp, hq, hpz, hqw, hd⟩ := exists_gridCube hw
      rw [ENNReal.coe_one, one_mul, edist_dist z w, ← hd, ← edist_dist]
      change familyEDist (gridAtlas ι).charts (z : FlatTorus ι) (w : FlatTorus ι) ≤ _
      rw [← hpz, ← hqw]
      exact familyEDist_map_le (gridAtlas ι).charts ⟨(), a⟩ ⟨p, hp⟩ ⟨q, hq⟩
    refine le_of_forall_gt fun ρ hρ => ?_
    rw [edist_dist, dist_eq_norm] at hρ
    have hρ0 : ENNReal.ofReal ‖x - y‖ < min ρ (ENNReal.ofReal (‖x - y‖ + 1)) :=
      lt_min hρ ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one _))
    have hfin : min ρ (ENNReal.ofReal (‖x - y‖ + 1)) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
    obtain ⟨v, hv, hvr⟩ := QuotientAddGroup.norm_lt_iff.1
      ((ENNReal.ofReal_lt_iff_lt_toReal (norm_nonneg _) hfin).1 hρ0)
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hx : ((z + v : EuclideanSpace ℝ ι) : FlatTorus ι) = x := by
      rw [QuotientAddGroup.mk_add, hv]
      abel
    have h2 := hG (z + v) z
    rw [ENNReal.coe_one, one_mul, edist_dist, dist_self_add_left] at h2
    rw [← hx]
    refine lt_of_le_of_lt h2 (lt_of_lt_of_le ?_ (min_le_left ρ (ENNReal.ofReal (‖x - z‖ + 1))))
    exact (ENNReal.ofReal_lt_iff_lt_toReal (norm_nonneg _) hfin).2 hvr

end TopComb.PolyhedralSpaces
