module

public import TopComb.Convex.JungExtension
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# The smallest ball that contains a given set is determined by few points

Let `S` be a nonempty compact set in a Euclidean space of dimension `n`, `R` its circumradius and
`c` its circumcenter, so that the ball of radius `R` around `c` is the smallest ball that contains
`S`. H. W. E. Jung (*Über den kleinsten Kreis, der eine ebene Figur einschließt*, J. Reine Angew.
Math. 137 (1910), 310–313, Problem I) constructs the smallest circle around finitely many points of
the plane:

* on the circle there are two of the points that are the ends of a diameter, or three of the points
  that form an acute triangle;
* solve the problem for any three of the points; the largest circle that is obtained in this way is
  the smallest circle for the whole set.

For two points the smallest circle has their segment as a diameter. For three points with an obtuse
or right angle it has the longest side as a diameter, and for an acute triangle it is the
circumcircle.

## Main results

* `TopComb.Jung.isCircumcenter_of_mem_convexHull`: a ball that contains `S` is the smallest one if
  its center lies in the convex hull of the points of `S` on its boundary.
* `TopComb.Jung.exists_card_le_isCircumcenter`: some `n + 1` or fewer points of `S` on the boundary
  have the same smallest ball as `S`.
* `TopComb.Jung.isGreatest_circumradius_card_eq` and `TopComb.Jung.isCircumcenter_iff_of_card_eq`:
  the largest of the smallest balls of the subsets with `n + 1` points is the smallest ball of `S`.
* `TopComb.Jung.exists_diameter_or_acute_triangle`: in the plane, the two points or three points on
  the smallest circle.
* `TopComb.Jung.isCircumcenter_pair`, `TopComb.Jung.isCircumcenter_triple_of_pi_div_two_le_angle`,
  `TopComb.Jung.dist_eq_circumradius_of_acute`: the smallest circles for two and three points.
-/

@[expose] public section

open Bornology Metric Set Finset Module
open scoped InnerProductSpace RealInnerProductSpace EuclideanGeometry

namespace TopComb.Jung

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If the center `c` of a ball of radius `R` lies in the convex hull of points on its boundary,
then every ball that contains these points has radius at least `R`. -/
theorem exists_le_dist_of_mem_convexHull {T : Set E} {c : E} {R : ℝ} (hT : ∀ x ∈ T, dist x c = R)
    (hc : c ∈ convexHull ℝ T) (m : E) : ∃ x ∈ T, R ≤ dist x m := by
  by_contra! h
  have h1 : convexHull ℝ T ⊆ {x | ⟪m - c, c⟫ < ⟪m - c, x⟫} := by
    refine convexHull_min (fun x hx ↦ ?_)
      (convex_halfSpace_gt (innerₗ E (m - c)).isLinear _)
    have h2 := h x hx
    have h3 : dist x m ^ 2 < dist x c ^ 2 := by
      rw [hT x hx]
      exact pow_lt_pow_left₀ h2 dist_nonneg two_ne_zero
    rw [dist_eq_norm, dist_eq_norm, show x - m = (x - c) - (m - c) by abel, norm_sub_sq_real] at h3
    have h4 : ⟪x - c, m - c⟫ = ⟪m - c, x⟫ - ⟪m - c, c⟫ := by rw [real_inner_comm, inner_sub_right]
    change ⟪m - c, c⟫ < ⟪m - c, x⟫
    nlinarith [sq_nonneg ‖m - c‖]
  have h2 : ⟪m - c, c⟫ < ⟪m - c, c⟫ := h1 hc
  exact lt_irrefl _ h2

/-- A ball of radius `R` around `c` that contains `S` is the smallest one if `c` lies in the convex
hull of the points of `S` on its boundary. -/
theorem isCircumcenter_of_mem_convexHull {S : Set E} {c : E} {R : ℝ} (hS : ∀ x ∈ S, dist x c ≤ R)
    (hc : c ∈ convexHull ℝ {x ∈ S | dist x c = R}) :
    IsCircumcenter S c ∧ circumradius S = R := by
  have hb : IsBounded S := isBounded_closedBall.subset hS
  have h1 (m : E) : R ≤ radiusAt S m := by
    obtain ⟨x, hx, hxm⟩ := exists_le_dist_of_mem_convexHull
      (T := {x ∈ S | dist x c = R}) (fun x hx ↦ hx.2) hc m
    exact hxm.trans (dist_le_radiusAt hb hx.1 m)
  have hR : 0 ≤ R := by
    obtain ⟨x, hx, -⟩ := exists_le_dist_of_mem_convexHull
      (T := {x ∈ S | dist x c = R}) (fun x hx ↦ hx.2) hc c
    exact dist_nonneg.trans_eq hx.2
  have h2 : radiusAt S c = R := (radiusAt_le hR hS).antisymm (h1 c)
  have h3 : IsCircumcenter S c := .of_isMinOn fun m ↦ h2.trans_le (h1 m)
  exact ⟨h3, h3.symm.trans h2⟩

section Pairs

/-- The smallest ball that contains two points has their segment as a diameter. -/
theorem isCircumcenter_pair (x y : E) :
    IsCircumcenter {x, y} (midpoint ℝ x y) ∧ circumradius {x, y} = dist x y / 2 := by
  have h1 : dist x (midpoint ℝ x y) = dist x y / 2 := by
    rw [dist_left_midpoint (𝕜 := ℝ), Real.norm_ofNat]; ring
  have h2 : dist y (midpoint ℝ x y) = dist x y / 2 := by
    rw [dist_right_midpoint (𝕜 := ℝ), Real.norm_ofNat]; ring
  refine isCircumcenter_of_mem_convexHull ?_ ?_
  · rintro _ (rfl | rfl)
    · exact h1.le
    · exact h2.le
  · have h3 : {z ∈ ({x, y} : Set E) | dist z (midpoint ℝ x y) = dist x y / 2} = {x, y} := by
      refine Set.Subset.antisymm (fun z hz ↦ hz.1) ?_
      rintro _ (rfl | rfl)
      · exact ⟨Or.inl rfl, h1⟩
      · exact ⟨Or.inr rfl, h2⟩
    rw [h3, convexHull_pair]
    exact midpoint_mem_segment x y

private theorem angle_lt_pi_div_two_iff {x y z : E} :
    ∠ x y z < Real.pi / 2 ↔ 0 < ⟪x - y, z - y⟫ := by
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle, Real.arccos_lt_pi_div_two, vsub_eq_sub,
    vsub_eq_sub]
  constructor
  · intro h
    by_contra! h1
    exact absurd h (not_lt.2 (div_nonpos_of_nonpos_of_nonneg h1 (by positivity)))
  · intro h
    have h1 : x - y ≠ 0 := fun h1 ↦ by simp [h1] at h
    have h2 : z - y ≠ 0 := fun h1 ↦ by simp [h1] at h
    positivity

private theorem inner_sub_sub_eq (x y z : E) :
    ⟪x - y, z - y⟫ = dist y (midpoint ℝ x z) ^ 2 - (dist x z / 2) ^ 2 := by
  have h1 : y - midpoint ℝ x z = -((1 / 2 : ℝ) • ((x - y) + (z - y))) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  have h2 : ‖x - z‖ = ‖(x - y) - (z - y)‖ := by congr 1; abel
  generalize x - y = p at *
  generalize z - y = q at *
  rw [dist_eq_norm, dist_eq_norm, h1, h2, norm_neg, norm_smul, mul_pow, div_pow,
    norm_add_sq_real, norm_sub_sq_real, Real.norm_of_nonneg (by norm_num)]
  ring

/-- For three points with a right or obtuse angle at `y` the smallest ball has the opposite side as
a diameter. -/
theorem isCircumcenter_triple_of_pi_div_two_le_angle {x y z : E} (h : Real.pi / 2 ≤ ∠ x y z) :
    IsCircumcenter {x, y, z} (midpoint ℝ x z) ∧ circumradius {x, y, z} = dist x z / 2 := by
  have h1 : dist x (midpoint ℝ x z) = dist x z / 2 := by
    rw [dist_left_midpoint (𝕜 := ℝ), Real.norm_ofNat]; ring
  have h2 : dist z (midpoint ℝ x z) = dist x z / 2 := by
    rw [dist_right_midpoint (𝕜 := ℝ), Real.norm_ofNat]; ring
  have h3 : dist y (midpoint ℝ x z) ≤ dist x z / 2 := by
    have h4 := mt angle_lt_pi_div_two_iff.2 (not_lt.2 h)
    rw [inner_sub_sub_eq, not_lt, sub_nonpos] at h4
    exact le_of_sq_le_sq h4 (by positivity)
  refine isCircumcenter_of_mem_convexHull ?_ ?_
  · rintro _ (rfl | rfl | rfl)
    · exact h1.le
    · exact h3
    · exact h2.le
  · refine convexHull_mono (s := {x, z}) ?_ (by
      rw [convexHull_pair]; exact midpoint_mem_segment x z)
    rintro _ (rfl | rfl)
    · exact ⟨by simp, h1⟩
    · exact ⟨by simp, h2⟩

/-- A point of a segment that is equidistant from the ends is the midpoint. -/
theorem eq_midpoint_of_mem_segment_of_dist_eq {x z c : E} (hc : c ∈ segment ℝ x z)
    (h : dist x c = dist z c) : c = midpoint ℝ x z := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hc
  have h1 : dist x (a • x + b • z) = b * dist x z := by
    rw [dist_eq_norm, dist_eq_norm, show x - (a • x + b • z) = b • (x - z) by
      rw [show a = 1 - b by linarith]; module, norm_smul, Real.norm_of_nonneg hb]
  have h2 : dist z (a • x + b • z) = a * dist x z := by
    rw [dist_eq_norm, dist_eq_norm, show z - (a • x + b • z) = -(a • (x - z)) by
      rw [show b = 1 - a by linarith]; module, norm_neg, norm_smul, Real.norm_of_nonneg ha]
  rcases eq_or_ne x z with rfl | hxz
  · rw [midpoint_self, ← add_smul, hab, one_smul]
  · have h4 : a = b := (mul_right_cancel₀ (dist_ne_zero.2 hxz) (h1.symm.trans (h.trans h2))).symm
    rw [midpoint_eq_smul_add, invOf_eq_inv, ← h4, show a = 2⁻¹ by rw [← h4] at hab; linarith,
      smul_add]

/-- Let `x`, `y`, `z` be points on a sphere whose center is an affine combination of them in which
`y` has a positive coefficient. Then the triangle has an acute angle at `y`, if `y ≠ x` and
`y ≠ z`. -/
private theorem angle_lt_of_combination {x y z c : E} {R u v w : ℝ} (hv : 0 < v)
    (huvw : u + v + w = 1) (hc : u • x + v • y + w • z = c) (hx : dist x c = R)
    (hy : dist y c = R) (hz : dist z c = R) (hyx : y ≠ x) (hyz : y ≠ z) :
    ∠ x y z < Real.pi / 2 := by
  rw [angle_lt_pi_div_two_iff]
  obtain ⟨X, hX⟩ : ∃ X, X = x - c := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = y - c := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = z - c := ⟨_, rfl⟩
  rw [dist_eq_norm, ← hX] at hx
  rw [dist_eq_norm, ← hY] at hy
  rw [dist_eq_norm, ← hZ] at hz
  have h0 : v • Y = -(u • X + w • Z) := by
    have h : u • X + v • Y + w • Z = u • x + v • y + w • z - (u + v + w) • c := by
      rw [hX, hY, hZ]; module
    rw [hc, huvw, one_smul, sub_self] at h
    rw [← sub_eq_zero, ← h]
    abel
  rw [show x - y = X - Y by rw [hX, hY]; abel, show z - y = Z - Y by rw [hZ, hY]; abel]
  have hXX : ⟪X, X⟫ = R ^ 2 := by rw [real_inner_self_eq_norm_sq, hx]
  have hYY : ⟪Y, Y⟫ = R ^ 2 := by rw [real_inner_self_eq_norm_sq, hy]
  have hZZ : ⟪Z, Z⟫ = R ^ 2 := by rw [real_inner_self_eq_norm_sq, hz]
  have h1 : v * ⟪Y, X⟫ = -(u * R ^ 2 + w * ⟪X, Z⟫) := by
    rw [← real_inner_smul_left, h0, inner_neg_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hXX, real_inner_comm X Z]
  have h2 : v * ⟪Y, Z⟫ = -(u * ⟪X, Z⟫ + w * R ^ 2) := by
    rw [← real_inner_smul_left, h0, inner_neg_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hZZ]
  have h3 : v * ⟪X - Y, Z - Y⟫ = ‖X + Z‖ ^ 2 / 2 := by
    rw [norm_add_sq_real, hx, hz, inner_sub_left, inner_sub_right, inner_sub_right, hYY,
      real_inner_comm Y X]
    rw [show v = 1 - u - w by linarith] at h1 h2 ⊢
    linear_combination -h1 - h2
  have h4 : X + Z ≠ 0 := fun h ↦ by
    have hXZ : X = -Z := eq_neg_of_add_eq_zero_left h
    have h5 : v • Y = (u - w) • Z := by rw [h0, hXZ]; module
    have h6 : v * R = |u - w| * R := by
      rw [← hz, ← Real.norm_eq_abs, ← norm_smul, ← h5, norm_smul, hy, hz,
        Real.norm_of_nonneg hv.le]
    have hR : R ≠ 0 := fun h ↦ by
      rw [h, norm_eq_zero] at hx hy
      rw [hX, sub_eq_zero] at hx
      rw [hY, sub_eq_zero] at hy
      exact hyx (hy.trans hx.symm)
    have h7 := mul_right_cancel₀ hR h6
    rcases abs_choice (u - w) with h8 | h8
    · rw [← h8, ← h7] at h5
      have h9 := smul_right_injective E hv.ne' h5
      rw [hY, hZ] at h9
      exact hyz (sub_left_injective h9)
    · rw [show u - w = -v by linarith, neg_smul, ← smul_neg, ← hXZ] at h5
      have h9 := smul_right_injective E hv.ne' h5
      rw [hY, hX] at h9
      exact hyx (sub_left_injective h9)
  have h5 : 0 < v * ⟪X - Y, Z - Y⟫ := by
    rw [h3]
    have := norm_pos_iff.2 h4
    positivity
  exact pos_of_mul_pos_right h5 hv.le

end Pairs

variable [FiniteDimensional ℝ E]

/-- **The smallest ball is determined by at most `n + 1` points.** A nonempty compact set `S` in a
Euclidean space of dimension `n` contains at most `n + 1` points on the boundary of the smallest
ball that contains `S` for which this ball is also the smallest one. -/
theorem exists_card_le_isCircumcenter {S : Set E} (hS : IsCompact S) (hne : S.Nonempty) {c : E}
    (hc : IsCircumcenter S c) :
    ∃ t : Finset E, ↑t ⊆ S ∧ t.Nonempty ∧ t.card ≤ finrank ℝ E + 1 ∧
      (∀ x ∈ t, dist x c = circumradius S) ∧ IsCircumcenter (t : Set E) c ∧
      circumradius (t : Set E) = circumradius S := by
  classical
  obtain ⟨ι, _, z, w, hzT, hai, hw, hw1, hsum⟩ :=
    eq_pos_convex_span_of_mem_convexHull (mem_convexHull_of_isCircumcenter hS hne hc)
  have hz (i : ι) := hzT (mem_range_self i)
  have hcz : c ∈ convexHull ℝ (range z) := by
    rw [← hsum]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ (hw i).le) hw1
      fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩
  have hcoe : ((univ.image z : Finset E) : Set E) = range z := by simp
  have h1 : IsCircumcenter (range z) c ∧ circumradius (range z) = circumradius S := by
    refine isCircumcenter_of_mem_convexHull (by rintro _ ⟨i, rfl⟩; exact (hz i).2.le) ?_
    convert hcz using 2
    exact Set.Subset.antisymm (fun x hx ↦ hx.1) (by rintro _ ⟨i, rfl⟩; exact ⟨⟨i, rfl⟩, (hz i).2⟩)
  refine ⟨univ.image z, ?_, ?_, ?_, ?_, hcoe ▸ h1.1, hcoe ▸ h1.2⟩
  · rw [hcoe]; rintro _ ⟨i, rfl⟩; exact (hz i).1
  · have : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp at hw1
    exact Finset.univ_nonempty.image z
  · refine (Finset.card_image_le.trans_eq Finset.card_univ).trans
      (hai.card_le_finrank_succ.trans ?_)
    have := Submodule.finrank_le (vectorSpan ℝ (range z))
    omega
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact (hz i).2

/-- **Jung's construction, the radius** (H. W. E. Jung, *Über den kleinsten Kreis, der eine ebene
Figur einschließt* (1910), Problem I). Let `S` be a compact set with at least `n + 1` points in a
Euclidean space of dimension `n`. The largest of the circumradii of the subsets with `n + 1` points
is the circumradius of `S`. In the plane these are the triples of points of `S`. -/
theorem isGreatest_circumradius_card_eq {S : Set E} (hS : IsCompact S)
    (hcard : ((finrank ℝ E + 1 : ℕ) : ℕ∞) ≤ S.encard) :
    IsGreatest {r | ∃ t : Finset E, ↑t ⊆ S ∧ t.card = finrank ℝ E + 1 ∧
      circumradius (t : Set E) = r} (circumradius S) := by
  classical
  have hne : S.Nonempty := by
    rw [← Set.encard_pos]
    exact lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos _) hcard
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc⟩ := exists_isCircumcenter_of_proper hS.isBounded hne
    obtain ⟨t, htS, -, htc, -, -, htr⟩ := exists_card_le_isCircumcenter hS hne hc
    obtain ⟨t', htt', ht'S, ht'c⟩ := Set.exists_superset_subset_encard_eq htS
      (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast htc) hcard
    have hfin : t'.Finite := Set.finite_of_encard_eq_coe ht'c
    refine ⟨hfin.toFinset, by simpa using ht'S, ?_, ?_⟩
    · rw [← Nat.cast_inj (R := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard, hfin.coe_toFinset, ht'c]
    · rw [hfin.coe_toFinset]
      exact (circumradius_mono ht'S hS.isBounded).antisymm
        (htr.symm.trans_le (circumradius_mono htt' hfin.isBounded))
  · rintro _ ⟨t, ht, -, rfl⟩
    exact circumradius_mono ht hS.isBounded

/-- If a nonempty subset `t` of `S` has the same circumradius as `S`, then the smallest balls of `t`
and of `S` agree. -/
theorem isCircumcenter_iff_of_circumradius_eq {S t : Set E} (hS : IsBounded S) (htS : t ⊆ S)
    (ht : t.Nonempty) (h : circumradius t = circumradius S) {c : E} :
    IsCircumcenter t c ↔ IsCircumcenter S c := by
  obtain ⟨c', hc'⟩ := exists_isCircumcenter_of_proper hS (ht.mono htS)
  have h1 : IsCircumcenter t c' := by
    refine le_antisymm ?_ (circumradius_le_radiusAt t c')
    rw [h, ← hc']
    exact radiusAt_mono htS hS c'
  constructor
  · intro hc
    rwa [isCircumcenter_unique (hS.subset htS) ht hc h1]
  · intro hc
    rwa [isCircumcenter_unique hS (ht.mono htS) hc hc']

/-- **Jung's construction, the circle** (H. W. E. Jung, *Über den kleinsten Kreis, der eine ebene
Figur einschließt* (1910), Problem I). Let `S` be a compact set in a Euclidean space of dimension
`n`. If a subset `t` with `n + 1` points has the largest circumradius among all such subsets, then
the smallest ball that contains `t` is the smallest ball that contains `S`. -/
theorem isCircumcenter_iff_of_card_eq {S : Set E} (hS : IsCompact S) {t : Finset E} (htS : ↑t ⊆ S)
    (htc : t.card = finrank ℝ E + 1)
    (hmax : ∀ t' : Finset E, ↑t' ⊆ S → t'.card = finrank ℝ E + 1 →
      circumradius (t' : Set E) ≤ circumradius (t : Set E)) {c : E} :
    IsCircumcenter (t : Set E) c ↔ IsCircumcenter S c := by
  have ht : t.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨t', ht'S, ht'c, ht'⟩ := (isGreatest_circumradius_card_eq hS (by
    rw [← htc, ← Set.encard_coe_eq_coe_finsetCard]; exact Set.encard_le_encard htS)).1
  refine isCircumcenter_iff_of_circumradius_eq hS.isBounded htS (by simpa using ht) ?_
  exact (circumradius_mono htS hS.isBounded).antisymm (ht'.symm.trans_le (hmax t' ht'S ht'c))

/-- For an acute triangle the smallest ball has all three vertices on its boundary: in the plane, it
is the disk of the circumcircle. -/
theorem dist_eq_circumradius_of_acute {x y z : E} (hx : ∠ y x z < Real.pi / 2)
    (hy : ∠ x y z < Real.pi / 2) (hz : ∠ x z y < Real.pi / 2) {c : E}
    (hc : IsCircumcenter {x, y, z} c) :
    dist x c = circumradius {x, y, z} ∧ dist y c = circumradius {x, y, z} ∧
      dist z c = circumradius {x, y, z} := by
  -- a vertex with an acute angle lies on the boundary
  have key : ∀ {x y z : E}, ∠ x y z < Real.pi / 2 → IsCircumcenter {x, y, z} c →
      dist y c = circumradius {x, y, z} := by
    intro x y z hy hc
    set S : Set E := {x, y, z}
    have hS : IsCompact S := (Set.toFinite S).isCompact
    have hle (v) (hv : v ∈ S) : dist v c ≤ circumradius S :=
      (dist_le_radiusAt hS.isBounded hv c).trans_eq hc
    by_contra hne
    have hlt : dist y c < circumradius S := (hle y (by simp [S])).lt_of_ne hne
    have hR : 0 < circumradius S := dist_nonneg.trans_lt hlt
    have hcT := mem_convexHull_of_isCircumcenter hS ⟨x, by simp [S]⟩ hc
    set T := {v ∈ S | dist v c = circumradius S}
    have hT : T ⊆ {x, z} := by
      rintro v ⟨rfl | rfl | rfl, hv⟩
      · simp
      · exact absurd hv hne
      · simp
    have hsingle (v : E) (hv : T ⊆ {v}) : False := by
      have h1 : c ∈ ({v} : Set E) := by
        have := convexHull_mono (𝕜 := ℝ) hv hcT
        rwa [convexHull_singleton] at this
      obtain ⟨u, hu, -⟩ := exists_le_dist_of_mem_convexHull (T := T) (fun v hv ↦ hv.2) hcT c
      have h2 : dist u c = circumradius S := hu.2
      rw [Set.mem_singleton_iff.1 (hv hu), ← Set.mem_singleton_iff.1 h1, dist_self] at h2
      exact hR.ne h2
    have hxT : dist x c = circumradius S := by
      by_contra h1
      refine hsingle z fun v hv ↦ ?_
      rcases hT hv with rfl | h2
      · exact absurd hv.2 h1
      · exact h2
    have hzT : dist z c = circumradius S := by
      by_contra h1
      refine hsingle x fun v hv ↦ ?_
      rcases hT hv with h2 | rfl
      · exact h2
      · exact absurd hv.2 h1
    have hseg : c ∈ segment ℝ x z := by
      rw [← convexHull_pair]; exact convexHull_mono hT hcT
    have hmid : c = midpoint ℝ x z :=
      eq_midpoint_of_mem_segment_of_dist_eq hseg (hxT.trans hzT.symm)
    have h1 := angle_lt_pi_div_two_iff.1 hy
    rw [inner_sub_sub_eq, ← hmid] at h1
    have h2 : dist x z / 2 = circumradius S := by
      rw [← hxT, hmid, dist_left_midpoint (𝕜 := ℝ), Real.norm_ofNat]; ring
    rw [h2] at h1
    nlinarith [dist_nonneg (x := y) (y := c)]
  have e1 : ({y, x, z} : Set E) = {x, y, z} := Set.insert_comm _ _ _
  have e2 : ({x, z, y} : Set E) = {x, y, z} := by rw [Set.pair_comm]
  exact ⟨e1 ▸ key hx (e1.symm ▸ hc), key hy hc, e2 ▸ key hz (e2.symm ▸ hc)⟩

/-- **Two or three points on the smallest circle** (H. W. E. Jung, *Über den kleinsten Kreis, der
eine ebene Figur einschließt* (1910), Problem I). Let `S` be a compact set in the plane with at
least two points. On the smallest circle that contains `S` there are two points of `S` that are the
ends of a diameter, or three points of `S` that form an acute triangle. -/
theorem exists_diameter_or_acute_triangle (hE : finrank ℝ E = 2) {S : Set E} (hS : IsCompact S)
    (hnt : S.Nontrivial) {c : E} (hc : IsCircumcenter S c) :
    (∃ x ∈ S, ∃ y ∈ S, dist x c = circumradius S ∧ dist y c = circumradius S ∧
      c = midpoint ℝ x y) ∨
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, dist x c = circumradius S ∧ dist y c = circumradius S ∧
      dist z c = circumradius S ∧ AffineIndependent ℝ ![x, y, z] ∧
      ∠ y x z < Real.pi / 2 ∧ ∠ x y z < Real.pi / 2 ∧ ∠ x z y < Real.pi / 2 := by
  obtain ⟨ι, _, z, w, hzT, hai, hw, hw1, hsum⟩ :=
    eq_pos_convex_span_of_mem_convexHull (mem_convexHull_of_isCircumcenter hS hnt.nonempty hc)
  have hz (i : ι) := hzT (mem_range_self i)
  have hR : 0 < circumradius S := by
    refine (circumradius_nonneg S).lt_of_ne fun h ↦ ?_
    obtain ⟨x, hx, y, hy, hxy⟩ := hnt
    have h1 (v) (hv : v ∈ S) : v = c :=
      dist_le_zero.1 ((dist_le_radiusAt hS.isBounded hv c).trans_eq (hc.trans h.symm))
    exact hxy ((h1 x hx).trans (h1 y hy).symm)
  have hcard : Fintype.card ι ≤ 3 := by
    have h1 := hai.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (range z))
    omega
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k := ⟨_, rfl⟩
  let e : Fin k ≃ ι := (Fintype.equivFinOfCardEq hk).symm
  have h1 : ∑ i, w (e i) = 1 := (Equiv.sum_comp e w).trans hw1
  have h2 : ∑ i, w (e i) • z (e i) = c := (Equiv.sum_comp e fun i ↦ w i • z i).trans hsum
  have hinj : Function.Injective (z ∘ e) := hai.injective.comp e.injective
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · simp at h1
  · -- a single point is its own center
    rw [Fin.sum_univ_one] at h1 h2
    rw [h1, one_smul] at h2
    have h3 : dist (z (e 0)) c = circumradius S := (hz _).2
    rw [h2, dist_self] at h3
    exact absurd h3 hR.ne
  · left
    rw [Fin.sum_univ_two] at h1 h2
    refine ⟨z (e 0), (hz _).1, z (e 1), (hz _).1, (hz _).2, (hz _).2, ?_⟩
    exact eq_midpoint_of_mem_segment_of_dist_eq ⟨_, _, (hw _).le, (hw _).le, h1, h2⟩
      ((hz _).2.trans (hz _).2.symm)
  · right
    rw [Fin.sum_univ_three] at h1 h2
    have h01 : z (e 0) ≠ z (e 1) := hinj.ne (by decide : (0 : Fin 3) ≠ 1)
    have h02 : z (e 0) ≠ z (e 2) := hinj.ne (by decide : (0 : Fin 3) ≠ 2)
    have h12 : z (e 1) ≠ z (e 2) := hinj.ne (by decide : (1 : Fin 3) ≠ 2)
    refine ⟨z (e 0), (hz _).1, z (e 1), (hz _).1, z (e 2), (hz _).1, (hz _).2, (hz _).2, (hz _).2,
      ?_, ?_, ?_, ?_⟩
    · convert hai.comp_embedding e.toEmbedding using 1
      ext i
      fin_cases i <;> rfl
    · exact angle_lt_of_combination (hw _)
        (by linarith : w (e 1) + w (e 0) + w (e 2) = 1) (by rw [← h2]; abel) (hz _).2 (hz _).2
        (hz _).2 h01 h02
    · exact angle_lt_of_combination (hw _) h1 h2 (hz _).2 (hz _).2 (hz _).2
        h01.symm h12
    · exact angle_lt_of_combination (hw _)
        (by linarith : w (e 0) + w (e 2) + w (e 1) = 1) (by rw [← h2]; abel) (hz _).2 (hz _).2
        (hz _).2 h02.symm h12.symm

end TopComb.Jung
