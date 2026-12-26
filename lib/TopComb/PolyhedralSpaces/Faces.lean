module

public import TopComb.PolyhedralSpaces.ModelCharts

/-!
# Faces of convex polyhedra in model spaces

Let `H` be a finite set of pairs `(a, b)` of points of a metric space `X`. The *polyhedron* of `H`
consists of the points that are not farther from `a` than from `b` for all pairs of `H`. The *faces*
are the sets of the points of the polyhedron that have the same distance from `a` and `b` for the
pairs of a given subset of `H`; also the empty set is a face.

For compact polyhedra of diameter less than `π / √κ` in spaces with polar coordinates of curvature
`κ` and antipodal directions, for instance in model spaces, the following holds.

* `ConeCharts.exists_extension`: a segment in a polyhedron can be extended beyond an interior point
  until it reaches a further hyperplane of the polyhedron.
* `finite_setOf_partialIsometry`: there are only finitely many isometries between two polyhedra.
* `ConeCharts.isGeodesicSpace_polyhedron`: polyhedra are convex.

## References

* M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  Chapter I.7.
-/

@[expose] public section

open Set Filter Real TauCeti TopComb.MetricCones TopComb.LengthStructures
open scoped Topology ENNReal

namespace TopComb.PolyhedralSpaces

/-! ### Polyhedra and faces -/

section Faces

variable {X : Type*} [MetricSpace X] {H J : Set (X × X)} {F : Set X} {p q : X}

/-- The **polyhedron** given by a set of half-spaces. -/
def polyhedron (H : Set (X × X)) : Set X := ⋂ h ∈ H, halfSpace h.1 h.2

theorem mem_polyhedron : p ∈ polyhedron H ↔ ∀ h ∈ H, dist p h.1 ≤ dist p h.2 := mem_iInter₂

theorem isPolyhedralSet_polyhedron (hH : H.Finite) : IsPolyhedralSet (polyhedron H) := ⟨H, hH, rfl⟩

/-- The set of the points of the polyhedron of `H` that lie on the hyperplanes of `J`. -/
def face (H J : Set (X × X)) : Set X := {p ∈ polyhedron H | ∀ h ∈ J, dist p h.1 = dist p h.2}

/-- A **face** of the polyhedron of `H`: the empty set, or the intersection of the polyhedron with
some of its hyperplanes. The polyhedron itself is a face. -/
def IsFace (H : Set (X × X)) (F : Set X) : Prop := F = ∅ ∨ ∃ J ⊆ H, F = face H J

theorem isFace_empty (H : Set (X × X)) : IsFace H ∅ := .inl rfl

theorem isFace_polyhedron (H : Set (X × X)) : IsFace H (polyhedron H) :=
  .inr ⟨∅, empty_subset _, by simp [face]⟩

theorem IsFace.subset (h : IsFace H F) : F ⊆ polyhedron H := by
  rcases h with rfl | ⟨J, -, rfl⟩
  · exact empty_subset _
  · exact sep_subset _ _

theorem IsFace.inter {F' : Set X} (h : IsFace H F) (h' : IsFace H F') : IsFace H (F ∩ F') := by
  rcases h with rfl | ⟨J, hJ, rfl⟩
  · exact .inl (empty_inter _)
  rcases h' with rfl | ⟨J', hJ', rfl⟩
  · exact .inl (inter_empty _)
  refine .inr ⟨J ∪ J', union_subset hJ hJ', ?_⟩
  ext p
  simp only [face, mem_inter_iff, mem_ofPred_eq, mem_union, or_imp, forall_and]
  tauto

theorem finite_setOf_isFace (hH : H.Finite) : {F | IsFace H F}.Finite := by
  refine ((hH.finite_subsets.image (face H)).insert ∅).subset ?_
  rintro F (rfl | ⟨J, hJ, rfl⟩)
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ ⟨J, hJ, rfl⟩

theorem polyhedron_union_swap (H J : Set (X × X)) :
    polyhedron (H ∪ J ∪ Prod.swap '' J) = face H J := by
  ext p
  simp only [mem_polyhedron, face, mem_union, mem_ofPred_eq]
  constructor
  · exact fun h => ⟨fun a ha => h a (.inl (.inl ha)), fun a ha =>
      le_antisymm (h a (.inl (.inr ha))) (h a.swap (.inr ⟨a, ha, rfl⟩))⟩
  · rintro ⟨h1, h2⟩ a ((ha | ha) | ⟨b, hb, rfl⟩)
    exacts [h1 a ha, (h2 a ha).le, (h2 b hb).ge]

/-- A nonempty face is a polyhedron. -/
theorem IsFace.exists_eq_polyhedron (h : IsFace H F) (hH : H.Finite) (hF : F.Nonempty) :
    ∃ H' : Set (X × X), H'.Finite ∧ F = polyhedron H' := by
  rcases h with rfl | ⟨J, hJ, rfl⟩
  · exact absurd hF not_nonempty_empty
  · exact ⟨_, (hH.union (hH.subset hJ)).union ((hH.subset hJ).image _),
      (polyhedron_union_swap H J).symm⟩

/-- The hyperplanes of the polyhedron that contain the point `p`. -/
def activeSet (H : Set (X × X)) (p : X) : Set (X × X) := {h ∈ H | dist p h.1 = dist p h.2}

end Faces

/-! ### Lines through a point of a polyhedron -/

namespace ConeCharts

variable {κ : ℝ} {X : Type*} [MetricSpace X] {K : ConeCharts κ X} {H : Set (X × X)} {p q y : X}
  {r s d : ℝ} {v w : K.Base p}

/-- If two opposite directions at a point `p` of a hyperplane belong to one of its half-spaces, then
the line in these directions lies in the hyperplane. -/
theorem IsAntipodal.dist_exp_eq (hK : K.IsAntipodal) (hvw : dist v w = π) {a b : X}
    (heq : dist p a = dist p b) (hr : 0 < r) (hr' : √κ * r < π) (hs : 0 < s) (hs' : √κ * s < π)
    (hv : K.exp p r v ∈ halfSpace a b) (hw : K.exp p s w ∈ halfSpace a b) {t : ℝ} (ht : 0 ≤ t)
    (ht' : √κ * t < π) : dist (K.exp p t w) a = dist (K.exp p t w) b := by
  rcases ht.eq_or_lt with rfl | ht
  · rwa [K.exp_zero]
  by_cases hab : a = b
  · rw [hab]
  obtain ⟨a', b', h⟩ := K.exists_halfSpace_directions heq hab
  have h1 := (h r hr hr' v).1.1 hv
  have h2 := (h s hs hs' w).1.1 hw
  have h3 := hK p a' v w hvw
  have h4 := hK p b' v w hvw
  rw [dist_comm a' w] at h3
  rw [dist_comm b' w] at h4
  have h5 := (h t ht ht' w).1.2 h2
  have h6 := (h t ht ht' w).2.2 (by linarith)
  exact le_antisymm h5 h6

/-- A point has a neighbourhood in which the half-spaces of the polyhedron that contain it in their
interior are satisfied. -/
theorem eventually_exp_mem_halfSpace {a b : X} (h : dist p a < dist p b) (w : K.Base p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), K.exp p r w ∈ halfSpace a b := by
  have h1 : ∀ᶠ q in 𝓝 p, dist q a < dist q b :=
    (isOpen_lt (by fun_prop) (by fun_prop) : IsOpen {q : X | dist q a < dist q b}).mem_nhds h
  exact ((K.tendsto_exp w).eventually h1).mono fun r hr => le_of_lt hr

/-- **Extension of segments**: let `p` be a point of a compact polyhedron in which the distances
from `p` are less than `π / √κ`, and let the polyhedron contain points in two opposite directions at
`p`. Then the segment from `p` in one of these directions can be extended until it reaches a
hyperplane of the polyhedron that does not contain `p`. All hyperplanes that contain `p` contain the
segment. -/
theorem exists_extension (hK : K.IsAntipodal) (hH : H.Finite) (hc : IsCompact (polyhedron H))
    (hsmall : ∀ q ∈ polyhedron H, √κ * dist p q < π) (hp : p ∈ polyhedron H) (hvw : dist v w = π)
    (hr : 0 < r) (hr' : √κ * r < π) (hs : 0 < s) (hs' : √κ * s < π)
    (hv : K.exp p r v ∈ polyhedron H) (hw : K.exp p s w ∈ polyhedron H) :
    ∃ t, 0 < t ∧ √κ * t < π ∧ (∀ u ∈ Icc 0 t, K.exp p u w ∈ polyhedron H) ∧
      activeSet H p ⊂ activeSet H (K.exp p t w) := by
  have hactive : ∀ h ∈ activeSet H p, ∀ t, 0 ≤ t → √κ * t < π →
      dist (K.exp p t w) h.1 = dist (K.exp p t w) h.2 := fun h hh t ht ht' =>
    hK.dist_exp_eq hvw hh.2 hr hr' hs hs' (mem_iInter₂.1 hv h hh.1) (mem_iInter₂.1 hw h hh.1) ht ht'
  -- a radius for which the ray has left the polyhedron
  obtain ⟨q₀, hq₀, hmax⟩ := hc.exists_isMaxOn ⟨p, hp⟩
    (continuous_const.dist continuous_id : Continuous fun q => dist p q).continuousOn
  obtain ⟨R, hR0, hR, hRlt⟩ : ∃ R, 0 < R ∧ √κ * R < π ∧ ∀ q ∈ polyhedron H, dist p q < R := by
    have h1 : Tendsto (fun R => √κ * R) (𝓝[>] (dist p q₀)) (𝓝 (√κ * dist p q₀)) :=
      ((by fun_prop : Continuous fun R : ℝ => √κ * R).tendsto _).mono_left nhdsWithin_le_nhds
    obtain ⟨R, hR, hR'⟩ := ((h1.eventually_lt_const (hsmall q₀ hq₀)).and
      (self_mem_nhdsWithin (s := Ioi (dist p q₀)))).exists
    exact ⟨R, dist_nonneg.trans_lt hR', hR, fun q hq => (hmax hq).trans_lt hR'⟩
  have hκ {t : ℝ} (ht : t ≤ R) : √κ * t < π :=
    (mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg κ)).trans_lt hR
  have hexit : K.exp p R w ∉ polyhedron H := fun h => by
    have := hRlt _ h
    rw [K.dist_exp hR0.le hR.le] at this
    exact lt_irrefl _ this
  -- the first parameter at which a further hyperplane is reached
  let g (h : X × X) (t : ℝ) : ℝ := dist (K.exp p t w) h.2 - dist (K.exp p t w) h.1
  have hexp : Continuous fun t : ℝ => K.exp p t w :=
    (K.continuous_exp p).comp (by fun_prop : Continuous fun r : ℝ => (r, w))
  have hg (h : X × X) : Continuous (g h) := by fun_prop
  have hg0 : ∀ h ∈ H \ activeSet H p, 0 < g h 0 := by
    intro h hh
    have h1 := mem_polyhedron.1 hp h hh.1
    have h2 : dist p h.1 ≠ dist p h.2 := fun he => hh.2 ⟨hh.1, he⟩
    simp only [g, K.exp_zero]
    exact sub_pos.2 (lt_of_le_of_ne h1 h2)
  have hzero : ∀ h ∈ H \ activeSet H p, ∀ t, 0 ≤ t → g h t < 0 → ∃ u ∈ Ioo 0 t, g h u = 0 := by
    intro h hh t ht hneg
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc' ht (hg h).continuousOn ⟨hneg.le, (hg0 h hh).le⟩
    refine ⟨u, ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩, hu'⟩
    · rintro rfl
      exact (hg0 h hh).ne' hu'
    · rintro rfl
      exact hneg.ne hu'
  let Z : Set ℝ := Icc 0 R ∩ ⋃ h ∈ H \ activeSet H p, {t | g h t = 0}
  have hZc : IsCompact Z := isCompact_Icc.inter_right
    ((hH.sdiff).isClosed_biUnion fun h _ => isClosed_eq (hg h) continuous_const)
  have hZ : Z.Nonempty := by
    simp only [mem_polyhedron, not_forall] at hexit
    obtain ⟨h, hh, hlt⟩ := hexit
    have hh' : h ∈ H \ activeSet H p := ⟨hh, fun hact => hlt (hactive h hact R hR0.le hR).le⟩
    obtain ⟨u, hu, hu'⟩ := hzero h hh' R hR0.le (sub_neg.2 (not_le.1 hlt))
    exact ⟨u, Ioo_subset_Icc_self hu, mem_biUnion hh' hu'⟩
  obtain ⟨t, ⟨htR, ht⟩, hleast⟩ := hZc.exists_isLeast hZ
  obtain ⟨h₀, hh₀, ht0⟩ := mem_iUnion₂.1 ht
  have ht0 : g h₀ t = 0 := ht0
  have htpos : 0 < t := by
    refine lt_of_le_of_ne htR.1 ?_
    rintro rfl
    exact (hg0 h₀ hh₀).ne' ht0
  have hseg : ∀ u ∈ Icc 0 t, K.exp p u w ∈ polyhedron H := by
    intro u hu
    refine mem_polyhedron.2 fun h hh => ?_
    by_cases hact : h ∈ activeSet H p
    · exact (hactive h hact u hu.1 (hκ (hu.2.trans htR.2))).le
    · by_contra! hlt
      obtain ⟨u', hu', h0⟩ := hzero h ⟨hh, hact⟩ u hu.1 (sub_neg.2 hlt)
      have := hleast ⟨⟨hu'.1.le, (hu'.2.le.trans hu.2).trans htR.2⟩, mem_biUnion ⟨hh, hact⟩ h0⟩
      linarith [hu'.2, hu.2]
  refine ⟨t, htpos, hκ htR.2, hseg, fun h hh => ⟨hh.1, hactive h hh t htpos.le (hκ htR.2)⟩,
    fun hsub => hh₀.2 (hsub ⟨hh₀.1, ?_⟩)⟩
  exact (sub_eq_zero.1 ht0).symm

/-! ### Points between two other points -/

/-- If `p` lies strictly between `y` and `q`, and if the distance of `y` and `q` is less than
`π / √κ`, then the directions at `p` to these points have the distance `π`. -/
theorem exists_directions_of_between (K : ConeCharts κ X) (hy : p ≠ y) (hq : p ≠ q)
    (hd : √κ * dist y q < π) (h : dist y p + dist p q = dist y q) : ∃ v w : K.Base p, dist v w = π ∧
      K.exp p (dist p y) v = y ∧ K.exp p (dist p q) w = q := by
  have hy0 := dist_pos.2 hy
  have hq0 := dist_pos.2 hq
  have hκ := Real.sqrt_nonneg κ
  rw [dist_comm y p] at h
  have h1 : √κ * dist p y < π := by nlinarith
  have h2 : √κ * dist p q < π := by nlinarith
  obtain ⟨v, hv⟩ := K.exists_exp_eq hy h1
  obtain ⟨w, hw⟩ := K.exists_exp_eq hq h2
  refine ⟨v, w, ?_, hv, hw⟩
  have h3 := K.dist_exp_exp hy0.le h1.le hq0.le h2.le v w
  rw [hv, hw, ← h, ← sideDist_pi hy0.le h1.le hq0.le h2.le (by rw [h]; exact hd.le), eq_comm,
    sideDist_inj hy0 h1 hq0 h2 ⟨dist_nonneg, K.dist_le_pi _ _⟩ ⟨pi_pos.le, le_rfl⟩] at h3
  exact h3

/-- Points in opposite directions at `p` have the sum of their distances from `p` as distance. -/
theorem dist_exp_exp_of_dist_eq_pi (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (hs : 0 ≤ s) (hs' : √κ * s ≤ π)
    (hrs : √κ * (r + s) ≤ π) (hvw : dist v w = π) :
    dist (K.exp p r v) (K.exp p s w) = r + s := by
  rw [K.dist_exp_exp hr hr' hs hs', hvw, sideDist_pi hr hr' hs hs' hrs]

/-- **Uniqueness of points between two points**: a point `q` between `p` and `y` is determined by
its distances if the distance of `p` and `y` is less than `π / √κ`. -/
theorem eq_of_between (K : ConeCharts κ X) {q' : X} (hpy : √κ * dist p y < π)
    (h : dist p q + dist q y = dist p y) (h1 : dist p q' = dist p q) (h2 : dist q' y = dist q y) :
    q = q' := by
  by_cases hpq : p = q
  · subst hpq
    rw [dist_self, dist_eq_zero] at h1
    exact h1
  have hq0 := dist_pos.2 hpq
  have hpy0 : 0 < dist p y := by linarith [dist_nonneg (x := q) (y := y)]
  have hq1 : √κ * dist p q < π := (mul_le_mul_of_nonneg_left
    (by linarith [dist_nonneg (x := q) (y := y)]) (Real.sqrt_nonneg κ)).trans_lt hpy
  obtain ⟨u, hu⟩ := K.exists_exp_eq (dist_pos.1 hpy0) hpy
  have key {z : X} (hz : dist p z = dist p q) (hz' : dist z y = dist q y) :
      K.exp p (dist p q) u = z := by
    obtain ⟨w, hw⟩ := K.exists_exp_eq (dist_pos.1 (hz ▸ hq0)) (hz.symm ▸ hq1)
    rw [hz] at hw
    have h3 := K.dist_exp_exp hq0.le hq1.le hpy0.le hpy.le w u
    rw [hw, hu, hz', show dist q y = |dist p q - dist p y| by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [dist_nonneg (x := q) (y := y)])]
      linarith, eq_comm,
      ← sideDist_of_mul_eq_zero (θ := 0) hq0.le hq1.le hpy0.le hpy.le (by simp),
      sideDist_inj hq0 hq1 hpy0 hpy ⟨dist_nonneg, K.dist_le_pi _ _⟩ ⟨le_rfl, pi_pos.le⟩] at h3
    rw [← dist_eq_zero.1 h3, hw]
  exact (key rfl rfl).symm.trans (key h1 h2)

/-! ### Convexity -/

theorem dist_exp_exp_same (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (hs : 0 ≤ s) (hs' : √κ * s ≤ π) :
    dist (K.exp p r w) (K.exp p s w) = |r - s| := by
  rw [K.dist_exp_exp hr hr' hs hs', dist_self, sideDist_of_mul_eq_zero hr hr' hs hs' (by simp)]

/-- **Polyhedra are convex**: the segment between two points of a polyhedron at a distance less than
`π / √κ` lies in the polyhedron. -/
theorem exp_mem_polyhedron (hp : p ∈ polyhedron H) (hd : √κ * d < π)
    (hw : K.exp p d w ∈ polyhedron H) {u : ℝ} (hu : u ∈ Icc 0 d) :
    K.exp p u w ∈ polyhedron H := by
  refine mem_polyhedron.2 fun h hh => ?_
  by_contra! hlt
  have hexp : Continuous fun t : ℝ => K.exp p t w :=
    (K.continuous_exp p).comp (by fun_prop : Continuous fun r : ℝ => (r, w))
  let g (t : ℝ) : ℝ := dist (K.exp p t w) h.2 - dist (K.exp p t w) h.1
  have hg : Continuous g := by fun_prop
  have hgu : g u < 0 := sub_neg.2 hlt
  have hg0 : 0 ≤ g 0 := by
    simp only [g, K.exp_zero]
    exact sub_nonneg.2 (mem_polyhedron.1 hp h hh)
  have hgd : 0 ≤ g d := sub_nonneg.2 (mem_polyhedron.1 hw h hh)
  obtain ⟨s₁, hs₁, h1⟩ := intermediate_value_Icc' hu.1 hg.continuousOn ⟨hgu.le, hg0⟩
  obtain ⟨s₂, hs₂, h2⟩ := intermediate_value_Icc hu.2 hg.continuousOn ⟨hgu.le, hgd⟩
  have h1' : s₁ < u := lt_of_le_of_ne hs₁.2 (by rintro rfl; exact hgu.ne h1)
  have h2' : u < s₂ := lt_of_le_of_ne hs₂.1 (by rintro rfl; exact hgu.ne h2)
  have hκ {t : ℝ} (ht : t ≤ d) : √κ * t < π :=
    (mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg κ)).trans_lt hd
  -- the hyperplane contains two points of the ray, so it contains the points between them
  have hdist {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ d) :
      dist (K.exp p s w) (K.exp p t w) = t - s := by
    rw [dist_exp_exp_same hs (hκ (hst.trans ht)).le (hs.trans hst) (hκ ht).le, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hst)]
  have h12 := hdist hs₁.1 (h1'.trans h2').le hs₂.2
  have h12pos : 0 < s₂ - s₁ := by linarith
  have h12κ : √κ * (s₂ - s₁) < π := hκ (by linarith [hs₂.2, hs₁.1])
  obtain ⟨w', hw'⟩ := K.exists_exp_eq (dist_pos.1 (h12.symm ▸ h12pos)) (h12.symm ▸ h12κ)
  rw [h12] at hw'
  have hmid : K.exp p u w = K.exp (K.exp p s₁ w) (u - s₁) w' := by
    have hu0 : 0 ≤ u - s₁ := by linarith
    have huκ : √κ * (u - s₁) ≤ π := (hκ (by linarith [hu.2, hs₁.1])).le
    refine K.eq_of_between (y := K.exp p s₂ w) (h12.symm ▸ h12κ) ?_ ?_ ?_
    · rw [h12, hdist hs₁.1 h1'.le hu.2, hdist hu.1 h2'.le hs₂.2]
      ring
    · rw [K.dist_exp hu0 huκ, hdist hs₁.1 h1'.le hu.2]
    · conv_lhs => rw [← hw']
      rw [dist_exp_exp_same hu0 huκ h12pos.le h12κ.le, hdist hu.1 h2'.le hs₂.2, abs_sub_comm,
        abs_of_nonneg (by linarith)]
      ring
  have heq : dist (K.exp p s₁ w) h.1 = dist (K.exp p s₁ w) h.2 := (sub_eq_zero.1 h1).symm
  by_cases hab : h.1 = h.2
  · exact hlt.ne (by rw [hab])
  obtain ⟨a', b', hdir⟩ := K.exists_halfSpace_directions heq hab
  have h3 := hdir _ h12pos h12κ w'
  rw [hw'] at h3
  have h4 := h3.1.1 (sub_eq_zero.1 h2).ge
  have h5 := (hdir (u - s₁) (sub_pos.2 h1') (hκ (by linarith [hu.2, hs₁.1])) w').1.2 h4
  rw [← hmid] at h5
  exact absurd h5 (not_le.2 hlt)

/-- A polyhedron in which the distances are less than `π / √κ` is a geodesic space. -/
theorem isGeodesicSpace_polyhedron (K : ConeCharts κ X)
    (hsmall : ∀ p ∈ polyhedron H, ∀ q ∈ polyhedron H, √κ * dist p q < π) :
    IsGeodesicSpace (polyhedron H) where
  exists_isGeodesicSegment := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    by_cases hpq : p = q
    · subst hpq
      exact ⟨fun _ => ⟨p, hp⟩, rfl, rfl, by simp⟩
    have hd := hsmall p hp q hq
    have h0 := dist_pos.2 hpq
    obtain ⟨w, hw⟩ := K.exists_exp_eq hpq hd
    let c (t : ℝ) : ℝ := projIcc (0 : ℝ) 1 zero_le_one t * dist p q
    have hc (t : ℝ) : c t ∈ Icc 0 (dist p q) :=
      ⟨mul_nonneg (projIcc _ _ _ t).2.1 h0.le, mul_le_of_le_one_left h0.le (projIcc _ _ _ t).2.2⟩
    have hcκ (t : ℝ) : √κ * c t ≤ π :=
      (mul_le_mul_of_nonneg_left (hc t).2 (Real.sqrt_nonneg κ)).trans hd.le
    have hct {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : c t = t * dist p q := by
      simp only [c, projIcc_of_mem _ ht]
    refine ⟨fun t => ⟨K.exp p (c t) w, exp_mem_polyhedron hp hd (hw.symm ▸ hq) (hc t)⟩, ?_, ?_, ?_⟩
    · refine Subtype.ext ?_
      change K.exp p (c 0) w = p
      rw [hct (by simp), zero_mul, K.exp_zero]
    · refine Subtype.ext ?_
      change K.exp p (c 1) w = q
      rw [hct (by simp), one_mul, hw]
    · intro s hs t ht
      change dist (K.exp p (c s) w) (K.exp p (c t) w) = |s - t| * dist p q
      rw [dist_exp_exp_same (hc s).1 (hcκ s) (hc t).1 (hcκ t), hct hs, hct ht, ← sub_mul, abs_mul,
        abs_of_pos h0]

end ConeCharts

/-! ### Isometries between polyhedra -/

section Isometries

variable {κ : ℝ} {X Y : Type*} [MetricSpace X] [MetricSpace Y] {K : ConeCharts κ X}
  {K' : ConeCharts κ Y} {H : Set (X × X)} {H' : Set (Y × Y)}

/-- The **extreme points** of a set: the points that do not lie strictly between two points of the
set. -/
def metricExtremePoints (F : Set X) : Set X :=
  {p ∈ F | ∀ y ∈ F, ∀ z ∈ F, dist y p + dist p z = dist y z → p = y ∨ p = z}

/-- A compact polyhedron of diameter less than `π / √κ` has only finitely many extreme points. -/
theorem finite_metricExtremePoints (hK : K.IsAntipodal) (hK2 : K.HasAntipodes) (hH : H.Finite)
    (hsmall : ∀ p ∈ polyhedron H, ∀ q ∈ polyhedron H, √κ * dist p q < π) :
    (metricExtremePoints (polyhedron H)).Finite := by
  refine Set.Finite.of_injOn (f := activeSet H) (t := {J | J ⊆ H}) (fun p _ => sep_subset _ _) ?_
    hH.finite_subsets
  intro p hp q hq hpq
  by_contra hne
  have hd := hsmall p hp.1 q hq.1
  have hd0 := dist_pos.2 hne
  obtain ⟨w, hw⟩ := K.exists_exp_eq hne hd
  obtain ⟨v, hv⟩ := hK2 p w
  -- the segment from `q` to `p` can be extended beyond `p`
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ h ∈ H, K.exp p r v ∈ halfSpace h.1 h.2 := by
    refine hH.eventually_all.2 fun h hh => ?_
    rcases (mem_polyhedron.1 hp.1 h hh).lt_or_eq with hlt | heq
    · exact ConeCharts.eventually_exp_mem_halfSpace hlt v
    · have hq' : h ∈ activeSet H q := hpq ▸ ⟨hh, heq⟩
      by_cases hab : h.1 = h.2
      · exact Eventually.of_forall fun r => by simp [hab]
      obtain ⟨a', b', hdir⟩ := K.exists_halfSpace_directions heq hab
      have h2 := hdir _ hd0 hd w
      rw [hw] at h2
      have h3 := h2.2.1 hq'.2.ge
      have h4 := hK p a' v w hv
      have h5 := hK p b' v w hv
      rw [dist_comm a' w] at h4
      rw [dist_comm b' w] at h5
      filter_upwards [eventually_radius κ] with r hr
      exact (hdir r hr.1 hr.2 v).1.2 (by linarith)
  have h2 : Tendsto (fun r : ℝ => √κ * (r + dist p q)) (𝓝[>] 0) (𝓝 (√κ * (0 + dist p q))) :=
    ((by fun_prop : Continuous fun r : ℝ => √κ * (r + dist p q)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [zero_add] at h2
  obtain ⟨r, ⟨hr, hr'⟩, hrd⟩ :=
    ((h1.and (eventually_radius κ)).and (h2.eventually_lt_const hd)).exists
  have h3 : dist (K.exp p r v) q = r + dist p q := by
    conv_lhs => rw [← hw]
    exact ConeCharts.dist_exp_exp_of_dist_eq_pi hr'.1.le hr'.2.le hd0.le hd.le hrd.le hv
  have h4 := K.dist_exp hr'.1.le hr'.2.le v
  rcases hp.2 _ (mem_iInter₂.2 hr) q hq.1 (by rw [h3, dist_comm, h4]) with h | h
  · rw [← h, dist_self] at h4
    exact hr'.1.ne h4
  · exact hne h

/-- An isometry of a compact polyhedron of diameter less than `π / √κ` is determined by the images
of the extreme points. -/
private theorem mem_of_extreme (hK : K.IsAntipodal) (hH : H.Finite)
    (hc : IsCompact (polyhedron H))
    (hsmall : ∀ p ∈ polyhedron H, ∀ q ∈ polyhedron H, √κ * dist p q < π) {R R' : Set (X × Y)}
    (hR : ∀ {p p' q q'}, (p, q) ∈ R → (p', q') ∈ R → dist p p' = dist q q')
    (hR' : ∀ {p p' q q'}, (p, q) ∈ R' → (p', q') ∈ R' → dist p p' = dist q q')
    (h1 : Prod.fst '' R = polyhedron H) (h1' : Prod.fst '' R' = polyhedron H)
    (hext : ∀ p ∈ metricExtremePoints (polyhedron H), ∀ q, (p, q) ∈ R → (p, q) ∈ R')
    (K' : ConeCharts κ Y) (n : ℕ) :
    ∀ p q, (H \ activeSet H p).ncard = n → (p, q) ∈ R → (p, q) ∈ R' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p q hn hpq
    have hp : p ∈ polyhedron H := h1.subset ⟨_, hpq, rfl⟩
    by_cases hpe : p ∈ metricExtremePoints (polyhedron H)
    · exact hext p hpe q hpq
    simp only [metricExtremePoints, mem_ofPred_eq, hp, true_and, not_forall, not_or] at hpe
    obtain ⟨y, hy, z, hz, hyz, hpy, hpz⟩ := hpe
    obtain ⟨v, w, hvw, hv, hw⟩ := K.exists_directions_of_between hpy hpz (hsmall y hy z hz) hyz
    have hyκ := hsmall p hp y hy
    have hzκ := hsmall p hp z hz
    obtain ⟨t, ht, ht', hseg, hact⟩ := ConeCharts.exists_extension hK hH hc (hsmall p hp) hp hvw
      (dist_pos.2 hpy) hyκ (dist_pos.2 hpz) hzκ (hv.symm ▸ hy) (hw.symm ▸ hz)
    obtain ⟨s, hs, hs', hseg', hact'⟩ := ConeCharts.exists_extension hK hH hc (hsmall p hp) hp
      ((dist_comm w v).trans hvw) (dist_pos.2 hpz) hzκ (dist_pos.2 hpy) hyκ (hw.symm ▸ hz)
      (hv.symm ▸ hy)
    -- the two ends have a distance less than `π / √κ`
    have hst : √κ * (s + t) < π := by
      by_contra! hge
      have hκ : 0 < √κ := by
        refine lt_of_le_of_ne (Real.sqrt_nonneg κ) fun h => ?_
        rw [← h, zero_mul] at hge
        exact absurd pi_pos (not_lt.2 hge)
      have h2 : √κ * (π / √κ) = π := mul_div_cancel₀ _ hκ.ne'
      let s' := π / √κ - t
      have hs1 : 0 ≤ s' := by
        refine sub_nonneg.2 ((le_div_iff₀ hκ).2 ?_)
        rw [mul_comm]
        exact ht'.le
      have hs2 : s' ≤ s := by
        have : π / √κ ≤ s + t := (div_le_iff₀ hκ).2 (by rwa [mul_comm])
        linarith
      have h3 : √κ * (s' + t) = π := by rw [sub_add_cancel, h2]
      have h4 := ConeCharts.dist_exp_exp_of_dist_eq_pi (K := K) (p := p) hs1
        ((mul_le_mul_of_nonneg_left hs2 hκ.le).trans hs'.le) ht.le ht'.le h3.le hvw
      have h5 := hsmall _ (hseg' s' ⟨hs1, hs2⟩) _ (hseg t ⟨ht.le, le_rfl⟩)
      rw [h4, h3] at h5
      exact lt_irrefl _ h5
    have hsum := ConeCharts.dist_exp_exp_of_dist_eq_pi (K := K) (p := p) hs.le hs'.le ht.le ht'.le
      hst.le hvw
    have hlt {x : X} (hx : activeSet H p ⊂ activeSet H x) : (H \ activeSet H x).ncard < n := by
      rw [← hn]
      refine ncard_lt_ncard ?_ (hH.sdiff)
      refine ⟨sdiff_subset_sdiff_right hx.1, fun hsub => hx.2 fun a ha => ?_⟩
      by_contra hcon
      exact (hsub ⟨ha.1, hcon⟩).2 ha
    obtain ⟨⟨x₁, y₁⟩, hxy₁, hx₁⟩ := h1.symm.subset (hseg' s ⟨hs.le, le_rfl⟩)
    obtain ⟨⟨x₂, y₂⟩, hxy₂, hx₂⟩ := h1.symm.subset (hseg t ⟨ht.le, le_rfl⟩)
    have hx₁ : x₁ = K.exp p s v := hx₁
    have hx₂ : x₂ = K.exp p t w := hx₂
    subst hx₁ hx₂
    have g1 := ih _ (hlt hact') _ _ rfl hxy₁
    have g2 := ih _ (hlt hact) _ _ rfl hxy₂
    obtain ⟨⟨p', q'⟩, hpq', hp'⟩ := h1'.symm.subset hp
    have hp' : p' = p := hp'
    subst hp'
    have hd1 := K.dist_exp hs.le hs'.le v
    have hd2 := K.dist_exp ht.le ht'.le w
    have hqq' : q = q' := by
      refine K'.eq_of_between (p := y₁) (y := y₂) ?_ ?_ ?_ ?_
      · rw [← hR hxy₁ hxy₂, hsum]
        exact hst
      · rw [← hR hxy₁ hpq, ← hR hpq hxy₂, ← hR hxy₁ hxy₂, hsum, dist_comm, hd1, hd2]
      · rw [← hR' g1 hpq', ← hR hxy₁ hpq]
      · rw [← hR' hpq' g2, ← hR hpq hxy₂]
    exact hqq' ▸ hpq'

/-- An isometry between two sets maps extreme points to extreme points. -/
private theorem extreme_of_mem {F : Set X} {F' : Set Y} {R : Set (X × Y)}
    (hR : ∀ {p p' q q'}, (p, q) ∈ R → (p', q') ∈ R → dist p p' = dist q q')
    (h1 : Prod.fst '' R = F) (h2 : Prod.snd '' R = F') {p : X} {q : Y} (hpq : (p, q) ∈ R)
    (hp : p ∈ metricExtremePoints F) : q ∈ metricExtremePoints F' := by
  refine ⟨h2.subset ⟨_, hpq, rfl⟩, fun y hy z hz h => ?_⟩
  obtain ⟨⟨y', y⟩, hy', rfl⟩ := h2.symm.subset hy
  obtain ⟨⟨z', z⟩, hz', rfl⟩ := h2.symm.subset hz
  have h3 : dist y' p + dist p z' = dist y' z' := by
    rw [hR hy' hpq, hR hpq hz', hR hy' hz']
    exact h
  rcases hp.2 y' (h1.subset ⟨_, hy', rfl⟩) z' (h1.subset ⟨_, hz', rfl⟩) h3 with h | h
  · exact .inl (dist_eq_zero.1 ((hR hpq hy').symm.trans (dist_eq_zero.2 h)))
  · exact .inr (dist_eq_zero.1 ((hR hpq hz').symm.trans (dist_eq_zero.2 h)))

/-- **Finitely many isometries**: between two compact polyhedra of diameter less than `π / √κ` in
spaces with polar coordinates of curvature `κ` and antipodal directions there are only finitely many
isometries. An isometry is given by its graph. -/
theorem finite_setOf_partialIsometry (hK : K.IsAntipodal) (hK2 : K.HasAntipodes)
    (hK' : K'.IsAntipodal) (hK2' : K'.HasAntipodes) (hH : H.Finite) (hH' : H'.Finite)
    (hc : IsCompact (polyhedron H))
    (hsmall : ∀ p ∈ polyhedron H, ∀ q ∈ polyhedron H, √κ * dist p q < π)
    (hsmall' : ∀ p ∈ polyhedron H', ∀ q ∈ polyhedron H', √κ * dist p q < π) :
    {R : Set (X × Y) | (∀ {p p' q q'}, (p, q) ∈ R → (p', q') ∈ R → dist p p' = dist q q') ∧
      Prod.fst '' R = polyhedron H ∧ Prod.snd '' R = polyhedron H'}.Finite := by
  have hfin := (finite_metricExtremePoints hK hK2 hH hsmall).prod
    (finite_metricExtremePoints hK' hK2' hH' hsmall')
  refine Set.Finite.of_injOn (f := fun R => R ∩ metricExtremePoints (polyhedron H) ×ˢ
    metricExtremePoints (polyhedron H')) (fun R _ => inter_subset_right) ?_ hfin.finite_subsets
  have key {R R' : Set (X × Y)}
      (hR : (∀ {p p' q q'}, (p, q) ∈ R → (p', q') ∈ R → dist p p' = dist q q') ∧
        Prod.fst '' R = polyhedron H ∧ Prod.snd '' R = polyhedron H')
      (hR' : (∀ {p p' q q'}, (p, q) ∈ R' → (p', q') ∈ R' → dist p p' = dist q q') ∧
        Prod.fst '' R' = polyhedron H ∧ Prod.snd '' R' = polyhedron H')
      (h : R ∩ metricExtremePoints (polyhedron H) ×ˢ metricExtremePoints (polyhedron H') ⊆ R') :
      R ⊆ R' := fun ⟨p, q⟩ hpq =>
    mem_of_extreme hK hH hc hsmall hR.1 hR'.1 hR.2.1 hR'.2.1
      (fun p hp q hpq => h ⟨hpq, hp, extreme_of_mem hR.1 hR.2.1 hR.2.2 hpq hp⟩) K' _ p q rfl hpq
  intro R hR R' hR' h
  have h : R ∩ metricExtremePoints (polyhedron H) ×ˢ metricExtremePoints (polyhedron H') =
    R' ∩ metricExtremePoints (polyhedron H) ×ˢ metricExtremePoints (polyhedron H') := h
  exact subset_antisymm (key hR hR' (h.subset.trans inter_subset_left))
    (key hR' hR (h.symm.subset.trans inter_subset_left))

end Isometries

end TopComb.PolyhedralSpaces
