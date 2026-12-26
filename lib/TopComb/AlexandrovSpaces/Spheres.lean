module

public import TopComb.AlexandrovSpaces.Quotients
public import TopComb.LengthSpaces.ModelSpaces

/-!
# Unit spheres and their quotients

* `isAlexandrov_angSphere`: the unit sphere with the angular metric in a real inner product space of
  dimension at least two is an Alexandrov space of curvature at least `1`.
* `isAlexandrov_quotient_angSphere`: **the quotient of a unit sphere by a group of isometries with
  closed orbits is an Alexandrov space of curvature at least `1`** (D. Burago, Y. Burago, S. Ivanov,
  *A Course in Metric Geometry*, 2001, p. 356).
* `antipodalAction`: the action of the group `{1, -1}` on the unit sphere. The quotient is the
  projective space with its metric of curvature `1`, and `dist_projective` is the formula
  `min θ (π - θ)` for the distance of two lines with angle `θ`.
-/

@[expose] public section

open Real Set Metric Module TauCeti TopComb.LengthSpaces MulAction TopComb.Discontinuity
open scoped Topology

namespace TopComb.AlexandrovSpaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A unit sphere in a space of dimension at least two is a geodesic space for the angular metric.
Opposite points are joined by a shortest path through any third point. -/
theorem isGeodesicSpace_angSphere (h : 1 < Module.rank ℝ E) : IsGeodesicSpace (AngSphere E) := by
  have key (x y : AngSphere E) (hxy : dist x y < π) : ∃ γ : ℝ → AngSphere E,
      IsGeodesicSegment γ x y :=
    (IsCBBSpace.isCBBOn_univ (κ := 1)).exists_isGeodesicSegment (mem_univ x) (mem_univ y)
      (by rwa [sqrt_one, one_mul])
  refine ⟨fun x y => ?_⟩
  rcases (AngSphere.dist_le_pi x y).lt_or_eq with hxy | hxy
  · exact key x y hxy
  -- a third point
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m : AngSphere E, dist x m < π ∧ dist m y < π := by
    obtain ⟨v, hv⟩ : ∃ v : E, v ∉ Submodule.span ℝ {(x : E)} := by
      by_contra! hall
      have : Submodule.span ℝ {(x : E)} = ⊤ := Submodule.eq_top_iff'.2 hall
      have hr := rank_span_le (R := ℝ) {(x : E)}
      rw [this, rank_top, Cardinal.mk_singleton] at hr
      exact absurd h (not_lt.2 hr)
    have hv0 : v ≠ 0 := by
      rintro rfl; exact hv (Submodule.zero_mem _)
    let m : AngSphere E := ⟨(‖v‖⁻¹ : ℝ) • v, by simp [norm_smul, hv0]⟩
    have hne (w : AngSphere E) (hw : (w : E) = x ∨ (w : E) = -x) : m ≠ w := fun hmw => by
      have h1 : v = ‖v‖ • (m : E) := by simp [m, smul_smul, hv0]
      refine hv (h1 ▸ Submodule.smul_mem _ _ ?_)
      rw [hmw]
      rcases hw with hw | hw <;> rw [hw]
      · exact Submodule.mem_span_singleton_self _
      · exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
    have hy : y = -x := by
      have := AngSphere.dist_neg_left x y
      rw [hxy, sub_self] at this
      exact (dist_eq_zero.1 this).symm
    refine ⟨m, lt_of_le_of_ne (AngSphere.dist_le_pi _ _) fun h0 => ?_,
      lt_of_le_of_ne (AngSphere.dist_le_pi _ _) fun h0 => ?_⟩
    · have := AngSphere.dist_neg_left x m
      rw [h0, sub_self] at this
      exact hne (-x) (.inr rfl) (dist_eq_zero.1 this).symm
    · have := AngSphere.dist_neg_right m x
      rw [← hy, h0] at this
      exact hne x (.inl rfl) (dist_eq_zero.1 (by linarith))
  obtain ⟨γ₁, h₁⟩ := key x m hm₁
  obtain ⟨γ₂, h₂⟩ := key m y hm₂
  have hd : dist x m + dist m y = dist x y := by
    have := AngSphere.dist_neg_left x y
    rw [hxy, sub_self] at this
    rw [← dist_eq_zero.1 this, AngSphere.dist_neg_right, dist_comm m x, AngSphere.dist_neg_right,
      dist_self]
    ring
  obtain ⟨σ, hσ, -, hx, hy⟩ := exists_isShortestOn_through h₁ h₂ hd
  refine ⟨fun t => σ (t * dist x y - dist x m), isGeodesicSegment_of_dist_le_mul_abs
    (by simp [hx]) (by simp [← hd, hy]) fun s hs t ht => ?_⟩
  have hmem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
      u * dist x y - dist x m ∈ Icc (-dist x m) (dist m y) :=
    ⟨by linarith [mul_nonneg hu.1 (dist_nonneg (x := x) (y := y))],
      by linarith [mul_le_of_le_one_left (dist_nonneg (x := x) (y := y)) hu.2]⟩
  rw [hσ _ (hmem hs) _ (hmem ht), show s * dist x y - dist x m - (t * dist x y - dist x m) =
    dist x y * (s - t) by ring, abs_mul, abs_of_nonneg dist_nonneg]

/-- **Unit spheres are Alexandrov spaces** of curvature at least `1`, for the angular metric, in
real inner product spaces of dimension at least two. -/
theorem isAlexandrov_angSphere [CompleteSpace (AngSphere E)] (h : 1 < Module.rank ℝ E) :
    IsAlexandrov 1 (AngSphere E) :=
  { (inferInstance : IsCBBSpace 1 (AngSphere E)) with
    completeSpace := inferInstance
    isGeodesicSpace := isGeodesicSpace_angSphere h
    sqrt_mul_dist_le := fun x y => by
      rw [sqrt_one, one_mul]; exact AngSphere.dist_le_pi x y }

/-- **Quotients of spheres** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
p. 356): if a group acts by isometries with closed orbits on the unit sphere of a Euclidean space of
dimension at least two, then the quotient is an Alexandrov space of curvature at least `1`. -/
theorem isAlexandrov_quotient_angSphere [FiniteDimensional ℝ E] (hE : 2 ≤ finrank ℝ E)
    {G : Type*} [Group G] [MulAction G (AngSphere E)] [IsIsometricSMul G (AngSphere E)]
    (h : ∀ x : AngSphere E, IsClosed (orbit G x)) :
    letI := quotientMetricSpace h
    IsAlexandrov 1 (orbitRel.Quotient G (AngSphere E)) :=
  have := isAlexandrov_angSphere (E := E) (by rw [← finrank_eq_rank]; exact_mod_cast hE)
  isAlexandrov_quotient h

/-! ### The projective space -/

section Sign

/-- The distance of two orbits of the group `{1, -1}`. -/
theorem dist_mk_mk_units {X : Type*} [PseudoMetricSpace X] [MulAction ℤˣ X]
    [IsIsometricSMul ℤˣ X] (x y : X) :
    dist (⟦x⟧ : orbitRel.Quotient ℤˣ X) ⟦y⟧ = min (dist x y) (dist x ((-1 : ℤˣ) • y)) := by
  rw [orbitRel.Quotient.dist_mk_mk]
  have hb : BddBelow (range fun g : ℤˣ => dist x (g • y)) :=
    ⟨0, by rintro _ ⟨g, rfl⟩; exact dist_nonneg⟩
  refine le_antisymm (le_min ?_ (ciInf_le hb _)) (le_ciInf fun g => ?_)
  · simpa using ciInf_le hb 1
  · rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_smul]; exact min_le_left _ _
    · exact min_le_right _ _

/-- The action of the group `{1, -1}` on the unit sphere, where `-1` is the antipodal map. -/
instance antipodalAction : MulAction ℤˣ (AngSphere E) where
  smul g x := ⟨g • (x : E), by
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp⟩
  one_smul x := AngSphere.ext (one_smul ℤˣ (x : E))
  mul_smul g h x := AngSphere.ext (mul_smul g h (x : E))

omit [InnerProductSpace ℝ E] in
@[simp] theorem coe_units_smul (g : ℤˣ) (x : AngSphere E) :
    ((g • x : AngSphere E) : E) = g • (x : E) := rfl

omit [InnerProductSpace ℝ E] in
theorem neg_one_units_smul (x : AngSphere E) : (-1 : ℤˣ) • x = -x :=
  AngSphere.ext (by simp)

instance : IsIsometricSMul ℤˣ (AngSphere E) :=
  ⟨fun g => Isometry.of_dist_eq fun x y => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · simp only [one_smul]
    · simp only [neg_one_units_smul, AngSphere.dist_neg_neg]⟩

/-- **The metric of the projective space**: the distance of the lines through the unit vectors `x`
and `y` is the smaller one of the two angles between them. -/
theorem dist_projective (x y : AngSphere E) :
    dist (⟦x⟧ : orbitRel.Quotient ℤˣ (AngSphere E)) ⟦y⟧ = min (dist x y) (π - dist x y) := by
  rw [dist_mk_mk_units, neg_one_units_smul, AngSphere.dist_neg_right]

/-- **The projective space** of a Euclidean space of dimension at least two is an Alexandrov space
of curvature at least `1`. -/
theorem isAlexandrov_projective [CompleteSpace (AngSphere E)] (h : 1 < Module.rank ℝ E) :
    letI := quotientMetricSpace (isClosed_orbit_of_finite (G := ℤˣ) (X := AngSphere E))
    IsAlexandrov 1 (orbitRel.Quotient ℤˣ (AngSphere E)) :=
  have := isAlexandrov_angSphere h
  isAlexandrov_quotient_of_finite

end Sign

end TopComb.AlexandrovSpaces
