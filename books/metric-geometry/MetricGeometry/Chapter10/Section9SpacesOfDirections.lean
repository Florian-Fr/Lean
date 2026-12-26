module

public import TopComb.AlexandrovDirections.Overview

/-!
# Chapter 10, Section 9: spaces of directions and tangent cones

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 379 and 390–393: 10.8.6, 10.9.1
and 10.9.3–10.9.7.

Alexandrov spaces are the spaces with `IsAlexandrov k X`, the dimension is the Hausdorff dimension,
and finite-dimensional means `dimH univ ≠ ⊤`. The space of directions `Σ_p` is `SpaceOfDirections
p`, the completion of the space of directions of shortest paths from `p` with the angle as distance.
The cone `K_p` over it is `TangentCone p = KCone 0 (SpaceOfDirections p)` with the origin `apex`,
and `IsTangentCone p o` means that the pointed spaces `(λX, p)` converge to the space of `o` with
the base point `o` for `λ → ∞`, the Gromov-Hausdorff tangent cone. The unit sphere `S^{n-1}` of `ℝⁿ`
with the angular metric is `AngSphere (EuclideanSpace ℝ (Fin n))`.
-/

@[expose] public section

open Real Set Metric TopComb.LengthSpaces TopComb.AlexandrovSpaces TopComb.AlexandrovCones
open TopComb.Discontinuity TopComb.MetricCones TopComb.MetricCones.KCone TopComb.MetricAngles
open TopComb.TangentCones TopComb.PointedConvergence TopComb.AlexandrovDirections
open scoped ENNReal

namespace MetricGeometry

variable {X : Type*} [MetricSpace X] {k : ℝ} {n : ℕ}

/-! ### Compactness and the tangent cone -/

variable (k) in
/-- **Proposition 10.9.1** (p. 390): the space of directions at every point of a finite-dimensional
Alexandrov space is compact. -/
theorem proposition_10_9_1 [H : IsAlexandrov k X] (hX : dimH (univ : Set X) ≠ ⊤) (p : X) :
    CompactSpace (SpaceOfDirections p) :=
  H.compactSpace_spaceOfDirections k hX p

variable (k) in
/-- **Theorem 10.9.3** (p. 391): at every point of a finite-dimensional Alexandrov space the
Gromov-Hausdorff tangent cone exists and is the cone `K_p` over the space of directions. Every
complete pointed space that is a Gromov-Hausdorff tangent cone at `p` is isometric to `K_p`, with
the origin as base point. -/
theorem theorem_10_9_3 [H : IsAlexandrov k X] (hX : dimH (univ : Set X) ≠ ⊤) (p : X) :
    IsTangentCone p (apex : TangentCone p) ∧
      ∀ {C : Type*} [MetricSpace C] [CompleteSpace C] (o : C), IsTangentCone p o →
        PointedIsometric (apex : TangentCone p) o := by
  have h := H.isTangentCone_apex k hX p
  have := H.properSpace_of_dimH_ne_top X k hX
  have : ProperSpace (TangentCone p) := h.properSpace
  exact ⟨h, fun o ho => h.pointedIsometric ho⟩

variable (k) in
/-- **Remark 10.9.4** (p. 392), the logarithmic map: in a finite-dimensional Alexandrov space the
map `logMap p` to the tangent cone changes the distance of `x` and `y` at most by `ε * (dist x p +
dist y p)` for `x` and `y` near `p`. -/
theorem remark_10_9_4_logarithm [H : IsAlexandrov k X] (hX : dimH (univ : Set X) ≠ ⊤) (p : X)
    {ε : ℝ} (hε : 0 < ε) : ∃ r > 0, ∀ x ∈ closedBall p r, ∀ y ∈ closedBall p r,
      |dist (logMap p x) (logMap p y) - dist x y| ≤ ε * (dist x p + dist y p) :=
  H.exists_abs_dist_logMap_sub_le k hX p hε

variable (k) in
/-- **Remark 10.9.4** (p. 392), angles: for a point `p` of a finite-dimensional Alexandrov space and
`ε > 0` there is `r > 0` such that the comparison angle at `p` of points `x` and `y` with positive
distances less than `r` from `p` differs by less than `ε` from the angle of any two shortest paths
from `p` to `x` and `y`. The comparison angle can be taken in the plane of any curvature `k'`. -/
theorem remark_10_9_4 [H : IsAlexandrov k X] (hX : dimH (univ : Set X) ≠ ⊤) (p : X) (k' : ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∃ r > 0, ∀ x y, 0 < dist p x → dist p x < r → 0 < dist p y →
      dist p y < r → ∀ γ η : ShortestFrom p, IsShortestTo γ x → IsShortestTo η y →
        |compAngle k' (dist p x) (dist p y) (dist x y) - upperAngle γ.toFun η.toFun| < ε := by
  obtain ⟨r, hr, h⟩ := H.exists_abs_compAngle_sub_upperAngle_lt k hX p k' hε
  exact ⟨r, hr, fun x y hx hxr hy hyr => h x (mem_closedBall'.2 hxr.le) y (mem_closedBall'.2 hyr.le)
    (dist_pos.1 hx).symm (dist_pos.1 hy).symm⟩

/-- The angle in `remark_10_9_4` is an angle in the strict sense: any two shortest paths from a
point of an Alexandrov space form an angle, and it is the distance of their directions. -/
theorem angle_eq_dist_direction [H : IsAlexandrov k X] {p : X} (γ η : ShortestFrom p) :
    HasAngle γ.toFun η.toFun (upperAngle γ.toFun η.toFun) ∧
      dist (direction γ) (direction η) = upperAngle γ.toFun η.toFun := by
  have h : IsCBBOn (min k 0) (closedBall p 1) :=
    (H.anti_curvature (min_le_left k 0)).isCBBOn_univ.mono (subset_univ _)
  exact ⟨dist_direction γ η ▸ h.hasAngle_dist_direction (min_le_right _ _) one_pos γ η,
    dist_direction γ η⟩

variable (k) in
/-- **Corollary 10.9.5** (p. 392): the tangent cone at every point of an `n`-dimensional Alexandrov
space is an `n`-dimensional Alexandrov space of curvature at least `0`. -/
theorem corollary_10_9_5 [H : IsAlexandrov k X] (hn : dimH (univ : Set X) = n) (p : X) :
    IsAlexandrov 0 (TangentCone p) ∧ dimH (univ : Set (TangentCone p)) = n :=
  ⟨H.isAlexandrov_tangentCone k (hn ▸ ENNReal.natCast_ne_top n) p,
    (H.dimH_tangentCone k p).trans hn⟩

/-! ### The space of directions -/

variable (k) in
/-- **Corollary 10.9.6** (p. 393): for `n ≥ 2` the space of directions at every point of an
`n`-dimensional Alexandrov space is a nonempty compact Alexandrov space of curvature at least `1`
and dimension `n - 1`. -/
theorem corollary_10_9_6 [H : IsAlexandrov k X] (hn2 : 2 ≤ n) (hn : dimH (univ : Set X) = n)
    (p : X) : IsAlexandrov 1 (SpaceOfDirections p) ∧ Nonempty (SpaceOfDirections p) ∧
      CompactSpace (SpaceOfDirections p) ∧
      dimH (univ : Set (SpaceOfDirections p)) = (n - 1 : ℕ) := by
  have hX : dimH (univ : Set X) ≠ ⊤ := hn ▸ ENNReal.natCast_ne_top n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨H.isAlexandrov_spaceOfDirections k hX (by rw [hn]; exact_mod_cast (by omega : m + 1 ≠ 1))
    p, (H.nonempty_spaceOfDirections_iff k p).2 ?_, H.compactSpace_spaceOfDirections k hX p,
    H.dimH_spaceOfDirections hn p⟩
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  rw [subsingleton_univ.dimH_zero] at hn
  exact m.succ_ne_zero (by exact_mod_cast hn.symm)

variable (k) in
/-- **Corollary 10.9.6** (p. 393), dimension one: the space of directions at a point of a
one-dimensional Alexandrov space consists of one point or of two points at distance `π`. -/
theorem corollary_10_9_6_one [H : IsAlexandrov k X] (hn : dimH (univ : Set X) = 1) (p : X) :
    (∃ ξ : SpaceOfDirections p, ∀ θ, θ = ξ) ∨
      ∃ ξ ζ : SpaceOfDirections p, dist ξ ζ = π ∧ ∀ θ, θ = ξ ∨ θ = ζ :=
  H.spaceOfDirections_of_dimH_eq_one hn p

variable (k) in
/-- **Theorem 10.8.6** (p. 379): the space of directions at a point of an `n`-dimensional Alexandrov
space, `n ≥ 2`, is an Alexandrov space of curvature at least `1` and dimension `n - 1`; for `n = 1`
it has one or two points. -/
theorem theorem_10_8_6 [H : IsAlexandrov k X] (hn : dimH (univ : Set X) = n) (p : X) :
    (2 ≤ n → IsAlexandrov 1 (SpaceOfDirections p) ∧
      dimH (univ : Set (SpaceOfDirections p)) = (n - 1 : ℕ)) ∧
    (n = 1 → (univ : Set (SpaceOfDirections p)).encard = 1 ∨
      (univ : Set (SpaceOfDirections p)).encard = 2) := by
  refine ⟨fun h => ?_, ?_⟩
  · have := corollary_10_9_6 k h hn p
    exact ⟨this.1, this.2.2.2⟩
  · rintro rfl
    rcases corollary_10_9_6_one k (by simpa using hn) p with ⟨ξ, h⟩ | ⟨ξ, ζ, h1, h2⟩
    · exact .inl (encard_eq_one.2 ⟨ξ, eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun θ _ => h θ⟩⟩)
    · refine .inr (encard_eq_two.2 ⟨ξ, ζ, ?_, (eq_univ_of_forall h2).symm⟩)
      rintro rfl
      exact pi_ne_zero (h1.symm.trans (dist_self ξ))

variable (k) in
/-- **The dimension of cones**, used for Corollary 10.9.6 (p. 393): the `k`-cone over a nonempty
Alexandrov space of curvature at least `1` and dimension `m` has the dimension `m + 1`. -/
theorem dimension_of_cone {A : Type*} [MetricSpace A] [Nonempty A] [IsAlexandrov 1 A] {m : ℕ}
    (hm : dimH (univ : Set A) = m) : dimH (univ : Set (KCone k A)) = (m + 1 : ℕ) := by
  rw [dimH_kCone A k, hm]
  norm_cast

/-! ### Regular points -/

/-- **Definition 10.9.7** (p. 393): a point `p` is regular if the space of directions at `p` is
isometric to the unit sphere `S^{n-1}`. -/
theorem definition_10_9_7 (p : X) : IsRegularPoint n p ↔
    Nonempty (SpaceOfDirections p ≃ᵢ AngSphere (EuclideanSpace ℝ (Fin n))) := Iff.rfl

/-- **Definition 10.9.7** (p. 393), the equivalent condition: a point `p` is regular if and only if
the tangent cone at `p` is isometric to `ℝⁿ`. The isometry need not send the origin to `0`. -/
theorem definition_10_9_7_cone (p : X) :
    IsRegularPoint n p ↔ Nonempty (TangentCone p ≃ᵢ EuclideanSpace ℝ (Fin n)) :=
  isRegularPoint_iff_nonempty_isometryEquiv

/-- **Definition 10.9.7** (p. 393): in the definition the number `n` is the dimension of the space,
because an Alexandrov space with a point whose space of directions is isometric to `S^{n-1}` has the
dimension `n`. -/
theorem definition_10_9_7_dimension [IsAlexandrov k X] {p : X} (h : IsRegularPoint n p) :
    dimH (univ : Set X) = n :=
  h.dimH_eq k

end MetricGeometry
