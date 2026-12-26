module

public import TopComb.AlexandrovSpaces.Hinge
public import TopComb.AlexandrovSpaces.LocalQuadruples

/-!
# Equivalent conditions for Alexandrov spaces, and change of the bound

* `IsAlexandrov.quadruple`: in an Alexandrov space of curvature at least `κ` the three comparison
  angles at `p` for the points `a`, `b`, `c` have sum at most `2π`, for all `p`, `a`, `b`, `c`.
* `isAlexandrov_iff_quadruple`: a complete geodesic space, with diameter at most `π / √κ` if
  `κ > 0`, is an Alexandrov space if and only if the quadruple condition holds.
* `curvatureGE_iff_quadruple_of_ne`: the local quadruple condition for four different points.
* `isAlexandrov_tfae`: the distance condition, the monotonicity condition, the angle condition and
  the quadruple condition are equivalent, each for all triangles.
* `IsAlexandrov.anti_curvature`: **an Alexandrov space of curvature at least `κ` is an Alexandrov
  space of curvature at least `κ'` for all `κ' ≤ κ`**. For `κ > 0` this uses the bound `2π / √κ` for
  the perimeter of triangles, because the comparison with the bound `κ'` concerns more triangles.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.AlexandrovSpaces

/-- The comparison angle is zero if the first side has length zero. -/
theorem compAngle_zero_side_left (κ b c : ℝ) : compAngle κ 0 b c = 0 := by
  rw [compAngle, compHav_of_sn_eq_zero_left (curvatureSine_zero_right κ)]
  simp

/-- The comparison angle is zero if the second side has length zero. -/
theorem compAngle_zero_side_right (κ a c : ℝ) : compAngle κ a 0 c = 0 := by
  rw [compAngle_comm, compAngle_zero_side_left]

variable {X : Type*} [MetricSpace X] {κ κ' : ℝ}

/-- If comparison angles are bounded by the angles between shortest paths, then the quadruple
condition holds, because three angles at a point have sum at most `2π`. -/
private theorem quadruple_of_le_upperAngle [IsGeodesicSpace X] [CurvatureGE κ X] {p a b c : X}
    {P : X → X → Prop} (h : ∀ (x y : X) (γ η : ℝ → X), IsShortestOn γ (Icc 0 (dist p x)) →
      IsShortestOn η (Icc 0 (dist p y)) → γ 0 = p → η 0 = p → γ (dist p x) = x → η (dist p y) = y →
      0 < dist p x → 0 < dist p y → P x y →
      compAngle κ' (dist p x) (dist p y) (dist x y) ≤ upperAngle γ η)
    (hpa : 0 < dist p a) (hpb : 0 < dist p b) (hpc : 0 < dist p c)
    (hab : P a b) (hbc : P b c) (hca : P c a) :
    compAngle κ' (dist p a) (dist p b) (dist a b) + compAngle κ' (dist p b) (dist p c) (dist b c) +
      compAngle κ' (dist p c) (dist p a) (dist c a) ≤ 2 * π := by
  obtain ⟨_, h₁⟩ := IsGeodesicSpace.exists_isGeodesicSegment p a
  obtain ⟨_, h₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment p b
  obtain ⟨_, h₃⟩ := IsGeodesicSpace.exists_isGeodesicSegment p c
  obtain ⟨α, hα, α0, αa, -⟩ := exists_isShortestOn h₁
  obtain ⟨β, hβ, β0, βb, -⟩ := exists_isShortestOn h₂
  obtain ⟨δ, hδ, δ0, δc, -⟩ := exists_isShortestOn h₃
  have k1 := h a b α β hα hβ α0 β0 αa βb hpa hpb hab
  have k2 := h b c β δ hβ hδ β0 δ0 βb δc hpb hpc hbc
  have k3 := h c a δ α hδ hα δ0 α0 δc αa hpc hpa hca
  have := CurvatureGE.upperAngle_add_add_le (κ := κ) hpa hpb hpc hα hβ hδ (α0.trans β0.symm)
    (α0.trans δ0.symm)
  linarith

variable (κ) in
/-- **The quadruple condition in an Alexandrov space** of curvature at least `κ`: for all points
`p`, `a`, `b`, `c` the three comparison angles at `p` have sum at most `2π`. There is no condition
on the points or on the perimeters; a comparison angle is `0` by definition if one of the sides at
`p` has length `0` or `π / √κ`. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Proposition 10.1.1, for the comparison in the large.) -/
theorem IsAlexandrov.quadruple [h : IsAlexandrov κ X] (p a b c : X) :
    compAngle κ (dist p a) (dist p b) (dist a b) + compAngle κ (dist p b) (dist p c) (dist b c) +
      compAngle κ (dist p c) (dist p a) (dist c a) ≤ 2 * π := by
  have := h.isGeodesicSpace
  have hle (x y z : ℝ) := compAngle_le_pi κ x y z
  rcases (dist_nonneg (x := p) (y := a)).eq_or_lt with ha | ha
  · rw [← ha, compAngle_zero_side_left, compAngle_zero_side_right]
    linarith [hle (dist p b) (dist p c) (dist b c), pi_pos]
  rcases (dist_nonneg (x := p) (y := b)).eq_or_lt with hb | hb
  · rw [← hb, compAngle_zero_side_left, compAngle_zero_side_right]
    linarith [hle (dist p c) (dist p a) (dist c a), pi_pos]
  rcases (dist_nonneg (x := p) (y := c)).eq_or_lt with hc | hc
  · rw [← hc, compAngle_zero_side_left, compAngle_zero_side_right]
    linarith [hle (dist p a) (dist p b) (dist a b), pi_pos]
  refine quadruple_of_le_upperAngle (κ := κ) (P := fun _ _ => True)
    (fun x y γ η hγ hη γ0 η0 γx ηy hx hy _ => ?_) ha hb hc trivial trivial trivial
  have := h.compAngle_le_upperAngle hx.le hy.le hγ hη (γ0.trans η0.symm)
  rwa [γx, ηy] at this

/-- **Alexandrov spaces in terms of distances between four points**: a complete geodesic space, with
distances at most `π / √κ` if `κ > 0`, is an Alexandrov space of curvature at least `κ` if and only
if the quadruple condition holds. In the condition on the right only quadruples whose three
triangles have perimeter less than `2π / √κ` occur; by `IsAlexandrov.quadruple` it then holds for
all. -/
theorem isAlexandrov_iff_quadrupleOn [CompleteSpace X] [IsGeodesicSpace X]
    (hd : ∀ x y : X, √κ * dist x y ≤ π) : IsAlexandrov κ X ↔ QuadrupleOn κ (univ : Set X) :=
  ⟨fun h p _ a _ b _ c _ _ _ _ _ _ _ => h.quadruple κ p a b c, fun h =>
    { isCBBSpace_iff_quadruple.2 fun p a b c =>
        h p (mem_univ p) a (mem_univ a) b (mem_univ b) c (mem_univ c) with
      completeSpace := inferInstance
      isGeodesicSpace := inferInstance
      sqrt_mul_dist_le := hd }⟩

/-- **Equivalent conditions for Alexandrov spaces.** Let `X` be a complete geodesic space, with
distances at most `π / √κ` if `κ > 0`. The following conditions are equivalent, each for all
triangles:
1. `X` is an Alexandrov space of curvature at least `κ`.
2. Distance condition: for `m` between `x` and `y` the distance `dist z m` is at least the
   corresponding distance in the model triangle, which is given by Stewart's theorem.
3. Monotonicity condition: the comparison angle at `p` for `a'`, `b` is at least that for `a`, `b`
   if `a'` lies between `p` and `a`. Only triangles of perimeter less than `2π / √κ` are considered.
4. Angle condition: angles between shortest paths are at least the comparison angles, and adjacent
   angles have sum at most `π`.
5. Quadruple condition: the three comparison angles at `p` for `a`, `b`, `c` have sum at most `2π`.

(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Sections 4.3, 4.6 and
10.1.) -/
theorem isAlexandrov_tfae [CompleteSpace X] [IsGeodesicSpace X]
    (hd : ∀ x y : X, √κ * dist x y ≤ π) : List.TFAE [
      IsAlexandrov κ X,
      ∀ x y z m : X, dist x m + dist m y = dist x y →
        curvatureSine κ (dist m y) * hav κ (dist z x) +
            curvatureSine κ (dist x m) * hav κ (dist z y) -
          2 * (curvatureSine κ (dist x y / 2) * curvatureSine κ (dist x m / 2) *
            curvatureSine κ (dist m y / 2)) ≤ curvatureSine κ (dist x y) * hav κ (dist z m),
      ∀ p a b a' : X, dist p a' + dist a' a = dist p a →
        √κ * (dist p a + dist a b + dist b p) < 2 * π → 0 < dist p b → 0 < dist p a' →
        compAngle κ (dist p a) (dist p b) (dist a b) ≤
          compAngle κ (dist p a') (dist p b) (dist a' b),
      (∀ (γ η : ℝ → X) (a b : ℝ), 0 < a → 0 < b → IsShortestOn γ (Icc 0 a) →
        IsShortestOn η (Icc 0 b) → γ 0 = η 0 →
        compAngle κ a b (dist (γ a) (η b)) ≤ upperAngle γ η) ∧
      ∀ (γ η : ℝ → X) (a b c : ℝ), 0 < a → 0 < b → 0 < c → IsShortestOn γ (Icc (-a) b) →
        IsShortestOn η (Icc 0 c) → γ 0 = η 0 →
        upperAngle γ η + upperAngle η (fun t => γ (-t)) ≤ π,
      ∀ p a b c : X,
        compAngle κ (dist p a) (dist p b) (dist a b) +
          compAngle κ (dist p b) (dist p c) (dist b c) +
          compAngle κ (dist p c) (dist p a) (dist c a) ≤ 2 * π] := by
  have mk (h : IsCBBSpace κ X) : IsAlexandrov κ X :=
    { h with
      completeSpace := inferInstance
      isGeodesicSpace := inferInstance
      sqrt_mul_dist_le := hd }
  tfae_have 1 → 2 := fun h x y z m hm => h.stewart_le κ hm
  tfae_have 2 → 1 := fun h => mk ⟨fun _ _ _ => IsGeodesicSpace.exists_isGeodesicSegment _ _,
    fun {x y z m} _ _ _ hm hp => by
      rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
      · refine (dist_eq_cevianDist_of_left hm hp ?_).ge
        linarith [dist_nonneg (x := x) (y := m), dist_nonneg (x := m) (y := y)]
      rw [cevianDist_le_iff_stewart (isModelTriangle_dist_add hm hp) dist_nonneg dist_nonneg
        (by rwa [hm]) dist_nonneg (hd _ _), hm]
      exact h x y z m hm⟩
  tfae_have 1 → 3 := fun h p a b a' ha hp hb ha' =>
    (h.isCBBOn univ).le_compAngle (mem_univ _) (mem_univ _) (mem_univ _) ha hp hb ha'
  tfae_have 3 → 1 := fun h => mk ⟨isCBBOn_iff_le_compAngle.2
    ⟨fun _ _ _ _ _ => IsGeodesicSpace.exists_isGeodesicSegment _ _,
      fun p _ a _ b _ a' ha hp hb ha' => h p a b a' ha hp hb ha'⟩⟩
  tfae_have 1 → 4 := fun h => ⟨fun γ η a b ha hb hγ hη h0 =>
    h.compAngle_le_upperAngle ha.le hb.le hγ hη h0,
    fun γ η a b c ha hb hc hγ hη h0 =>
      (CurvatureGE.upperAngle_add_eq_pi (κ := κ) ha hb hc hγ hη h0).le⟩
  tfae_have 4 → 1 := fun h => mk (isCBBSpace_iff_compAngle_le_upperAngle.2
    ⟨fun γ η a b ha hb hγ hη h0 _ => h.1 γ η a b ha hb hγ hη h0, h.2⟩)
  tfae_have 1 → 5 := fun h => h.quadruple κ
  tfae_have 5 → 1 := fun h => (isAlexandrov_iff_quadrupleOn hd).2
    fun p _ a _ b _ c _ _ _ _ _ _ _ => h p a b c
  tfae_finish

/-- The comparison angle between two sides of equal length is zero if the third side is zero. -/
theorem compAngle_self_zero {κ r : ℝ} (hr : 0 ≤ curvatureSine κ r) : compAngle κ r r 0 = 0 := by
  refine le_antisymm (compAngle_le_of_hav_le hr hr ⟨le_rfl, pi_pos.le⟩ ?_)
    (compAngle_nonneg _ _ _ _)
  simp

/-- **Curvature at least `κ` in terms of four different points**: a locally compact length space has
curvature at least `κ` if and only if every point has a neighbourhood `U` such that for all
different points `p`, `a`, `b`, `c` of `U` the three comparison angles at `p` have sum at most `2π`.
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition 10.1.1.) -/
theorem curvatureGE_iff_quadruple_of_ne [LocallyCompactSpace X] [IsLengthSpace X] :
    CurvatureGE κ X ↔ ∀ x : X, ∃ U ∈ 𝓝 x, ∀ p ∈ U, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U,
      p ≠ a → p ≠ b → p ≠ c → a ≠ b → b ≠ c → c ≠ a →
      compAngle κ (dist p a) (dist p b) (dist a b) +
        compAngle κ (dist p b) (dist p c) (dist b c) +
        compAngle κ (dist p c) (dist p a) (dist c a) ≤ 2 * π := by
  rw [curvatureGE_iff_quadrupleOn]
  refine forall_congr' fun x => ⟨fun ⟨U, hU, h⟩ => ?_, fun ⟨U, hU, h⟩ => ⟨U, hU, ?_⟩⟩
  · obtain ⟨r, hr, hper⟩ := exists_ball_perimeter_lt κ x
    exact ⟨U ∩ Metric.ball x r, inter_mem hU (Metric.ball_mem_nhds x hr),
      fun p hp a ha b hb c hc h₁ h₂ h₃ _ _ _ => h p hp.1 a ha.1 b hb.1 c hc.1 (dist_pos.2 h₁)
        (dist_pos.2 h₂) (dist_pos.2 h₃) (hper p hp.2 a ha.2 b hb.2) (hper p hp.2 b hb.2 c hc.2)
        (hper p hp.2 c hc.2 a ha.2)⟩
  · intro p hp a ha b hb c hc h₁ h₂ h₃ hab hbc hca
    have hle (x y z : ℝ) := compAngle_le_pi κ x y z
    have ha0 : 0 ≤ curvatureSine κ (dist p a) := (isModelTriangle_dist hab).sn_nonneg₂
    have hb0 : 0 ≤ curvatureSine κ (dist p b) := (isModelTriangle_dist hbc).sn_nonneg₂
    have hc0 : 0 ≤ curvatureSine κ (dist p c) := (isModelTriangle_dist hca).sn_nonneg₂
    rcases eq_or_ne a b with rfl | h₄
    · rw [dist_self, compAngle_self_zero ha0]
      linarith [hle (dist p a) (dist p c) (dist a c), hle (dist p c) (dist p a) (dist c a)]
    rcases eq_or_ne b c with rfl | h₅
    · rw [dist_self, compAngle_self_zero hb0]
      linarith [hle (dist p a) (dist p b) (dist a b), hle (dist p b) (dist p a) (dist b a)]
    rcases eq_or_ne c a with rfl | h₆
    · rw [dist_self, compAngle_self_zero hc0]
      linarith [hle (dist p c) (dist p b) (dist c b), hle (dist p b) (dist p c) (dist b c)]
    exact h p hp a ha b hb c hc (dist_pos.1 h₁) (dist_pos.1 h₂) (dist_pos.1 h₃) h₄ h₅ h₆

/-! ### Change of the bound -/

/-- **A lower curvature bound implies the smaller ones** in the large: an Alexandrov space of
curvature at least `κ` is an Alexandrov space of curvature at least `κ'` for all `κ' ≤ κ`. (D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 4.6.9, for the
comparison in the large.) -/
theorem IsAlexandrov.anti_curvature [h : IsAlexandrov κ X] (hκ : κ' ≤ κ) : IsAlexandrov κ' X := by
  have := h.completeSpace
  have := h.isGeodesicSpace
  have hd := h.sqrt_mul_dist_le
  have hs : √κ' ≤ √κ := sqrt_le_sqrt hκ
  have hd' (x y : X) : √κ' * dist x y ≤ π :=
    (mul_le_mul_of_nonneg_right hs dist_nonneg).trans (hd x y)
  refine (isAlexandrov_iff_quadrupleOn hd').2 fun p _ a _ b _ c _ => ?_
  refine quadruple_of_le_upperAngle (κ := κ)
    (P := fun x y => √κ' * (dist p x + dist x y + dist y p) < 2 * π)
    fun x y γ η hγ hη γ0 η0 γx ηy hx hy hP => ?_
  have hmod : IsModelTriangle κ' (dist p x) (dist p y) (dist x y) := by
    have := isModelTriangle_dist hP
    rw [dist_comm y p, dist_comm y x] at this
    exact this.swap
  have h0 : γ 0 = η 0 := γ0.trans η0.symm
  rcases (h.perimeter_le κ p x y).lt_or_eq with hP' | hP'
  · refine (compAngle_mono_curvature (κ := κ) ?_ hκ).trans ?_
    · have := isModelTriangle_dist hP'
      rw [dist_comm y p, dist_comm y x] at this
      exact this.swap
    · have := h.compAngle_le_upperAngle hx.le hy.le hγ hη h0
      rwa [γx, ηy] at this
  -- the perimeter is `2π / √κ`
  have hs0 : 0 < √κ := by
    refine (sqrt_nonneg κ).lt_of_ne fun h' => ?_
    rw [← h', zero_mul] at hP'
    linarith [pi_pos]
  rw [dist_comm y p] at hP'
  have hθ := upperAngle_nonneg γ η
  have hdeg (hw : dist x y = |dist p x - dist p y|) :
      compAngle κ' (dist p x) (dist p y) (dist x y) ≤ upperAngle γ η := by
    refine compAngle_le_of_hav_le hmod.sn_nonneg₁ hmod.sn_nonneg₂ ⟨hθ, upperAngle_le_pi _ _⟩ ?_
    rw [hw, hav_abs]
    have := mul_nonneg (mul_nonneg hmod.sn_nonneg₁ hmod.sn_nonneg₂)
      (show 0 ≤ (1 - cos (upperAngle γ η)) / 2 by linarith [cos_le_one (upperAngle γ η)])
    linarith
  rcases (hd p x).eq_or_lt with hx' | hx'
  · refine hdeg ?_
    have h1 : dist p x = dist p y + dist x y :=
      mul_left_cancel₀ hs0.ne' (by rw [mul_add]; linarith)
    rw [abs_of_nonneg (by linarith [dist_nonneg (x := x) (y := y)])]
    linarith
  rcases (hd p y).eq_or_lt with hy' | hy'
  · refine hdeg ?_
    have h1 : dist p y = dist p x + dist x y :=
      mul_left_cancel₀ hs0.ne' (by rw [mul_add]; linarith)
    rw [abs_sub_comm, abs_of_nonneg (by linarith [dist_nonneg (x := x) (y := y)])]
    linarith
  refine (compAngle_le_pi _ _ _ _).trans ?_
  by_contra! hlt
  have := perimeter_lt_of_upperAngle_lt hx hy hx' hy' hγ hη h0 hlt
  rw [γx, ηy] at this
  linarith

end TopComb.AlexandrovSpaces
