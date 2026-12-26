module

public import TopComb.AlexandrovSpaces.Overview

/-!
# Chapter 10, Section 1: one more definition

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, introduction to Chapter 10 and
Section 10.1, pp. 351–354.

A space of curvature at least `κ` is a metric space `X` with
`TopComb.LengthSpaces.CurvatureGE κ X`: every point has a neighbourhood in which the comparison with
triangles in the plane of curvature `κ` holds. `TopComb.AlexandrovSpaces.IsAlexandrov κ X` is the
notion of an Alexandrov space in which the comparison holds for all triangles; for the definition by
small triangles this is the globalization theorem, Theorem 10.3.1. The comparison angle with sides
`a`, `b` and opposite side `c` is `compAngle κ a b c`. Geodesics are curves parametrized by arc
length that are locally shortest paths (`IsLocalGeodesicOn`), shortest paths are `IsShortestOn`.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces
open scoped Topology

namespace MetricGeometry

variable {X : Type*} [MetricSpace X] {κ : ℝ}

/-- **Alexandrov spaces** of curvature at least `κ` (p. 351): complete metric spaces in which any
two points are joined by a shortest path, in which the comparison holds for all triangles, and which
for `κ > 0` have distances at most `π / √κ`. The bound for the distances replaces the list of
excluded one-dimensional spaces. -/
theorem definition_alexandrov_space : IsAlexandrov κ X ↔
    CompleteSpace X ∧ IsGeodesicSpace X ∧ IsCBBSpace κ X ∧
      (0 < κ → ∀ x y : X, dist x y ≤ π / √κ) := by
  refine ⟨fun h => ⟨h.completeSpace, h.isGeodesicSpace, h.toIsCBBSpace, fun hκ => h.dist_le hκ⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ => { h₃ with
      completeSpace := h₁
      isGeodesicSpace := h₂
      sqrt_mul_dist_le := fun x y => ?_ }⟩
  rcases le_or_gt κ 0 with hκ | hκ
  · rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; exact pi_pos.le
  · have := h₄ hκ x y
    rwa [le_div_iff₀ (sqrt_pos.2 hκ), mul_comm] at this

/-- **Equivalent definitions** (p. 352): in a complete space with shortest paths, and with distances
at most `π / √κ` if `κ > 0`, the conditions for distances, for the monotonicity of comparison
angles, for angles, and for quadruples are equivalent, each for all triangles. The distance
condition says that the distance from `z` to a point `m` between `x` and `y` is at least that in the
comparison triangle; it is written with Stewart's theorem. -/
theorem definition_alexandrov_space_tfae [CompleteSpace X] [IsGeodesicSpace X]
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
          compAngle κ (dist p c) (dist p a) (dist c a) ≤ 2 * π] :=
  isAlexandrov_tfae hd

/-- **Proposition 10.1.1** (p. 353), the quadruple condition: a locally compact length space has
curvature at least `κ` if and only if every point has a neighbourhood `U` such that for any four
different points `a`, `b`, `c`, `d` of `U` the comparison angles at `a` satisfy
`∠bac + ∠cad + ∠dab ≤ 2π`. -/
theorem proposition_10_1_1 [LocallyCompactSpace X] [IsLengthSpace X] :
    CurvatureGE κ X ↔ ∀ x : X, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → c ≠ d → d ≠ b →
      compAngle κ (dist a b) (dist a c) (dist b c) +
        compAngle κ (dist a c) (dist a d) (dist c d) +
        compAngle κ (dist a d) (dist a b) (dist d b) ≤ 2 * π :=
  curvatureGE_iff_quadruple_of_ne

/-- **Exercise 10.1.2** (p. 353): geodesics in a space of curvature at least `κ` do not branch. If
the geodesic `γ` on the interval `s` and the geodesic `σ` on the interval `t` have a common piece on
`[a, b]`, `a < b`, then they are pieces of one geodesic. The parameters are chosen such that `γ` and
`σ` agree on `[a, b]`. -/
theorem exercise_10_1_2 [CurvatureGE κ X] {γ σ : ℝ → X} {s t : Set ℝ} (hs : s.OrdConnected)
    (ht : t.OrdConnected) (hγ : IsLocalGeodesicOn γ s) (hσ : IsLocalGeodesicOn σ t) {a b : ℝ}
    (hab : a < b) (habs : Icc a b ⊆ s ∩ t) (h : EqOn γ σ (Icc a b)) :
    ∃ τ : ℝ → X, IsLocalGeodesicOn τ (s ∪ t) ∧ EqOn τ γ s ∧ EqOn τ σ t :=
  exists_isLocalGeodesicOn_union (κ := κ) hs ht hγ hσ hab (habs ⟨le_rfl, hab.le⟩)
    (habs ⟨hab.le, le_rfl⟩) h

/-- **Exercise 10.1.3** (p. 353): if the quadruple condition holds near a point, then the three
angles between three shortest paths from this point have sum at most `2π`. -/
theorem exercise_10_1_3 {γ₁ γ₂ γ₃ : ℝ → X} {l₁ l₂ l₃ θ₁₂ θ₂₃ θ₃₁ : ℝ} {U : Set X}
    (hU : U ∈ 𝓝 (γ₁ 0)) (hq : QuadrupleOn κ U) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃)
    (h₁ : IsShortestOn γ₁ (Icc 0 l₁)) (h₂ : IsShortestOn γ₂ (Icc 0 l₂))
    (h₃ : IsShortestOn γ₃ (Icc 0 l₃)) (h₁₂ : γ₁ 0 = γ₂ 0) (h₁₃ : γ₁ 0 = γ₃ 0)
    (H₁₂ : HasAngle γ₁ γ₂ θ₁₂) (H₂₃ : HasAngle γ₂ γ₃ θ₂₃) (H₃₁ : HasAngle γ₃ γ₁ θ₃₁) :
    θ₁₂ + θ₂₃ + θ₃₁ ≤ 2 * π :=
  add_add_le_two_pi_of_hasAngle hU hq hl₁ hl₂ hl₃ h₁ h₂ h₃ h₁₂ h₁₃ H₁₂ H₂₃ H₃₁

/-- **Exercise 10.1.3** (p. 353) in a space of curvature at least `κ`, where the angles exist. -/
theorem exercise_10_1_3_curvature [CurvatureGE κ X] {γ₁ γ₂ γ₃ : ℝ → X} {l₁ l₂ l₃ : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃) (h₁ : IsShortestOn γ₁ (Icc 0 l₁))
    (h₂ : IsShortestOn γ₂ (Icc 0 l₂)) (h₃ : IsShortestOn γ₃ (Icc 0 l₃)) (h₁₂ : γ₁ 0 = γ₂ 0)
    (h₁₃ : γ₁ 0 = γ₃ 0) : ∃ θ₁₂ θ₂₃ θ₃₁ : ℝ, HasAngle γ₁ γ₂ θ₁₂ ∧ HasAngle γ₂ γ₃ θ₂₃ ∧
      HasAngle γ₃ γ₁ θ₃₁ ∧ θ₁₂ + θ₂₃ + θ₃₁ ≤ 2 * π := by
  obtain ⟨θ₁₂, H₁⟩ := CurvatureGE.exists_hasAngle (κ := κ) hl₁ hl₂ h₁ h₂ h₁₂
  obtain ⟨θ₂₃, H₂⟩ := CurvatureGE.exists_hasAngle (κ := κ) hl₂ hl₃ h₂ h₃ (h₁₂.symm.trans h₁₃)
  obtain ⟨θ₃₁, H₃⟩ := CurvatureGE.exists_hasAngle (κ := κ) hl₃ hl₁ h₃ h₁ h₁₃.symm
  refine ⟨θ₁₂, θ₂₃, θ₃₁, H₁, H₂, H₃, ?_⟩
  have := CurvatureGE.upperAngle_add_add_le (κ := κ) hl₁ hl₂ hl₃ h₁ h₂ h₃ h₁₂ h₁₃
  rwa [H₁.upperAngle_eq, H₂.upperAngle_eq, H₃.upperAngle_eq] at this

/-- **Exercise 10.1.4** (p. 354): if two geodesics `γ` on `[0, a]` and `σ` on `[0, b]` in a space of
curvature at least `κ` start at one point and form a zero angle, then they agree on the smaller one
of the two intervals. So one of them is a subinterval of the other. -/
theorem exercise_10_1_4 [CurvatureGE κ X] {γ σ : ℝ → X} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hγ : IsLocalGeodesicOn γ (Icc 0 a)) (hσ : IsLocalGeodesicOn σ (Icc 0 b)) (h0 : γ 0 = σ 0)
    (hθ : HasAngle γ σ 0) : EqOn γ σ (Icc 0 (min a b)) :=
  eqOn_of_upperAngle_eq_zero_of_curvatureGE (κ := κ) ordConnected_Icc
    (hγ.mono (Icc_subset_Icc_right (min_le_left _ _)))
    (hσ.mono (Icc_subset_Icc_right (min_le_right _ _))) (lt_min ha hb) ⟨le_rfl, (lt_min ha hb).le⟩
    ⟨(lt_min ha hb).le, le_rfl⟩ h0 hθ.upperAngle_eq

/-- **Exercise 10.1.5** (p. 354): let two shortest paths `γ` on `[0, l]` and `σ` on `[0, m]` in a
space of curvature at least `κ` have two points `γ s₁ = σ t₁` and `γ s₂ = σ t₂` in common, with
`s₁ < s₂` and `t₁ < t₂`. Then these points are the end points of both paths, or the paths coincide
between them, and then are pieces of one geodesic. -/
theorem exercise_10_1_5 [CurvatureGE κ X] {γ σ : ℝ → X} {l m s₁ s₂ t₁ t₂ : ℝ}
    (hγ : IsShortestOn γ (Icc 0 l)) (hσ : IsShortestOn σ (Icc 0 m)) (hs₁ : 0 ≤ s₁) (hs : s₁ < s₂)
    (hs₂ : s₂ ≤ l) (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) (ht₂ : t₂ ≤ m) (h₁ : γ s₁ = σ t₁)
    (h₂ : γ s₂ = σ t₂) : (s₁ = 0 ∧ s₂ = l ∧ t₁ = 0 ∧ t₂ = m) ∨
      ∀ u ∈ Icc 0 (s₂ - s₁), γ (s₁ + u) = σ (t₁ + u) :=
  or_iff_not_imp_left.2 (eqOn_of_two_common_points (κ := κ) hγ hσ hs₁ hs hs₂ ht₁ ht ht₂ h₁ h₂)

/-- The second case of Exercise 10.1.5 occurs: a shortest path in the line and the same path have
all their points in common. -/
example : IsShortestOn (id : ℝ → ℝ) (Icc 0 3) ∧ ∃ s₁ s₂ : ℝ, 0 < s₁ ∧ s₁ < s₂ ∧ s₂ < 3 :=
  ⟨fun _ _ _ _ => Real.dist_eq _ _, 1, 2, by norm_num, by norm_num, by norm_num⟩

end MetricGeometry
