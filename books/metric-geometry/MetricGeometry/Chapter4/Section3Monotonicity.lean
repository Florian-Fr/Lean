module

public import MetricGeometry.Chapter4.Section1Conditions
public import TopComb.LengthSpaces.TriangleGluing

/-!
# Chapter 4, Section 3: monotonicity of angles and Alexandrov's lemma

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 114–118: 4.3.1–4.3.4, 4.3.7,
4.3.8.

The space `X` has a strictly intrinsic metric (`IsGeodesicSpace X`). A hinge is a pair of shortest
paths `α : [0, a] → X`, `β : [0, b] → X`, parametrized by arc length, with `α 0 = β 0`. The angle
`θ(x, y)` in the comparison triangle for `α x`, `α 0`, `β y` is `compAngle 0 x y (d(α x, β y))`,
because `x` and `y` are the distances from the common point. The `k`-plane is `kPlane k`.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.ModelSpaces
  TopComb.NormalBalls TopComb.ComparisonTriangles
open scoped Topology EuclideanGeometry

namespace MetricGeometry

variable {X : Type*} [MetricSpace X]

/-- The Euclidean plane. -/
local notation "𝔼²" => EuclideanSpace ℝ (Fin 2)

private theorem perimeter_zero (d : ℝ) : √(0 : ℝ) * d < 2 * π := by
  rw [sqrt_zero, zero_mul]; positivity

/-! ### The monotonicity condition -/

/-- **Definition 4.3.1** (p. 114), the monotonicity condition: `X` has nonpositive (nonnegative)
curvature if and only if every point has a neighbourhood such that for all hinges in it the angle
`θ(x, y)` is nondecreasing (nonincreasing) in each of the variables `x ∈ (0, a]` and `y ∈ (0, b]`
with the other one fixed. -/
theorem definition_4_3_1 [IsGeodesicSpace X] :
    (CurvatureLE 0 X ↔ ∀ q : X, ∃ U ∈ 𝓝 q, ∀ (α β : ℝ → X) (a b : ℝ), IsShortestOn α (Icc 0 a) →
      IsShortestOn β (Icc 0 b) → α 0 = β 0 → MapsTo α (Icc 0 a) U → MapsTo β (Icc 0 b) U →
      (∀ y ∈ Ioc 0 b, MonotoneOn (fun x => compAngle 0 x y (dist (α x) (β y))) (Ioc 0 a)) ∧
      ∀ x ∈ Ioc 0 a, MonotoneOn (fun y => compAngle 0 x y (dist (α x) (β y))) (Ioc 0 b)) ∧
    (CurvatureGE 0 X ↔ ∀ q : X, ∃ U ∈ 𝓝 q, ∀ (α β : ℝ → X) (a b : ℝ), IsShortestOn α (Icc 0 a) →
      IsShortestOn β (Icc 0 b) → α 0 = β 0 → MapsTo α (Icc 0 a) U → MapsTo β (Icc 0 b) U →
      (∀ y ∈ Ioc 0 b, AntitoneOn (fun x => compAngle 0 x y (dist (α x) (β y))) (Ioc 0 a)) ∧
      ∀ x ∈ Ioc 0 a, AntitoneOn (fun y => compAngle 0 x y (dist (α x) (β y))) (Ioc 0 b)) := by
  constructor
  · rw [exercise_4_6_3_le.out 1 5 rfl rfl]
    refine forall_congr' fun q => exists_congr fun U => and_congr_right fun hU =>
      ⟨fun H α β a b h1 h2 h0 m1 m2 => ⟨fun y hy x hx x' hx' h => ?_,
        fun x hx y hy y' hy' h => ?_⟩, fun H α β a b h1 h2 h0 m1 m2 _ s s' t t' hs hss hsa ht htt
          htb => ?_⟩
    · exact H α β a b h1 h2 h0 m1 m2 (perimeter_zero _) x x' y y hx.1 h hx'.2 hy.1 le_rfl hy.2
    · exact H α β a b h1 h2 h0 m1 m2 (perimeter_zero _) x x y y' hx.1 le_rfl hx.2 hy.1 h hy'.2
    · obtain ⟨i1, i2⟩ := H α β a b h1 h2 h0 m1 m2
      exact (i1 t ⟨ht, htt.trans htb⟩ ⟨hs, hss.trans hsa⟩ ⟨hs.trans_le hss, hsa⟩ hss).trans
        (i2 s' ⟨hs.trans_le hss, hsa⟩ ⟨ht, htt.trans htb⟩ ⟨ht.trans_le htt, htb⟩ htt)
  · rw [exercise_4_6_3_ge.out 1 5 rfl rfl]
    refine forall_congr' fun q => exists_congr fun U => and_congr_right fun hU =>
      ⟨fun H α β a b h1 h2 h0 m1 m2 => ⟨fun y hy x hx x' hx' h => ?_,
        fun x hx y hy y' hy' h => ?_⟩, fun H α β a b h1 h2 h0 m1 m2 _ s s' t t' hs hss hsa ht htt
          htb => ?_⟩
    · exact H α β a b h1 h2 h0 m1 m2 (perimeter_zero _) x x' y y hx.1 h hx'.2 hy.1 le_rfl hy.2
    · exact H α β a b h1 h2 h0 m1 m2 (perimeter_zero _) x x y y' hx.1 le_rfl hx.2 hy.1 h hy'.2
    · obtain ⟨i1, i2⟩ := H α β a b h1 h2 h0 m1 m2
      exact (i2 s' ⟨hs.trans_le hss, hsa⟩ ⟨ht, htt.trans htb⟩ ⟨ht.trans_le htt, htb⟩ htt).trans
        (i1 t ⟨ht, htt.trans htb⟩ ⟨hs, hss.trans hsa⟩ ⟨hs.trans_le hss, hsa⟩ hss)

/-- **Proposition 4.3.2** (p. 114): if the monotonicity condition holds near every point, with
nondecreasing or with nonincreasing angles, then the angle between any two shortest paths with a
common starting point is defined. -/
theorem proposition_4_3_2 [IsGeodesicSpace X]
    (h : (∀ q : X, ∃ U ∈ 𝓝 q, MonotonicityConditionLE 0 U) ∨
      ∀ q : X, ∃ U ∈ 𝓝 q, MonotonicityConditionGE 0 U)
    {α β : ℝ → X} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : IsShortestOn α (Icc 0 a))
    (hβ : IsShortestOn β (Icc 0 b)) (h0 : α 0 = β 0) : ∃ θ, HasAngle α β θ := by
  rcases h with h | h
  · have := (exercise_4_6_3_le.out 5 1 rfl rfl).1 h
    exact CurvatureLE.exists_hasAngle (κ := 0) ha hb hα hβ h0
  · have := (exercise_4_6_3_ge.out 5 1 rfl rfl).1 h
    exact CurvatureGE.exists_hasAngle (κ := 0) ha hb hα hβ h0

/-- **Lemma 4.3.7** (p. 117): in a space with nonnegative curvature in the sense of the monotonicity
condition the sum of adjacent angles is `π`. The shortest path `γ` from `p₀` to `r₀` has the inner
point `q₀ = γ 0`, and `η` is a shortest path from `q₀` to `s₀`. -/
theorem lemma_4_3_7 [IsGeodesicSpace X] (h : ∀ q : X, ∃ U ∈ 𝓝 q, MonotonicityConditionGE 0 U)
    {γ η : ℝ → X} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hγ : IsShortestOn γ (Icc (-a) b)) (hη : IsShortestOn η (Icc 0 c)) (h0 : γ 0 = η 0) :
    ∃ θ₁ θ₂, HasAngle (fun t => γ (-t)) η θ₁ ∧ HasAngle η γ θ₂ ∧ θ₁ + θ₂ = π := by
  have := (exercise_4_6_3_ge.out 5 1 rfl rfl).1 h
  have k1 : IsShortestOn (fun t => γ (-t)) (Icc 0 a) := fun u hu v hv => by
    rw [hγ _ ⟨by linarith [hu.2], by linarith [hu.1]⟩ _ ⟨by linarith [hv.2], by linarith [hv.1]⟩,
      ← abs_neg]
    congr 1; ring
  obtain ⟨θ₁, i1⟩ := CurvatureGE.exists_hasAngle (κ := 0) ha hc k1 hη (by simpa using h0)
  obtain ⟨θ₂, i2⟩ := CurvatureGE.exists_hasAngle (κ := 0) hc hb hη
    (hγ.mono (Icc_subset_Icc_left (neg_nonpos.2 ha.le))) h0.symm
  refine ⟨θ₁, θ₂, i1, i2, ?_⟩
  rw [← CurvatureGE.upperAngle_add_eq_pi (κ := 0) ha hb hc hγ hη h0, i2.symm.upperAngle_eq,
    i1.symm.upperAngle_eq, add_comm]

/-! ### Alexandrov's lemma -/

/-- **Lemma 4.3.3** (p. 115), Alexandrov's lemma: let `a`, `b`, `c`, `d` be points of the plane, let
`a'b'c'` be a triangle with `|a'b'| = |ab|`, `|b'c'| = |bc|`, `|a'c'| = |ad| + |dc|`, and let `d'`
be the point of `[a'c']` with `|a'd'| = |ad|`. Then `∠adb + ∠bdc < π` if and only if
`|b'd'| < |bd|`, and in this case `∠b'a'd' < ∠bad` and `∠b'c'd' < ∠bcd`; and the same holds for the
reversed inequalities. In the book `a` and `c` are in different half-planes of the line `bd`; only
`a, b, c ≠ d` is needed, and `a, c ≠ b` for the statement on the angles at `a` and `c`. -/
theorem lemma_4_3_3 {a b c d a' b' c' d' : 𝔼²} (hab : dist a b = dist a' b')
    (hbc : dist b c = dist b' c') (hac : dist a d + dist d c = dist a' c')
    (hd' : d' ∈ segment ℝ a' c') (had : dist a d = dist a' d') (ha : a ≠ d) (hb : b ≠ d)
    (hc : c ≠ d) :
    (∠ a d b + ∠ b d c < π ↔ dist b' d' < dist b d) ∧
      (π < ∠ a d b + ∠ b d c ↔ dist b d < dist b' d') ∧
      (b ≠ a → b ≠ c → (dist b' d' < dist b d → ∠ b' a' d' < ∠ b a d ∧ ∠ b' c' d' < ∠ b c d) ∧
        (dist b d < dist b' d' → ∠ b a d < ∠ b' a' d' ∧ ∠ b c d < ∠ b' c' d')) := by
  have hs := dist_add_dist_of_mem_segment hd'
  have hdc : dist d c = dist d' c' := by linarith
  refine ⟨dist_lt_iff_angle_add_lt_pi hab hbc had hdc hs ha hc hb,
    lt_dist_iff_pi_lt_angle_add hab hbc had hdc hs ha hc hb, fun hba hbc' => ?_⟩
  have hcb : dist c b = dist c' b' := by rw [dist_comm, hbc, dist_comm]
  have hcd : dist c d = dist c' d' := by rw [dist_comm, hdc, dist_comm]
  have hba' : b' ≠ a' := (dist_ne_zero.1 (hab ▸ dist_ne_zero.2 hba.symm)).symm
  have hbc'' : b' ≠ c' := dist_ne_zero.1 (hbc ▸ dist_ne_zero.2 hbc')
  have hda : d' ≠ a' := (dist_ne_zero.1 (had ▸ dist_ne_zero.2 ha)).symm
  have hdc' : d' ≠ c' := dist_ne_zero.1 (hdc ▸ dist_ne_zero.2 hc.symm)
  exact ⟨fun h => ⟨(angle_lt_iff_dist_lt hab had hba ha.symm).2 h,
      (angle_lt_iff_dist_lt hcb hcd hbc' hc.symm).2 h⟩,
    fun h => ⟨(angle_lt_iff_dist_lt hab.symm had.symm hba' hda).2 h,
      (angle_lt_iff_dist_lt hcb.symm hcd.symm hbc'' hdc').2 h⟩⟩

/-- Angles in the `k`-plane: the angle between two shortest paths `[y, x]` and `[y, z]` exists and
is given by the law of cosines. -/
theorem hasAngle_kPlane {k : ℝ} {γ η : ℝ → kPlane k} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hγ : IsShortestOn γ (Icc 0 a)) (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0)
    (hp : √k * (a + dist (γ a) (η b) + b) < 2 * π) :
    HasAngle γ η (compAngle k a b (dist (γ a) (η b))) := by
  have := (kPlane_curvature k).1
  have := (kPlane_curvature k).2.1
  have := (kPlane_curvature k).2.2
  obtain ⟨θ, h1, h2⟩ := (IsCATSpace.isCATOn (κ := k) (univ : Set (kPlane k))).exists_hasAngle ha hb
    hγ hη h0 (mapsTo_univ _ _) (mapsTo_univ _ _) hp
  obtain ⟨θ', h3, h4⟩ := (IsCBBSpace.isCBBOn (κ := k) (univ : Set (kPlane k))).exists_hasAngle ha hb
    hγ hη h0 (mapsTo_univ _ _) (mapsTo_univ _ _) hp
  obtain rfl : θ' = θ := h3.upperAngle_eq.symm.trans h1.upperAngle_eq
  rwa [← le_antisymm h2 h4]

/-- **Remark 4.3.4** (p. 116): Alexandrov's lemma in the `k`-plane, thus in a sphere and in a
hyperbolic plane. The angles `α₁ = ∠adb` and `α₂ = ∠bdc` are those of the shortest paths `γ₁`, `η`,
`γ₂` from `d` to `a`, `b`, `c`; the angles at `a`, `c`, `a'`, `c'` are written as
`compAngle k` of the sides (`hasAngle_kPlane`). The triangle `a'b'c'` has perimeter less than
`2π / √k`, which is no condition for `k ≤ 0`. -/
theorem remark_4_3_4 {k : ℝ} {a b c d a' b' c' d' : kPlane k} (hab : dist a b = dist a' b')
    (hbc : dist b c = dist b' c') (hac : dist a d + dist d c = dist a' c')
    (had : dist a d = dist a' d') (hd' : dist a' d' + dist d' c' = dist a' c') (ha : a ≠ d)
    (hb : b ≠ d) (hc : c ≠ d) (hp : √k * (dist a' b' + dist b' c' + dist a' c') < 2 * π)
    {γ₁ η γ₂ : ℝ → kPlane k} (h₁ : IsShortestOn γ₁ (Icc 0 (dist d a)))
    (h₂ : IsShortestOn η (Icc 0 (dist d b))) (h₃ : IsShortestOn γ₂ (Icc 0 (dist d c)))
    (s₁ : γ₁ 0 = d) (s₂ : η 0 = d) (s₃ : γ₂ 0 = d) (e₁ : γ₁ (dist d a) = a) (e₂ : η (dist d b) = b)
    (e₃ : γ₂ (dist d c) = c) {α₁ α₂ : ℝ} (hα₁ : HasAngle γ₁ η α₁) (hα₂ : HasAngle η γ₂ α₂) :
    (α₁ + α₂ < π ↔ dist b' d' < dist b d) ∧ (π < α₁ + α₂ ↔ dist b d < dist b' d') ∧
      (b ≠ a → b ≠ c → (dist b' d' < dist b d ↔ compAngle k (dist a' b') (dist a' d') (dist b' d') <
          compAngle k (dist a b) (dist a d) (dist b d)) ∧
        (dist b' d' < dist b d ↔ compAngle k (dist c' b') (dist c' d') (dist b' d') <
          compAngle k (dist c b) (dist c d) (dist b d)) ∧
        (dist b d < dist b' d' ↔ compAngle k (dist a b) (dist a d) (dist b d) <
          compAngle k (dist a' b') (dist a' d') (dist b' d')) ∧
        (dist b d < dist b' d' ↔ compAngle k (dist c b) (dist c d) (dist b d) <
          compAngle k (dist c' b') (dist c' d') (dist b' d'))) := by
  have hdc : dist d c = dist d' c' := by linarith
  have pa : 0 < dist d a := dist_pos.2 ha.symm
  have pb : 0 < dist d b := dist_pos.2 hb.symm
  have pc : 0 < dist d c := dist_pos.2 hc.symm
  have hsq := sqrt_nonneg k
  -- the comparison of `d'` with the sum of the angles at `d`
  have hcev : dist b' d' = cevianDist k (dist b a) (dist b c) (dist d a) (dist d c) := by
    obtain ⟨p1, p2, p3⟩ : √k * dist a' c' < π ∧ √k * dist c' b' < π ∧ √k * dist b' a' < π := by
      have := isModelTriangle_dist (κ := k) (x := a') (y := c') (z := b')
        (by rwa [show dist a' c' + dist c' b' + dist b' a' = dist a' b' + dist b' c' + dist a' c' by
          rw [dist_comm c', dist_comm b' a']; ring])
      exact ⟨this.lt₂, by rw [dist_comm]; exact this.lt₃, this.lt₁⟩
    rw [dist_kPlane_eq_cevianDist hd' p1 p2 p3 (by
      rw [dist_comm c', dist_comm b' a']; linarith), dist_comm b' a', ← hab, ← hbc, ← had, ← hdc,
      dist_comm a b, dist_comm a d]
  have hp' : √k * (dist b a + (dist d a + dist d c) + dist b c) < 2 * π := by
    rwa [dist_comm b a, dist_comm d a, hac, hab, hbc,
      show dist a' b' + dist a' c' + dist b' c' = dist a' b' + dist b' c' + dist a' c' by ring]
  have hle {x : ℝ} (h : x ≤ dist b a + (dist d a + dist d c) + dist b c) : √k * x < 2 * π :=
    (mul_le_mul_of_nonneg_left h hsq).trans_lt hp'
  have m0 : IsModelTriangle k (dist b a) (dist d a + dist d c) (dist b c) := by
    refine ⟨?_, ?_, ?_, hp'⟩
    · linarith [dist_triangle b c d, dist_triangle b d a, dist_comm b d, dist_triangle b c a,
        dist_triangle c d a, dist_comm c d]
    · rw [dist_comm d a, hac, dist_comm b a, hab, hbc]; exact dist_triangle a' b' c'
    · linarith [dist_triangle b a c, dist_triangle a d c, dist_comm a d]
  have m1 : IsModelTriangle k (dist b d) (dist d a) (dist b a) := by
    have := isModelTriangle_dist_left (κ := k) (p := d) (x := b) (y := a)
      (hle (by linarith [dist_triangle d c b, dist_comm c b, dist_comm a d]))
    rwa [dist_comm d b] at this
  have m2 : IsModelTriangle k (dist b d) (dist d c) (dist b c) := by
    have := isModelTriangle_dist_left (κ := k) (p := d) (x := b) (y := c)
      (hle (by linarith [dist_triangle d a b, dist_comm a b, dist_comm c d]))
    rwa [dist_comm d b] at this
  -- the angles at `d`
  have a1 : α₁ = compAngle k (dist b d) (dist d a) (dist b a) := by
    have := hasAngle_kPlane pa pb h₁ h₂ (s₁.trans s₂.symm)
      (by rw [e₁, e₂]; exact hle (by linarith [dist_triangle d c b, dist_comm c b, dist_comm a b]))
    rw [← hα₁.upperAngle_eq, this.upperAngle_eq, e₁, e₂, compAngle_comm, dist_comm d b,
      dist_comm a b]
  have a2 : α₂ = compAngle k (dist b d) (dist d c) (dist b c) := by
    have := hasAngle_kPlane pb pc h₂ h₃ (s₂.trans s₃.symm)
      (by rw [e₂, e₃]; exact hle (by linarith [dist_triangle d a b, dist_comm a b]))
    rw [← hα₂.upperAngle_eq, this.upperAngle_eq, e₂, e₃, dist_comm d b]
  have pr : 0 < dist b d := dist_pos.2 hb
  refine ⟨?_, ?_, fun hba hbc' => ?_⟩
  · rw [← not_le, ← not_le, hcev, le_cevianDist_iff_pi_le m0 pa pc pr m1 m2, a1, a2]
  · rw [← not_le, ← not_le, hcev, cevianDist_le_iff_le_pi m0 pa pc pr m1 m2, a1, a2]
  -- the angles at `a` and `c`
  have key {x y z x' y' z' : kPlane k} (e1 : dist x y = dist x' y') (e2 : dist x z = dist x' z')
      (hy : y ≠ x) (hz : z ≠ x) (h : √k * (dist x y + dist y z + dist z x) < 2 * π)
      (h' : √k * (dist x' y' + dist y' z' + dist z' x') < 2 * π) :
      (dist y' z' < dist y z ↔ compAngle k (dist x' y') (dist x' z') (dist y' z') <
        compAngle k (dist x y) (dist x z) (dist y z)) ∧
      (dist y z < dist y' z' ↔ compAngle k (dist x y) (dist x z) (dist y z) <
        compAngle k (dist x' y') (dist x' z') (dist y' z')) := by
    have n1 := isModelTriangle_dist_left h
    have n2 := isModelTriangle_dist_left h'
    rw [← e1, ← e2] at n2 ⊢
    have q1 := dist_pos.2 hy.symm
    have q2 := dist_pos.2 hz.symm
    exact ⟨by rw [← not_le, ← not_le, compAngle_le_compAngle_iff n1 n2 q1 q2],
      by rw [← not_le, ← not_le, compAngle_le_compAngle_iff n2 n1 q1 q2]⟩
  have hcb : dist c b = dist c' b' := by rw [dist_comm, hbc, dist_comm]
  have hcd : dist c d = dist c' d' := by rw [dist_comm, hdc, dist_comm]
  have hp'' {x : ℝ} (h : x ≤ dist a' b' + dist b' c' + dist a' c') : √k * x < 2 * π :=
    (mul_le_mul_of_nonneg_left h hsq).trans_lt hp
  have ka := key hab had hba ha.symm
    (hle (by linarith [dist_triangle b c d, dist_comm a b, dist_comm c d]))
    (hp'' (by linarith [dist_triangle b' c' d', dist_comm d' a', dist_comm c' d']))
  have kc := key hcb hcd hbc' hc.symm
    (hle (by linarith [dist_triangle b a d, dist_comm c b, dist_comm a d]))
    (hp'' (by linarith [dist_triangle b' a' d', dist_comm c' b', dist_comm b' a']))
  exact ⟨ka.1, kc.1, ka.2, kc.2⟩

/-! ### Two points on two sides -/

/-- In the plane the distance of two points on the sides of an angle is given by the law of cosines
with the angle of the whole triangle. -/
private theorem compAngle_lineMap {p q r : 𝔼²} {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : dist q p = a) (h2 : dist q r = b) (hs : s ∈ Ioc 0 a) (ht : t ∈ Ioc 0 b) :
    IsModelTriangle 0 s t
        (dist (AffineMap.lineMap q p (s / a) : 𝔼²) (AffineMap.lineMap q r (t / b))) ∧
      compAngle 0 s t (dist (AffineMap.lineMap q p (s / a) : 𝔼²) (AffineMap.lineMap q r (t / b))) =
        compAngle 0 a b (dist p r) := by
  have e1 : dist q (AffineMap.lineMap q p (s / a)) = s := by
    rw [dist_left_lineMap, h1, norm_of_nonneg (div_nonneg hs.1.le ha.le), div_mul_cancel₀ _ ha.ne']
  have e2 : dist q (AffineMap.lineMap q r (t / b)) = t := by
    rw [dist_left_lineMap, h2, norm_of_nonneg (div_nonneg ht.1.le hb.le), div_mul_cancel₀ _ hb.ne']
  have n1 : (AffineMap.lineMap q p (s / a) : 𝔼²) ≠ q :=
    (dist_ne_zero.1 (by rw [e1]; exact hs.1.ne')).symm
  have n2 : (AffineMap.lineMap q r (t / b) : 𝔼²) ≠ q :=
    (dist_ne_zero.1 (by rw [e2]; exact ht.1.ne')).symm
  have n3 : p ≠ q := (dist_ne_zero.1 (by rw [h1]; exact ha.ne')).symm
  have n4 : r ≠ q := (dist_ne_zero.1 (by rw [h2]; exact hb.ne')).symm
  constructor
  · have := isModelTriangle_dist_left (κ := 0) (p := q) (x := AffineMap.lineMap q p (s / a))
      (y := AffineMap.lineMap q r (t / b)) (perimeter_zero _)
    rwa [e1, e2] at this
  · have h3 := angle_eq_compAngle n1 n2
    have h4 := angle_eq_compAngle n3 n4
    rw [e1, e2] at h3
    rw [h1, h2] at h4
    rw [← h3, ← h4]
    have k {x : 𝔼²} {u : ℝ} (hu : 0 < u) :
        (AffineMap.lineMap q x u : 𝔼²) -ᵥ q = u • (x -ᵥ q) := by
      rw [AffineMap.lineMap_apply, vadd_vsub]
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle, k (div_pos hs.1 ha),
      k (div_pos ht.1 hb), InnerProductGeometry.angle_smul_left_of_pos _ _ (div_pos hs.1 ha),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (div_pos ht.1 hb)]

/-- A triangle with a point on one side as a hinge, unless one of the two sides is trivial. -/
private theorem exists_hinge {U : Set X} {x y z : X} {γ₁ γ₂ γ₃ : ℝ → X}
    (h₁ : IsGeodesicSegment γ₁ x z) (h₂ : IsGeodesicSegment γ₂ z y) (h₃ : IsGeodesicSegment γ₃ y x)
    (m₁ : MapsTo γ₁ (Icc 0 1) U) (m₃ : MapsTo γ₃ (Icc 0 1) U) {x' y' z' d' : 𝔼²}
    (e1 : dist x' y' = dist x y) (e2 : dist y' z' = dist y z) (e3 : dist x' z' = dist x z) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hd' : d' ∈ segment ℝ x' z') (hd : dist x' d' = dist x (γ₁ t)) :
    dist (γ₁ t) y = dist d' y' ∨ ∃ (α β : ℝ → X) (a b s : ℝ), 0 < a ∧ 0 < b ∧
      IsShortestOn α (Icc 0 a) ∧ IsShortestOn β (Icc 0 b) ∧ α 0 = β 0 ∧
      IsGeodesicSegment γ₂ (α a) (β b) ∧ MapsTo α (Icc 0 a) U ∧ MapsTo β (Icc 0 b) U ∧
      dist x' z' = a ∧ dist x' y' = b ∧ dist z' y' = dist (α a) (β b) ∧ s ∈ Icc 0 a ∧
      α s = γ₁ t ∧ β b = y ∧ (AffineMap.lineMap x' z' (s / a) : 𝔼²) = d' ∧
      (AffineMap.lineMap x' y' (b / b) : 𝔼²) = y' := by
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with py | py
  · left
    obtain rfl : x = y := dist_eq_zero.1 py.symm
    obtain rfl : x' = y' := dist_eq_zero.1 (e1.trans py.symm)
    rw [dist_comm, ← hd, dist_comm]
  rcases (dist_nonneg (x := x) (y := z)).eq_or_lt with pz | pz
  · left
    have hd0 := hd
    rw [h₁.dist_source_apply ht, ← pz, mul_zero] at hd0
    rw [← dist_eq_zero.1 hd0, ← dist_eq_zero.1 (hd.symm.trans hd0), e1]
  right
  have hu {c u : ℝ} (hc : 0 < c) (hu : u ∈ Icc 0 c) : u / c ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hu.1 hc.le, (div_le_one hc).2 hu.2⟩
  rw [dist_comm x y] at py
  refine ⟨_, _, dist x z, dist y x, t * dist x z, pz, py, h₁.isShortestOn, ?_, ?_, ?_,
    fun u hu' => m₁ (hu pz hu'), fun u hu' => m₃ (?_ : 1 - u / dist y x ∈ Icc (0 : ℝ) 1), e3,
    by rw [e1, dist_comm], ?_, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, ?_, ?_, ?_, ?_⟩
  · have := h₃.reverse.isShortestOn
    rwa [dist_comm x y] at this
  · simp [h₁.source, h₃.target]
  · simpa [div_self pz.ne', div_self py.ne', h₁.target, h₃.source] using h₂
  · have := hu py hu'
    exact ⟨sub_nonneg.2 this.2, sub_le_self _ this.1⟩
  · simp [div_self pz.ne', div_self py.ne', h₁.target, h₃.source, dist_comm z' y', e2,
      dist_comm z y]
  · simp [mul_div_cancel_right₀ _ pz.ne']
  · simp [div_self py.ne', h₃.source]
  · rw [mul_div_cancel_right₀ _ pz.ne']
    rw [segment_eq_image_lineMap] at hd'
    obtain ⟨u, hu', rfl⟩ := hd'
    rw [dist_left_lineMap, norm_of_nonneg hu'.1, e3, h₁.dist_source_apply ht] at hd
    rw [mul_right_cancel₀ pz.ne' hd]
  · rw [div_self py.ne', AffineMap.lineMap_apply_one]

/-- **Exercise 4.3.8** (p. 117): nonpositive (nonnegative) curvature is equivalent to the following
condition. Every point has a neighbourhood such that for all triangles `pqr` in it, with comparison
triangle `p'q'r'`, and for points `p₁ ∈ [qp]`, `r₁ ∈ [qr]` and `p₁' ∈ [q'p']`, `r₁' ∈ [q'r']` with
`|qp₁| = |q'p₁'|`, `|qr₁| = |q'r₁'|` one has `|p₁r₁| ≤ |p₁'r₁'|` (`|p₁r₁| ≥ |p₁'r₁'|`). The sides
`α` from `q` to `p` and `β` from `q` to `r` are parametrized by arc length, and `p₁ = α s`,
`r₁ = β t`. -/
theorem exercise_4_3_8 [IsGeodesicSpace X] :
    (CurvatureLE 0 X ↔ ∀ x : X, ∃ U ∈ 𝓝 x, ∀ (α β ζ : ℝ → X) (a b : ℝ), 0 < a → 0 < b →
      IsShortestOn α (Icc 0 a) → IsShortestOn β (Icc 0 b) → α 0 = β 0 →
      IsGeodesicSegment ζ (α a) (β b) → MapsTo α (Icc 0 a) U → MapsTo β (Icc 0 b) U →
      MapsTo ζ (Icc 0 1) U → ∀ p' q' r' : 𝔼², dist q' p' = a → dist q' r' = b →
      dist p' r' = dist (α a) (β b) → ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 b, dist (α s) (β t) ≤
        dist (AffineMap.lineMap q' p' (s / a) : 𝔼²) (AffineMap.lineMap q' r' (t / b))) ∧
    (CurvatureGE 0 X ↔ ∀ x : X, ∃ U ∈ 𝓝 x, ∀ (α β ζ : ℝ → X) (a b : ℝ), 0 < a → 0 < b →
      IsShortestOn α (Icc 0 a) → IsShortestOn β (Icc 0 b) → α 0 = β 0 →
      IsGeodesicSegment ζ (α a) (β b) → MapsTo α (Icc 0 a) U → MapsTo β (Icc 0 b) U →
      MapsTo ζ (Icc 0 1) U → ∀ p' q' r' : 𝔼², dist q' p' = a → dist q' r' = b →
      dist p' r' = dist (α a) (β b) → ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 b,
        dist (AffineMap.lineMap q' p' (s / a) : 𝔼²) (AffineMap.lineMap q' r' (t / b)) ≤
          dist (α s) (β t)) := by
  -- one of the two points is the vertex
  have h00 {α β : ℝ → X} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : IsShortestOn α (Icc 0 a))
      (h2 : IsShortestOn β (Icc 0 b)) (h0 : α 0 = β 0) {p' q' r' : 𝔼²} (e1 : dist q' p' = a)
      (e2 : dist q' r' = b) {s t : ℝ} (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 b) (h : s = 0 ∨ t = 0) :
      dist (α s) (β t) =
        dist (AffineMap.lineMap q' p' (s / a) : 𝔼²) (AffineMap.lineMap q' r' (t / b)) := by
    rcases h with rfl | rfl
    · rw [h0, h2.dist_zero ht, zero_div, AffineMap.lineMap_apply_zero, dist_left_lineMap, e2,
        norm_of_nonneg (div_nonneg ht.1 hb.le), div_mul_cancel₀ _ hb.ne']
    · rw [← h0, dist_comm, h1.dist_zero hs, zero_div, AffineMap.lineMap_apply_zero,
        dist_comm, dist_left_lineMap, e1, norm_of_nonneg (div_nonneg hs.1 ha.le),
        div_mul_cancel₀ _ ha.ne']
  have hmt {α β : ℝ → X} {a b : ℝ} (h1 : IsShortestOn α (Icc 0 a))
      (h2 : IsShortestOn β (Icc 0 b)) (h0 : α 0 = β 0) {s t : ℝ} (hs : s ∈ Icc 0 a)
      (ht : t ∈ Icc 0 b) : IsModelTriangle 0 s t (dist (α s) (β t)) := by
    have := isModelTriangle_dist_left (κ := 0) (p := α 0) (x := α s) (y := β t) (perimeter_zero _)
    rwa [h1.dist_zero hs, h0, h2.dist_zero ht] at this
  constructor
  · refine ⟨fun hX q => ?_, fun H => definition_4_1_9.1.2 fun q => ?_⟩
    · obtain ⟨U, hU, H⟩ := (exercise_4_6_3_le.out 1 5 rfl rfl).1 hX q
      refine ⟨U, hU, fun α β ζ a b ha hb h1 h2 h0 _ m1 m2 _ p' q' r' e1 e2 e3 s hs t ht => ?_⟩
      by_cases h : s = 0 ∨ t = 0
      · exact (h00 ha hb h1 h2 h0 e1 e2 hs ht h).le
      · rw [not_or] at h
        have hs0 := hs.1.lt_of_ne' h.1
        have ht0 := ht.1.lt_of_ne' h.2
        obtain ⟨k1, k2⟩ := compAngle_lineMap ha hb e1 e2 ⟨hs0, hs.2⟩ ⟨ht0, ht.2⟩
        rw [← compAngle_le_compAngle_iff (hmt h1 h2 h0 hs ht) k1 hs0 ht0, k2, e3]
        exact H α β a b h1 h2 h0 m1 m2 (perimeter_zero _) s a t b hs0 hs.2 le_rfl ht0 ht.2 le_rfl
    · obtain ⟨U, hU, h⟩ := H q
      refine ⟨U, hU, ?_⟩
      rintro x y z γ₁ γ₂ γ₃ h₁ h₂ h₃ m₁ m₂ m₃ x' y' z' e1 e2 e3 _ ⟨t, ht, rfl⟩ d' hd' hd
      rcases exists_hinge h₁ h₂ h₃ m₁ m₃ e1 e2 e3 ht hd' hd with e | ⟨α, β, a, b, s, ha, hb, k1, k2,
        k0, k3, n1, n2, f1, f2, f3, hs, g1, g2, g3, g4⟩
      · exact e.le
      · have := h α β γ₂ a b ha hb k1 k2 k0 k3 n1 n2 m₂ z' x' y' f1 f2 f3 s hs b ⟨hb.le, le_rfl⟩
        rwa [g1, g2, g3, g4] at this
  · refine ⟨fun hX q => ?_, fun H => definition_4_1_9.2.2 fun q => ?_⟩
    · obtain ⟨U, hU, H⟩ := (exercise_4_6_3_ge.out 1 5 rfl rfl).1 hX q
      refine ⟨U, hU, fun α β ζ a b ha hb h1 h2 h0 _ m1 m2 _ p' q' r' e1 e2 e3 s hs t ht => ?_⟩
      by_cases h : s = 0 ∨ t = 0
      · exact (h00 ha hb h1 h2 h0 e1 e2 hs ht h).ge
      · rw [not_or] at h
        have hs0 := hs.1.lt_of_ne' h.1
        have ht0 := ht.1.lt_of_ne' h.2
        obtain ⟨k1, k2⟩ := compAngle_lineMap ha hb e1 e2 ⟨hs0, hs.2⟩ ⟨ht0, ht.2⟩
        rw [← compAngle_le_compAngle_iff k1 (hmt h1 h2 h0 hs ht) hs0 ht0, k2, e3]
        exact H α β a b h1 h2 h0 m1 m2 (perimeter_zero _) s a t b hs0 hs.2 le_rfl ht0 ht.2 le_rfl
    · obtain ⟨U, hU, h⟩ := H q
      refine ⟨U, hU, ?_⟩
      rintro x y z γ₁ γ₂ γ₃ h₁ h₂ h₃ m₁ m₂ m₃ x' y' z' e1 e2 e3 _ ⟨t, ht, rfl⟩ d' hd' hd
      rcases exists_hinge h₁ h₂ h₃ m₁ m₃ e1 e2 e3 ht hd' hd with e | ⟨α, β, a, b, s, ha, hb, k1, k2,
        k0, k3, n1, n2, f1, f2, f3, hs, g1, g2, g3, g4⟩
      · exact e.ge
      · have := h α β γ₂ a b ha hb k1 k2 k0 k3 n1 n2 m₂ z' x' y' f1 f2 f3 s hs b ⟨hb.le, le_rfl⟩
        rwa [g1, g2, g3, g4] at this

end MetricGeometry
