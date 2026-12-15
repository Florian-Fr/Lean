module

public import TopComb.MetricThickening.Circle.Orbitope

@[expose] public section

/-!
# The faces of the Barvinok–Novik orbitopes `B_2` and `B_4` (Theorem 11)

Theorem 11 of arXiv:1907.06276, cited there from Barvinok–Novik and Smilansky: the proper faces of
`B_4 = conv(sm_4(S¹))` are the vertices `sm_4(t)`, the edges `conv(sm_4({t, t + d}))` with
`0 < d ≤ 2π/3`, and the triangles `conv(sm_4({t, t + 2π/3, t + 4π/3}))`
(`isProperFace_orbitope_two_iff`). The proper faces of the disk `B_2` are its boundary points
`sm_2(t)` (`isProperFace_orbitope_one_iff`).

The listed sets are faces because they are exposed by explicit raked polynomials
(`isProperFace_of_rakedPoly_max`): `cos(τ − t)` for a vertex, `cos 3(τ − t)` for a triangle, and
`3(4u² − 1) cos(τ − s) − cos 3(τ − s)` with `s = t + d/2`, `u = cos(d/2)`, for an edge with
`d < 2π/3`; an edge with `d = 2π/3` is a face of a triangle. Conversely, a proper face is the
convex hull of the moment points it contains, and any three of these are maxima of one raked
polynomial with positive maximum, which `cubicTrig_max_pair` describes.
-/

noncomputable section

namespace TopComb.CircleThickening

open Set Real TopComb.Circle

section Exposed

variable {k : ℕ}

/-- The face of `B_{2k}` exposed by a raked polynomial with maximum `M > 0`: the convex hull of the
moment points where the maximum is attained. It is a proper face that does not contain `0`. -/
theorem isProperFace_of_rakedPoly_max {z : EuclideanSpace ℝ (Fin (2 * k))} {M : ℝ} (hM : 0 < M)
    (hle : ∀ t, rakedPoly k z t ≤ M) (hne : ∃ t, rakedPoly k z t = M) :
    IsProperFace (orbitope k) (convexHull ℝ (symTrigMoment k '' {t | rakedPoly k z t = M})) ∧
      (0 : EuclideanSpace ℝ (Fin (2 * k))) ∉
        convexHull ℝ (symTrigMoment k '' {t | rakedPoly k z t = M}) := by
  set ℓ := innerₛₗ ℝ z
  have h : ∀ x ∈ range (symTrigMoment k), ℓ x ≤ M := by
    rintro _ ⟨t, rfl⟩
    exact hle t
  have e : {x ∈ range (symTrigMoment k) | ℓ x = M} =
      symTrigMoment k '' {t | rakedPoly k z t = M} := by
    ext x
    constructor
    · rintro ⟨⟨t, rfl⟩, hx⟩
      exact ⟨t, hx, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, rfl⟩, ht⟩
  obtain ⟨h1, h2⟩ := convexHull_sep_eq_of_le ℓ h
  rw [e] at h1
  have h0 : (0 : EuclideanSpace ℝ (Fin (2 * k))) ∉
      convexHull ℝ (symTrigMoment k '' {t | rakedPoly k z t = M}) := by
    rw [h1]
    rintro ⟨-, h0⟩
    simp [ℓ] at h0
    linarith
  refine ⟨⟨?_, convex_convexHull ℝ _, ?_, fun hF => h0 (hF ▸ zero_mem_orbitope k)⟩, h0⟩
  · obtain ⟨t, ht⟩ := hne
    exact ⟨_, subset_convexHull ℝ _ ⟨t, ht, rfl⟩⟩
  · rw [h1]
    exact h2

end Exposed

section RotatedPolynomials

/-- Coefficients of `τ ↦ A cos(τ − s) + C cos 3(τ − s)` as a raked polynomial for `k = 2`. -/
def rotEvenCoeff (A C s : ℝ) : EuclideanSpace ℝ (Fin (2 * 2)) :=
  !₂[A * cos s, A * sin s, C * cos (3 * s), C * sin (3 * s)]

theorem rakedPoly_rotEvenCoeff (A C s τ : ℝ) :
    rakedPoly 2 (rotEvenCoeff A C s) τ = A * cos (τ - s) + C * cos (3 * (τ - s)) := by
  rw [rakedPoly_two_eq]
  simp [rotEvenCoeff, cubicTrig, cos_sub, mul_sub]
  ring

/-- Coefficients of `τ ↦ cos(τ − s)` as a raked polynomial for `k = 1`. -/
def rotCoeffOne (s : ℝ) : EuclideanSpace ℝ (Fin (2 * 1)) := !₂[cos s, sin s]

theorem rakedPoly_rotCoeffOne (s τ : ℝ) : rakedPoly 1 (rotCoeffOne s) τ = cos (τ - s) := by
  rw [rakedPoly_one_eq]
  simp [rotCoeffOne, cubicTrig, cos_sub]
  ring

/-- `cos x = 1` exactly at the multiples of `2π`, as an equality of angles. -/
theorem cos_sub_eq_one_iff_angle {τ t : ℝ} : cos (τ - t) = 1 ↔ (τ : Real.Angle) = t := by
  rw [cos_eq_one_iff, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by linarith⟩

/-- The moment points where `cos(τ − t)` is maximal (`k ≥ 1`). -/
theorem image_cos_sub_eq_one {k : ℕ} (t : ℝ) :
    symTrigMoment k '' {τ | cos (τ - t) = 1} = {symTrigMoment k t} := by
  ext x
  simp only [mem_image, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact symTrigMoment_congr (cos_sub_eq_one_iff_angle.1 hτ)
  · rintro rfl
    exact ⟨t, by simp, rfl⟩

end RotatedPolynomials

section Two

/-- The vertex `sm_4(t)` is a face of `B_4`, exposed by `cos(τ − t)`. -/
theorem isProperFace_vertex_two (t : ℝ) :
    IsProperFace (orbitope 2) {symTrigMoment 2 t} := by
  have hp : ∀ τ, rakedPoly 2 (rotEvenCoeff 1 0 t) τ = cos (τ - t) := fun τ => by
    rw [rakedPoly_rotEvenCoeff]; ring
  have h := (isProperFace_of_rakedPoly_max (z := rotEvenCoeff 1 0 t) one_pos
    (fun τ => (hp τ).symm ▸ cos_le_one _) ⟨t, by rw [hp, sub_self, cos_zero]⟩).1
  simp only [hp, image_cos_sub_eq_one, convexHull_singleton] at h
  exact h

/-- The triangles: `cos 3(τ − t) = 1` exactly at `t`, `t + 2π/3`, `t + 4π/3`. -/
theorem image_cos_three_eq_one (t : ℝ) :
    symTrigMoment 2 '' {τ | cos (3 * (τ - t)) = 1} =
      {symTrigMoment 2 t, symTrigMoment 2 (t + 2 * π / 3), symTrigMoment 2 (t + 4 * π / 3)} := by
  ext x
  simp only [mem_image, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 hτ
    have hτ' : τ = t + 2 * π * n / 3 := by linarith
    have hr := Int.emod_add_mul_ediv n 3
    have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    have key : ∀ r : ℤ, n % 3 = r → (τ : Real.Angle) = (t + 2 * π * r / 3 : ℝ) := by
      intro r hr'
      rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
      refine ⟨n / 3, ?_⟩
      rw [hτ']
      have : (n : ℝ) = r + 3 * ((n / 3 : ℤ) : ℝ) := by rw [← hr']; exact_mod_cast hr.symm
      rw [this]
      ring
    rcases hcases with h | h | h
    · left
      exact symTrigMoment_congr (by simpa using key 0 h)
    · right; left
      exact symTrigMoment_congr (by simpa using key 1 h)
    · right; right
      refine symTrigMoment_congr ?_
      rw [key 2 h]
      congr 1
      push_cast
      ring
  · rintro (rfl | rfl | rfl)
    · exact ⟨t, by simp, rfl⟩
    · exact ⟨t + 2 * π / 3, by rw [show 3 * (t + 2 * π / 3 - t) = 2 * π by ring, cos_two_pi],
        rfl⟩
    · refine ⟨t + 4 * π / 3, ?_, rfl⟩
      rw [show 3 * (t + 4 * π / 3 - t) = (2 : ℕ) * (2 * π) by push_cast; ring, cos_nat_mul_two_pi]

/-- The triangle `conv(sm_4({t, t + 2π/3, t + 4π/3}))` is a face of `B_4`, exposed by
`cos 3(τ − t)`, and does not contain `0`. -/
theorem isProperFace_triangle_two (t : ℝ) :
    IsProperFace (orbitope 2) (convexHull ℝ
      {symTrigMoment 2 t, symTrigMoment 2 (t + 2 * π / 3), symTrigMoment 2 (t + 4 * π / 3)}) ∧
      (0 : EuclideanSpace ℝ (Fin (2 * 2))) ∉ convexHull ℝ
        {symTrigMoment 2 t, symTrigMoment 2 (t + 2 * π / 3), symTrigMoment 2 (t + 4 * π / 3)} := by
  have hp : ∀ τ, rakedPoly 2 (rotEvenCoeff 0 1 t) τ = cos (3 * (τ - t)) := fun τ => by
    rw [rakedPoly_rotEvenCoeff]; ring
  have h := isProperFace_of_rakedPoly_max (z := rotEvenCoeff 0 1 t) one_pos
    (fun τ => (hp τ).symm ▸ cos_le_one _) ⟨t, by rw [hp, sub_self, mul_zero, cos_zero]⟩
  simp only [hp, image_cos_three_eq_one] at h
  exact h

/-- The polynomial identity behind the edges:
`8u³ − (3(4u² − 1)x − (4x³ − 3x)) = 4(x − u)²(x + 2u)`. -/
theorem edge_cubic_identity (x u : ℝ) :
    8 * u ^ 3 - (3 * (4 * u ^ 2 - 1) * x - (4 * x ^ 3 - 3 * x)) =
      4 * (x - u) ^ 2 * (x + 2 * u) := by ring

/-- An edge `conv(sm_4({t, t + d}))` with `0 < d < 2π/3` is a face of `B_4`, exposed by
`3(4u² − 1) cos(τ − s) − cos 3(τ − s)`, `s = t + d/2`, `u = cos(d/2)`. -/
theorem isProperFace_edge_two_of_lt (t : ℝ) {d : ℝ} (hd0 : 0 < d) (hd : d < 2 * π / 3) :
    IsProperFace (orbitope 2) (convexHull ℝ {symTrigMoment 2 t, symTrigMoment 2 (t + d)}) := by
  set u := cos (d / 2)
  set s := t + d / 2
  have hu : 1 / 2 < u := by
    rw [← cos_pi_div_three]
    exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) (by linarith)
  have hp : ∀ τ, rakedPoly 2 (rotEvenCoeff (3 * (4 * u ^ 2 - 1)) (-1) s) τ =
      8 * u ^ 3 - 4 * (cos (τ - s) - u) ^ 2 * (cos (τ - s) + 2 * u) := fun τ => by
    rw [rakedPoly_rotEvenCoeff, ← edge_cubic_identity, cos_three_mul]
    ring
  have hpos : ∀ τ, 0 < cos (τ - s) + 2 * u := fun τ => by linarith [neg_one_le_cos (τ - s)]
  have hle : ∀ τ, rakedPoly 2 (rotEvenCoeff (3 * (4 * u ^ 2 - 1)) (-1) s) τ ≤ 8 * u ^ 3 :=
    fun τ => by
      rw [hp]
      have := hpos τ
      have : 0 ≤ 4 * (cos (τ - s) - u) ^ 2 * (cos (τ - s) + 2 * u) := by positivity
      linarith
  have heq : ∀ τ, rakedPoly 2 (rotEvenCoeff (3 * (4 * u ^ 2 - 1)) (-1) s) τ = 8 * u ^ 3 ↔
      cos (τ - s) = u := fun τ => by
    rw [hp]
    constructor
    · intro h
      have h' : 4 * (cos (τ - s) - u) ^ 2 * (cos (τ - s) + 2 * u) = 0 := by linarith
      rcases mul_eq_zero.1 h' with h' | h'
      · have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 ((mul_eq_zero.1 h').resolve_left
          (by norm_num))
        linarith
      · exact absurd h' (hpos τ).ne'
    · intro h
      rw [h]
      ring
  have himg : symTrigMoment 2 '' {τ | rakedPoly 2 (rotEvenCoeff (3 * (4 * u ^ 2 - 1)) (-1) s) τ =
      8 * u ^ 3} = {symTrigMoment 2 t, symTrigMoment 2 (t + d)} := by
    ext x
    simp only [mem_image, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, heq]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      rcases Real.Angle.cos_eq_iff_coe_eq_or_eq_neg.1 hτ with h | h
      · right
        refine symTrigMoment_congr ?_
        rw [angle_coe_eq_add_of_sub_eq h]
        congr 1
        ring
      · left
        rw [← Real.Angle.coe_neg] at h
        refine symTrigMoment_congr ?_
        rw [angle_coe_eq_add_of_sub_eq h]
        congr 1
        ring
    · rintro (rfl | rfl)
      · exact ⟨t, by rw [show t - s = -(d / 2) by ring, cos_neg], rfl⟩
      · exact ⟨t + d, by rw [show t + d - s = d / 2 by ring], rfl⟩
  have h := (isProperFace_of_rakedPoly_max (by positivity) hle
    ⟨s + d / 2, (heq _).2 (by rw [add_sub_cancel_left])⟩).1
  rwa [himg] at h

/-- The edge `conv(sm_4({t, t + 2π/3}))` is a face of the triangle
`conv(sm_4({t, t + 2π/3, t + 4π/3}))`, exposed by `cos(τ − t − π/3)`. -/
theorem isExtreme_triangle_edge_two (t : ℝ) :
    IsExtreme ℝ (convexHull ℝ
      {symTrigMoment 2 t, symTrigMoment 2 (t + 2 * π / 3), symTrigMoment 2 (t + 4 * π / 3)})
      (convexHull ℝ {symTrigMoment 2 t, symTrigMoment 2 (t + 2 * π / 3)}) := by
  set ℓ := innerₛₗ ℝ (rotEvenCoeff 1 0 (t + π / 3))
  have hℓ : ∀ τ, ℓ (symTrigMoment 2 τ) = cos (τ - (t + π / 3)) := fun τ => by
    simp only [ℓ, innerₛₗ_apply_apply]
    change rakedPoly 2 _ τ = _
    rw [rakedPoly_rotEvenCoeff]
    ring
  have v1 : ℓ (symTrigMoment 2 t) = 1 / 2 := by
    rw [hℓ, show t - (t + π / 3) = -(π / 3) by ring, cos_neg, cos_pi_div_three]
  have v2 : ℓ (symTrigMoment 2 (t + 2 * π / 3)) = 1 / 2 := by
    rw [hℓ, show t + 2 * π / 3 - (t + π / 3) = π / 3 by ring, cos_pi_div_three]
  have v3 : ℓ (symTrigMoment 2 (t + 4 * π / 3)) = -1 := by
    rw [hℓ, show t + 4 * π / 3 - (t + π / 3) = π by ring, cos_pi]
  have h := isExtreme_convexHull_of_le ℓ (M := 1 / 2) (s := {symTrigMoment 2 t,
    symTrigMoment 2 (t + 2 * π / 3), symTrigMoment 2 (t + 4 * π / 3)}) (by
      rintro x (rfl | rfl | rfl)
      · rw [v1]
      · rw [v2]
      · rw [v3]; norm_num)
  have e : {x ∈ ({symTrigMoment 2 t, symTrigMoment 2 (t + 2 * π / 3),
      symTrigMoment 2 (t + 4 * π / 3)} : Set _) | ℓ x = 1 / 2} =
      {symTrigMoment 2 t, symTrigMoment 2 (t + 2 * π / 3)} := by
    ext x
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl, hx⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [v3] at hx; norm_num at hx
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, v1⟩
      · exact ⟨Or.inr (Or.inl rfl), v2⟩
  rwa [e] at h

/-- Every edge `conv(sm_4({t, t + d}))` with `0 < d ≤ 2π/3` is a face of `B_4`. -/
theorem isProperFace_edge_two (t : ℝ) {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 2 * π / 3) :
    IsProperFace (orbitope 2) (convexHull ℝ {symTrigMoment 2 t, symTrigMoment 2 (t + d)}) := by
  rcases hd.lt_or_eq with hd | rfl
  · exact isProperFace_edge_two_of_lt t hd0 hd
  obtain ⟨hT, hT0⟩ := isProperFace_triangle_two t
  have hsub : convexHull ℝ {symTrigMoment 2 t, symTrigMoment 2 (t + 2 * π / 3)} ⊆
      convexHull ℝ {symTrigMoment 2 t, symTrigMoment 2 (t + 2 * π / 3),
        symTrigMoment 2 (t + 4 * π / 3)} :=
    convexHull_mono (insert_subset_insert (singleton_subset_iff.2 (mem_insert _ _)))
  refine ⟨⟨_, subset_convexHull ℝ _ (mem_insert _ _)⟩, convex_convexHull ℝ _,
    hT.2.2.1.trans (isExtreme_triangle_edge_two t), fun h => hT0 (hsub ?_)⟩
  rw [h]
  exact zero_mem_orbitope 2

/-- `t₁ + δ` with `δ = (t₂ − t₁ mod 2π) ∈ (−π, π]` is the point `t₂` of the circle. -/
theorem coe_add_toReal_sub (t₁ t₂ : ℝ) :
    ((t₁ + ((t₂ - t₁ : ℝ) : Real.Angle).toReal : ℝ) : Real.Angle) = t₂ := by
  rw [Real.Angle.coe_add, Real.Angle.coe_toReal, Real.Angle.coe_sub]
  abel

/-- **Theorem 11** of arXiv:1907.06276 (Barvinok–Novik, Smilansky; cited in the paper). The
proper faces of `B_4` are exactly the vertices `sm_4(t)`, the edges `conv(sm_4({t, t + d}))` with
`0 < d ≤ 2π/3` (the endpoints of an arc of length at most `2π/3`), and the triangles
`conv(sm_4({t, t + 2π/3, t + 4π/3}))`. -/
theorem isProperFace_orbitope_two_iff (F : Set (EuclideanSpace ℝ (Fin (2 * 2)))) :
    IsProperFace (orbitope 2) F ↔
      (∃ t, F = {symTrigMoment 2 t}) ∨
      (∃ t d, 0 < d ∧ d ≤ 2 * π / 3 ∧
        F = convexHull ℝ {symTrigMoment 2 t, symTrigMoment 2 (t + d)}) ∨
      (∃ t, F = convexHull ℝ
        {symTrigMoment 2 t, symTrigMoment 2 (t + 2 * π / 3), symTrigMoment 2 (t + 4 * π / 3)}) := by
  constructor
  swap
  · rintro (⟨t, rfl⟩ | ⟨t, d, hd0, hd, rfl⟩ | ⟨t, rfl⟩)
    · exact isProperFace_vertex_two t
    · exact isProperFace_edge_two t hd0 hd
    · exact (isProperFace_triangle_two t).1
  intro hF
  set m := symTrigMoment 2
  set Z := {t | m t ∈ F}
  have hFZ : F = convexHull ℝ (m '' Z) := hF.eq_convexHull_orbitope
  obtain ⟨t₁, ht₁⟩ : Z.Nonempty := by
    have h := hF.1
    rw [hFZ, convexHull_nonempty_iff, image_nonempty] at h
    exact h
  by_cases h1 : ∀ t ∈ Z, (t : Real.Angle) = t₁
  · left
    refine ⟨t₁, ?_⟩
    have himg : m '' Z = {m t₁} := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact symTrigMoment_congr (h1 t ht)
      · rintro rfl
        exact ⟨t₁, ht₁, rfl⟩
    rw [hFZ, himg, convexHull_singleton]
  push Not at h1
  obtain ⟨t₂, ht₂, hne⟩ := h1
  set δ := ((t₂ - t₁ : ℝ) : Real.Angle).toReal with hδ_def
  have hδ : ((t₁ + δ : ℝ) : Real.Angle) = t₂ := coe_add_toReal_sub t₁ t₂
  have hδ0 : δ ≠ 0 := by
    intro h
    rw [hδ_def, Real.Angle.toReal_eq_zero_iff, Real.Angle.coe_sub, sub_eq_zero] at h
    exact hne h
  have hδπ : |δ| ≤ π := Real.Angle.abs_toReal_le_pi _
  have key : ∀ t ∈ Z, |δ| ≤ 2 * π / 3 ∧ ((t : Real.Angle) = t₁ ∨
      (t : Real.Angle) = (t₁ + δ : ℝ) ∨ (|δ| = 2 * π / 3 ∧ (t : Real.Angle) = (t₁ - δ : ℝ))) := by
    intro t ht
    obtain ⟨z, M, hM, hle, e1, e2, e3⟩ := hF.exists_rakedPoly_max ht₁ ht₂ ht
    simp only [rakedPoly_two_eq] at hle e1 e2 e3
    have e2' : cubicTrig (z 0) (z 1) (z 2) (z 3) (t₁ + δ) = M := by
      rw [cubicTrig_congr hδ]; exact e2
    obtain ⟨-, hd, hall⟩ := cubicTrig_max_pair hM hle e1 e2' hδ0 hδπ
    exact ⟨hd, hall t e3⟩
  have hd3 := (key t₁ ht₁).1
  have hm2 : m (t₁ + δ) = m t₂ := symTrigMoment_congr hδ
  by_cases h2 : ∀ t ∈ Z, (t : Real.Angle) = t₁ ∨ (t : Real.Angle) = (t₁ + δ : ℝ)
  · right; left
    have himg : m '' Z = {m t₁, m (t₁ + δ)} := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        rcases h2 t ht with h | h
        · exact Or.inl (symTrigMoment_congr h)
        · exact Or.inr (symTrigMoment_congr h)
      · rintro (rfl | rfl)
        · exact ⟨t₁, ht₁, rfl⟩
        · exact ⟨t₂, ht₂, hm2.symm⟩
    rcases lt_or_gt_of_ne hδ0 with hneg | hpos
    · refine ⟨t₁ + δ, -δ, by linarith, by rw [abs_of_neg hneg] at hd3; exact hd3, ?_⟩
      rw [hFZ, himg, show t₁ + δ + -δ = t₁ by ring, pair_comm]
    · refine ⟨t₁, δ, hpos, by rw [abs_of_pos hpos] at hd3; exact hd3, ?_⟩
      rw [hFZ, himg]
  · right; right
    push Not at h2
    obtain ⟨t₃, ht₃, h31, h32⟩ := h2
    obtain ⟨hδ3, ht3⟩ : |δ| = 2 * π / 3 ∧ (t₃ : Real.Angle) = (t₁ - δ : ℝ) := by
      rcases (key t₃ ht₃).2 with h | h | h
      · exact absurd h h31
      · exact absurd h h32
      · exact h
    have himg : m '' Z = {m t₁, m (t₁ + δ), m (t₁ - δ)} := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        rcases (key t ht).2 with h | h | ⟨-, h⟩
        · exact Or.inl (symTrigMoment_congr h)
        · exact Or.inr (Or.inl (symTrigMoment_congr h))
        · exact Or.inr (Or.inr (symTrigMoment_congr h))
      · rintro (rfl | rfl | rfl)
        · exact ⟨t₁, ht₁, rfl⟩
        · exact ⟨t₂, ht₂, hm2.symm⟩
        · exact ⟨t₃, ht₃, symTrigMoment_congr ht3⟩
    refine ⟨t₁, ?_⟩
    have hsub : m (t₁ - 2 * π / 3) = m (t₁ + 4 * π / 3) :=
      symTrigMoment_congr (Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨-1, by push_cast; ring⟩)
    rw [hFZ, himg]
    rcases (abs_eq (by positivity)).1 hδ3 with h | h
    · rw [h, hsub]
    · rw [h, show t₁ - -(2 * π / 3) = t₁ + 2 * π / 3 by ring,
        show t₁ + -(2 * π / 3) = t₁ - 2 * π / 3 by ring, hsub, pair_comm]

end Two

section One

/-- The point `sm_2(t)` is a face of `B_2`, exposed by `cos(τ − t)`. -/
theorem isProperFace_vertex_one (t : ℝ) :
    IsProperFace (orbitope 1) {symTrigMoment 1 t} := by
  have h := (isProperFace_of_rakedPoly_max (z := rotCoeffOne t) one_pos
    (fun τ => (rakedPoly_rotCoeffOne t τ).symm ▸ cos_le_one _)
    ⟨t, by rw [rakedPoly_rotCoeffOne, sub_self, cos_zero]⟩).1
  simp only [rakedPoly_rotCoeffOne, image_cos_sub_eq_one, convexHull_singleton] at h
  exact h

/-- The proper faces of the disk `B_2` are its boundary points `sm_2(t)`. -/
theorem isProperFace_orbitope_one_iff (F : Set (EuclideanSpace ℝ (Fin (2 * 1)))) :
    IsProperFace (orbitope 1) F ↔ ∃ t, F = {symTrigMoment 1 t} := by
  constructor
  swap
  · rintro ⟨t, rfl⟩
    exact isProperFace_vertex_one t
  intro hF
  set m := symTrigMoment 1
  set Z := {t | m t ∈ F}
  have hFZ : F = convexHull ℝ (m '' Z) := hF.eq_convexHull_orbitope
  obtain ⟨t₁, ht₁⟩ : Z.Nonempty := by
    have h := hF.1
    rw [hFZ, convexHull_nonempty_iff, image_nonempty] at h
    exact h
  have h1 : ∀ t ∈ Z, (t : Real.Angle) = t₁ := by
    intro t₂ ht₂
    by_contra hne
    obtain ⟨z, M, hM, hle, e1, e2, -⟩ := hF.exists_rakedPoly_max ht₁ ht₂ ht₂
    simp only [rakedPoly_one_eq] at hle e1 e2
    set δ := ((t₂ - t₁ : ℝ) : Real.Angle).toReal with hδ_def
    have hδ : ((t₁ + δ : ℝ) : Real.Angle) = t₂ := coe_add_toReal_sub t₁ t₂
    have hδ0 : δ ≠ 0 := by
      intro h
      rw [hδ_def, Real.Angle.toReal_eq_zero_iff, Real.Angle.coe_sub, sub_eq_zero] at h
      exact hne h
    have e2' : cubicTrig (z 0) (z 1) 0 0 (t₁ + δ) = M := by
      rw [cubicTrig_congr hδ]; exact e2
    exact (cubicTrig_max_pair hM hle e1 e2' hδ0 (Real.Angle.abs_toReal_le_pi _)).1 ⟨rfl, rfl⟩
  refine ⟨t₁, ?_⟩
  have himg : m '' Z = {m t₁} := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact symTrigMoment_congr (h1 t ht)
    · rintro rfl
      exact ⟨t₁, ht₁, rfl⟩
  rw [hFZ, himg, convexHull_singleton]

end One

end TopComb.CircleThickening
