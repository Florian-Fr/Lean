module

public import TopComb.AlexandrovSpaces.Basic
public import TopComb.LengthSpaces.AngleBounds
import Mathlib.Tactic.LinearCombination

/-!
# Hinges and triangles of arbitrary perimeter

The comparison in a CBB(κ) space concerns triangles of perimeter less than `2π / √κ`. Here the
condition on the perimeter is removed.

A *hinge* consists of two shortest paths from a common point with an angle `θ`. By the law of
cosines, the third side `c` of a triangle in the plane of curvature `κ` with the sides `a`, `b` and
the angle `θ` between them satisfies
`hav κ c = hav κ (a - b) + sn a * sn b * ((1 - cos θ) / 2)`, where `sn = curvatureSine κ` and
`hav κ r = sn (r / 2) ^ 2`.

* `perimeter_lt_of_upperAngle_lt`, `hav_dist_le_of_upperAngle_lt`: in a CBB(κ) space a hinge with
  sides of length less than `π / √κ` and angle `θ < π` closes to a triangle of perimeter less than
  `2π / √κ`, whose third side is at most that of the model triangle.
* `dist_eq_abs_sub_of_upperAngle_eq_zero`: two shortest paths with angle zero have a common initial
  piece.
* `IsAlexandrov.perimeter_le`: **in an Alexandrov space of curvature at least `κ > 0` all triangles
  have perimeter at most `2π / √κ`**. This is Corollary 10.4.2 of D. Burago, Y. Burago, S. Ivanov,
  *A Course in Metric Geometry* (2001), for the comparison in the large.
* `IsAlexandrov.hav_dist_le`: the comparison for all hinges in an Alexandrov space.
* `IsAlexandrov.compAngle_le_upperAngle`: angles are at least the comparison angles, for all
  triangles.
* `IsAlexandrov.stewart_le`: the distance condition for all triangles, in the form of Stewart's
  theorem.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.AlexandrovSpaces

/-! ### The law of cosines -/

section Model

variable {κ a b c θ : ℝ}

/-- The law of cosines as an upper bound for the third side. -/
theorem hav_le_of_compAngle_le (h : IsModelTriangle κ a b c) (ha : 0 < a) (hb : 0 < b)
    (hθ : θ ≤ π) (hc : compAngle κ a b c ≤ θ) :
    hav κ c ≤ hav κ (a - b) + curvatureSine κ a * curvatureSine κ b * ((1 - cos θ) / 2) := by
  have hsa := h.sn_pos₁ ha
  have hsb := h.sn_pos₂ hb
  have h1 := cos_le_cos_of_nonneg_of_le_pi (compAngle_nonneg _ _ _ _) hθ hc
  rw [h.cos_compAngle] at h1
  have h2 := compHav_mul (c := c) hsa.ne' hsb.ne'
  have h3 := mul_le_mul_of_nonneg_right (show compHav κ a b c ≤ (1 - cos θ) / 2 by linarith)
    (mul_pos hsa hsb).le
  linarith

/-- The law of cosines as an upper bound for the comparison angle. If a side has length `0` or
`π / √κ`, the comparison angle is `0` by definition. -/
theorem compAngle_le_of_hav_le (ha : 0 ≤ curvatureSine κ a) (hb : 0 ≤ curvatureSine κ b)
    (hθ : θ ∈ Icc 0 π)
    (h : hav κ c ≤
      hav κ (a - b) + curvatureSine κ a * curvatureSine κ b * ((1 - cos θ) / 2)) :
    compAngle κ a b c ≤ θ := by
  rcases ha.eq_or_lt with ha | ha
  · rw [compAngle, compHav_of_sn_eq_zero_left ha.symm]; simpa using hθ.1
  rcases hb.eq_or_lt with hb | hb
  · rw [compAngle, compHav_of_sn_eq_zero_right hb.symm]; simpa using hθ.1
  have h2 := compHav_mul (c := c) ha.ne' hb.ne'
  have h3 : compHav κ a b c ≤ (1 - cos θ) / 2 :=
    le_of_mul_le_mul_right (by linarith) (mul_pos ha hb)
  rw [compAngle, ← arccos_cos hθ.1 hθ.2]
  exact arccos_le_arccos (by linarith)

/-- `hav κ` is symmetric with respect to `π / √κ`. -/
theorem hav_two_pi_div_sub (hκ : 0 < κ) (r : ℝ) : hav κ (2 * π / √κ - r) = hav κ r := by
  have h : √κ ≠ 0 := (sqrt_pos.2 hκ).ne'
  rw [hav, hav, curvatureSine_of_pos hκ, curvatureSine_of_pos hκ,
    show √κ * ((2 * π / √κ - r) / 2) = π - √κ * (r / 2) by field_simp, sin_pi_sub]

end Model

variable {X : Type*} [MetricSpace X] {κ : ℝ} {γ η : ℝ → X} {a b : ℝ}

theorem _root_.TopComb.LengthSpaces.IsShortestOn.continuousOn {s : Set ℝ}
    (h : IsShortestOn γ s) : ContinuousOn γ s := h.isLocalGeodesicOn.continuousOn

/-! ### Hinges in CBB(κ) spaces -/

section Hinge

variable [IsCBBSpace κ X]

private theorem hav_dist_le_aux (ha : 0 < a) (hb : 0 < b) (hγ : IsShortestOn γ (Icc 0 a))
    (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0)
    (hp : √κ * (a + dist (γ a) (η b) + b) < 2 * π) :
    hav κ (dist (γ a) (η b)) ≤ hav κ (a - b) +
      curvatureSine κ a * curvatureSine κ b * ((1 - cos (upperAngle γ η)) / 2) := by
  have h1 := hγ.dist_zero ⟨ha.le, le_rfl⟩
  have h2 := hη.dist_zero ⟨hb.le, le_rfl⟩
  refine hav_le_of_compAngle_le ?_ ha hb (upperAngle_le_pi _ _)
    (IsCBBSpace.compAngle_le_upperAngle ha hb hγ hη h0 hp)
  have h := isModelTriangle_dist (κ := κ) (x := γ 0) (y := γ a) (z := η b)
    (by rwa [h1, dist_comm (η b), h0, h2])
  rw [h1, dist_comm (η b) (γ 0), h0, h2, dist_comm (η b)] at h
  exact h.swap

/-- **The perimeter of a hinge.** In a CBB(κ) space let two shortest paths from a common point have
length less than `π / √κ` and form an angle less than `π`. Then the triangle with these sides has
perimeter less than `2π / √κ`. -/
theorem perimeter_lt_of_upperAngle_lt (ha : 0 < a) (hb : 0 < b) (ha' : √κ * a < π)
    (hb' : √κ * b < π) (hγ : IsShortestOn γ (Icc 0 a)) (hη : IsShortestOn η (Icc 0 b))
    (h0 : γ 0 = η 0) (hθ : upperAngle γ η < π) :
    √κ * (a + dist (γ a) (η b) + b) < 2 * π := by
  by_contra! hcon
  have hκ : 0 < κ := by
    by_contra! h
    rw [sqrt_eq_zero_of_nonpos h, zero_mul] at hcon
    linarith [pi_pos]
  have hs := sqrt_pos.2 hκ
  -- the first parameter `t` at which the perimeter is `2π / √κ`
  set φ : ℝ → ℝ := fun s => √κ * (s + dist (γ s) (η b) + b)
  have hφ : ContinuousOn φ (Icc 0 a) :=
    ((continuousOn_id.add (continuous_dist.comp_continuousOn
      (hγ.continuousOn.prodMk continuousOn_const))).add
      continuousOn_const).const_smul √κ
  have hK : IsCompact (Icc 0 a ∩ φ ⁻¹' Ici (2 * π)) :=
    isCompact_Icc.of_isClosed_subset (hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  obtain ⟨t, ⟨ht, ht2⟩, hmin⟩ := hK.exists_isLeast ⟨a, ⟨ha.le, le_rfl⟩, hcon⟩
  have hd0 : dist (γ 0) (η b) = b := by rw [h0, hη.dist_zero ⟨hb.le, le_rfl⟩]
  have ht0 : 0 < t := by
    refine ht.1.lt_of_ne fun h => ?_
    subst h
    simp only [mem_preimage, mem_Ici, φ, hd0] at ht2
    linarith
  have hlt : ∀ s ∈ Ioo 0 t, φ s < 2 * π := fun s hs' => by
    by_contra! h
    exact absurd (hmin ⟨⟨hs'.1.le, hs'.2.le.trans ht.2⟩, h⟩) (not_le.2 hs'.2)
  have hsub : Ioo 0 t ⊆ Icc 0 a := fun s hs' => ⟨hs'.1.le, hs'.2.le.trans ht.2⟩
  have hne : (𝓝[Ioo 0 t] t).NeBot := right_nhdsWithin_Ioo_neBot ht0
  have hγt : Tendsto (fun s => dist (γ s) (η b)) (𝓝[Ioo 0 t] t) (𝓝 (dist (γ t) (η b))) :=
    ((hγ.continuousOn t ht).mono hsub).dist tendsto_const_nhds
  have hφt : φ t = 2 * π := le_antisymm
    (le_of_tendsto ((hφ t ht).mono hsub) (eventually_mem_nhdsWithin.mono fun s hs' =>
      (hlt s hs').le)) ht2
  have hsn : Continuous (curvatureSine κ) := (contDiff_curvatureSine κ).continuous
  have key : hav κ (dist (γ t) (η b)) ≤ hav κ (t - b) +
      curvatureSine κ t * curvatureSine κ b * ((1 - cos (upperAngle γ η)) / 2) := by
    refine le_of_tendsto_of_tendsto (((continuous_hav κ).tendsto _).comp hγt)
      (((((continuous_hav κ).comp (continuous_id.sub continuous_const)).add
        ((hsn.mul continuous_const).mul continuous_const)).tendsto t).mono_left
        nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun s hs' => ?_)
    exact hav_dist_le_aux hs'.1 hb (hγ.mono (Icc_subset_Icc_right (hs'.2.le.trans ht.2))) hη h0
      (hlt s hs')
  have hdt : dist (γ t) (η b) = 2 * π / √κ - (t + b) := by
    rw [eq_sub_iff_add_eq, eq_div_iff hs.ne', ← hφt]; ring
  rw [hdt, hav_two_pi_div_sub hκ] at key
  have h1 := hav_add_sub_hav_sub κ t b
  have h2 : 0 < curvatureSine κ t * curvatureSine κ b :=
    mul_pos (sn_pos ht0 ((mul_le_mul_of_nonneg_left ht.2 hs.le).trans_lt ha')) (sn_pos hb hb')
  have h3 : cos π < cos (upperAngle γ η) :=
    cos_lt_cos_of_nonneg_of_le_pi (upperAngle_nonneg _ _) le_rfl hθ
  rw [cos_pi] at h3
  nlinarith

/-- **The comparison of hinges** in a CBB(κ) space for an angle `θ < π` and sides of length at most
`π / √κ`, with no condition on the third side: the perimeter is at most `2π / √κ`, and the third
side is at most that of the model triangle with the same two sides and the same angle. -/
theorem perimeter_le_and_hav_dist_le (ha : 0 < a) (hb : 0 < b) (ha' : √κ * a ≤ π)
    (hb' : √κ * b ≤ π) (hγ : IsShortestOn γ (Icc 0 a)) (hη : IsShortestOn η (Icc 0 b))
    (h0 : γ 0 = η 0) (hθ : upperAngle γ η < π) :
    √κ * (a + dist (γ a) (η b) + b) ≤ 2 * π ∧
      hav κ (dist (γ a) (η b)) ≤ hav κ (a - b) +
        curvatureSine κ a * curvatureSine κ b * ((1 - cos (upperAngle γ η)) / 2) := by
  have hsn : Continuous (curvatureSine κ) := (contDiff_curvatureSine κ).continuous
  have hne : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := right_nhdsWithin_Ioo_neBot one_pos
  have hlim {c : ℝ} : Tendsto (fun r : ℝ => r * c) (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 c) := by
    have : Continuous fun r : ℝ => r * c := by fun_prop
    simpa only [one_mul] using (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioo (0 : ℝ) 1))
  have hin {c : ℝ} (hc : 0 < c) : ∀ᶠ r : ℝ in 𝓝[Ioo (0 : ℝ) 1] 1, r * c ∈ Icc 0 c :=
    eventually_mem_nhdsWithin.mono fun r hr =>
      ⟨(mul_pos hr.1 hc).le, mul_le_of_le_one_left hc.le hr.2.le⟩
  have hd : Tendsto (fun r : ℝ => dist (γ (r * a)) (η (r * b))) (𝓝[Ioo (0 : ℝ) 1] 1)
      (𝓝 (dist (γ a) (η b))) :=
    ((hγ.continuousOn a ⟨ha.le, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, hin ha⟩)).dist
      ((hη.continuousOn b ⟨hb.le, le_rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, hin hb⟩))
  have hlt : ∀ᶠ r : ℝ in 𝓝[Ioo (0 : ℝ) 1] 1,
      √κ * (r * a + dist (γ (r * a)) (η (r * b)) + r * b) < 2 * π := by
    refine eventually_mem_nhdsWithin.mono fun r hr => ?_
    have hl {c : ℝ} (hc : √κ * c ≤ π) : √κ * (r * c) < π := by
      rw [mul_left_comm]
      nlinarith [hr.1, hr.2, pi_pos]
    exact perimeter_lt_of_upperAngle_lt (mul_pos hr.1 ha) (mul_pos hr.1 hb) (hl ha') (hl hb')
      (hγ.mono (Icc_subset_Icc_right (mul_le_of_le_one_left ha.le hr.2.le)))
      (hη.mono (Icc_subset_Icc_right (mul_le_of_le_one_left hb.le hr.2.le))) h0 hθ
  refine ⟨le_of_tendsto (((hlim.add hd).add hlim).const_mul √κ) (hlt.mono fun r hr => hr.le), ?_⟩
  refine le_of_tendsto_of_tendsto (((continuous_hav κ).tendsto _).comp hd)
    ((((continuous_hav κ).tendsto _).comp (hlim.sub hlim)).add
      ((((hsn.tendsto _).comp hlim).mul ((hsn.tendsto _).comp hlim)).mul_const _)) ?_
  filter_upwards [hlt, eventually_mem_nhdsWithin] with r hr hr'
  exact hav_dist_le_aux (mul_pos hr'.1 ha) (mul_pos hr'.1 hb)
    (hγ.mono (Icc_subset_Icc_right (mul_le_of_le_one_left ha.le hr'.2.le)))
    (hη.mono (Icc_subset_Icc_right (mul_le_of_le_one_left hb.le hr'.2.le))) h0 hr

/-- The comparison of hinges with an angle less than `π` in a CBB(κ) space. -/
theorem hav_dist_le_of_upperAngle_lt (ha : 0 < a) (hb : 0 < b) (ha' : √κ * a ≤ π)
    (hb' : √κ * b ≤ π) (hγ : IsShortestOn γ (Icc 0 a)) (hη : IsShortestOn η (Icc 0 b))
    (h0 : γ 0 = η 0) (hθ : upperAngle γ η < π) :
    hav κ (dist (γ a) (η b)) ≤ hav κ (a - b) +
      curvatureSine κ a * curvatureSine κ b * ((1 - cos (upperAngle γ η)) / 2) :=
  (perimeter_le_and_hav_dist_le ha hb ha' hb' hγ hη h0 hθ).2

/-- **Shortest paths with angle zero** in a CBB(κ) space, of length at most `π / √κ`: the distance
between `γ a` and `η b` is `|a - b|`. So one of the paths is a part of the other. -/
theorem dist_eq_abs_sub_of_upperAngle_eq_zero (ha : 0 < a) (hb : 0 < b) (ha' : √κ * a ≤ π)
    (hb' : √κ * b ≤ π) (hγ : IsShortestOn γ (Icc 0 a)) (hη : IsShortestOn η (Icc 0 b))
    (h0 : γ 0 = η 0) (hθ : upperAngle γ η = 0) : dist (γ a) (η b) = |a - b| := by
  obtain ⟨h1, h2⟩ := perimeter_le_and_hav_dist_le ha hb ha' hb' hγ hη h0 (by rw [hθ]; exact pi_pos)
  have h3 := hγ.dist_zero ⟨ha.le, le_rfl⟩
  have h4 := hη.dist_zero ⟨hb.le, le_rfl⟩
  rw [← h0] at h4
  have h5 := dist_triangle_left (γ a) (η b) (γ 0)
  have hs := sqrt_nonneg κ
  refine le_antisymm ?_ ?_
  · rw [hθ, cos_zero, sub_self, zero_div, mul_zero, add_zero, ← hav_abs κ (a - b)] at h2
    refine (hav_le_hav_iff dist_nonneg (abs_nonneg _) ?_ ?_).1 h2
    · nlinarith [mul_le_mul_of_nonneg_left h5 hs]
    · rcases abs_cases (a - b) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
        nlinarith [mul_nonneg hs ha.le, mul_nonneg hs hb.le]
  · rw [abs_le]
    constructor <;>
      linarith [dist_triangle (γ 0) (γ a) (η b), dist_triangle_right (γ 0) (γ a) (η b)]

/-- Two shortest paths with angle zero in a CBB(κ) space coincide as long as both are defined and
have length at most `π / √κ`. -/
theorem eqOn_of_upperAngle_eq_zero (ha' : √κ * a ≤ π) (hγ : IsShortestOn γ (Icc 0 a))
    (hη : IsShortestOn η (Icc 0 a)) (h0 : γ 0 = η 0) (hθ : upperAngle γ η = 0) :
    EqOn γ η (Icc 0 a) := fun s hs => by
  rcases hs.1.eq_or_lt with h | h
  · rw [← h, h0]
  have h1 := (mul_le_mul_of_nonneg_left hs.2 (sqrt_nonneg κ)).trans ha'
  have := dist_eq_abs_sub_of_upperAngle_eq_zero h h h1 h1 (hγ.mono (Icc_subset_Icc_right hs.2))
    (hη.mono (Icc_subset_Icc_right hs.2)) h0 hθ
  rwa [sub_self, abs_zero, dist_eq_zero] at this

end Hinge

/-! ### Triangles in Alexandrov spaces -/

section Triangles

/-- **Two hinges with a common side.** Let `m` be a point between `x` and `y`, different from `x`,
`y` and `z`. There are shortest paths from `m` to `x`, `y` and `z`, and the two angles at `m` that
they form with the path to `z` have sum `π`. -/
theorem exists_adjacent_hinges [IsGeodesicSpace X] [CurvatureGE κ X] {x y z m : X}
    (hm : dist x m + dist m y = dist x y) (hxm : 0 < dist x m) (hmy : 0 < dist m y)
    (hmz : 0 < dist m z) : ∃ α β ζ : ℝ → X, IsShortestOn α (Icc 0 (dist x m)) ∧
      IsShortestOn β (Icc 0 (dist m y)) ∧ IsShortestOn ζ (Icc 0 (dist m z)) ∧ α 0 = ζ 0 ∧
      β 0 = ζ 0 ∧ α (dist x m) = x ∧ β (dist m y) = y ∧ ζ (dist m z) = z ∧ ζ 0 = m ∧
      upperAngle β ζ + upperAngle α ζ = π := by
  obtain ⟨γ₁, h₁⟩ := IsGeodesicSpace.exists_isGeodesicSegment x m
  obtain ⟨γ₂, h₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment m y
  obtain ⟨γ₃, h₃⟩ := IsGeodesicSpace.exists_isGeodesicSegment m z
  obtain ⟨σ, s1, s0, sx, sy⟩ := exists_isShortestOn_through h₁ h₂ hm
  obtain ⟨ζ, z1, z0, zz, -⟩ := exists_isShortestOn h₃
  refine ⟨fun t => σ (-t), σ, ζ, fun u hu v hv => ?_, s1.mono (Icc_subset_Icc_left (by linarith)),
    z1, by simp only [neg_zero, s0, z0], s0.trans z0.symm, sx, sy, zz, z0, ?_⟩
  · rw [s1 _ ⟨by linarith [hu.2], by linarith [hu.1]⟩ _ ⟨by linarith [hv.2], by linarith [hv.1]⟩,
      ← abs_neg]
    congr 1; ring
  · rw [upperAngle_comm (fun t => σ (-t))]
    exact CurvatureGE.upperAngle_add_eq_pi (κ := κ) hxm hmy hmz s1 z1 (s0.trans z0.symm)

variable [h : IsAlexandrov κ X]

/-- The identity that combines the two hinges at a point of a side of a triangle. -/
private theorem hinge_sum {p q e A B u : ℝ} (hp : 0 ≤ curvatureSine κ p)
    (hq : 0 ≤ curvatureSine κ q)
    (h1 : A ≤ hav κ (p - e) + curvatureSine κ p * curvatureSine κ e * ((1 - u) / 2))
    (h2 : B ≤ hav κ (q - e) + curvatureSine κ q * curvatureSine κ e * ((1 + u) / 2)) :
    curvatureSine κ q * A + curvatureSine κ p * B ≤ curvatureSine κ (p + q) * hav κ e +
      2 * (curvatureSine κ ((p + q) / 2) * curvatureSine κ (p / 2) * curvatureSine κ (q / 2)) := by
  have h3 := stewart_aux' κ e p q
  rw [hav_sub_comm κ e p, hav_sub_comm κ e q] at h3
  have h4 := mul_le_mul_of_nonneg_left h1 hq
  have h5 := mul_le_mul_of_nonneg_left h2 hp
  linarith

variable (κ) in
/-- **The perimeter of triangles** in an Alexandrov space of curvature at least `κ > 0` is at most
`2π / √κ`. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Corollary 10.4.2,
for the comparison in the large.) For `κ ≤ 0` the statement is empty. -/
theorem IsAlexandrov.perimeter_le (x y z : X) :
    √κ * (dist x y + dist y z + dist z x) ≤ 2 * π := by
  by_contra! hcon
  have hκ : 0 < κ := by
    by_contra! h
    rw [sqrt_eq_zero_of_nonpos h, zero_mul] at hcon
    linarith [pi_pos]
  have hs := sqrt_pos.2 hκ
  have := h.isGeodesicSpace
  have hd := h.sqrt_mul_dist_le
  set S := (dist x y + dist y z + dist z x) / 2
  have hS : π < √κ * S := by simp only [S]; linarith
  -- if `S` is at most a distance, then the perimeter is at most `2π / √κ`
  have hbad (u v : X) : dist u v < S := by
    by_contra! h'
    linarith [hd u v, mul_le_mul_of_nonneg_left h' hs.le]
  have dxy := hbad x y
  have dyz := hbad y z
  have dzx := hbad z x
  have hS2 : 2 * S = dist x y + dist y z + dist z x := by simp only [S]; ring
  -- the point `m` on the side `[x, y]` such that both parts of the triangle have the same perimeter
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  obtain ⟨σ, hσ, σ0, σ1, -⟩ := exists_isShortestOn hγ
  set p := S - dist z x
  set q := S - dist y z
  have hpq : p + q = dist x y := by simp only [p, q]; linarith
  have hp : 0 < p := by simp only [p]; linarith
  have hq : 0 < q := by simp only [q]; linarith
  have hxm : dist x (σ p) = p := by
    rw [← σ0]; exact hσ.dist_zero ⟨hp.le, by linarith⟩
  have hmy : dist (σ p) y = q := by
    conv_lhs => rw [← σ1]
    rw [hσ p ⟨hp.le, by linarith⟩ _ ⟨dist_nonneg, le_rfl⟩, abs_sub_comm,
      abs_of_nonneg (by linarith)]
    linarith
  generalize σ p = m at hxm hmy
  have hmz : 0 < dist m z := by
    refine dist_pos.2 fun h' => ?_
    subst h'
    rw [dist_comm] at hmy
    linarith [dist_comm m x]
  obtain ⟨α, β, ζ, hα, hβ, hζ, α0, β0, αx, βy, ζz, -, hsum⟩ :=
    exists_adjacent_hinges (κ := κ) (x := x) (y := y) (z := z) (m := m) (by rw [hxm, hmy, hpq])
      (by rwa [hxm]) (by rwa [hmy]) hmz
  have hpπ : √κ * dist x m < π :=
    (mul_lt_mul_of_pos_left (show dist x m < dist x y by linarith) hs).trans_le (hd x y)
  have hqπ : √κ * dist m y < π :=
    (mul_lt_mul_of_pos_left (show dist m y < dist x y by linarith) hs).trans_le (hd x y)
  rw [hxm] at hα αx hpπ
  rw [hmy] at hβ βy hqπ
  have hez := hd m z
  -- both angles at `m` are less than `π`
  have key {δ : ℝ → X} {r : ℝ} {w : X} (hr : 0 < r) (hrπ : √κ * r ≤ π) (hrw : r + dist z w = S)
      (hT : S ≤ 2 * (dist x y - r) + dist m z) (hδ : IsShortestOn δ (Icc 0 r))
      (δ0 : δ 0 = ζ 0) (δw : δ r = w)
      (hz : upperAngle δ ζ = 0) : False := by
    have h1 := dist_eq_abs_sub_of_upperAngle_eq_zero hr hmz hrπ hez hδ hζ δ0 hz
    rw [δw, ζz, dist_comm] at h1
    rcases abs_cases (r - dist m z) with ⟨h', -⟩ | ⟨h', -⟩
    · linarith
    · linarith [hbad m z]
  have hα' := upperAngle_nonneg α ζ
  have hβ' := upperAngle_nonneg β ζ
  have hpA : p + dist z x = S := by simp only [p]; ring
  have hqB : q + dist z y = S := by simp only [q]; rw [dist_comm z y]; ring
  have hα0 : upperAngle α ζ ≠ 0 := key hp hpπ.le hpA
    (by linarith [dist_triangle_left z y m]) hα α0 αx
  have hβ0 : upperAngle β ζ ≠ 0 := key hq hqπ.le hqB
    (by linarith [dist_triangle_left z x m, dist_comm m x]) hβ β0 βy
  obtain ⟨P1, H1⟩ := perimeter_le_and_hav_dist_le hp hmz hpπ.le hez hα hζ α0
    (by linarith [hβ'.lt_of_ne' hβ0])
  obtain ⟨-, H2⟩ := perimeter_le_and_hav_dist_le hq hmz hqπ.le hez hβ hζ β0
    (by linarith [hα'.lt_of_ne' hα0])
  rw [αx, ζz, dist_comm x z] at P1 H1
  rw [βy, ζz, dist_comm y z, show upperAngle β ζ = π - upperAngle α ζ by linarith, cos_pi_sub,
    sub_neg_eq_add] at H2
  have sp := sn_pos hp hpπ
  have sq := sn_pos hq hqπ
  have H := hinge_sum sp.le sq.le H1 H2
  rw [show dist z x = S - p by linarith, show dist z y = S - q by linarith] at H
  have h3 := stewart_aux' κ S p q
  have hSe : S + dist m z ≤ 2 * π / √κ := by
    rw [le_div_iff₀' hs, ← hpA]; convert P1 using 2
  have hle : hav κ (dist m z) ≤ hav κ S := by
    rw [← hav_two_pi_div_sub hκ S]
    refine hav_le_hav dist_nonneg (by linarith) ?_
    rw [mul_sub, mul_div_cancel₀ _ hs.ne']
    linarith
  have hSn : curvatureSine κ S < 0 := by
    rw [curvatureSine_of_pos hκ]
    refine div_neg_of_neg_of_pos ?_ hs
    have h4 : √κ * (2 * S) ≤ 3 * π := by
      rw [hS2]; linarith [hd x y, hd y z, hd z x]
    rw [show √κ * S = (√κ * S - 2 * π) + 2 * π by ring, sin_add_two_pi]
    exact sin_neg_of_neg_of_neg_pi_lt (by linarith [pi_pos]) (by linarith)
  have hl : 0 ≤ curvatureSine κ (p + q) := by rw [hpq]; exact sn_nonneg dist_nonneg (hd x y)
  have h5 := mul_le_mul_of_nonneg_left hle hl
  have h6 : curvatureSine κ S * curvatureSine κ p * curvatureSine κ q < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hSn sp) sq
  linarith

/-- **The comparison of hinges in an Alexandrov space**: the third side of a hinge is at most that
of the model triangle with the same two sides and the same angle. There is no condition on the
perimeter or on the angle. -/
theorem IsAlexandrov.hav_dist_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : IsShortestOn γ (Icc 0 a))
    (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0) :
    hav κ (dist (γ a) (η b)) ≤ hav κ (a - b) +
      curvatureSine κ a * curvatureSine κ b * ((1 - cos (upperAngle γ η)) / 2) := by
  have h1 := hγ.dist_zero ⟨ha, le_rfl⟩
  have h2 := hη.dist_zero ⟨hb, le_rfl⟩
  rcases ha.eq_or_lt with rfl | ha
  · rw [h0, h2, zero_sub, hav_neg]; simp
  rcases hb.eq_or_lt with rfl | hb
  · rw [← h0, dist_comm, h1, sub_zero]; simp
  have hdiam := h.sqrt_mul_dist_le
  have ha' : √κ * a ≤ π := by rw [← h1]; exact hdiam _ _
  have hb' : √κ * b ≤ π := by rw [← h2]; exact hdiam _ _
  rcases (upperAngle_le_pi γ η).lt_or_eq with hθ | hθ
  · exact hav_dist_le_of_upperAngle_lt ha hb ha' hb' hγ hη h0 hθ
  rw [hθ, cos_pi, show (1 - -1 : ℝ) / 2 = 1 by norm_num, mul_one, ← hav_add_sub_hav_sub,
    add_sub_cancel]
  have h3 := h.perimeter_le κ (γ 0) (γ a) (η b)
  have hs := sqrt_nonneg κ
  have hη0 : dist (η b) (γ 0) = b := by rw [h0, dist_comm, h2]
  rw [h1, hη0] at h3
  rcases le_total (√κ * (a + b)) π with hab | hab
  · refine hav_le_hav dist_nonneg ?_ hab
    linarith [dist_triangle_left (γ a) (η b) (γ 0), dist_comm (η b) (γ 0)]
  · have hκ : 0 < κ := by
      by_contra! h'
      rw [sqrt_eq_zero_of_nonpos h', zero_mul] at hab
      linarith [pi_pos]
    have hs := sqrt_pos.2 hκ
    rw [← hav_two_pi_div_sub hκ (a + b)]
    refine hav_le_hav dist_nonneg ?_ ?_
    · rw [le_sub_iff_add_le, le_div_iff₀' hs]
      convert h3 using 2; ring
    · rw [mul_sub, mul_div_cancel₀ _ hs.ne']; linarith

/-- **The angle condition for all triangles** of an Alexandrov space: the angle between two shortest
paths is at least the comparison angle. If a side has length `π / √κ`, the comparison angle is `0`
by definition. -/
theorem IsAlexandrov.compAngle_le_upperAngle (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hγ : IsShortestOn γ (Icc 0 a)) (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0) :
    compAngle κ a b (dist (γ a) (η b)) ≤ upperAngle γ η := by
  have hdiam := h.sqrt_mul_dist_le
  refine compAngle_le_of_hav_le (sn_nonneg ha ?_) (sn_nonneg hb ?_)
    ⟨upperAngle_nonneg _ _, upperAngle_le_pi _ _⟩ (h.hav_dist_le ha hb hγ hη h0)
  · rw [← hγ.dist_zero ⟨ha, le_rfl⟩]; exact hdiam _ _
  · rw [← hη.dist_zero ⟨hb, le_rfl⟩]; exact hdiam _ _

variable (κ) in
/-- **The distance condition for all triangles** of an Alexandrov space. For a point `m` between `x`
and `y` and a point `z` the distance `dist z m` is at least the corresponding distance in the model
triangle, which is given by Stewart's theorem. There is no condition on the perimeter; for triangles
of perimeter less than `2π / √κ` see `IsCBBOn.le_dist`. -/
theorem IsAlexandrov.stewart_le {x y z m : X} (hm : dist x m + dist m y = dist x y) :
    curvatureSine κ (dist m y) * hav κ (dist z x) + curvatureSine κ (dist x m) * hav κ (dist z y) -
        2 * (curvatureSine κ (dist x y / 2) * curvatureSine κ (dist x m / 2) *
          curvatureSine κ (dist m y / 2)) ≤
      curvatureSine κ (dist x y) * hav κ (dist z m) := by
  have := h.isGeodesicSpace
  rcases (dist_nonneg (x := x) (y := m)).eq_or_lt with h1 | h1
  · obtain rfl : x = m := dist_eq_zero.1 h1.symm
    simp
  rcases (dist_nonneg (x := m) (y := y)).eq_or_lt with h2 | h2
  · obtain rfl : m = y := dist_eq_zero.1 h2.symm
    simp
  have hd := h.sqrt_mul_dist_le
  have sp : 0 ≤ curvatureSine κ (dist x m) := sn_nonneg dist_nonneg (hd _ _)
  have sq : 0 ≤ curvatureSine κ (dist m y) := sn_nonneg dist_nonneg (hd _ _)
  rcases (dist_nonneg (x := m) (y := z)).eq_or_lt with h3 | h3
  · obtain rfl : m = z := dist_eq_zero.1 h3.symm
    have h4 := stewart_aux' κ 0 (dist x m) (dist m y)
    simp only [dist_self, hav_zero_right, mul_zero, zero_sub, hav_neg, curvatureSine_zero_right,
      zero_mul, add_zero, zero_add] at h4 ⊢
    rw [dist_comm m x, ← hm]
    linarith
  obtain ⟨α, β, ζ, hα, hβ, hζ, α0, β0, αx, βy, ζz, -, hsum⟩ :=
    exists_adjacent_hinges (κ := κ) hm h1 h2 h3
  have H1 := h.hav_dist_le h1.le h3.le hα hζ α0
  have H2 := h.hav_dist_le h2.le h3.le hβ hζ β0
  rw [αx, ζz, dist_comm x z] at H1
  rw [βy, ζz, dist_comm y z, show upperAngle β ζ = π - upperAngle α ζ by linarith, cos_pi_sub,
    sub_neg_eq_add] at H2
  have H := hinge_sum sp sq H1 H2
  rw [dist_comm z m, ← hm]
  linarith

end Triangles

end TopComb.AlexandrovSpaces
