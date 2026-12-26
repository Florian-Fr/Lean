module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic

@[expose] public section

/-!
# Rainbow triangles around a disk

Three points in the plane, one of each of three colors, are given by a function `q : Fin 3 → Plane`.
`Meets q` says that no open halfplane at distance one from the origin contains them, and `Strict q`
the same for closed halfplanes; the convex hull has then distance at most one, or less than one,
from the origin.

A configuration `p : Fin 3 → Fin m → Plane` consists of `m` rainbow triples `p · i`. The structure
`Setup` describes triples whose convex hull touches the unit disk from outside in the point `u i`.
Such a triple contains either the point `u i` itself, or two points of the tangent at `u i` on both
sides of `u i`. The other points are free. The points are compared by their directions (`Dir`): the
halfplanes through the origin that replace the halfplanes at distance one.

`Improves p` says that the points can be redistributed to `m` rainbow triples that all satisfy
`Meets`, one of them `Strict`.
-/

namespace TopComb.PlanarColoredTverberg

open scoped InnerProductSpace

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The inner product of the plane in coordinates. -/
theorem inner_eq (v w : Plane) : ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- No open halfplane at distance one from the origin contains the three points. -/
def Meets (q : Fin 3 → Plane) : Prop := ¬∃ w : Plane, ‖w‖ = 1 ∧ ∀ c, 1 < ⟪q c, w⟫_ℝ

/-- No closed halfplane at distance one from the origin contains the three points. -/
def Strict (q : Fin 3 → Plane) : Prop := ¬∃ w : Plane, ‖w‖ = 1 ∧ ∀ c, 1 ≤ ⟪q c, w⟫_ℝ

/-- The rainbow triple with the points `r`, `s`, `t` of the three colors. -/
def tri {m : ℕ} (p : Fin 3 → Fin m → Plane) (r s t : Fin m) : Fin 3 → Plane :=
  fun c => p c (![r, s, t] c)

/-- The points can be redistributed to rainbow triples that satisfy `Meets`, one of them
`Strict`. -/
def Improves {m : ℕ} (p : Fin 3 → Fin m → Plane) : Prop :=
  ∃ π : Fin 3 → Equiv.Perm (Fin m), (∀ i, Meets fun c => p c (π c i)) ∧
    ∃ i, Strict fun c => p c (π c i)

theorem Improves.mk {m : ℕ} {p : Fin 3 → Fin m → Plane} (s t : Fin m → Fin m)
    (hs : Function.Injective s) (ht : Function.Injective t)
    (h : ∀ r, Meets (tri p r (s r) (t r))) (h' : ∃ r, Strict (tri p r (s r) (t r))) :
    Improves p := by
  have key : ∀ r, tri p r (s r) (t r) = fun c => p c
      ((![Equiv.refl _, Equiv.ofBijective s hs.bijective_of_finite,
        Equiv.ofBijective t ht.bijective_of_finite] : Fin 3 → Equiv.Perm (Fin m)) c r) := by
    intro r
    funext c
    fin_cases c <;> rfl
  refine ⟨![Equiv.refl _, Equiv.ofBijective s hs.bijective_of_finite,
    Equiv.ofBijective t ht.bijective_of_finite], fun r => ?_, ?_⟩
  · rw [← key]; exact h r
  · obtain ⟨r, hr⟩ := h'
    exact ⟨r, by rw [← key]; exact hr⟩

/-- Unit vectors `u i` with tangent directions `τ i`, in linear coordinates `x`, `y` of the plane:
`g i` gives a positive multiple of the inner product with `u i`, and `e i` the coordinates of
`τ i`. -/
structure Frame (m : ℕ) (g e : Fin m → ℝ × ℝ) where
  /-- The unit vectors. -/
  u : Fin m → Plane
  /-- The tangent directions. -/
  τ : Fin m → Plane
  /-- The first coordinate. -/
  x : Plane →ₗ[ℝ] ℝ
  /-- The second coordinate. -/
  y : Plane →ₗ[ℝ] ℝ
  /-- The scaling factors. -/
  l : Fin m → ℝ
  norm_u : ∀ i, ‖u i‖ = 1
  l_pos : ∀ i, 0 < l i
  inner_u : ∀ i v, l i * ⟪v, u i⟫_ℝ = (g i).1 * x v + (g i).2 * y v
  x_τ : ∀ i, x (τ i) = (e i).1
  y_τ : ∀ i, y (τ i) = (e i).2
  inner_τ : ∀ i, ⟪τ i, u i⟫_ℝ = 0
  span : ∀ w : Plane, ∃ μ ν : ℝ, ∀ v, ⟪v, w⟫_ℝ = μ * x v + ν * y v

variable {m : ℕ} {g e : Fin m → ℝ × ℝ}

namespace Frame

variable (F : Frame m g e)

/-- The point `p` has the direction with coordinates `a`, `b`: the halfplanes at distance one that
contain `p` belong to halfplanes through the origin that contain this direction. -/
def Dir (p : Plane) (a b : ℝ) : Prop := ∃ d : Plane, F.x d = a ∧ F.y d = b ∧
  ∀ w : Plane, ‖w‖ = 1 → (1 < ⟪p, w⟫_ℝ → 0 < ⟪d, w⟫_ℝ) ∧ (1 ≤ ⟪p, w⟫_ℝ → 0 ≤ ⟪d, w⟫_ℝ)

/-- The point `p` has the coordinates `a`, `b` up to a positive factor. -/
def Free (p : Plane) (a b : ℝ) : Prop := ∃ r : ℝ, 0 < r ∧ F.x p = r * a ∧ F.y p = r * b

variable {F}

theorem Free.dir {p : Plane} {a b : ℝ} (h : F.Free p a b) : F.Dir p a b := by
  obtain ⟨r, hr, ha, hb⟩ := h
  refine ⟨r⁻¹ • p, by simp [ha, hr.ne'], by simp [hb, hr.ne'], fun w _ => ?_⟩
  rw [real_inner_smul_left]
  exact ⟨fun h => mul_pos (inv_pos.2 hr) (by linarith),
    fun h => (mul_pos (inv_pos.2 hr) (by linarith)).le⟩

theorem Dir.lt {p : Plane} {a b : ℝ} (h : F.Dir p a b) (i : Fin m)
    (hi : (g i).1 * a + (g i).2 * b < 0) : ⟪p, F.u i⟫_ℝ < 1 := by
  obtain ⟨d, rfl, rfl, h⟩ := h
  by_contra! hc
  have := (h _ (F.norm_u i)).2 hc
  have h2 := F.inner_u i d
  nlinarith [mul_nonneg (F.l_pos i).le this]

/-- A relation with nonnegative coefficients between the directions of three points. -/
theorem meets_of_relation {q : Fin 3 → Plane} {a₀ b₀ a₁ b₁ a₂ b₂ α β γ : ℝ}
    (h₀ : F.Dir (q 0) a₀ b₀) (h₁ : F.Dir (q 1) a₁ b₁) (h₂ : F.Dir (q 2) a₂ b₂)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hs : 0 < α + β + γ)
    (hx : α * a₀ + β * a₁ + γ * a₂ = 0) (hy : α * b₀ + β * b₁ + γ * b₂ = 0) : Meets q := by
  rintro ⟨w, hw, h⟩
  obtain ⟨d₀, rfl, rfl, h₀⟩ := h₀
  obtain ⟨d₁, rfl, rfl, h₁⟩ := h₁
  obtain ⟨d₂, rfl, rfl, h₂⟩ := h₂
  replace h₀ := (h₀ w hw).1 (h 0)
  replace h₁ := (h₁ w hw).1 (h 1)
  replace h₂ := (h₂ w hw).1 (h 2)
  obtain ⟨μ, ν, hμ⟩ := F.span w
  have hz : α * ⟪d₀, w⟫_ℝ + β * ⟪d₁, w⟫_ℝ + γ * ⟪d₂, w⟫_ℝ = 0 := by
    rw [hμ, hμ, hμ]; linear_combination μ * hx + ν * hy
  have h3 := mul_nonneg hα h₀.le
  have h4 := mul_nonneg hβ h₁.le
  have h5 := mul_nonneg hγ h₂.le
  rcases hα.eq_or_lt with rfl | hα
  · rcases hβ.eq_or_lt with rfl | hβ
    · nlinarith [mul_pos (show 0 < γ by linarith) h₂]
    · nlinarith [mul_pos hβ h₁]
  · nlinarith [mul_pos hα h₀]

/-- A relation with nonnegative coefficients between the directions of three points, with a positive
coefficient at a free point. -/
theorem strict_of_relation {q : Fin 3 → Plane} {a₀ b₀ a₁ b₁ a₂ b₂ α β γ : ℝ}
    (h₀ : F.Dir (q 0) a₀ b₀) (h₁ : F.Dir (q 1) a₁ b₁) (h₂ : F.Dir (q 2) a₂ b₂)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hs : (0 < α ∧ F.Free (q 0) a₀ b₀) ∨ (0 < β ∧ F.Free (q 1) a₁ b₁) ∨
      (0 < γ ∧ F.Free (q 2) a₂ b₂))
    (hx : α * a₀ + β * a₁ + γ * a₂ = 0) (hy : α * b₀ + β * b₁ + γ * b₂ = 0) : Strict q := by
  rintro ⟨w, hw, h⟩
  obtain ⟨μ, ν, hμ⟩ := F.span w
  -- the linear form of `w` in the coordinates
  have hf : ∀ (c : Fin 3) (a b : ℝ), F.Free (q c) a b → 0 < μ * a + ν * b := by
    rintro c a b ⟨r, hr, ha, hb⟩
    have h1 := h c
    rw [hμ, ha, hb] at h1
    by_contra! h2
    nlinarith [mul_nonneg hr.le (neg_nonneg.2 h2)]
  have hd : ∀ (c : Fin 3) (a b : ℝ), F.Dir (q c) a b → 0 ≤ μ * a + ν * b := by
    rintro c a b ⟨d, rfl, rfl, h1⟩
    rw [← hμ]
    exact (h1 w hw).2 (h c)
  have h3 := mul_nonneg hα (hd _ _ _ h₀)
  have h4 := mul_nonneg hβ (hd _ _ _ h₁)
  have h5 := mul_nonneg hγ (hd _ _ _ h₂)
  have hz : α * (μ * a₀ + ν * b₀) + β * (μ * a₁ + ν * b₁) + γ * (μ * a₂ + ν * b₂) = 0 := by
    linear_combination μ * hx + ν * hy
  rcases hs with ⟨h6, h7⟩ | ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> linarith [mul_pos h6 (hf _ _ _ h7)]

/-- Three points whose directions have nonnegative determinants in the cyclic order `0, 1, 2`. -/
theorem meets_pos {q : Fin 3 → Plane} {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
    (h₀ : F.Dir (q 0) a₀ b₀) (h₁ : F.Dir (q 1) a₁ b₁) (h₂ : F.Dir (q 2) a₂ b₂)
    (hα : 0 ≤ a₁ * b₂ - b₁ * a₂) (hβ : 0 ≤ a₂ * b₀ - b₂ * a₀) (hγ : 0 ≤ a₀ * b₁ - b₀ * a₁)
    (hs : 0 < (a₁ * b₂ - b₁ * a₂) + (a₂ * b₀ - b₂ * a₀) + (a₀ * b₁ - b₀ * a₁)) : Meets q :=
  meets_of_relation h₀ h₁ h₂ hα hβ hγ hs (by ring) (by ring)

/-- Three points whose directions have nonnegative determinants in the cyclic order `0, 2, 1`. -/
theorem meets_neg {q : Fin 3 → Plane} {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
    (h₀ : F.Dir (q 0) a₀ b₀) (h₁ : F.Dir (q 1) a₁ b₁) (h₂ : F.Dir (q 2) a₂ b₂)
    (hα : 0 ≤ a₂ * b₁ - b₂ * a₁) (hβ : 0 ≤ a₀ * b₂ - b₀ * a₂) (hγ : 0 ≤ a₁ * b₀ - b₁ * a₀)
    (hs : 0 < (a₂ * b₁ - b₂ * a₁) + (a₀ * b₂ - b₀ * a₂) + (a₁ * b₀ - b₁ * a₀)) : Meets q :=
  meets_of_relation h₀ h₁ h₂ hα hβ hγ hs (by ring) (by ring)

/-- `meets_pos` with a positive determinant opposite to a free point. -/
theorem strict_pos {q : Fin 3 → Plane} {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
    (h₀ : F.Dir (q 0) a₀ b₀) (h₁ : F.Dir (q 1) a₁ b₁) (h₂ : F.Dir (q 2) a₂ b₂)
    (hα : 0 ≤ a₁ * b₂ - b₁ * a₂) (hβ : 0 ≤ a₂ * b₀ - b₂ * a₀) (hγ : 0 ≤ a₀ * b₁ - b₀ * a₁)
    (hs : (0 < a₁ * b₂ - b₁ * a₂ ∧ F.Free (q 0) a₀ b₀) ∨
      (0 < a₂ * b₀ - b₂ * a₀ ∧ F.Free (q 1) a₁ b₁) ∨
      (0 < a₀ * b₁ - b₀ * a₁ ∧ F.Free (q 2) a₂ b₂)) : Strict q :=
  strict_of_relation h₀ h₁ h₂ hα hβ hγ hs (by ring) (by ring)

/-- `meets_neg` with a positive determinant opposite to a free point. -/
theorem strict_neg {q : Fin 3 → Plane} {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
    (h₀ : F.Dir (q 0) a₀ b₀) (h₁ : F.Dir (q 1) a₁ b₁) (h₂ : F.Dir (q 2) a₂ b₂)
    (hα : 0 ≤ a₂ * b₁ - b₂ * a₁) (hβ : 0 ≤ a₀ * b₂ - b₀ * a₂) (hγ : 0 ≤ a₁ * b₀ - b₁ * a₀)
    (hs : (0 < a₂ * b₁ - b₂ * a₁ ∧ F.Free (q 0) a₀ b₀) ∨
      (0 < a₀ * b₂ - b₀ * a₂ ∧ F.Free (q 1) a₁ b₁) ∨
      (0 < a₁ * b₀ - b₁ * a₀ ∧ F.Free (q 2) a₂ b₂)) : Strict q :=
  strict_of_relation h₀ h₁ h₂ hα hβ hγ hs (by ring) (by ring)

end Frame

/-- The triple `p · i` touches the unit disk in `u i`: the points of the colors `k.1` and `k.2` lie
on the tangent on the two sides of `u i`, or coincide with `u i` if `k.1 = k.2`. -/
def IsType (F : Frame m g e) (p : Fin 3 → Fin m → Plane) (i : Fin m) (k : Fin 3 × Fin 3) : Prop :=
  (∃ t s : ℝ, 0 ≤ t ∧ 0 ≤ s ∧ (k.1 = k.2 ∨ (0 < t ∧ 0 < s)) ∧ p k.1 i = F.u i + t • F.τ i ∧
    p k.2 i = F.u i - s • F.τ i) ∧ ∀ c, 1 ≤ ⟪p c i, F.u i⟫_ℝ

/-- All triples touch the unit disk, with types `k i`; a color that is free in the triples `i` and
`j` has its points of both triples on the far side of the tangents at `u i` and `u j`. -/
structure Setup (F : Frame m g e) (p : Fin 3 → Fin m → Plane) (k : Fin m → Fin 3 × Fin 3) :
    Prop where
  type : ∀ i, IsType F p i (k i)
  far : ∀ c i j, c ≠ (k i).1 → c ≠ (k i).2 → c ≠ (k j).1 → c ≠ (k j).2 → 1 ≤ ⟪p c i, F.u j⟫_ℝ

section IsType

variable {F : Frame m g e} {p : Fin 3 → Fin m → Plane} {i : Fin m} {k : Fin 3 × Fin 3}

theorem IsType.pin (h : IsType F p i k) {w : Plane} (hw : ‖w‖ = 1) (h₁ : 1 ≤ ⟪p k.1 i, w⟫_ℝ)
    (h₂ : 1 ≤ ⟪p k.2 i, w⟫_ℝ) : w = F.u i := by
  obtain ⟨⟨t, s, ht, hs, hts, h3, h4⟩, -⟩ := h
  suffices h : 1 ≤ ⟪F.u i, w⟫_ℝ by
    have h5 := real_inner_le_norm (F.u i) w
    rw [F.norm_u, hw, one_mul] at h5
    exact ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (F.norm_u i) hw).1 (le_antisymm h5 h)).symm
  have h5 := h₁
  have h6 := h₂
  rw [h3, inner_add_left, real_inner_smul_left] at h5
  rw [h4, inner_sub_left, real_inner_smul_left] at h6
  rcases hts with h7 | ⟨h7, h8⟩
  · rw [← h7, h3, inner_add_left, real_inner_smul_left] at h₂
    rw [← h7, h3] at h4
    have h9 := congrArg (fun v => ⟪v, w⟫_ℝ) h4
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at h9
    by_contra! h10
    nlinarith [mul_nonneg (mul_nonneg ht hs) (sq_nonneg ⟪F.τ i, w⟫_ℝ),
      mul_pos (show 0 < t * ⟪F.τ i, w⟫_ℝ by linarith) (show 0 < -(s * ⟪F.τ i, w⟫_ℝ) by linarith)]
  · by_contra! h9
    nlinarith [mul_le_mul_of_nonneg_left h5 h8.le, mul_le_mul_of_nonneg_left h6 h7.le]

theorem IsType.meets (h : IsType F p i k) {q : Fin 3 → Plane} (h₁ : q k.1 = p k.1 i)
    (h₂ : q k.2 = p k.2 i) : Meets q := by
  rintro ⟨w, hw, hq⟩
  have h3 := h.pin hw (h₁ ▸ (hq _).le) (h₂ ▸ (hq _).le)
  subst h3
  obtain ⟨⟨t, s, ht, hs, hts, h3, h4⟩, -⟩ := h
  have h5 := hq k.1
  rw [h₁, h3, inner_add_left, real_inner_smul_left, F.inner_τ, real_inner_self_eq_norm_sq,
    F.norm_u] at h5
  norm_num at h5

theorem IsType.strict (h : IsType F p i k) {q : Fin 3 → Plane} (h₁ : q k.1 = p k.1 i)
    (h₂ : q k.2 = p k.2 i) (c : Fin 3) (hc : ⟪q c, F.u i⟫_ℝ < 1) : Strict q := by
  rintro ⟨w, hw, hq⟩
  have h3 := h.pin hw (h₁ ▸ hq _) (h₂ ▸ hq _)
  subst h3
  exact (hq c).not_gt hc

theorem IsType.plus (h : IsType F p i k) : F.Dir (p k.1 i) (e i).1 (e i).2 := by
  obtain ⟨⟨t, s, ht, hs, hts, h3, h4⟩, -⟩ := h
  refine ⟨F.τ i, F.x_τ i, F.y_τ i, fun w hw => ?_⟩
  have h5 := real_inner_le_norm (F.u i) w
  rw [F.norm_u, hw, one_mul] at h5
  rw [h3, inner_add_left, real_inner_smul_left]
  constructor
  · intro h
    by_contra! h6
    nlinarith [mul_nonneg ht (neg_nonneg.2 h6)]
  · intro h
    rcases ht.eq_or_lt with rfl | ht
    · rw [zero_mul, add_zero] at h
      rw [← (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (F.norm_u i) hw).1 (le_antisymm h5 h),
        F.inner_τ]
    · by_contra! h6
      nlinarith [mul_pos ht (neg_pos.2 h6)]

theorem IsType.minus (h : IsType F p i k) : F.Dir (p k.2 i) (-(e i).1) (-(e i).2) := by
  obtain ⟨⟨t, s, ht, hs, hts, h3, h4⟩, -⟩ := h
  refine ⟨-F.τ i, by rw [map_neg, F.x_τ], by rw [map_neg, F.y_τ], fun w hw => ?_⟩
  have h5 := real_inner_le_norm (F.u i) w
  rw [F.norm_u, hw, one_mul] at h5
  rw [h4, inner_sub_left, real_inner_smul_left, inner_neg_left]
  constructor
  · intro h
    by_contra! h6
    nlinarith [mul_nonneg hs (neg_nonneg.2 h6)]
  · intro h
    rcases hs.eq_or_lt with rfl | hs
    · rw [zero_mul, sub_zero] at h
      rw [← (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (F.norm_u i) hw).1 (le_antisymm h5 h),
        F.inner_τ, neg_zero]
    · by_contra! h6
      nlinarith [mul_pos hs (neg_pos.2 h6)]

/-- A point of the tangent and a point with the opposite direction. -/
theorem IsType.strict_of_dir (h : IsType F p i k) {q : Fin 3 → Plane} {c c' : Fin 3}
    (h₁ : q c = p k.1 i) (h₂ : F.Dir (q c') (-(e i).1) (-(e i).2))
    (hc : ⟪q c', F.u i⟫_ℝ < 1) : Strict q := by
  rintro ⟨w, hw, hq⟩
  obtain ⟨d, hx, hy, hd⟩ := h₂
  have h3 := (hd w hw).2 (hq c')
  obtain ⟨μ, ν, hμ⟩ := F.span w
  rw [hμ, hx, hy] at h3
  have h4 := hμ (F.τ i)
  rw [F.x_τ, F.y_τ] at h4
  have h5 := hq c
  obtain ⟨⟨t, s, ht, -, -, h6, -⟩, -⟩ := h
  rw [h₁, h6, inner_add_left, real_inner_smul_left] at h5
  have h7 := real_inner_le_norm (F.u i) w
  rw [F.norm_u, hw, one_mul] at h7
  have h8 : 1 ≤ ⟪F.u i, w⟫_ℝ := by
    nlinarith [mul_nonneg ht (show 0 ≤ -⟪F.τ i, w⟫_ℝ by linarith)]
  have h9 := (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (F.norm_u i) hw).1 (le_antisymm h7 h8)
  exact (hq c').not_gt (h9 ▸ hc)

end IsType

/-- The coordinates of a free point. -/
theorem Setup.free {F : Frame m g e} {p : Fin 3 → Fin m → Plane} {k : Fin m → Fin 3 × Fin 3}
    (H : Setup F p k) (c : Fin 3) (i : Fin m) (h₁ : c ≠ (k i).1) (h₂ : c ≠ (k i).2) :
    ∃ a b : ℝ, F.Free (p c i) a b ∧
      ∀ j, c ≠ (k j).1 → c ≠ (k j).2 → 0 < (g j).1 * a + (g j).2 * b := by
  refine ⟨F.x (p c i), F.y (p c i), ⟨1, one_pos, by simp, by simp⟩, fun j h3 h4 => ?_⟩
  rw [← F.inner_u]
  exact mul_pos (F.l_pos j) (zero_lt_one.trans_le (H.far c i j h₁ h₂ h3 h4))

/-- If a color is free in two triples, then either the two points can be exchanged, or each of them
lies on the far side of the other tangent. -/
theorem setup_of_not_improves {F : Frame m g e} {p : Fin 3 → Fin m → Plane}
    {k : Fin m → Fin 3 × Fin 3} (h : ∀ i, IsType F p i (k i)) (hp : ¬Improves p) :
    Setup F p k := by
  refine ⟨h, fun c i j h1 h2 h3 h4 => ?_⟩
  by_contra! h5
  refine hp ⟨fun c' => if c' = c then Equiv.swap i j else 1, fun r => ?_, j, ?_⟩
  · by_cases hr : c = (k r).1 ∨ c = (k r).2
    · have hri : r ≠ i := by rintro rfl; tauto
      have hrj : r ≠ j := by rintro rfl; tauto
      refine (h r).meets ?_ ?_ <;> dsimp only <;> split_ifs <;>
        simp [Equiv.swap_apply_of_ne_of_ne hri hrj]
    · push Not at hr
      exact (h r).meets (by simp [hr.1.symm]) (by simp [hr.2.symm])
  · refine (h j).strict (by simp [h3.symm]) (by simp [h4.symm]) c ?_
    simpa using h5

end TopComb.PlanarColoredTverberg
