module

public import EuclideanRips.Crossing
public import TopComb.Planar.SimplePolygon
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Visibility in simple polygons: Lemma 6.1

Lemma 6.1 of arXiv:1602.04131 (`lemma_6_1`): let `N` be a simple polygon in the plane and `v` a
point outside or on `N`, such that for every vertex `P ≠ v` of `N` all points of `N` on the ray
from `v` through `P` lie between `v` and `P`. Then some edge `AB` of `N` meets the segment `vP` for
every vertex `P`.

A point `x` is *visible* from `v` (`IsVisible`) if the half-open segment `[v, x)` misses `N`. For
`v` outside `N` the proof runs as follows.
* No two vertices lie on a common ray from `v`, so no edge lies on a line through `v`
  (`cross_sub_ne_zero`).
* A point of an edge, off the lines from `v` through the vertices, is a point of `N`; the first
  point of `N` on the segment from `v` to it is a visible point inside an edge
  (`exists_visible_inside_edge`).
* Visibility spreads along an edge (`isVisible_vertices_of_inside`): near a visible point inside
  an edge the nearby points of the edge are visible (a compactness argument,
  `eventually_isVisible`), and near a point of `N` that is not visible no point is visible, since
  a segment crossing an edge transversally keeps crossing it (`eventually_not_isVisible`). So
  both endpoints `A`, `B` of that edge are visible.
* At a visible vertex the polygon turns back (`turns_of_isVisible`): the two neighbours lie on
  the same side of the line through `v` and the vertex. Otherwise the points of a small disk
  around the vertex off `N` would all lie in the component of `v` or in that of the far part
  of the ray (`false_of_corner`), both unbounded, while by the Jordan curve theorem points of
  the bounded component come arbitrarily close to every point of `N`.
* Then `N` lies in the closed cone spanned from `v` by `A` and `B` (`polygon_subset_cone`):
  the part of `N` in the cone is closed, and it is open in `N`, because near `A` and `B` the
  polygon turns into the cone; `N` is connected. The ray from `v` through a vertex `P` therefore
  meets `AB`, and by the hypothesis on `P` it does so between `v` and `P`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology TopComb.Planar

namespace EuclideanRips

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### Cross products -/

theorem cross_self (x : E2) : cross x x = 0 := by
  simp only [cross]; ring

theorem continuous_cross : Continuous fun q : E2 × E2 => cross q.1 q.2 := by
  unfold cross
  fun_prop

theorem cross_eq_zero_of_cross_eq_zero {u x y : E2} (hu : u ≠ 0) (hx : cross u x = 0)
    (hy : cross u y = 0) : cross x y = 0 := by
  obtain ⟨s, rfl⟩ := exists_eq_smul_of_cross_eq_zero hu hx
  obtain ⟨t, rfl⟩ := exists_eq_smul_of_cross_eq_zero hu hy
  simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring

/-- Coordinates in the basis `a, b` of the plane:
`cross a b • z = cross z b • a + cross a z • b`. -/
theorem cross_smul_eq (a b z : E2) : cross a b • z = cross z b • a + cross a z • b := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

theorem ne_zero_of_cross_ne_zero {a d : E2} (h : cross d a ≠ 0) : a ≠ 0 := by
  rintro rfl
  simp [cross] at h

/-! ### Components of the complement -/

/-- Points joined by a continuous image of a preconnected set off `N` lie in the same component of
the complement of `N`. -/
theorem connectedComponentIn_eq_of_image {N : Set E2} {f : ℝ → E2} (hf : Continuous f)
    {I : Set ℝ} (hI : IsPreconnected I) (hfI : ∀ r ∈ I, f r ∉ N) {r₁ r₂ : ℝ} (h₁ : r₁ ∈ I)
    (h₂ : r₂ ∈ I) : connectedComponentIn Nᶜ (f r₁) = connectedComponentIn Nᶜ (f r₂) := by
  have hsub : f '' I ⊆ connectedComponentIn Nᶜ (f r₁) :=
    (hI.image f hf.continuousOn).subset_connectedComponentIn (mem_image_of_mem f h₁)
      (by rintro _ ⟨r, hr, rfl⟩; exact hfI r hr)
  exact connectedComponentIn_eq (hsub (mem_image_of_mem f h₂))

/-- A ray `{v + t • a | t ≥ t₀}`, `a ≠ 0`, is unbounded. -/
theorem not_isBounded_ray {v a : E2} (ha : a ≠ 0) (t₀ : ℝ) :
    ¬ Bornology.IsBounded ((fun t : ℝ => v + t • a) '' Ici t₀) := by
  intro h
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 h
  have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha
  set t := max t₀ ((C + ‖v‖ + 1) / ‖a‖)
  have ht := hC _ ⟨t, le_max_left _ _, rfl⟩
  have h1 : (C + ‖v‖ + 1) ≤ t * ‖a‖ := by
    rw [← div_le_iff₀ hpos]; exact le_max_right _ _
  have h2 : ‖t • a‖ ≤ ‖v + t • a‖ + ‖v‖ := by
    calc ‖t • a‖ = ‖(v + t • a) - v‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖v + t • a‖ + ‖v‖ := norm_sub_le _ _
  have h3 : ‖t • a‖ = t * ‖a‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg]
    have : 0 ≤ (C + ‖v‖ + 1) / ‖a‖ := by
      have : 0 ≤ C := (norm_nonneg _).trans (hC _ ⟨t₀, le_rfl, rfl⟩)
      positivity
    exact this.trans (le_max_right _ _)
  linarith

/-! ### The corner lemma -/

/-- One half of the corner lemma: near `x`, on the side `σ • cross a (· - x) ≥ 0` the set `N` lies
on the line through `x` in direction `d`. If the points `x + s • a`, `s ≠ 0`, of the disk lie off
`N` in unbounded components of the complement, so do all points of the disk on that side. -/
theorem not_isBounded_of_half {N : Set E2} (hNc : IsClosed N) {x a d : E2} {ρ σ : ℝ}
    (hd : cross d a ≠ 0)
    (hside : ∀ y ∈ ball x ρ, y ∈ N → 0 ≤ σ * cross a (y - x) → cross d (y - x) = 0)
    (hrad : ∀ s : ℝ, s ≠ 0 → x + s • a ∈ ball x ρ →
      x + s • a ∉ N ∧ ¬ Bornology.IsBounded (connectedComponentIn Nᶜ (x + s • a)))
    {y : E2} (hy : y ∈ ball x ρ) (hyN : y ∉ N) (hσ : 0 ≤ σ * cross a (y - x)) :
    ¬ Bornology.IsBounded (connectedComponentIn Nᶜ y) := by
  have ha := ne_zero_of_cross_ne_zero hd
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha
  -- Replace `y` by a point off the line through `x` in direction `d`, in the same component.
  obtain ⟨y', hy', hy'N, hσ', hd', hcomp⟩ : ∃ y' ∈ ball x ρ, y' ∉ N ∧
      0 ≤ σ * cross a (y' - x) ∧ cross d (y' - x) ≠ 0 ∧
      connectedComponentIn Nᶜ y' = connectedComponentIn Nᶜ y := by
    by_cases h0 : cross d (y - x) = 0
    · have hU : IsOpen (ball x ρ ∩ Nᶜ) := isOpen_ball.inter hNc.isOpen_compl
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU y ⟨hy, hyN⟩
      set ε := r / (2 * ‖a‖)
      have hε : 0 < ε := by positivity
      have hmem : y + ε • a ∈ ball y r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hε]
        have : ε * ‖a‖ = r / 2 := by
          simp only [ε]; field_simp
        linarith
      refine ⟨y + ε • a, (hball hmem).1, (hball hmem).2, ?_, ?_, ?_⟩
      · have : cross a (y + ε • a - x) = cross a (y - x) := by
          simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rwa [this]
      · have : cross d (y + ε • a - x) = cross d (y - x) + ε * cross d a := by
          simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [this, h0, zero_add]
        exact mul_ne_zero hε.ne' hd
      · have hsub : ball y r ⊆ connectedComponentIn Nᶜ y :=
          (convex_ball y r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr)
            (fun z hz => (hball hz).2)
        exact (connectedComponentIn_eq (hsub hmem)).symm
    · exact ⟨y, hy, hyN, hσ, h0, rfl⟩
  rw [← hcomp]
  -- The convex piece of the disk on the side of `y'`.
  set τ := cross d (y' - x)
  let P : Set E2 := {z | z ∈ ball x ρ ∧ 0 ≤ σ * cross a (z - x) ∧ 0 < τ * cross d (z - x)}
  have hlin : ∀ (u z₁ z₂ : E2) (c₁ c₂ : ℝ), c₁ + c₂ = 1 →
      cross u (c₁ • z₁ + c₂ • z₂ - x) = c₁ * cross u (z₁ - x) + c₂ * cross u (z₂ - x) := by
    intro u z₁ z₂ c₁ c₂ hc
    simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (u 0 * x 1 - u 1 * x 0) * hc
  have hPconv : Convex ℝ P := by
    intro z₁ hz₁ z₂ hz₂ c₁ c₂ hc₁ hc₂ hc
    refine ⟨convex_ball x ρ hz₁.1 hz₂.1 hc₁ hc₂ hc, ?_, ?_⟩
    · rw [hlin a z₁ z₂ c₁ c₂ hc]
      nlinarith [mul_nonneg hc₁ hz₁.2.1, mul_nonneg hc₂ hz₂.2.1]
    · rw [hlin d z₁ z₂ c₁ c₂ hc]
      rcases eq_or_lt_of_le hc₁ with h | h
      · rw [← h, zero_add] at hc
        rw [← h, hc]; nlinarith [hz₂.2.2]
      · nlinarith [mul_pos h hz₁.2.2, mul_nonneg hc₂ hz₂.2.2.le]
  have hPN : ∀ z ∈ P, z ∉ N := by
    intro z hz hzN
    have := hside z hz.1 hzN hz.2.1
    have h := hz.2.2
    rw [this, mul_zero] at h
    exact lt_irrefl 0 h
  have hτ : τ ≠ 0 := hd'
  have hy'P : y' ∈ P := ⟨hy', hσ', mul_self_pos.2 hτ⟩
  -- A point `x + s • a` of the piece.
  set k := τ * cross d a
  have hk : k ≠ 0 := mul_ne_zero hτ hd
  set ε := ρ / (2 * ‖a‖)
  have hρ : 0 < ρ := (dist_nonneg.trans_lt hy')
  have hε : 0 < ε := by positivity
  obtain ⟨s, hs0, hsk⟩ : ∃ s : ℝ, s ≠ 0 ∧ |s| = ε ∧ 0 < s * k := by
    rcases lt_or_gt_of_ne hk with h | h
    · exact ⟨-ε, by linarith, by rw [abs_neg, abs_of_pos hε], by nlinarith⟩
    · exact ⟨ε, hε.ne', abs_of_pos hε, mul_pos hε h⟩
  have hsball : x + s • a ∈ ball x ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hsk.1]
    have : ε * ‖a‖ = ρ / 2 := by simp only [ε]; field_simp
    linarith
  have hsP : x + s • a ∈ P := by
    refine ⟨hsball, ?_, ?_⟩
    · have : cross a (x + s • a - x) = 0 := by
        rw [add_sub_cancel_left, cross_smul_right, cross_self, mul_zero]
      rw [this, mul_zero]
    · rw [add_sub_cancel_left, cross_smul_right]
      have := hsk.2
      simp only [k] at this
      linarith
  have hsub : P ⊆ connectedComponentIn Nᶜ y' :=
    hPconv.isPreconnected.subset_connectedComponentIn hy'P hPN
  rw [connectedComponentIn_eq (hsub hsP)]
  exact (hrad s hs0 hsball).2

/-- **The corner lemma.** Near a point `x` of a closed set `N`, let `N` lie on two rays from `x`
in directions `d₁` and `d₂` on opposite sides of the line through `x` in direction `a`, and let
the other points `x + s • a` of a disk around `x` lie off `N` in unbounded components of the
complement. Then every point of the disk off `N` lies in an unbounded component; so a point of
the disk in a bounded component gives a contradiction. -/
theorem false_of_corner {N : Set E2} (hNc : IsClosed N) {x a d₁ d₂ : E2} {ρ : ℝ}
    (h₁ : 0 < cross a d₁) (h₂ : cross a d₂ < 0)
    (hloc : ∀ y ∈ ball x ρ, y ∈ N →
      (∃ s : ℝ, 0 ≤ s ∧ y = x + s • d₁) ∨ (∃ s : ℝ, 0 ≤ s ∧ y = x + s • d₂))
    (hrad : ∀ s : ℝ, s ≠ 0 → x + s • a ∈ ball x ρ →
      x + s • a ∉ N ∧ ¬ Bornology.IsBounded (connectedComponentIn Nᶜ (x + s • a)))
    (hbdd : ∃ y ∈ ball x ρ, y ∉ N ∧ Bornology.IsBounded (connectedComponentIn Nᶜ y)) :
    False := by
  obtain ⟨y, hy, hyN, hb⟩ := hbdd
  by_cases h : 0 ≤ cross a (y - x)
  · refine not_isBounded_of_half (σ := 1) (d := d₁) hNc ?_ ?_ hrad hy hyN (by linarith) hb
    · rw [cross_comm]; linarith
    · intro z hz hzN hσ
      rcases hloc z hz hzN with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · rw [add_sub_cancel_left, cross_smul_right, cross_self, mul_zero]
      · rw [add_sub_cancel_left, cross_smul_right] at hσ ⊢
        have : s = 0 := by nlinarith
        rw [this, zero_mul]
  · refine not_isBounded_of_half (σ := -1) (d := d₂) hNc ?_ ?_ hrad hy hyN (by linarith) hb
    · rw [cross_comm]; linarith
    · intro z hz hzN hσ
      rcases hloc z hz hzN with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · rw [add_sub_cancel_left, cross_smul_right] at hσ ⊢
        have : s = 0 := by nlinarith
        rw [this, zero_mul]
      · rw [add_sub_cancel_left, cross_smul_right, cross_self, mul_zero]

/-! ### Segments from `v` -/

/-- If no point of `[v, x]` lies in the closed set `K`, the same holds for all `y` near `x`. -/
theorem eventually_forall_Icc_notMem {K : Set E2} (hK : IsClosed K) {v x : E2}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, v + s • (x - v) ∉ K) :
    ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc (0 : ℝ) 1, v + s • (y - v) ∉ K := by
  let C : Set E2 := Prod.fst '' {q : E2 × Icc (0 : ℝ) 1 | v + (q.2 : ℝ) • (q.1 - v) ∈ K}
  have hC : IsClosed C :=
    isClosedMap_fst_of_compactSpace _ (hK.preimage (by fun_prop))
  have hxC : x ∉ C := by
    rintro ⟨⟨y, s⟩, hs, rfl⟩
    exact h s s.2 hs
  filter_upwards [hC.isOpen_compl.mem_nhds hxC] with y hy s hs hmem
  exact hy ⟨(y, ⟨s, hs⟩), hmem, rfl⟩

/-- `x` is visible from `v` with respect to `N = polygon p`: the half-open segment `[v, x)` misses
`N`. -/
def IsVisible {n : ℕ} [NeZero n] (p : Fin n → E2) (v x : E2) : Prop :=
  ∀ s : ℝ, 0 ≤ s → s < 1 → v + s • (x - v) ∉ polygon p

/-- Solving `t • (y - v) = (a - v) + μ • (b - a)` by Cramer's rule. -/
theorem cramer_eq {v y a b : E2} (hD : cross (y - v) (b - a) ≠ 0) :
    v + (cross (a - v) (b - v) / cross (y - v) (b - a)) • (y - v) =
      a + (cross (a - v) (y - v) / cross (y - v) (b - a)) • (b - a) := by
  set D := cross (y - v) (b - a)
  have key : cross (a - v) (b - v) • (y - v) =
      D • (a - v) + cross (a - v) (y - v) • (b - a) := by
    ext k
    fin_cases k <;> simp [D, cross] <;> ring
  calc v + (cross (a - v) (b - v) / D) • (y - v)
      = v + D⁻¹ • (cross (a - v) (b - v) • (y - v)) := by rw [smul_smul, div_eq_inv_mul]
    _ = a + (cross (a - v) (y - v) / D) • (b - a) := by
      rw [key, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hD, one_smul, div_eq_inv_mul]
      abel

/-- Two points of an edge on a common ray from `v` are equal, when the edge is not on a line
through `v`. -/
theorem false_of_mem_edge_of_sub_eq_smul {n : ℕ} [NeZero n] {p : Fin n → E2} {v : E2}
    {i : Fin n} (hc : cross (p i - v) (p (i + 1) - v) ≠ 0) {w₁ w₂ : E2} (h₁ : w₁ ∈ edge p i)
    (h₂ : w₂ ∈ edge p i) {s : ℝ} (hs : s ≠ 1) (h : w₁ - v = s • (w₂ - v)) : False := by
  rw [edge, segment_eq_image'] at h₁ h₂
  obtain ⟨l₁, -, rfl⟩ := h₁
  obtain ⟨l₂, -, rfl⟩ := h₂
  have e0 := congrArg (· 0) h
  have e1 := congrArg (· 1) h
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at e0 e1
  have : (1 - s) * cross (p i - v) (p (i + 1) - v) = 0 := by
    simp only [cross, PiLp.sub_apply]
    linear_combination (p (i + 1) 1 - p i 1) * e0 - (p (i + 1) 0 - p i 0) * e1
  rcases mul_eq_zero.1 this with h | h
  · exact hs (by linarith)
  · exact hc h

section Polygon

variable {n : ℕ} [NeZero n] {p : Fin n → E2} {v : E2}

/-- Under the hypothesis of Lemma 6.1, two vertices on a common ray from `v` are equal. -/
theorem eq_of_sub_eq_smul (hp : IsSimplePolygon p) (hray : ∀ j (t : ℝ), 0 ≤ t →
      v + t • (p j - v) ∈ polygon p → t ≤ 1) {i j : Fin n} {t : ℝ} (ht : 0 < t)
    (h : p j - v = t • (p i - v)) : i = j := by
  have hj : v + t • (p i - v) ∈ polygon p := by
    rw [← h, add_sub_cancel]; exact left_mem_polygon p j
  rcases eq_or_lt_of_le (hray i t ht.le hj) with h1 | h1
  · rw [h1, one_smul] at h
    exact (hp.injective (sub_left_inj.1 h)).symm
  · have hi : v + t⁻¹ • (p j - v) ∈ polygon p := by
      rw [h, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel]
      exact left_mem_polygon p i
    have h2 := hray j t⁻¹ (inv_nonneg.2 ht.le) hi
    have h3 := (one_lt_inv₀ ht).2 h1
    linarith

theorem sub_ne_zero_of_notMem (hvN : v ∉ polygon p) (j : Fin n) : p j - v ≠ 0 :=
  sub_ne_zero.2 fun h => hvN (h ▸ left_mem_polygon p j)

/-- Under the hypothesis of Lemma 6.1, no edge lies on a line through `v`. -/
theorem cross_sub_ne_zero (hp : IsSimplePolygon p) (hvN : v ∉ polygon p)
    (hray : ∀ j (t : ℝ), 0 ≤ t → v + t • (p j - v) ∈ polygon p → t ≤ 1) (i : Fin n) :
    cross (p i - v) (p (i + 1) - v) ≠ 0 := by
  intro h0
  obtain ⟨t, ht⟩ := exists_eq_smul_of_cross_eq_zero (sub_ne_zero_of_notMem hvN i) h0
  rcases lt_or_ge 0 t with htpos | htneg
  · exact fin_add_one_ne (by linarith [hp.three_le]) i
      (eq_of_sub_eq_smul hp hray htpos ht).symm
  · apply hvN
    refine edge_subset_polygon p i ?_
    rw [edge, mem_segment_iff_sameRay, ht]
    have : t • (p i - v) = (-t) • (v - p i) := by rw [neg_smul, ← smul_neg, neg_sub]
    rw [this]
    exact SameRay.sameRay_nonneg_smul_right _ (by linarith)

/-- The first point of `N` on the segment from `v` to a point `z` of `N` is visible. -/
theorem exists_isVisible_smul (hvN : v ∉ polygon p) {z : E2} (hz : z ∈ polygon p) :
    ∃ t : ℝ, 0 < t ∧ v + t • (z - v) ∈ polygon p ∧ IsVisible p v (v + t • (z - v)) := by
  let T : Set ℝ := Icc 0 1 ∩ (fun t : ℝ => v + t • (z - v)) ⁻¹' polygon p
  have hTc : IsClosed T := isClosed_Icc.inter ((isClosed_polygon p).preimage (by fun_prop))
  have hT1 : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, by simpa using hz⟩
  have hbdd : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  have ht0 : sInf T ∈ T := hTc.csInf_mem ⟨1, hT1⟩ hbdd
  have hpos : 0 < sInf T := by
    rcases eq_or_lt_of_le ht0.1.1 with h | h
    · exfalso; apply hvN; have := ht0.2; rw [← h] at this; simpa using this
    · exact h
  refine ⟨sInf T, hpos, ht0.2, fun s hs0 hs1 hmem => ?_⟩
  rw [add_sub_cancel_left, smul_smul] at hmem
  have hmemT : s * sInf T ∈ T := ⟨⟨by positivity, by nlinarith [ht0.1.2]⟩, hmem⟩
  have := csInf_le hbdd hmemT
  nlinarith

/-- A point of the edge `[p 0, p 1]` off all lines through `v` and a vertex. -/
theorem exists_generic (hp : IsSimplePolygon p) (hvN : v ∉ polygon p)
    (hray : ∀ j (t : ℝ), 0 ≤ t → v + t • (p j - v) ∈ polygon p → t ≤ 1) :
    ∃ z ∈ polygon p, ∀ j, cross (p j - v) (z - v) ≠ 0 := by
  set q := p (0 + 1)
  let f : Fin n → ℝ → ℝ := fun j s => cross (p j - v) (p 0 + s • (q - p 0) - v)
  have hf : ∀ j s, f j s = cross (p j - v) (p 0 - v) + s * cross (p j - v) (q - p 0) := by
    intro j s
    simp only [f, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hsub : ∀ j, ({s | f j s = 0} : Set ℝ).Subsingleton := by
    intro j s₁ hs₁ s₂ hs₂
    change f j s₁ = 0 at hs₁
    change f j s₂ = 0 at hs₂
    rw [hf] at hs₁ hs₂
    by_cases hc1 : cross (p j - v) (q - p 0) = 0
    · exfalso
      rw [hc1, mul_zero, add_zero] at hs₁
      have hq : cross (p j - v) (q - v) = 0 := by
        have : q - v = (q - p 0) + (p 0 - v) := by abel
        rw [this, cross_add_right, hc1, hs₁, add_zero]
      exact cross_sub_ne_zero hp hvN hray 0
        (cross_eq_zero_of_cross_eq_zero (sub_ne_zero_of_notMem hvN j) hs₁ hq)
    · have : (s₁ - s₂) * cross (p j - v) (q - p 0) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hc1
  have hfin : (⋃ j, {s | f j s = 0}).Finite := finite_iUnion fun j => (hsub j).finite
  obtain ⟨s, hs, hsbad⟩ := (Set.Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finite hfin
  refine ⟨p 0 + s • (q - p 0), edge_subset_polygon p 0 ?_, fun j hj => hsbad ?_⟩
  · rw [edge, segment_eq_image']
    exact ⟨s, Ioo_subset_Icc_self hs, rfl⟩
  · exact mem_iUnion.2 ⟨j, hj⟩

/-- A visible point inside an edge. -/
theorem exists_visible_inside_edge (hp : IsSimplePolygon p) (hvN : v ∉ polygon p)
    (hray : ∀ j (t : ℝ), 0 ≤ t → v + t • (p j - v) ∈ polygon p → t ≤ 1) :
    ∃ i x, x ∈ edge p i ∧ x ≠ p i ∧ x ≠ p (i + 1) ∧ IsVisible p v x := by
  obtain ⟨z, hz, hgen⟩ := exists_generic hp hvN hray
  obtain ⟨t, ht, hmem, hvis⟩ := exists_isVisible_smul hvN hz
  obtain ⟨i, hi⟩ := mem_polygon.1 hmem
  have hne : ∀ k, v + t • (z - v) ≠ p k := by
    intro k hk
    apply hgen k
    rw [← hk, add_sub_cancel_left, cross_comm, cross_smul_right, cross_self, mul_zero, neg_zero]
  exact ⟨i, _, hi, hne i, hne (i + 1), hvis⟩

/-- Near a visible point inside an edge, the points of the edge are visible. -/
theorem eventually_isVisible (hp : IsSimplePolygon p) (hvN : v ∉ polygon p)
    (hray : ∀ j (t : ℝ), 0 ≤ t → v + t • (p j - v) ∈ polygon p → t ≤ 1) {i : Fin n} {x : E2}
    (hx : x ∈ edge p i) (hxi : x ≠ p i) (hxi' : x ≠ p (i + 1)) (hvis : IsVisible p v x) :
    ∀ᶠ y in 𝓝 x, y ∈ edge p i → IsVisible p v y := by
  obtain ⟨ρ, hρ, hloc⟩ := exists_ball_inter_polygon_subset p x
  have hKc : IsClosed (polygon p ∩ (ball x ρ)ᶜ) :=
    (isClosed_polygon p).inter isOpen_ball.isClosed_compl
  have hK : ∀ s ∈ Icc (0 : ℝ) 1, v + s • (x - v) ∉ polygon p ∩ (ball x ρ)ᶜ := by
    rintro s ⟨hs0, hs1⟩ ⟨hmem, hb⟩
    rcases eq_or_lt_of_le hs1 with h | h
    · rw [h, one_smul, add_sub_cancel] at hb
      exact hb (mem_ball_self hρ)
    · exact hvis s hs0 h hmem
  filter_upwards [eventually_forall_Icc_notMem hKc hK] with y hy hyE s hs0 hs1 hmem
  have hball : v + s • (y - v) ∈ ball x ρ := by
    by_contra hb
    exact hy s ⟨hs0, hs1.le⟩ ⟨hmem, hb⟩
  obtain ⟨m, hxm, hwm⟩ := hloc _ hball hmem
  obtain rfl := hp.eq_of_mem_edge hx hxi hxi' hxm
  exact false_of_mem_edge_of_sub_eq_smul (cross_sub_ne_zero hp hvN hray m) hwm hyE
    hs1.ne (by rw [add_sub_cancel_left])

/-- Near a point of `N` that is not visible, no point is visible: the segment from `v` crosses an
edge transversally before reaching it. -/
theorem eventually_not_isVisible (hp : IsSimplePolygon p) (hvN : v ∉ polygon p)
    (hray : ∀ j (t : ℝ), 0 ≤ t → v + t • (p j - v) ∈ polygon p → t ≤ 1) {y : E2}
    (hy : y ∈ polygon p) (hvis : ¬ IsVisible p v y) :
    ∀ᶠ y' in 𝓝 y, ¬ IsVisible p v y' := by
  simp only [IsVisible, not_forall, not_not, exists_prop] at hvis
  obtain ⟨s, hs0, hs1, hw⟩ := hvis
  have hspos : 0 < s := by
    rcases eq_or_lt_of_le hs0 with h | h
    · exfalso; apply hvN; rw [← h, zero_smul, add_zero] at hw; exact hw
    · exact h
  have hnv : ∀ k, v + s • (y - v) ≠ p k := by
    intro k hk
    have hyk : y = v + s⁻¹ • (p k - v) := by
      rw [← hk, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hspos.ne', one_smul,
        add_sub_cancel]
    have := hray k s⁻¹ (inv_nonneg.2 hs0) (hyk ▸ hy)
    have := (one_lt_inv₀ hspos).2 hs1
    linarith
  obtain ⟨m, hm⟩ := mem_polygon.1 hw
  have hm' := hm
  rw [edge, segment_eq_image'] at hm'
  obtain ⟨μ, hμ, hμw⟩ := hm'
  dsimp only at hμw
  have hμ0 : μ ≠ 0 := by
    rintro rfl; rw [zero_smul, add_zero] at hμw; exact hnv m hμw.symm
  have hμ1 : μ ≠ 1 := by
    rintro rfl; rw [one_smul, add_sub_cancel] at hμw; exact hnv (m + 1) hμw.symm
  have hc := cross_sub_ne_zero hp hvN hray m
  set D : E2 → ℝ := fun y' => cross (y' - v) (p (m + 1) - p m)
  have e0 := congrArg (· 0) hμw
  have e1 := congrArg (· 1) hμw
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at e0 e1
  have hDy : s * D y = cross (p m - v) (p (m + 1) - v) := by
    simp only [D, cross, PiLp.sub_apply]
    linear_combination (p (m + 1) 0 - p m 0) * e1 - (p (m + 1) 1 - p m 1) * e0
  have hΛy : s * cross (p m - v) (y - v) = μ * cross (p m - v) (p (m + 1) - v) := by
    simp only [cross, PiLp.sub_apply]
    linear_combination (p m 1 - v 1) * e0 - (p m 0 - v 0) * e1
  have hD0 : D y ≠ 0 := by
    intro h; rw [h, mul_zero] at hDy; exact hc hDy.symm
  have hDc : Continuous D := by
    simp only [D, cross]; fun_prop
  have hTc : ContinuousAt (fun y' => cross (p m - v) (p (m + 1) - v) / D y') y :=
    continuousAt_const.div hDc.continuousAt hD0
  have hΛc : ContinuousAt (fun y' => cross (p m - v) (y' - v) / D y') y := by
    refine ContinuousAt.div ?_ hDc.continuousAt hD0
    exact (by simp only [cross]; fun_prop :
      Continuous fun y' : E2 => cross (p m - v) (y' - v)).continuousAt
  have hTy : cross (p m - v) (p (m + 1) - v) / D y = s := by
    rw [div_eq_iff hD0, ← hDy]
  have hΛy' : cross (p m - v) (y - v) / D y = μ := by
    rw [div_eq_iff hD0]
    have : s * (cross (p m - v) (y - v)) = s * (μ * D y) := by rw [hΛy, ← hDy]; ring
    exact mul_left_cancel₀ hspos.ne' this
  have hμI : μ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hμ.1 (Ne.symm hμ0), lt_of_le_of_ne hμ.2 hμ1⟩
  have h1 := hTc.eventually_mem (hTy ▸ Ioo_mem_nhds hspos hs1)
  have h2 := hΛc.eventually_mem (hΛy' ▸ Ioo_mem_nhds hμI.1 hμI.2)
  have h3 := hDc.continuousAt.eventually_ne hD0
  filter_upwards [h1, h2, h3] with y' hT hΛ hD' hvis'
  refine hvis' _ hT.1.le hT.2 (edge_subset_polygon p m ?_)
  rw [cramer_eq hD', edge, segment_eq_image']
  exact ⟨_, Ioo_subset_Icc_self hΛ, rfl⟩

/-- Visibility spreads along an edge: if a point inside an edge is visible, so are both of its
endpoints. -/
theorem isVisible_vertices_of_inside (hp : IsSimplePolygon p) (hvN : v ∉ polygon p)
    (hray : ∀ j (t : ℝ), 0 ≤ t → v + t • (p j - v) ∈ polygon p → t ≤ 1) {i : Fin n} {x : E2}
    (hx : x ∈ edge p i) (hxi : x ≠ p i) (hxi' : x ≠ p (i + 1)) (hvis : IsVisible p v x) :
    IsVisible p v (p i) ∧ IsVisible p v (p (i + 1)) := by
  set q : ℝ → E2 := fun s => p i + s • (p (i + 1) - p i)
  have hqc : Continuous q := by fun_prop
  have hqE : ∀ s ∈ Icc (0 : ℝ) 1, q s ∈ edge p i := by
    intro s hs; rw [edge, segment_eq_image']; exact ⟨s, hs, rfl⟩
  have hne : p (i + 1) - p i ≠ 0 :=
    sub_ne_zero.2 fun h => fin_add_one_ne (by linarith [hp.three_le]) i (hp.injective h)
  have hq0 : ∀ s, q s = p i → s = 0 := by
    intro s h
    have : s • (p (i + 1) - p i) = 0 := by
      have h' : p i + s • (p (i + 1) - p i) = p i + 0 := by rw [add_zero]; exact h
      exact add_left_cancel h'
    rcases smul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hne
  have hq1 : ∀ s, q s = p (i + 1) → s = 1 := by
    intro s h
    have : (s - 1) • (p (i + 1) - p i) = 0 := by
      rw [sub_smul, one_smul]
      have h' : p i + s • (p (i + 1) - p i) = p i + (p (i + 1) - p i) := by
        rw [add_sub_cancel]; exact h
      rw [add_left_cancel h', sub_self]
    rcases smul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hne
  have hopen : ∀ s ∈ Ioo (0 : ℝ) 1, IsVisible p v (q s) →
      ∀ᶠ r in 𝓝 s, IsVisible p v (q r) := by
    intro s hs hv
    have hev := eventually_isVisible hp hvN hray (hqE s (Ioo_subset_Icc_self hs))
      (fun h => hs.1.ne' (hq0 s h)) (fun h => hs.2.ne (hq1 s h)) hv
    filter_upwards [hqc.continuousAt.eventually hev, Icc_mem_nhds hs.1 hs.2] with r hr hrI
    exact hr (hqE r hrI)
  have hnot : ∀ s ∈ Icc (0 : ℝ) 1, ¬ IsVisible p v (q s) →
      ∀ᶠ r in 𝓝 s, ¬ IsVisible p v (q r) := fun s hs h =>
    hqc.continuousAt.eventually
      (eventually_not_isVisible hp hvN hray (edge_subset_polygon p i (hqE s hs)) h)
  rw [edge, segment_eq_image'] at hx
  obtain ⟨s₀, hs₀, rfl⟩ := hx
  have hs₀' : s₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hs₀.1 fun h => hxi (by rw [← h]; simp),
      lt_of_le_of_ne hs₀.2 fun h => hxi' (by rw [h]; simp)⟩
  have hmain : Ioo (0 : ℝ) 1 ⊆ {s | ∀ᶠ r in 𝓝 s, IsVisible p v (q r)} := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨s₀, hs₀', hopen s₀ hs₀' hvis⟩ ?_
    rintro s ⟨hcl, hs⟩
    refine hopen s hs ?_
    by_contra h
    obtain ⟨r, hrW, hru⟩ :=
      mem_closure_iff_nhds.1 hcl _ (hnot s (Ioo_subset_Icc_self hs) h)
    exact hrW hru.self_of_nhds
  constructor
  · have h0 : q 0 = p i := by simp [q]
    rw [← h0]
    by_contra h
    have hW : ∀ᶠ r in 𝓝[>] (0 : ℝ), ¬ IsVisible p v (q r) :=
      (hnot 0 ⟨le_rfl, zero_le_one⟩ h).filter_mono nhdsWithin_le_nhds
    obtain ⟨r, hr, hrI⟩ := (hW.and (Ioo_mem_nhdsGT zero_lt_one)).exists
    exact hr (hmain hrI).self_of_nhds
  · have h1 : q 1 = p (i + 1) := by simp [q]
    rw [← h1]
    by_contra h
    have hW : ∀ᶠ r in 𝓝[<] (1 : ℝ), ¬ IsVisible p v (q r) :=
      (hnot 1 ⟨zero_le_one, le_rfl⟩ h).filter_mono nhdsWithin_le_nhds
    obtain ⟨r, hr, hrI⟩ := (hW.and (Ioo_mem_nhdsLT zero_lt_one)).exists
    exact hr (hmain hrI).self_of_nhds

/-- At a visible vertex `p j` the polygon turns back: both neighbours lie strictly on the same side
of the line through `v` and `p j`. -/
theorem turns_of_isVisible (hp : IsSimplePolygon p) (hvN : v ∉ polygon p)
    (hcomp : ¬ Bornology.IsBounded (connectedComponentIn (polygon p)ᶜ v))
    (hray : ∀ j (t : ℝ), 0 ≤ t → v + t • (p j - v) ∈ polygon p → t ≤ 1) {j : Fin n}
    (hvis : IsVisible p v (p j)) :
    0 < cross (p j - v) (p (j + 1) - v) * cross (p j - v) (p (j - 1) - v) := by
  set a := p j - v with ha_def
  have ha : a ≠ 0 := sub_ne_zero_of_notMem hvN j
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hc₁ : cross a (p (j + 1) - v) ≠ 0 := cross_sub_ne_zero hp hvN hray j
  have hc₂ : cross a (p (j - 1) - v) ≠ 0 := by
    have := cross_sub_ne_zero hp hvN hray (j - 1)
    rw [sub_add_cancel, cross_comm] at this
    exact fun h => this (by rw [h, neg_zero])
  have hd₁ : cross a (p (j + 1) - p j) = cross a (p (j + 1) - v) := by
    simp only [ha_def, cross, PiLp.sub_apply]; ring
  have hd₂ : cross a (p (j - 1) - p j) = cross a (p (j - 1) - v) := by
    simp only [ha_def, cross, PiLp.sub_apply]; ring
  by_contra hneg
  have hlt : cross a (p (j + 1) - v) * cross a (p (j - 1) - v) < 0 :=
    lt_of_le_of_ne (not_lt.1 hneg) (mul_ne_zero hc₁ hc₂)
  obtain ⟨ρ₀, hρ₀, hloc₀⟩ := exists_ball_inter_polygon_subset p (p j)
  set ρ := min ρ₀ ‖a‖
  have hρ : 0 < ρ := lt_min hρ₀ hapos
  -- The polygon near `p j` lies on the two edges at `p j`.
  have hloc : ∀ y ∈ ball (p j) ρ, y ∈ polygon p →
      (∃ s : ℝ, 0 ≤ s ∧ y = p j + s • (p (j + 1) - p j)) ∨
        (∃ s : ℝ, 0 ≤ s ∧ y = p j + s • (p (j - 1) - p j)) := by
    intro y hy hyN
    obtain ⟨m, hjm, hym⟩ := hloc₀ y (ball_subset_ball (min_le_left _ _) hy) hyN
    rcases hp.eq_or_eq_of_mem_edge hjm with rfl | hm
    · rw [edge, segment_eq_image'] at hym
      obtain ⟨s, hs, rfl⟩ := hym
      exact Or.inl ⟨s, hs.1, rfl⟩
    · have hm' : m = j - 1 := eq_sub_of_add_eq hm
      rw [edge, hm, segment_symm, segment_eq_image'] at hym
      obtain ⟨s, hs, rfl⟩ := hym
      exact Or.inr ⟨s, hs.1, by rw [hm']⟩
  -- The other points of the line through `v` and `p j` lie in unbounded components.
  have hrad : ∀ s : ℝ, s ≠ 0 → p j + s • a ∈ ball (p j) ρ →
      p j + s • a ∉ polygon p ∧
        ¬ Bornology.IsBounded (connectedComponentIn (polygon p)ᶜ (p j + s • a)) := by
    intro s hs hsb
    have habs : |s| < 1 := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hsb
      have := hsb.trans_le (min_le_right _ _)
      by_contra h
      push Not at h
      nlinarith
    have hpt : p j + s • a = v + (1 + s) • a := by
      rw [add_smul, one_smul, ha_def]; abel
    have hf : Continuous fun t : ℝ => v + t • a := by fun_prop
    rw [hpt]
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · have hI : ∀ r ∈ Icc (0 : ℝ) (1 + s), v + r • a ∉ polygon p := fun r hr =>
        hvis r hr.1 (by linarith [hr.2])
      have h1 : (1 + s) ∈ Icc (0 : ℝ) (1 + s) := ⟨by linarith [abs_lt.1 habs], le_rfl⟩
      refine ⟨hI _ h1, ?_⟩
      rw [connectedComponentIn_eq_of_image hf isPreconnected_Icc hI h1
        ⟨le_rfl, by linarith [abs_lt.1 habs]⟩, zero_smul, add_zero]
      exact hcomp
    · have hI : ∀ r ∈ Ici (1 + s), v + r • a ∉ polygon p := fun r hr hmem => by
        have := hray j r (by linarith [mem_Ici.1 hr]) hmem
        linarith [mem_Ici.1 hr]
      refine ⟨hI _ (mem_Ici.2 le_rfl),
        fun hb => not_isBounded_ray (v := v) ha (1 + s) (hb.subset ?_)⟩
      exact (isPreconnected_Ici.image _ hf.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_Ici.2 le_rfl)) (by rintro _ ⟨r, hr, rfl⟩; exact hI r hr)
  have hbdd := hp.exists_isBounded_connectedComponentIn (left_mem_polygon p j) hρ
  rcases lt_or_gt_of_ne hc₁ with h₁ | h₁
  · have h₂ : 0 < cross a (p (j - 1) - v) := by nlinarith
    refine false_of_corner (isClosed_polygon p) (a := a) (d₁ := p (j - 1) - p j)
      (d₂ := p (j + 1) - p j) (by rwa [hd₂]) (by rwa [hd₁]) (fun y hy hyN => ?_) hrad hbdd
    exact (hloc y hy hyN).symm
  · have h₂ : cross a (p (j - 1) - v) < 0 := by nlinarith
    exact false_of_corner (isClosed_polygon p) (a := a) (d₁ := p (j + 1) - p j)
      (d₂ := p (j - 1) - p j) (by rwa [hd₁]) (by rwa [hd₂]) hloc hrad hbdd

/-- If both endpoints of the edge `[p i, p (i + 1)]` are visible, the polygon lies in the closed
cone spanned from `v` by `p i` and `p (i + 1)`: the coordinates `cross (z - v) b / c` and
`cross a (z - v) / c` of `z - v` in the basis `a = p i - v`, `b = p (i + 1) - v`, where
`c = cross a b`, are nonnegative. -/
theorem polygon_subset_cone (hp : IsSimplePolygon p) (hvN : v ∉ polygon p)
    (hcomp : ¬ Bornology.IsBounded (connectedComponentIn (polygon p)ᶜ v))
    (hray : ∀ j (t : ℝ), 0 ≤ t → v + t • (p j - v) ∈ polygon p → t ≤ 1) {i : Fin n}
    (hA : IsVisible p v (p i)) (hB : IsVisible p v (p (i + 1))) :
    ∀ z ∈ polygon p, 0 ≤ cross (z - v) (p (i + 1) - v) * cross (p i - v) (p (i + 1) - v) ∧
      0 ≤ cross (p i - v) (z - v) * cross (p i - v) (p (i + 1) - v) := by
  set a := p i - v with ha_def
  set b := p (i + 1) - v with hb_def
  set c := cross a b with hc_def
  have hc : c ≠ 0 := cross_sub_ne_zero hp hvN hray i
  have hcc : 0 < c * c := mul_self_pos.2 hc
  set α : E2 → ℝ := fun z => cross (z - v) b * c
  set β : E2 → ℝ := fun z => cross a (z - v) * c
  have hαc : Continuous α := by simp only [α, cross]; fun_prop
  have hβc : Continuous β := by simp only [β, cross]; fun_prop
  set M : Set E2 := {z | 0 ≤ α z ∧ 0 ≤ β z}
  have hMc : IsClosed M := (isClosed_le continuous_const hαc).inter
    (isClosed_le continuous_const hβc)
  have hturnA : 0 < c * cross a (p (i - 1) - v) := turns_of_isVisible hp hvN hcomp hray hA
  have hturnB : 0 < cross b (p (i + 1 + 1) - v) * -c := by
    have := turns_of_isVisible hp hvN hcomp hray hB
    rw [add_sub_cancel_right, cross_comm (p (i + 1) - v) (p i - v)] at this
    exact this
  -- The edge `[p i, p (i + 1)]` lies in the cone.
  have hedge : ∀ z ∈ edge p i, z ∈ M := by
    intro z hz
    rw [edge, segment_eq_image'] at hz
    obtain ⟨l, hl, rfl⟩ := hz
    have e1 : α (p i + l • (p (i + 1) - p i)) = (1 - l) * (c * c) := by
      simp only [α, hb_def, hc_def, ha_def, cross, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]; ring
    have e2 : β (p i + l • (p (i + 1) - p i)) = l * (c * c) := by
      simp only [β, hb_def, hc_def, ha_def, cross, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]; ring
    exact ⟨by rw [e1]; nlinarith [hl.2], by rw [e2]; nlinarith [hl.1]⟩
  -- The rays through `p i` and `p (i + 1)` meet the polygon only there.
  have hRA : ∀ z ∈ polygon p, cross a (z - v) = 0 → 0 ≤ α z → z = p i := by
    intro z hz h0 hα
    obtain ⟨t, ht⟩ := exists_eq_smul_of_cross_eq_zero (sub_ne_zero_of_notMem hvN i) h0
    have hαt : α z = t * (c * c) := by
      simp only [α]; rw [ht, cross_comm, cross_smul_right, cross_comm b a]; ring
    have ht0 : 0 ≤ t := by nlinarith
    have hzt : z = v + t • a := by rw [← ht, add_sub_cancel]
    have ht1 := hray i t ht0 (hzt ▸ hz)
    rcases eq_or_lt_of_le ht1 with h | h
    · rw [hzt, h, one_smul, ha_def, add_sub_cancel]
    · exact absurd (hzt ▸ hz) (hA t ht0 h)
  have hRB : ∀ z ∈ polygon p, cross b (z - v) = 0 → 0 ≤ β z → z = p (i + 1) := by
    intro z hz h0 hβ
    obtain ⟨t, ht⟩ := exists_eq_smul_of_cross_eq_zero (sub_ne_zero_of_notMem hvN (i + 1)) h0
    have hβt : β z = t * (c * c) := by
      simp only [β]; rw [ht, cross_smul_right]; ring
    have ht0 : 0 ≤ t := by nlinarith
    have hzt : z = v + t • b := by rw [← ht, add_sub_cancel]
    have ht1 := hray (i + 1) t ht0 (hzt ▸ hz)
    rcases eq_or_lt_of_le ht1 with h | h
    · rw [hzt, h, one_smul, hb_def, add_sub_cancel]
    · exact absurd (hzt ▸ hz) (hB t ht0 h)
  -- Near `p i` and `p (i + 1)` the polygon lies in the cone.
  have hlocA : ∃ ρ > 0, ∀ z ∈ ball (p i) ρ, z ∈ polygon p → z ∈ M := by
    obtain ⟨ρ₁, hρ₁, hloc⟩ := exists_ball_inter_polygon_subset p (p i)
    have hαA : α (p i) ∈ Ioi 0 := by
      show 0 < cross (p i - v) b * c
      rw [← ha_def]; exact hcc
    obtain ⟨ρ₂, hρ₂, hball⟩ :=
      Metric.isOpen_iff.1 (isOpen_Ioi.preimage hαc) (p i) hαA
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun z hz hzN => ?_⟩
    obtain ⟨m, him, hzm⟩ := hloc z (ball_subset_ball (min_le_left _ _) hz) hzN
    rcases hp.eq_or_eq_of_mem_edge him with rfl | hm
    · exact hedge z hzm
    · have hm' : m = i - 1 := eq_sub_of_add_eq hm
      rw [edge, hm, segment_symm, segment_eq_image'] at hzm
      obtain ⟨l, hl, rfl⟩ := hzm
      refine ⟨(hball (ball_subset_ball (min_le_right _ _) hz)).le, ?_⟩
      have e2 : β (p i + l • (p m - p i)) = l * (c * cross a (p (i - 1) - v)) := by
        simp only [β, hm', ha_def, cross, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul]; ring
      rw [e2]; nlinarith [hl.1]
  have hlocB : ∃ ρ > 0, ∀ z ∈ ball (p (i + 1)) ρ, z ∈ polygon p → z ∈ M := by
    obtain ⟨ρ₁, hρ₁, hloc⟩ := exists_ball_inter_polygon_subset p (p (i + 1))
    have hβB : β (p (i + 1)) ∈ Ioi 0 := by
      show 0 < cross a (p (i + 1) - v) * c
      rw [← hb_def]; exact hcc
    obtain ⟨ρ₂, hρ₂, hball⟩ :=
      Metric.isOpen_iff.1 (isOpen_Ioi.preimage hβc) (p (i + 1)) hβB
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun z hz hzN => ?_⟩
    obtain ⟨m, him, hzm⟩ := hloc z (ball_subset_ball (min_le_left _ _) hz) hzN
    rcases hp.eq_or_eq_of_mem_edge him with rfl | hm
    · rw [edge, segment_eq_image'] at hzm
      obtain ⟨l, hl, rfl⟩ := hzm
      refine ⟨?_, (hball (ball_subset_ball (min_le_right _ _) hz)).le⟩
      have e1 : α (p (i + 1) + l • (p (i + 1 + 1) - p (i + 1))) =
          l * (cross b (p (i + 1 + 1) - v) * -c) := by
        simp only [α, hb_def, cross, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul]; ring
      rw [e1]; nlinarith [hl.1]
    · rw [add_left_inj] at hm
      subst hm
      exact hedge z hzm
  obtain ⟨ρA, hρA, hA'⟩ := hlocA
  obtain ⟨ρB, hρB, hB'⟩ := hlocB
  set u : Set E2 := {z | 0 < α z ∧ 0 < β z} ∪ ball (p i) (ρA / 2) ∪ ball (p (i + 1)) (ρB / 2)
  have hu : IsOpen u :=
    (((isOpen_lt continuous_const hαc).inter (isOpen_lt continuous_const hβc)).union
      isOpen_ball).union isOpen_ball
  have huM : ∀ z ∈ polygon p, z ∈ u → z ∈ M := by
    rintro z hzN ((hz | hz) | hz)
    · exact ⟨hz.1.le, hz.2.le⟩
    · exact hA' z (ball_subset_ball (by linarith) hz) hzN
    · exact hB' z (ball_subset_ball (by linarith) hz) hzN
  have hsub : polygon p ⊆ u := by
    refine (isConnected_polygon p).isPreconnected.subset_of_closure_inter_subset hu
      ⟨p i, left_mem_polygon p i, Or.inl (Or.inr (mem_ball_self (by linarith)))⟩ ?_
    rintro z ⟨hzcl, hzN⟩
    have hzM : z ∈ M := by
      rw [closure_union, closure_union] at hzcl
      rcases hzcl with (hz | hz) | hz
      · exact closure_minimal (s := {z | 0 < α z ∧ 0 < β z})
          (fun w hw => show w ∈ M from ⟨hw.1.le, hw.2.le⟩) hMc hz
      · exact hA' z (closedBall_subset_ball (by linarith) (closure_ball_subset_closedBall hz)) hzN
      · exact hB' z (closedBall_subset_ball (by linarith) (closure_ball_subset_closedBall hz)) hzN
    by_cases hα : 0 < α z
    · by_cases hβ : 0 < β z
      · exact Or.inl (Or.inl ⟨hα, hβ⟩)
      · have h0 : β z = 0 := le_antisymm (not_lt.1 hβ) hzM.2
        have : cross a (z - v) = 0 := by
          rcases mul_eq_zero.1 h0 with h | h
          · exact h
          · exact absurd h hc
        rw [hRA z hzN this hzM.1]
        exact Or.inl (Or.inr (mem_ball_self (by linarith)))
    · have h0 : α z = 0 := le_antisymm (not_lt.1 hα) hzM.1
      have : cross b (z - v) = 0 := by
        rcases mul_eq_zero.1 h0 with h | h
        · rw [cross_comm, h, neg_zero]
        · exact absurd h hc
      rw [hRB z hzN this hzM.2]
      exact Or.inr (mem_ball_self (by linarith))
  exact fun z hz => huM z hz (hsub hz)

end Polygon

/-- **Lemma 6.1 of arXiv:1602.04131.** Let `N` be a simple polygon in the plane with vertices
`p 0, …, p (n - 1)`, and `v` a point outside or on `N` (on `N` or in the unbounded component of
its complement). Suppose that for every vertex `P ≠ v` of `N` all the intersections of the ray
from `v` through `P` with `N` lie between `v` and `P`. Then there is an edge `AB` of `N` such that
for every vertex `P` of `N` the segments `vP` and `AB` have nonempty intersection. -/
theorem lemma_6_1 {n : ℕ} [NeZero n] {p : Fin n → E2} (hp : IsSimplePolygon p) {v : E2}
    (hv : v ∈ polygon p ∨ ¬ Bornology.IsBounded (connectedComponentIn (polygon p)ᶜ v))
    (hray : ∀ j (t : ℝ), 0 ≤ t → p j ≠ v → v + t • (p j - v) ∈ polygon p → t ≤ 1) :
    ∃ i, ∀ j, (segment ℝ v (p j) ∩ segment ℝ (p i) (p (i + 1))).Nonempty := by
  by_cases hvN : v ∈ polygon p
  · obtain ⟨i, hi⟩ := mem_polygon.1 hvN
    exact ⟨i, fun j => ⟨v, left_mem_segment ℝ _ _, hi⟩⟩
  have hcomp := hv.resolve_left hvN
  replace hray : ∀ j (t : ℝ), 0 ≤ t → v + t • (p j - v) ∈ polygon p → t ≤ 1 :=
    fun j t ht => hray j t ht (sub_ne_zero.1 (sub_ne_zero_of_notMem hvN j))
  obtain ⟨i, x, hx, hxi, hxi', hvis⟩ := exists_visible_inside_edge hp hvN hray
  obtain ⟨hA, hB⟩ := isVisible_vertices_of_inside hp hvN hray hx hxi hxi' hvis
  have hcone := polygon_subset_cone hp hvN hcomp hray hA hB
  refine ⟨i, fun j => ?_⟩
  obtain ⟨h1, h2⟩ := hcone (p j) (left_mem_polygon p j)
  set a := p i - v with ha_def
  set b := p (i + 1) - v with hb_def
  set c := cross a b with hc_def
  set z := p j - v with hz_def
  have hc : c ≠ 0 := cross_sub_ne_zero hp hvN hray i
  have hcc : 0 < c * c := mul_self_pos.2 hc
  have hα : 0 ≤ cross z b / c := by
    have : cross z b / c = cross z b * c / (c * c) := by field_simp
    rw [this]; exact div_nonneg h1 hcc.le
  have hβ : 0 ≤ cross a z / c := by
    have : cross a z / c = cross a z * c / (c * c) := by field_simp
    rw [this]; exact div_nonneg h2 hcc.le
  have hdec : z = (cross z b / c) • a + (cross a z / c) • b := by
    have key := cross_smul_eq a b z
    rw [← hc_def] at key
    calc z = c⁻¹ • (c • z) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = _ := by rw [key, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  set α := cross z b / c
  set β := cross a z / c
  have hσ : 0 < α + β := by
    rcases eq_or_lt_of_le (add_nonneg hα hβ) with h | h
    · exfalso
      have hα0 : α = 0 := by linarith
      have hβ0 : β = 0 := by linarith
      rw [hα0, hβ0, zero_smul, zero_smul, add_zero] at hdec
      exact sub_ne_zero_of_notMem hvN j hdec
    · exact h
  have hy : v + (α + β)⁻¹ • (p j - v) = p i + (β / (α + β)) • (p (i + 1) - p i) := by
    have hpi : p i = v + a := by rw [ha_def, add_sub_cancel]
    have hpi' : p (i + 1) = v + b := by rw [hb_def, add_sub_cancel]
    rw [← hz_def, hdec, hpi, hpi']
    ext k
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hβσ : β / (α + β) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hβ hσ.le, (div_le_one hσ).2 (by linarith)⟩
  have hyE : v + (α + β)⁻¹ • (p j - v) ∈ segment ℝ (p i) (p (i + 1)) := by
    rw [hy, segment_eq_image']; exact ⟨_, hβσ, rfl⟩
  have ht1 : (α + β)⁻¹ ≤ 1 :=
    hray j _ (inv_nonneg.2 hσ.le) (edge_subset_polygon p i hyE)
  refine ⟨_, ?_, hyE⟩
  rw [segment_eq_image']
  exact ⟨_, ⟨inv_nonneg.2 hσ.le, ht1⟩, rfl⟩

end EuclideanRips
