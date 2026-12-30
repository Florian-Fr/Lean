module

public import TopComb.MetricThickening.CriticalSphere.Spheres

@[expose] public section

/-!
# Proposition 5.3 of arXiv:1706.04876 for the circle

Let `S` be the unit circle of a two-dimensional real inner product space, with the geodesic
(angular) metric, so that `r_1 = 2π/3`. This file proves the three clauses of Proposition 5.3 for
`S`: the map `πf` is a homotopy equivalence from `VR^m(S; r)` to `S` for `0 < r < 2π/3` (both
conventions), from `VR^m_<(S; 2π/3)` and from `VR^m_≤(S; 2π/3) ∖ W`, with homotopy inverse the
Dirac embedding. Here `W` is the set of laws whose support is a regular triangle. The same holds
for the chordal metric, with `r_1 = √3`.

The argument: if the support of `μ` lies within angle `h < π/2` of a unit vector `u`, then
`⟨u, f(μ)⟩ ≥ cos h > 0`, so `f(μ) ≠ 0` and `πf(μ)` is within angle `h` of `u`, hence within `2h`
of every support point (`dist_normalize_sphereMean_le_of_cap`). On the circle, a finite set of
diameter `ρ ≤ 2π/3` that contains no regular triangle lies within angle `ρ/2` of the midpoint `u`
of a pair `x, y` realizing the diameter (`exists_cap`). The proof is algebraic: in a plane the
Gram determinant of `x, y, z` vanishes, `p² + q² − 2cpq = 1 − c²` for `c = ⟨x, y⟩`,
`p = ⟨x, z⟩`, `q = ⟨y, z⟩` (`gram_eq_of_finrank_eq_two`), and with `p, q ≥ c ≥ −1/2` this gives
`p + q ≥ 1 + c` except for the third vertex of a regular triangle (`add_le_add_of_gram`).
Then the linear homotopy `(1 − t)μ + t δ_{πf(μ)}` stays in the thickening.

The numbered statements are those of M. Adamaszek, H. Adams, F. Frick, *Metric reconstruction via
optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open TopComb TopComb.Discontinuity Real
open scoped ContinuousMap

namespace TopComb.CriticalSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Cap

/-- The inner product of two points of the unit sphere is the cosine of their angular
distance. -/
theorem inner_eq_cos_dist (x y : AngSphere E) : inner ℝ (x : E) (y : E) = cos (dist x y) := by
  rw [AngSphere.dist_eq_angle, InnerProductGeometry.cos_angle, AngSphere.coe_norm,
    AngSphere.coe_norm, mul_one, div_one]

theorem cos_le_inner_of_dist_le {x u : AngSphere E} {h : ℝ} (hh : h ≤ π) (hd : dist x u ≤ h) :
    cos h ≤ inner ℝ (u : E) (x : E) := by
  rw [real_inner_comm, inner_eq_cos_dist]
  exact cos_le_cos_of_nonneg_of_le_pi dist_nonneg hh hd

theorem dist_le_of_cos_le_inner {x u : AngSphere E} {h : ℝ} (h0 : 0 ≤ h) (hh : h ≤ π)
    (hc : cos h ≤ inner ℝ (u : E) (x : E)) : dist x u ≤ h := by
  rw [AngSphere.dist_eq_arccos, real_inner_comm]
  calc arccos (inner ℝ (u : E) (x : E)) ≤ arccos (cos h) := arccos_le_arccos hc
    _ = h := arccos_cos h0 hh

theorem cos_le_inner_sphereMean {μ : FiniteProbability (AngSphere E)} {u : AngSphere E} {h : ℝ}
    (hh : h ≤ π) (hu : ∀ x ∈ μ.weights.support, dist x u ≤ h) :
    cos h ≤ inner ℝ (u : E) (sphereMean μ) := by
  rw [inner_sphereMean]
  calc cos h = μ.linearExt fun _ => cos h := (FiniteProbability.linearExt_const _ _).symm
    _ ≤ _ := FiniteProbability.linearExt_mono _ fun x hx => cos_le_inner_of_dist_le hh (hu x hx)

/-- A law on the sphere whose support lies within angle `h < π/2` of a point has a nonzero
mean. -/
theorem sphereMean_ne_zero_of_cap {μ : FiniteProbability (AngSphere E)} {u : AngSphere E}
    {h : ℝ} (h0 : 0 ≤ h) (hh : h < π / 2) (hu : ∀ x ∈ μ.weights.support, dist x u ≤ h) :
    sphereMean μ ≠ 0 := by
  intro hm
  have h1 := cos_le_inner_sphereMean (by linarith [pi_pos]) hu
  rw [hm, inner_zero_right] at h1
  have h2 : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hh⟩
  linarith

/-- If the support of a law on the sphere lies within angle `h < π/2` of `u`, then so does the
radial projection of its mean. -/
theorem dist_center_normalize_sphereMean_le {μ : FiniteProbability (AngSphere E)}
    {u : AngSphere E} {h : ℝ} (h0 : 0 ≤ h) (hh : h < π / 2)
    (hu : ∀ x ∈ μ.weights.support, dist x u ≤ h) (hm : sphereMean μ ≠ 0) :
    dist (AngSphere.normalize (sphereMean μ) hm) u ≤ h := by
  have hmpos : 0 < ‖sphereMean μ‖ := norm_pos_iff.mpr hm
  have hcos0 : 0 ≤ cos h := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hh⟩).le
  refine dist_le_of_cos_le_inner h0 (by linarith [pi_pos]) ?_
  rw [AngSphere.coe_normalize, real_inner_smul_right, ← div_eq_inv_mul, le_div_iff₀ hmpos]
  calc cos h * ‖sphereMean μ‖ ≤ cos h * 1 :=
        mul_le_mul_of_nonneg_left (norm_sphereMean_le μ) hcos0
    _ ≤ inner ℝ (u : E) (sphereMean μ) := by
        rw [mul_one]; exact cos_le_inner_sphereMean (by linarith [pi_pos]) hu

/-- If the support of a law on the sphere lies within angle `h < π/2` of a point, then the radial
projection of its mean is within angle `2h` of every support point. -/
theorem dist_normalize_sphereMean_le_of_cap {μ : FiniteProbability (AngSphere E)}
    {u : AngSphere E} {h : ℝ} (h0 : 0 ≤ h) (hh : h < π / 2)
    (hu : ∀ x ∈ μ.weights.support, dist x u ≤ h) (hm : sphereMean μ ≠ 0) {x : AngSphere E}
    (hx : x ∈ μ.weights.support) :
    dist x (AngSphere.normalize (sphereMean μ) hm) ≤ 2 * h := by
  calc dist x _ ≤ dist x u + dist u (AngSphere.normalize (sphereMean μ) hm) := dist_triangle _ _ _
    _ ≤ h + h := by
        rw [dist_comm u]
        exact add_le_add (hu x hx) (dist_center_normalize_sphereMean_le h0 hh hu hm)
    _ = 2 * h := by ring

end Cap

section Plane

/-- Two unit vectors whose inner product is not `±1` are linearly independent. -/
theorem linearIndependent_pair_of_abs_inner_lt {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hc : |inner ℝ x y| < 1) : LinearIndependent ℝ ![x, y] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 : inner ℝ x (s • x + t • y) = 0 := by rw [hst, inner_zero_right]
  have h2 : inner ℝ y (s • x + t • y) = 0 := by rw [hst, inner_zero_right]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hx] at h1
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hy, real_inner_comm x y] at h2
  have hc2 : 0 < 1 - inner ℝ x y ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one _).mpr hc
    linarith
  have hs : s * (1 - inner ℝ x y ^ 2) = 0 := by linear_combination h1 - inner ℝ x y * h2
  have hs0 : s = 0 := (mul_eq_zero.mp hs).resolve_right hc2.ne'
  refine ⟨hs0, ?_⟩
  have ht : t * (1 - inner ℝ x y ^ 2) = 0 := by linear_combination h2 - inner ℝ x y * h1
  exact (mul_eq_zero.mp ht).resolve_right hc2.ne'

/-- In a plane, the Gram determinant of three unit vectors vanishes:
`p² + q² − 2cpq = 1 − c²` for `c = ⟨x, y⟩`, `p = ⟨x, z⟩`, `q = ⟨y, z⟩`. -/
theorem gram_eq_of_finrank_eq_two (hE : Module.finrank ℝ E = 2) {x y z : E} (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hc : |inner ℝ x y| < 1) :
    inner ℝ x z ^ 2 + inner ℝ y z ^ 2 - 2 * inner ℝ x y * inner ℝ x z * inner ℝ y z =
      1 - inner ℝ x y ^ 2 := by
  have hli := linearIndependent_pair_of_abs_inner_lt hx hy hc
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp [hE])
  have hz' : z ∈ Submodule.span ℝ (Set.range ![x, y]) := hspan ▸ Submodule.mem_top
  rw [Matrix.range_cons_cons_empty] at hz'
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz'
  have hz2 : inner ℝ (a • x + b • y) (a • x + b • y) = 1 := by
    rw [real_inner_self_eq_norm_sq, hz, one_pow]
  have hxx : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hyy : inner ℝ y y = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have hyx : inner ℝ y x = inner ℝ x y := real_inner_comm x y
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hxx, hyy, hyx] at hz2 ⊢
  linear_combination (1 - inner ℝ x y ^ 2) * hz2

/-- The arithmetic behind the arc argument: if `p, q ≥ c ≥ −1/2` satisfy the planar Gram
relation, then `p + q ≥ 1 + c`, unless `p = q = −1/2`. -/
theorem add_le_add_of_gram {c p q : ℝ} (hc : -1 / 2 ≤ c) (hc1 : c < 1) (hp : c ≤ p)
    (hq : c ≤ q) (h : p ^ 2 + q ^ 2 - 2 * c * p * q = 1 - c ^ 2) :
    1 + c ≤ p + q ∨ (p = -1 / 2 ∧ q = -1 / 2) := by
  have hid : 2 * (p + q - (1 + c)) * (p + q - (1 + c) * (2 * c - 1)) =
      4 * (p - c) * (q - c) * (1 + c) := by linear_combination 2 * h
  have hrhs : 0 ≤ 4 * (p - c) * (q - c) * (1 + c) := by
    have := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)
    have h1c : 0 ≤ 1 + c := by linarith
    nlinarith
  rcases lt_or_eq_of_le hc with hc' | hc'
  · left
    have hpos : 0 < p + q - (1 + c) * (2 * c - 1) := by nlinarith
    by_contra hlt
    have := not_le.mp hlt
    nlinarith
  · subst hc'
    rcases lt_or_eq_of_le (show -1 ≤ p + q by linarith) with hs | hs
    · left
      have hpos : 0 < p + q - (1 + -1 / 2) * (2 * (-1 / 2) - 1) := by linarith
      by_contra hlt
      have := not_le.mp hlt
      nlinarith
    · right
      constructor <;> linarith

end Plane

section Triangle

theorem cos_two_pi_div_three : cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  norm_num

theorem dist_eq_two_pi_div_three_iff (x y : AngSphere E) :
    dist x y = 2 * π / 3 ↔ inner ℝ (x : E) (y : E) = -1 / 2 := by
  constructor
  · intro h
    rw [inner_eq_cos_dist, h, cos_two_pi_div_three]
  · intro h
    rw [AngSphere.dist_eq_arccos, h, ← cos_two_pi_div_three,
      arccos_cos (by positivity) (by linarith [pi_pos])]

theorem neg_half_le_inner_of_dist_le {x y : AngSphere E} (h : dist x y ≤ 2 * π / 3) :
    -1 / 2 ≤ inner ℝ (x : E) (y : E) := by
  rw [inner_eq_cos_dist, ← cos_two_pi_div_three]
  exact cos_le_cos_of_nonneg_of_le_pi dist_nonneg (by linarith [pi_pos]) h

/-- The vertices of a regular triangle on the sphere sum to zero. -/
theorem add_add_eq_zero_of_dist_eq {x y z : AngSphere E} (hxy : dist x y = 2 * π / 3)
    (hyz : dist y z = 2 * π / 3) (hxz : dist x z = 2 * π / 3) : (x : E) + y + z = 0 := by
  rw [dist_eq_two_pi_div_three_iff] at hxy hyz hxz
  have hxx : inner ℝ (x : E) (x : E) = 1 := by
    rw [real_inner_self_eq_norm_sq, AngSphere.coe_norm, one_pow]
  have hyy : inner ℝ (y : E) (y : E) = 1 := by
    rw [real_inner_self_eq_norm_sq, AngSphere.coe_norm, one_pow]
  have hzz : inner ℝ (z : E) (z : E) = 1 := by
    rw [real_inner_self_eq_norm_sq, AngSphere.coe_norm, one_pow]
  rw [← inner_self_eq_zero (𝕜 := ℝ)]
  simp only [inner_add_left, inner_add_right, hxx, hyy, hzz, hxy, hyz, hxz,
    real_inner_comm (x : E) (y : E), real_inner_comm (y : E) (z : E),
    real_inner_comm (x : E) (z : E)]
  norm_num

/-- On the circle, a point within angle `2π/3` of the three vertices of a regular triangle is one
of them. -/
theorem eq_of_dist_le_of_regular (hE : Module.finrank ℝ E = 2) {x y z w : AngSphere E}
    (hxy : dist x y = 2 * π / 3) (hyz : dist y z = 2 * π / 3) (hxz : dist x z = 2 * π / 3)
    (hwx : dist x w ≤ 2 * π / 3) (hwy : dist y w ≤ 2 * π / 3) (hwz : dist z w ≤ 2 * π / 3) :
    w = x ∨ w = y ∨ w = z := by
  have hsum := add_add_eq_zero_of_dist_eq hxy hyz hxz
  have hz : (z : E) = -((x : E) + y) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hsum
  have hc := (dist_eq_two_pi_div_three_iff x y).mp hxy
  have hp := neg_half_le_inner_of_dist_le hwx
  have hq := neg_half_le_inner_of_dist_le hwy
  have hr := neg_half_le_inner_of_dist_le hwz
  rw [hz, inner_neg_left, inner_add_left] at hr
  have hg := gram_eq_of_finrank_eq_two hE x.coe_norm y.coe_norm w.coe_norm
    (by rw [hc]; norm_num)
  rw [hc] at hg
  have h1 : inner ℝ (x : E) (w : E) = 1 ∨ inner ℝ (y : E) (w : E) = 1 ∨
      inner ℝ (z : E) (w : E) = 1 := by
    rw [hz, inner_neg_left, inner_add_left]
    rcases add_le_add_of_gram (c := -1 / 2) le_rfl (by norm_num) hp hq
      (by linear_combination hg) with h | ⟨h1, h2⟩
    · have hs : inner ℝ (x : E) (w : E) + inner ℝ (y : E) (w : E) = 1 / 2 := by linarith
      have hprod : (inner ℝ (x : E) (w : E) - 1) * (inner ℝ (y : E) (w : E) - 1) = 0 := by
        linear_combination (inner ℝ (x : E) (w : E) + inner ℝ (y : E) (w : E) - 1 / 2) * hs -
          hg
      rcases mul_eq_zero.mp hprod with h | h
      · left; linarith
      · right; left; linarith
    · right; right; rw [h1, h2]; norm_num
  rcases h1 with h | h | h
  · left; exact Subtype.ext ((inner_eq_one_iff_of_norm_eq_one x.coe_norm w.coe_norm).mp h).symm
  · right; left
    exact Subtype.ext ((inner_eq_one_iff_of_norm_eq_one y.coe_norm w.coe_norm).mp h).symm
  · right; right
    exact Subtype.ext ((inner_eq_one_iff_of_norm_eq_one z.coe_norm w.coe_norm).mp h).symm

/-- A regular triangle inscribed in the unit circle (a regular `2`-simplex inscribed in `S¹`):
three points at mutual angle `2π/3`. -/
def IsRegularTriangle (σ : Finset (AngSphere E)) : Prop :=
  σ.card = 3 ∧ ∀ x ∈ σ, ∀ y ∈ σ, x ≠ y → dist x y = 2 * π / 3

theorem isRegularTriangle_iff (σ : Finset (AngSphere E)) [DecidableEq (AngSphere E)] :
    IsRegularTriangle σ ↔ ∃ x y z : AngSphere E, σ = {x, y, z} ∧ dist x y = 2 * π / 3 ∧
      dist y z = 2 * π / 3 ∧ dist x z = 2 * π / 3 := by
  have hpos : (0 : ℝ) < 2 * π / 3 := by positivity
  constructor
  · rintro ⟨hc, hd⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hc
    exact ⟨x, y, z, rfl, hd x (by simp) y (by simp) hxy, hd y (by simp) z (by simp) hyz,
      hd x (by simp) z (by simp) hxz⟩
  · rintro ⟨x, y, z, rfl, hxy, hyz, hxz⟩
    have hne : ∀ {a b : AngSphere E}, dist a b = 2 * π / 3 → a ≠ b := fun h hab => by
      rw [hab, dist_self] at h; linarith
    refine ⟨Finset.card_eq_three.mpr ⟨x, y, z, hne hxy, hne hxz, hne hyz, rfl⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hab <;>
      first | exact absurd rfl hab | assumption | rwa [dist_comm]

/-- On the circle, a set of diameter at most `2π/3` that contains a regular triangle is that
triangle. -/
theorem eq_of_isRegularTriangle_subset (hE : Module.finrank ℝ E = 2) {σ τ : Finset (AngSphere E)}
    (hσ : ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ 2 * π / 3) (hτσ : τ ⊆ σ) (hτ : IsRegularTriangle τ) :
    σ = τ := by
  classical
  obtain ⟨x, y, z, rfl, hxy, hyz, hxz⟩ := (isRegularTriangle_iff τ).mp hτ
  refine le_antisymm (fun w hw => ?_) hτσ
  have hm : ∀ a ∈ ({x, y, z} : Finset (AngSphere E)), a ∈ σ := fun a ha => hτσ ha
  rcases eq_of_dist_le_of_regular hE hxy hyz hxz (hσ x (hm x (by simp)) w hw)
    (hσ y (hm y (by simp)) w hw) (hσ z (hm z (by simp)) w hw) with rfl | rfl | rfl <;> simp

/-- A set within angle `h < π/2` of a point contains no regular triangle. -/
theorem not_isRegularTriangle_of_cap {τ : Finset (AngSphere E)} {u : AngSphere E} {h : ℝ}
    (h0 : 0 ≤ h) (hh : h < π / 2) (hu : ∀ x ∈ τ, dist x u ≤ h) : ¬ IsRegularTriangle τ := by
  classical
  intro hτ
  obtain ⟨x, y, z, rfl, hxy, hyz, hxz⟩ := (isRegularTriangle_iff _).mp hτ
  have hcos : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hh⟩
  have hx := cos_le_inner_of_dist_le (by linarith [pi_pos]) (hu x (by simp))
  have hy := cos_le_inner_of_dist_le (by linarith [pi_pos]) (hu y (by simp))
  have hz := cos_le_inner_of_dist_le (by linarith [pi_pos]) (hu z (by simp))
  have h3 : inner ℝ (u : E) ((x : E) + y + z) = 0 := by
    rw [add_add_eq_zero_of_dist_eq hxy hyz hxz, inner_zero_right]
  rw [inner_add_right, inner_add_right] at h3
  linarith

end Triangle

section Arc

/-- On the circle, a finite set of diameter at most `ρ ≤ 2π/3` containing no regular triangle
lies within angle `ρ/2` of some point: the midpoint of the arc between two points at maximal
distance. -/
theorem exists_cap (hE : Module.finrank ℝ E = 2) {s : Finset (AngSphere E)} (hs : s.Nonempty)
    {ρ : ℝ} (hρ : ρ ≤ 2 * π / 3) (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ ρ)
    (htri : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, dist x y = 2 * π / 3 → dist y z = 2 * π / 3 →
      dist x z = 2 * π / 3 → False) :
    ∃ u : AngSphere E, ∃ h : ℝ, 0 ≤ h ∧ 2 * h ≤ ρ ∧ ∀ x ∈ s, dist x u ≤ h := by
  obtain ⟨⟨x, y⟩, hxy, hmax⟩ :=
    Finset.exists_max_image (s ×ˢ s) (fun p => dist p.1 p.2) (hs.product hs)
  simp only [Finset.mem_product] at hxy
  have hmax' : ∀ a ∈ s, ∀ b ∈ s, dist a b ≤ dist x y := fun a ha b hb =>
    hmax (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)
  have hρ' : dist x y ≤ ρ := hd x hxy.1 y hxy.2
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with h0 | hpos
  · refine ⟨x, 0, le_rfl, by linarith, fun z hz => ?_⟩
    have := hmax' z hz x hxy.1
    linarith
  set c := inner ℝ (x : E) (y : E) with hc_def
  have hcos : c = cos (dist x y) := inner_eq_cos_dist x y
  have hc1 : c < 1 := by
    by_contra hge
    have h1 : c = 1 := le_antisymm
      ((real_inner_le_norm _ _).trans (by rw [x.coe_norm, y.coe_norm, one_mul])) (not_lt.mp hge)
    have := (inner_eq_one_iff_of_norm_eq_one x.coe_norm y.coe_norm).mp h1
    rw [show x = y from Subtype.ext this, dist_self] at hpos
    exact lt_irrefl _ hpos
  have hc : -1 / 2 ≤ c := neg_half_le_inner_of_dist_le (hρ'.trans hρ)
  have habs : |c| < 1 := abs_lt.mpr ⟨by linarith, hc1⟩
  -- every point `z` of `s` satisfies `⟨x, z⟩ + ⟨y, z⟩ ≥ 1 + c`
  have harc : ∀ z ∈ s, 1 + c ≤ inner ℝ (x : E) (z : E) + inner ℝ (y : E) (z : E) := by
    intro z hz
    have hdπ : dist x y ≤ π := AngSphere.dist_le_pi x y
    have hp : c ≤ inner ℝ (x : E) (z : E) := by
      rw [hcos, inner_eq_cos_dist]
      exact cos_le_cos_of_nonneg_of_le_pi dist_nonneg hdπ (hmax' x hxy.1 z hz)
    have hq : c ≤ inner ℝ (y : E) (z : E) := by
      rw [hcos, inner_eq_cos_dist]
      exact cos_le_cos_of_nonneg_of_le_pi dist_nonneg hdπ (hmax' y hxy.2 z hz)
    have hg := gram_eq_of_finrank_eq_two hE x.coe_norm y.coe_norm z.coe_norm habs
    rcases add_le_add_of_gram hc hc1 hp hq hg with h | ⟨h1, h2⟩
    · exact h
    · exfalso
      have hc' : c = -1 / 2 := le_antisymm (h1 ▸ hp) hc
      exact htri x hxy.1 y hxy.2 z hz ((dist_eq_two_pi_div_three_iff x y).mpr hc')
        ((dist_eq_two_pi_div_three_iff y z).mpr h2) ((dist_eq_two_pi_div_three_iff x z).mpr h1)
  -- the midpoint `u` of the arc
  set v : E := (x : E) + y with hv_def
  have hxx : inner ℝ (x : E) (x : E) = 1 := by
    rw [real_inner_self_eq_norm_sq, AngSphere.coe_norm, one_pow]
  have hyy : inner ℝ (y : E) (y : E) = 1 := by
    rw [real_inner_self_eq_norm_sq, AngSphere.coe_norm, one_pow]
  have hv2 : ‖v‖ ^ 2 = 2 + 2 * c := by
    rw [← real_inner_self_eq_norm_sq, hv_def, inner_add_left, inner_add_right, inner_add_right,
      hxx, hyy, real_inner_comm (x : E) (y : E)]
    ring
  set k := cos (dist x y / 2) with hk_def
  have hk2 : k ^ 2 = 1 / 2 + c / 2 := by
    rw [hk_def, cos_sq, hcos]
    congr 3
    ring
  have hk0 : 0 < k := cos_pos_of_mem_Ioo ⟨by linarith, by linarith [hρ'.trans hρ, pi_pos]⟩
  have hvk : ‖v‖ = 2 * k := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [hv2]; nlinarith)
  have hv0 : v ≠ 0 := by
    intro h; rw [h, norm_zero] at hvk; linarith
  refine ⟨AngSphere.normalize v hv0, dist x y / 2, by positivity, by linarith, fun z hz => ?_⟩
  refine dist_le_of_cos_le_inner (by positivity) (by linarith [AngSphere.dist_le_pi x y, pi_pos])
    ?_
  rw [AngSphere.coe_normalize, real_inner_smul_left, hv_def, inner_add_left, hvk, ← hk_def,
    ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  nlinarith [harc z hz]

/-- On the circle, a law whose support has diameter at most `ρ ≤ 2π/3` and contains no regular
triangle has a nonzero mean. -/
theorem sphereMean_ne_zero_of_circle (hE : Module.finrank ℝ E = 2)
    {μ : FiniteProbability (AngSphere E)} {ρ : ℝ} (hρ : ρ ≤ 2 * π / 3)
    (hd : ∀ x ∈ μ.weights.support, ∀ y ∈ μ.weights.support, dist x y ≤ ρ)
    (htri : ∀ x ∈ μ.weights.support, ∀ y ∈ μ.weights.support, ∀ z ∈ μ.weights.support,
      dist x y = 2 * π / 3 → dist y z = 2 * π / 3 → dist x z = 2 * π / 3 → False) :
    sphereMean μ ≠ 0 := by
  obtain ⟨u, h, h0, hh, hu⟩ := exists_cap hE μ.support_nonempty hρ hd htri
  exact sphereMean_ne_zero_of_cap h0 (by linarith [pi_pos]) hu

/-- On the circle, if the support of a law has diameter at most `ρ ≤ 2π/3` and contains no
regular triangle, then the radial projection of its mean is within angle `ρ` of every support
point, and the support together with this point contains no regular triangle. -/
theorem dist_normalize_sphereMean_le_of_circle (hE : Module.finrank ℝ E = 2)
    {μ : FiniteProbability (AngSphere E)} {ρ : ℝ} (hρ : ρ ≤ 2 * π / 3)
    (hd : ∀ x ∈ μ.weights.support, ∀ y ∈ μ.weights.support, dist x y ≤ ρ)
    (htri : ∀ x ∈ μ.weights.support, ∀ y ∈ μ.weights.support, ∀ z ∈ μ.weights.support,
      dist x y = 2 * π / 3 → dist y z = 2 * π / 3 → dist x z = 2 * π / 3 → False)
    (hm : sphereMean μ ≠ 0) [DecidableEq (AngSphere E)] :
    (∀ x ∈ μ.weights.support, dist x (AngSphere.normalize (sphereMean μ) hm) ≤ ρ) ∧
      ∀ τ ⊆ μ.weights.support ∪ {AngSphere.normalize (sphereMean μ) hm},
        ¬ IsRegularTriangle τ := by
  obtain ⟨u, h, h0, hh, hu⟩ := exists_cap hE μ.support_nonempty hρ hd htri
  have hh' : h < π / 2 := by linarith [pi_pos]
  refine ⟨fun x hx => (dist_normalize_sphereMean_le_of_cap h0 hh' hu hm hx).trans hh,
    fun τ hτ => not_isRegularTriangle_of_cap (u := u) h0 hh' fun a ha => ?_⟩
  rcases Finset.mem_union.mp (hτ ha) with ha | ha
  · exact hu a ha
  · rw [Finset.mem_singleton.mp ha]
    exact dist_center_normalize_sphereMean_le h0 hh' hu hm

end Arc

section Homotopy

variable (K : PreAbstractSimplicialComplex (AngSphere E))

theorem continuous_sphereMean_complexThickening [FiniteDimensional ℝ E] :
    Continuous fun μ : ComplexThickening K => sphereMean μ.1 :=
  MetricThickening.continuous_barycenter.comp
    (continuous_toMetricThickening K (r := π) fun _ _ x _ y _ => AngSphere.dist_le_pi x y)

/-- The map `πf : K^m → S`, `μ ↦ f(μ)/‖f(μ)‖`, when the mean of every law of `K^m` is
nonzero. -/
def sphereProjectionOfNeZero [FiniteDimensional ℝ E]
    (hm : ∀ μ : ComplexThickening K, sphereMean μ.1 ≠ 0) : C(ComplexThickening K, AngSphere E) :=
  ⟨fun μ => AngSphere.normalize (sphereMean μ.1) (hm μ), AngSphere.continuous_normalize.comp
    ((continuous_sphereMean_complexThickening K).subtype_mk hm)⟩

open scoped Classical in
/-- `πf` is a homotopy equivalence with homotopy inverse the Dirac embedding, when the mean of
every law `μ` of `K^m` is nonzero and the support of `μ` together with `πf(μ)` is a simplex. -/
def sphereHomotopyEquivOfNeZero [FiniteDimensional ℝ E] (hsing : ∀ x : AngSphere E, {x} ∈ K)
    (hm : ∀ μ : ComplexThickening K, sphereMean μ.1 ≠ 0)
    (hstar : ∀ μ : ComplexThickening K,
      μ.1.weights.support ∪ {AngSphere.normalize (sphereMean μ.1) (hm μ)} ∈ K) :
    ComplexThickening K ≃ₕ AngSphere E := by
  classical
  exact retractionHomotopyEquiv K hsing (sphereProjectionOfNeZero K hm)
    (fun x => by
      ext
      simp [sphereProjectionOfNeZero, ComplexThickening.diracMap, ComplexThickening.dirac,
        sphereMean]) hstar

end Homotopy

/-- **Proposition 5.3** of arXiv:1706.04876 for the circle and `0 < r < 2π/3`, convention `≤`:
the map `πf : VR^m_≤(S¹; r) → S¹` is a homotopy equivalence, with homotopy inverse the Dirac
embedding. -/
theorem proposition_5_3_circle_le (hE : Module.finrank ℝ E = 2) {r : ℝ} (hr0 : 0 < r)
    (hr : r < 2 * π / 3) :
    ∃ e : ComplexThickening (vietorisRipsLe (AngSphere E) r) ≃ₕ AngSphere E,
      (∀ μ, ∃ hm : sphereMean μ.1 ≠ 0, e.toFun μ = AngSphere.normalize (sphereMean μ.1) hm) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLe hr0.le) x := by
  classical
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have htri (μ : ComplexThickening (vietorisRipsLe (AngSphere E) r)) :
      ∀ x ∈ μ.1.weights.support, ∀ y ∈ μ.1.weights.support, ∀ z ∈ μ.1.weights.support,
        dist x y = 2 * π / 3 → dist y z = 2 * π / 3 → dist x z = 2 * π / 3 → False :=
    fun x hx y hy _ _ hxy _ _ => by linarith [μ.2.2 x hx y hy]
  have hm (μ : ComplexThickening (vietorisRipsLe (AngSphere E) r)) : sphereMean μ.1 ≠ 0 :=
    sphereMean_ne_zero_of_circle hE hr.le μ.2.2 (htri μ)
  refine ⟨sphereHomotopyEquivOfNeZero _ (singleton_mem_vietorisRipsLe hr0.le) hm
    (fun μ => ?_), fun μ => ⟨hm μ, rfl⟩, fun _ => rfl⟩
  refine ⟨μ.1.support_nonempty.mono Finset.subset_union_left, ?_⟩
  exact dist_le_of_mem_union_singleton hr0.le μ.2.2
    (dist_normalize_sphereMean_le_of_circle hE hr.le μ.2.2 (htri μ) (hm μ)).1

/-- **Proposition 5.3** of arXiv:1706.04876 for the circle and `0 < r ≤ 2π/3`, convention `<`:
the map `πf : VR^m_<(S¹; r) → S¹` is a homotopy equivalence, with homotopy inverse the Dirac
embedding. For `r = 2π/3` this is the second clause of the proposition. -/
theorem proposition_5_3_circle_lt (hE : Module.finrank ℝ E = 2) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ 2 * π / 3) :
    ∃ e : ComplexThickening (vietorisRipsLt (AngSphere E) r) ≃ₕ AngSphere E,
      (∀ μ, ∃ hm : sphereMean μ.1 ≠ 0, e.toFun μ = AngSphere.normalize (sphereMean μ.1) hm) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLt hr0) x := by
  classical
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hρ (μ : ComplexThickening (vietorisRipsLt (AngSphere E) r)) :
      ∃ ρ < r, ∀ x ∈ μ.1.weights.support, ∀ y ∈ μ.1.weights.support, dist x y ≤ ρ :=
    exists_lt_forall_dist_le μ.1.support_nonempty μ.2.2
  have htri (μ : ComplexThickening (vietorisRipsLt (AngSphere E) r)) :
      ∀ x ∈ μ.1.weights.support, ∀ y ∈ μ.1.weights.support, ∀ z ∈ μ.1.weights.support,
        dist x y = 2 * π / 3 → dist y z = 2 * π / 3 → dist x z = 2 * π / 3 → False :=
    fun x hx y hy _ _ hxy _ _ => by linarith [μ.2.2 x hx y hy]
  have hm (μ : ComplexThickening (vietorisRipsLt (AngSphere E) r)) : sphereMean μ.1 ≠ 0 := by
    obtain ⟨ρ, hρr, hρs⟩ := hρ μ
    exact sphereMean_ne_zero_of_circle hE (hρr.le.trans hr) hρs (htri μ)
  refine ⟨sphereHomotopyEquivOfNeZero _ (singleton_mem_vietorisRipsLt hr0) hm
    (fun μ => ?_), fun μ => ⟨hm μ, rfl⟩, fun _ => rfl⟩
  obtain ⟨ρ, hρr, hρs⟩ := hρ μ
  obtain ⟨x₀, hx₀⟩ := μ.1.support_nonempty
  have hρ0 : 0 ≤ ρ := dist_nonneg.trans (hρs x₀ hx₀ x₀ hx₀)
  refine ⟨μ.1.support_nonempty.mono Finset.subset_union_left, fun x hx y hy => ?_⟩
  exact lt_of_le_of_lt (dist_le_of_mem_union_singleton hρ0 hρs
    (dist_normalize_sphereMean_le_of_circle hE (hρr.le.trans hr) hρs (htri μ) (hm μ)).1
    x hx y hy) hρr

section Critical

/-- The set `W` of Section 5 of arXiv:1706.04876 for the circle: the laws of
`VR^m_≤(S¹; 2π/3)` whose support is a regular triangle, that is, the interior points of the
regular triangles inscribed in `S¹`. -/
def circleW : Set (ComplexThickening (vietorisRipsLe (AngSphere E) (2 * π / 3))) :=
  {μ | IsRegularTriangle μ.1.weights.support}

/-- The faces of `VR_≤(S¹; 2π/3)` that contain no regular triangle. -/
def vietorisRipsLeNoTriangle (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    PreAbstractSimplicialComplex (AngSphere E) where
  faces := {σ | σ ∈ vietorisRipsLe (AngSphere E) (2 * π / 3) ∧ ∀ τ ⊆ σ, ¬ IsRegularTriangle τ}
  isRelLowerSet_faces := fun _ ⟨hσ, ht⟩ =>
    ⟨hσ.1, fun _ hτσ hτ => ⟨((vietorisRipsLe _ _).isRelLowerSet_faces hσ).2 hτσ hτ,
      fun ρ hρ => ht ρ (hρ.trans hτσ)⟩⟩

/-- `VR^m_≤(S¹; 2π/3) ∖ W` is the thickening of the faces containing no regular triangle. -/
def noTriangleHomeomorph (hE : Module.finrank ℝ E = 2) :
    {μ : ComplexThickening (vietorisRipsLe (AngSphere E) (2 * π / 3)) // μ ∉ circleW} ≃ₜ
      ComplexThickening (vietorisRipsLeNoTriangle E) where
  toFun μ := ⟨μ.1.1, μ.1.2, fun τ hτ ht => μ.2 (by
    change IsRegularTriangle _
    rwa [eq_of_isRegularTriangle_subset hE μ.1.2.2 hτ ht])⟩
  invFun μ := ⟨⟨μ.1, μ.2.1⟩, fun h => μ.2.2 _ subset_rfl h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by apply Isometry.continuous; exact Isometry.of_dist_eq fun _ _ => rfl
  continuous_invFun := by apply Isometry.continuous; exact Isometry.of_dist_eq fun _ _ => rfl

/-- **Proposition 5.3** of arXiv:1706.04876 for the circle, third clause: the map
`πf : VR^m_≤(S¹; 2π/3) ∖ W → S¹` is a homotopy equivalence, with homotopy inverse the Dirac
embedding. -/
theorem proposition_5_3_circle_critical (hE : Module.finrank ℝ E = 2) :
    ∃ e : {μ : ComplexThickening (vietorisRipsLe (AngSphere E) (2 * π / 3)) // μ ∉ circleW} ≃ₕ
        AngSphere E,
      (∀ μ, ∃ hm : sphereMean μ.1.1 ≠ 0, e.toFun μ = AngSphere.normalize (sphereMean μ.1.1) hm) ∧
      ∀ x, (e.invFun x).1 =
        ComplexThickening.diracMap
          (singleton_mem_vietorisRipsLe (by positivity : (0 : ℝ) ≤ 2 * π / 3)) x := by
  classical
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hpos : (0 : ℝ) < 2 * π / 3 := by positivity
  have htri (μ : ComplexThickening (vietorisRipsLeNoTriangle E)) :
      ∀ x ∈ μ.1.weights.support, ∀ y ∈ μ.1.weights.support, ∀ z ∈ μ.1.weights.support,
        dist x y = 2 * π / 3 → dist y z = 2 * π / 3 → dist x z = 2 * π / 3 → False := by
    intro x hx y hy z hz hxy hyz hxz
    refine μ.2.2 {x, y, z} (fun a ha => ?_) ((isRegularTriangle_iff _).mpr
      ⟨x, y, z, rfl, hxy, hyz, hxz⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have hm (μ : ComplexThickening (vietorisRipsLeNoTriangle E)) : sphereMean μ.1 ≠ 0 :=
    sphereMean_ne_zero_of_circle hE le_rfl μ.2.1.2 (htri μ)
  have hsing (x : AngSphere E) : ({x} : Finset (AngSphere E)) ∈ vietorisRipsLeNoTriangle E := by
    refine ⟨singleton_mem_vietorisRipsLe hpos.le x, fun τ hτ ht => ?_⟩
    have := (Finset.card_le_card hτ).trans_eq (Finset.card_singleton x)
    rw [ht.1] at this
    omega
  let e₀ := sphereHomotopyEquivOfNeZero _ hsing hm fun μ => by
    obtain ⟨h₁, h₂⟩ := dist_normalize_sphereMean_le_of_circle hE le_rfl μ.2.1.2 (htri μ) (hm μ)
    exact ⟨⟨μ.1.support_nonempty.mono Finset.subset_union_left,
      dist_le_of_mem_union_singleton hpos.le μ.2.1.2 h₁⟩, h₂⟩
  exact ⟨(noTriangleHomeomorph hE).toHomotopyEquiv.trans e₀,
    fun μ => ⟨hm (noTriangleHomeomorph hE μ), rfl⟩,
    fun _ => rfl⟩

end Critical

section ChordalCircle

/-! ### The chordal metric on the circle

For the chordal (Euclidean) metric, `r_1 = √3`, and the chordal scale `c` corresponds to the
angle `2 arcsin(c/2)`, which is `2π/3` for `c = √3`. -/

theorem two_mul_arcsin_sqrt_three : 2 * arcsin (√3 / 2) = 2 * π / 3 := by
  rw [← sin_pi_div_three, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  ring

theorem sqrt_three_le_two : √3 ≤ 2 := by
  rw [sqrt_le_left zero_le_two]; norm_num

/-- For `0 < c < √3`, the geodesic scale `2 arcsin(c/2)` lies in `(0, 2π/3)`. -/
theorem arcsin_scale_mem_circle {c : ℝ} (hc0 : 0 < c) (hc : c < √3) :
    0 < 2 * arcsin (c / 2) ∧ 2 * arcsin (c / 2) < 2 * π / 3 := by
  refine ⟨by have := arcsin_pos.mpr (half_pos hc0); linarith, ?_⟩
  have : arcsin (c / 2) < π / 3 := by
    rw [arcsin_lt_iff_lt_sin' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, sin_pi_div_three]
    linarith
  linarith

/-- For `0 < c ≤ √3`, the geodesic scale `2 arcsin(c/2)` lies in `(0, 2π/3]`. -/
theorem arcsin_scale_mem_circle' {c : ℝ} (hc0 : 0 < c) (hc : c ≤ √3) :
    0 < 2 * arcsin (c / 2) ∧ 2 * arcsin (c / 2) ≤ 2 * π / 3 := by
  refine ⟨by have := arcsin_pos.mpr (half_pos hc0); linarith, ?_⟩
  rw [← two_mul_arcsin_sqrt_three]
  have := arcsin_le_arcsin (show c / 2 ≤ √3 / 2 by linarith)
  linarith

end ChordalCircle

/-- **Proposition 5.3** of arXiv:1706.04876 for the circle with the chordal metric and
`0 < c < √3`, convention `≤`: the map `πf : VR^m_≤(S¹; c) → S¹` is a homotopy equivalence, with
homotopy inverse the Dirac embedding. -/
theorem proposition_5_3_circle_chordal_le (hE : Module.finrank ℝ E = 2) {c : ℝ} (hc0 : 0 < c)
    (hc : c < √3) :
    ∃ e : ComplexThickening (vietorisRipsLe (Metric.sphere (0 : E) 1) c) ≃ₕ
        Metric.sphere (0 : E) 1,
      (∀ μ, ∃ hm : sphereMean (FiniteProbability.map AngSphere.ofSphere μ.1) ≠ 0,
        e.toFun μ = (AngSphere.normalize _ hm).toSphere) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLe hc0.le) x := by
  classical
  have hc2 : c ≤ 2 := hc.le.trans sqrt_three_le_two
  obtain ⟨hr0, hr⟩ := arcsin_scale_mem_circle hc0 hc
  obtain ⟨e₀, h₁, h₂⟩ := proposition_5_3_circle_le hE hr0 hr
  refine exists_chord_homotopyEquiv (fun σ hσ => ?_) (fun τ hτ => ?_) _ _ e₀ h₁ h₂
  · refine ⟨hσ.1.image _, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (chord_le_iff hc0.le hc2 x y).mp (hσ.2 x hx y hy)
  · refine ⟨hτ.1.image _, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (chord_le_iff hc0.le hc2 _ _).mpr (hτ.2 x hx y hy)

/-- **Proposition 5.3** of arXiv:1706.04876 for the circle with the chordal metric and
`0 < c ≤ √3`, convention `<`: the map `πf : VR^m_<(S¹; c) → S¹` is a homotopy equivalence, with
homotopy inverse the Dirac embedding. For `c = √3` this is the second clause of the
proposition. -/
theorem proposition_5_3_circle_chordal_lt (hE : Module.finrank ℝ E = 2) {c : ℝ} (hc0 : 0 < c)
    (hc : c ≤ √3) :
    ∃ e : ComplexThickening (vietorisRipsLt (Metric.sphere (0 : E) 1) c) ≃ₕ
        Metric.sphere (0 : E) 1,
      (∀ μ, ∃ hm : sphereMean (FiniteProbability.map AngSphere.ofSphere μ.1) ≠ 0,
        e.toFun μ = (AngSphere.normalize _ hm).toSphere) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLt hc0) x := by
  classical
  have hc2 : c ≤ 2 := hc.trans sqrt_three_le_two
  obtain ⟨hr0, hr⟩ := arcsin_scale_mem_circle' hc0 hc
  obtain ⟨e₀, h₁, h₂⟩ := proposition_5_3_circle_lt hE hr0 hr
  refine exists_chord_homotopyEquiv (fun σ hσ => ?_) (fun τ hτ => ?_) _ _ e₀ h₁ h₂
  · refine ⟨hσ.1.image _, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (chord_lt_iff hc0.le hc2 x y).mp (hσ.2 x hx y hy)
  · refine ⟨hτ.1.image _, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (chord_lt_iff hc0.le hc2 _ _).mpr (hτ.2 x hx y hy)

open scoped Classical in
/-- A face of `VR_≤(S¹; √3)` for the chordal metric is a face of `VR_≤(S¹; 2π/3)` for the
geodesic metric. -/
theorem image_ofSphere_mem_vietorisRipsLe_sqrt_three :
    ∀ σ ∈ vietorisRipsLe (Metric.sphere (0 : E) 1) √3,
      σ.image AngSphere.ofSphere ∈ vietorisRipsLe (AngSphere E) (2 * π / 3) := by
  intro σ hσ
  refine ⟨hσ.1.image _, ?_⟩
  simp only [Finset.mem_image]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [← two_mul_arcsin_sqrt_three]
  exact (chord_le_iff (sqrt_nonneg 3) sqrt_three_le_two x y).mp (hσ.2 x hx y hy)

open scoped Classical in
/-- A face of `VR_≤(S¹; 2π/3)` for the geodesic metric is a face of `VR_≤(S¹; √3)` for the
chordal metric. -/
theorem image_toSphere_mem_vietorisRipsLe_two_pi_div_three :
    ∀ τ ∈ vietorisRipsLe (AngSphere E) (2 * π / 3),
      τ.image AngSphere.toSphere ∈ vietorisRipsLe (Metric.sphere (0 : E) 1) √3 := by
  intro τ hτ
  refine ⟨hτ.1.image _, ?_⟩
  simp only [Finset.mem_image]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  refine (chord_le_iff (sqrt_nonneg 3) sqrt_three_le_two _ _).mpr ?_
  rw [two_mul_arcsin_sqrt_three]
  exact hτ.2 x hx y hy

open scoped Classical in
/-- The set `W` for the circle with the chordal metric: the laws of `VR^m_≤(S¹; √3)` whose
support is a regular triangle. -/
def circleWChordal : Set (ComplexThickening (vietorisRipsLe (Metric.sphere (0 : E) 1) √3)) :=
  {μ | IsRegularTriangle (μ.1.weights.support.image AngSphere.ofSphere)}

/-- **Proposition 5.3** of arXiv:1706.04876 for the circle with the chordal metric, third
clause: the map `πf : VR^m_≤(S¹; √3) ∖ W → S¹` is a homotopy equivalence, with homotopy inverse
the Dirac embedding. -/
theorem proposition_5_3_circle_chordal_critical (hE : Module.finrank ℝ E = 2) :
    ∃ e : {μ : ComplexThickening (vietorisRipsLe (Metric.sphere (0 : E) 1) √3) //
        μ ∉ circleWChordal} ≃ₕ Metric.sphere (0 : E) 1,
      (∀ μ, ∃ hm : sphereMean (FiniteProbability.map AngSphere.ofSphere μ.1.1) ≠ 0,
        e.toFun μ = (AngSphere.normalize _ hm).toSphere) ∧
      ∀ x, (e.invFun x).1 =
        ComplexThickening.diracMap (singleton_mem_vietorisRipsLe (sqrt_nonneg 3)) x := by
  classical
  let h₀ := (chordAngleHomeomorph (image_ofSphere_mem_vietorisRipsLe_sqrt_three (E := E))
    image_toSphere_mem_vietorisRipsLe_two_pi_div_three).subtype (p := fun μ => μ ∉ circleWChordal)
    (q := fun μ => μ ∉ circleW) fun μ => by
      change ¬ IsRegularTriangle _ ↔ ¬ IsRegularTriangle _
      rw [show (chordAngleHomeomorph (image_ofSphere_mem_vietorisRipsLe_sqrt_three (E := E))
          image_toSphere_mem_vietorisRipsLe_two_pi_div_three μ).1.weights.support =
        μ.1.weights.support.image AngSphere.ofSphere from FiniteProbability.support_map _ _]
  obtain ⟨e₀, h₁, h₂⟩ := proposition_5_3_circle_critical hE
  refine ⟨(h₀.toHomotopyEquiv.trans e₀).trans AngSphere.homeomorph.toHomotopyEquiv,
    fun μ => ?_, fun x => ?_⟩
  · obtain ⟨hm, h⟩ := h₁ (h₀ μ)
    refine ⟨hm, ?_⟩
    change AngSphere.toSphere (e₀.toFun (h₀ μ)) = _
    rw [h]
    rfl
  · apply Subtype.ext
    change FiniteProbability.map AngSphere.toSphere (e₀.invFun (AngSphere.ofSphere x)).1.1 = _
    rw [h₂]
    exact FiniteProbability.map_dirac _ _

end TopComb.CriticalSphere
