import SphericalRips.RipsArea

/-!
# The area of a polar triangle as an angle excess (trigonometric part of the tiling)

Manuscript, §`sec:s2stat`, "An area bound" and the proof of Theorem `thm:cardinal`: the polar
triangle with apex `-x`, two legs of length `arccos a` and apex angle `Δ` has area
`E_a(Δ) = triArea a Δ = 2 arg (1 + ρ e^{iΔ})`. We never use a surface measure. Instead the
tiling clause is proved by discrete Gauss–Bonnet (module `RipsAreaTiling`), and this module
supplies the trigonometric identity behind it: `E_a(Δ)` is the angle excess `Δ + 2β - π` of the
triangle, where the doubled base angle `2β` is the apex angle, at a base vertex `y`, between the
two common tight neighbours of the base vertices `y, z` (the *rhombus* `-x, y, -x', z`).

* `gapOf a t = arccos ((t - a²)/(1 - a²))`: the angle, seen from a point, between two of its tight
  neighbours with inner product `t` (`gapOf_inner`: `t = a² + (1 - a²) cos Δ ↦ Δ`).
* `rhombInner a t = 4a²/(1 + t) - 1`: the inner product of the two common tight neighbours of two
  points with inner product `t` (module `RipsAreaRhombus`).
* `triArea_eq_excess`: `E_a(Δ) = Δ - π + gapOf a (rhombInner a (a² + (1 - a²) cos Δ))` for
  `0 < a < 1`, `Δ ∈ [0, π]`.
-/

noncomputable section

open Real

namespace SphericalRips

/-- The angle `Δ ∈ [0, π]` at a point `x` between two of its tight neighbours with inner product
`t`, i.e. the solution of `t = a² + (1 - a²) cos Δ`. -/
def gapOf (a t : ℝ) : ℝ := arccos ((t - a ^ 2) / (1 - a ^ 2))

/-- The inner product `4a²/(1 + t) - 1` of the two common tight neighbours of two points with
inner product `t` (the rhombus relation; (MW4) is its bound at `t = -a`). -/
def rhombInner (a t : ℝ) : ℝ := 4 * a ^ 2 / (1 + t) - 1

theorem gapOf_inner {a Δ : ℝ} (ha : a ^ 2 < 1) (h0 : 0 ≤ Δ) (hπ : Δ ≤ π) :
    gapOf a (a ^ 2 + (1 - a ^ 2) * cos Δ) = Δ := by
  have h : 1 - a ^ 2 ≠ 0 := by linarith
  unfold gapOf
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h]
  exact arccos_cos h0 hπ

theorem gapOf_nonneg (a t : ℝ) : 0 ≤ gapOf a t := arccos_nonneg _

theorem gapOf_le_pi (a t : ℝ) : gapOf a t ≤ π := arccos_le_pi _

/-- The cosine of the apex angle at a base vertex, as a function of `c = cos Δ`:
`(rhombInner - a²)/(1 - a²) = -((1 + ρ²) c + 2ρ)/(1 + 2ρ c + ρ²)`. -/
theorem rhomb_cos_eq {a c : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hc : -1 ≤ c) :
    (rhombInner a (a ^ 2 + (1 - a ^ 2) * c) - a ^ 2) / (1 - a ^ 2) =
      -((1 + rho a ^ 2) * c + 2 * rho a) / (1 + 2 * rho a * c + rho a ^ 2) := by
  have h1 : 0 < 1 + a := by linarith
  have h2 : 0 < 1 - a := by linarith
  have h3 : 0 < 1 + (a ^ 2 + (1 - a ^ 2) * c) := by
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ 1 - a ^ 2) (by linarith : (0 : ℝ) ≤ c + 1),
      sq_pos_of_pos ha0]
  have h4 : 0 < (1 + a) ^ 2 + 2 * (1 - a) * (1 + a) * c + (1 - a) ^ 2 := by nlinarith
  have h4' : 0 < 1 + 2 * rho a * c + rho a ^ 2 := by
    have : 1 + 2 * rho a * c + rho a ^ 2 =
        ((1 + a) ^ 2 + 2 * (1 - a) * (1 + a) * c + (1 - a) ^ 2) / (1 + a) ^ 2 := by
      unfold rho; field_simp
    rw [this]; positivity
  rw [div_eq_div_iff (by nlinarith) h4'.ne', rhombInner]
  unfold rho
  field_simp
  ring

/-- **The area of a polar triangle is its angle excess** (discrete Gauss–Bonnet, trigonometric
part): for `0 < a < 1` and `0 ≤ Δ ≤ π`,
`E_a(Δ) = Δ - π + gapOf a (rhombInner a (a² + (1 - a²) cos Δ))`. Here `Δ` is the apex angle and
the last term is the sum `2β` of the two (equal) base angles. -/
theorem triArea_eq_excess {a Δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (h0 : 0 ≤ Δ) (hπ : Δ ≤ π) :
    triArea a Δ = Δ - π + gapOf a (rhombInner a (a ^ 2 + (1 - a ^ 2) * cos Δ)) := by
  have hρ0 : 0 < rho a := rho_pos (by linarith) ha1
  have hρ1 : rho a < 1 := rho_lt_one ha0
  have hs0 : 0 ≤ sin Δ := sin_nonneg_of_nonneg_of_le_pi h0 hπ
  have hsc : sin Δ ^ 2 + cos Δ ^ 2 = 1 := sin_sq_add_cos_sq Δ
  have hc1 : -1 ≤ cos Δ := neg_one_le_cos Δ
  have hD : 0 < 1 + rho a * cos Δ := by nlinarith
  have hX := rhomb_cos_eq ha0 ha1 hc1
  unfold gapOf
  rw [hX]
  unfold triArea
  set ρ := rho a
  set c := cos Δ
  set s := sin Δ
  set D := 1 + ρ * c with hDdef
  set t := ρ * s / D with htdef
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hρ0.le hs0) hD.le
  have htD : t * D = ρ * s := by rw [htdef]; field_simp
  set φ := arctan t with hφ
  have hφ0 : 0 ≤ φ := arctan_nonneg.mpr ht0
  have hφ1 : φ < π / 2 := arctan_lt_pi_div_two t
  have hr : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := sq_sqrt (by positivity)
  have hr0 : 0 < √(1 + t ^ 2) := sqrt_pos.mpr (by positivity)
  have hA : cos (2 * φ) * (1 + t ^ 2) = 1 - t ^ 2 := by
    rw [cos_two_mul, hφ, cos_arctan, div_pow, hr]
    field_simp
    ring
  have hB : sin (2 * φ) * (1 + t ^ 2) = 2 * t := by
    rw [sin_two_mul, hφ, sin_arctan, cos_arctan]
    field_simp
    rw [hr]
  set u := cos (2 * φ)
  set v := sin (2 * φ)
  have hM : 0 < 1 + 2 * ρ * c + ρ ^ 2 := by nlinarith
  have hpos : 0 < (1 + t ^ 2) * D ^ 2 := by positivity
  -- `x = 2φ - Δ`: its cosine and the sign of its sine
  have hcosx : cos (2 * φ - Δ) * (1 + 2 * ρ * c + ρ ^ 2) = (1 + ρ ^ 2) * c + 2 * ρ := by
    rw [cos_sub]
    have key : ((u * c + v * s) * (1 + 2 * ρ * c + ρ ^ 2) - ((1 + ρ ^ 2) * c + 2 * ρ)) *
        ((1 + t ^ 2) * D ^ 2) = 0 := by
      linear_combination (2 * D ^ 2 * c ^ 2 * ρ + D ^ 2 * c * ρ ^ 2 + D ^ 2 * c) * hA +
        (2 * D ^ 2 * c * ρ * s + D ^ 2 * ρ ^ 2 * s + D ^ 2 * s) * hB +
        (-2 * D * c ^ 2 * ρ * t - 2 * D * c * ρ ^ 2 * t + 4 * D * c * ρ * s - 2 * D * c * t +
          2 * D * ρ ^ 2 * s - 2 * D * ρ * t + 2 * D * s - 2 * c ^ 2 * ρ ^ 2 * s -
          2 * c * ρ ^ 3 * s - 2 * c * ρ * s - 2 * ρ ^ 2 * s) * htD +
        (4 * D * c * ρ ^ 2 + 2 * D * ρ ^ 3 + 2 * D * ρ - 2 * c ^ 2 * ρ ^ 3 - 2 * c * ρ ^ 4 -
          2 * c * ρ ^ 2 - 2 * ρ ^ 3) * hsc +
        (2 * D * c ^ 2 * ρ - 2 * D * ρ - 2 * c ^ 3 * ρ ^ 2 - 2 * c ^ 2 * ρ ^ 3 +
          2 * c * ρ ^ 2 + 2 * ρ ^ 3) * hDdef
    rcases mul_eq_zero.mp key with h | h
    · linarith
    · exact absurd h hpos.ne'
  have hsinx : sin (2 * φ - Δ) * ((1 + t ^ 2) * D ^ 2) = s * (ρ ^ 2 - 1) := by
    rw [sin_sub]
    linear_combination (-D ^ 2 * s) * hA + (D ^ 2 * c) * hB +
      (2 * D * c + D * s * t + ρ * s ^ 2) * htD + (ρ ^ 2 * s) * hsc +
      (-D * s + c * ρ * s - s) * hDdef
  have hsin_le : sin (2 * φ - Δ) ≤ 0 := by
    have : sin (2 * φ - Δ) * ((1 + t ^ 2) * D ^ 2) ≤ 0 := by
      rw [hsinx]; exact mul_nonpos_of_nonneg_of_nonpos hs0 (by nlinarith)
    by_contra hc'
    push Not at hc'
    linarith [mul_pos hc' hpos]
  have hx0 : 2 * φ - Δ ≤ 0 := by
    by_contra hc'
    push Not at hc'
    have := sin_pos_of_pos_of_lt_pi hc' (by linarith)
    linarith
  have hcos' : -((1 + ρ ^ 2) * c + 2 * ρ) / (1 + 2 * ρ * c + ρ ^ 2) =
      cos (2 * φ - Δ + π) := by
    rw [cos_add_pi, ← hcosx]
    field_simp
  rw [hcos', arccos_cos (by linarith) (by linarith)]
  ring

end SphericalRips
