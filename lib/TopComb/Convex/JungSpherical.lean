module

public import TopComb.Convex.JungExtension
public import TopComb.Discontinuity.AngularSphere
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Jung's theorem on the sphere

Let `S` be a compact set in the sphere `Sⁿ` with the angular metric, `D` its diameter and `R` its
circumradius, the radius of a smallest ball that contains `S`. No hemisphere has to contain `S`, so
`R` can be any number in `[0, π]`. B. V. Dekster (*The Jung theorem for spherical and hyperbolic
spaces*, Acta Math. Hungar. 67 (1995), 315–331, Theorem 2) proves

`D ≥ ψₙ(R) = 2 arcsin(√((n + 1)/(2n)) sin R)`,

and for `D < ψₙ₋₁(R)` finds `n + 1` points of `S` on the boundary of the ball whose directions from
the center do not fit into a closed hemisphere, with pairwise distances between
`θₙ(R, D) = 2 arcsin((sin R / 2) λₙ(2 sin(D/2) / sin R))` and `D`. The function `λₙ` is
`TopComb.Jung.shortEdge`.

The sphere is the unit sphere `TopComb.Discontinuity.AngSphere E` of a Euclidean space `E` of
dimension `n + 1`. A ball of radius `R` that contains `S` is a ball around a circumcenter `c`. A
closed hemisphere of directions at `c` is given by a vector `u ≠ 0` orthogonal to `c`.

## Main results

* `TopComb.Jung.two_mul_arcsin_le_diam`: the inequality `ψₙ(R) ≤ D`.
* `TopComb.Jung.exists_simplex_of_diam_lt_arcsin`: the `n + 1` points for `D < ψₙ₋₁(R)`.
* `TopComb.Jung.exists_equidistant_of_diam_eq_arcsin`: for `D = ψₙ(R)` they are equidistant.
* `TopComb.Jung.exists_sphere_circumradius_eq_diam_eq`: for `0 < R ≤ π/2` the bounds are attained.
-/

@[expose] public section

open Bornology Metric Set Finset Module Real
open TopComb.Discontinuity (AngSphere)
open scoped InnerProductSpace RealInnerProductSpace

namespace TopComb.Jung

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inner product of two unit vectors is the cosine of their angular distance. -/
theorem inner_eq_cos_dist (x y : AngSphere E) : ⟪(x : E), y⟫ = cos (dist x y) := by
  have h := abs_real_inner_le_norm (x : E) y
  rw [x.coe_norm, y.coe_norm, mul_one, abs_le] at h
  rw [AngSphere.dist_eq_arccos, cos_arccos h.1 h.2]

/-- The chord `2 sin(d/2)` of two unit vectors at angular distance `d`, squared. -/
theorem two_mul_sin_dist_half_sq (x y : AngSphere E) :
    (2 * sin (dist x y / 2)) ^ 2 = 2 - 2 * ⟪(x : E), y⟫ := by
  rw [inner_eq_cos_dist, mul_pow, sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]
  ring

theorem radiusAt_le_pi (S : Set (AngSphere E)) (c : AngSphere E) : radiusAt S c ≤ π :=
  radiusAt_le pi_pos.le fun x _ ↦ x.dist_le_pi c

private theorem circumradius_le_pi {S : Set (AngSphere E)} {c : AngSphere E}
    (hc : IsCircumcenter S c) : circumradius S ≤ π :=
  hc.symm.trans_le (radiusAt_le_pi S c)

variable [FiniteDimensional ℝ E]

/-- Let `c` be a circumcenter of a compact set `S` in the sphere and `R` the circumradius. The point
`(cos R) c` lies in the convex hull of the points of `S` at distance `R` from `c`. -/
theorem cos_smul_mem_convexHull {S : Set (AngSphere E)} (hS : IsCompact S) {c : AngSphere E}
    (hc : IsCircumcenter S c) (hR : 0 < circumradius S) :
    cos (circumradius S) • (c : E) ∈
      convexHull ℝ ((fun x : AngSphere E ↦ (x : E)) '' {x ∈ S | dist x c = circumradius S}) := by
  set R := circumradius S with hRdef
  have hRπ : R ≤ π := circumradius_le_pi hc
  set F := {x ∈ S | dist x c = R}
  have hF : IsCompact F := hS.inter_right (isClosed_eq (continuous_id.dist continuous_const)
    continuous_const)
  by_contra h0
  obtain ⟨φ, s, hφp, hφ⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((hF.image AngSphere.continuous_coe).convexHull (𝕜 := ℝ)).isClosed h0
  let u₀ := (InnerProductSpace.toDual ℝ E).symm φ
  have hu₀ (x : E) : ⟪u₀, x⟫ = φ x := InnerProductSpace.toDual_symm_apply
  -- the component of `u₀` orthogonal to `c`
  let u := u₀ - ⟪u₀, (c : E)⟫ • (c : E)
  have hcc : ⟪(c : E), c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, c.coe_norm, one_pow]
  have huc : ⟪(c : E), u⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hcc, real_inner_comm]; ring
  have hle (x : AngSphere E) (hx : x ∈ S) : dist x c ≤ R :=
    (dist_le_radiusAt hS.isBounded hx c).trans_eq hc
  obtain ⟨t, ht0, -, ht⟩ := exists_pos_forall_lt_add_mul hS (f := fun x ↦ ⟪(c : E), x⟫)
    (g := fun x ↦ ⟪u, (x : E)⟫) (h := cos R)
    (continuous_const.inner AngSphere.continuous_coe).continuousOn
    (continuous_const.inner AngSphere.continuous_coe).continuousOn
    (fun x hx ↦ by
      rw [real_inner_comm, inner_eq_cos_dist]
      exact cos_le_cos_of_nonneg_of_le_pi dist_nonneg hRπ (hle x hx))
    (fun x hx hxR ↦ by
      have hxc : dist x c = R := by
        rw [real_inner_comm, inner_eq_cos_dist] at hxR
        exact injOn_cos ⟨dist_nonneg, x.dist_le_pi c⟩ ⟨hR.le, hRπ⟩ hxR
      have h1 := hφ x (subset_convexHull ℝ _ ⟨x, ⟨hx, hxc⟩, rfl⟩)
      have h2 : φ (cos R • (c : E)) = cos R * ⟪u₀, (c : E)⟫ := by rw [hu₀]; simp
      rw [h2] at hφp
      change 0 < ⟪u, (x : E)⟫
      rw [inner_sub_left, real_inner_smul_left, hxR, hu₀]
      linarith)
    (‖u‖ ^ 2 / 2)
  -- the point `c + t u`, normalized, is the center of a smaller ball
  let v := (c : E) + t • u
  have hv : ‖v‖ ^ 2 = 1 + t ^ 2 * ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, hcc,
      huc, real_inner_comm, huc, real_inner_self_eq_norm_sq]
    ring
  have hv1 : 1 ≤ ‖v‖ := by nlinarith [norm_nonneg v, mul_nonneg (sq_nonneg t) (sq_nonneg ‖u‖)]
  have hv2 : ‖v‖ ≤ 1 + t ^ 2 * ‖u‖ ^ 2 / 2 := by nlinarith [norm_nonneg v]
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  let c' := AngSphere.normalize v hv0
  have hlt : radiusAt S c' < R := by
    refine radiusAt_lt hS hR fun x hx ↦ ?_
    by_contra! h
    have h1 := cos_le_cos_of_nonneg_of_le_pi hR.le (x.dist_le_pi c') h
    rw [← inner_eq_cos_dist, real_inner_comm, AngSphere.coe_normalize, real_inner_smul_left,
      inv_mul_le_iff₀ (by linarith), inner_add_left, real_inner_smul_left] at h1
    have h2 := ht x hx
    have h3 : ‖v‖ * cos R ≤ cos R + t ^ 2 * ‖u‖ ^ 2 / 2 := by
      nlinarith [cos_le_one R, neg_one_le_cos R]
    linarith
  exact absurd (circumradius_le_radiusAt S c') (not_le.2 hlt)

/-- The bilinear form that measures directions at the center of a ball of radius `R`. -/
private noncomputable def dirForm (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := (r ^ 2)⁻¹ • (innerₗ E)

omit [FiniteDimensional ℝ E] in
private theorem dirForm_apply (r : ℝ) (x y : E) : dirForm E r x y = (r ^ 2)⁻¹ * ⟪x, y⟫ := rfl

omit [FiniteDimensional ℝ E] in
private theorem dirForm_sub {R : ℝ} (hR : sin R ≠ 0) {c x y : AngSphere E} (hx : dist x c = R)
    (hy : dist y c = R) :
    (2 * sin (dist x y / 2) / sin R) ^ 2 =
      2 - 2 * dirForm E (sin R) (x - cos R • (c : E)) (y - cos R • (c : E)) := by
  have hcc : ⟪(c : E), c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, c.coe_norm, one_pow]
  have hx' : ⟪(x : E), c⟫ = cos R := by rw [inner_eq_cos_dist, hx]
  have hy' : ⟪(c : E), y⟫ = cos R := by rw [real_inner_comm, inner_eq_cos_dist, hy]
  rw [dirForm_apply, div_pow, two_mul_sin_dist_half_sq, inner_sub_left, inner_sub_right,
    inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, hx', hy', hcc]
  field_simp
  rw [sin_sq]
  ring

omit [FiniteDimensional ℝ E] in
private theorem dirForm_self {R : ℝ} (hR : sin R ≠ 0) {c x : AngSphere E} (hx : dist x c = R) :
    dirForm E (sin R) (x - cos R • (c : E)) (x - cos R • (c : E)) = 1 := by
  have h := dirForm_sub hR hx hx
  rw [dist_self, zero_div, sin_zero, mul_zero, zero_div] at h
  linarith

private theorem card_le_of_dist_eq {n : ℕ} (hE : finrank ℝ E = n + 1) {S : Set (AngSphere E)}
    {c : AngSphere E} {R : ℝ} (ι : Type u) [Fintype ι] (z : ι → E)
    (hz : ∀ i, z i ∈ (fun x : AngSphere E ↦ (x : E)) '' {x ∈ S | dist x c = R})
    (hai : AffineIndependent ℝ z) : Fintype.card ι ≤ n + 1 := by
  refine card_le_of_affineIndependent_of_apply_eq hE (φ := innerₗ E (c : E)) (h := cos R)
    (fun h ↦ ?_) (fun i ↦ ?_) hai
  · have h1 := LinearMap.congr_fun h (c : E)
    rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq, c.coe_norm] at h1
    norm_num at h1
  · obtain ⟨x, hx, hxz⟩ := hz i
    rw [innerₗ_apply_apply, ← hxz, real_inner_comm, inner_eq_cos_dist, hx.2]

/-- **Jung's theorem on the sphere** (B. V. Dekster, *The Jung theorem for spherical and hyperbolic
spaces* (1995), Theorem 2 (i)). A compact set `S` in `Sⁿ`, `n ≥ 1`, of circumradius `R` has diameter
at least `2 arcsin(√((n + 1)/(2n)) sin R)`. -/
theorem two_mul_arcsin_le_diam {n : ℕ} (hn : 1 ≤ n) (hE : finrank ℝ E = n + 1)
    {S : Set (AngSphere E)} (hS : IsCompact S) :
    2 * arcsin (√((n + 1) / (2 * n)) * sin (circumradius S)) ≤ diam S := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have : Nonempty (AngSphere E) := ⟨.normalize v hv⟩
  obtain ⟨c, hc⟩ := exists_isCircumcenter hS.isBounded
  set R := circumradius S with hRdef
  have hRπ : R ≤ π := circumradius_le_pi hc
  have hs0 : 0 ≤ sin R := sin_nonneg_of_nonneg_of_le_pi (circumradius_nonneg S) hRπ
  rcases hs0.eq_or_lt with hs | hs
  · rw [← hs, mul_zero, arcsin_zero, mul_zero]; exact diam_nonneg
  have hR : 0 < R := (circumradius_nonneg S).lt_of_ne fun h ↦ by
    rw [hRdef, ← h, sin_zero] at hs; exact lt_irrefl _ hs
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ := exists_bilin_le_neg_one_div hn
    (card_le_of_dist_eq hE) (β := dirForm E (sin R))
    (by rintro _ ⟨x, hx, rfl⟩; exact dirForm_self hs.ne' hx.2) (cos_smul_mem_convexHull hS hc hR)
  have hd := dirForm_sub hs.ne' hx.2 hy.2
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd0 : 0 ≤ dist x y / 2 := by positivity
  have hd1 : dist x y / 2 ≤ π / 2 := by linarith [x.dist_le_pi y]
  have hsd : 0 ≤ sin (dist x y / 2) := sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith)
  have h1 : √((n + 1) / (2 * n)) * sin R ≤ sin (dist x y / 2) := by
    refine le_of_sq_le_sq ?_ hsd
    rw [mul_pow, sq_sqrt (by positivity)]
    have h2 : 2 + 2 / (n : ℝ) ≤ (2 * sin (dist x y / 2) / sin R) ^ 2 := by
      rw [hd]
      have : -1 / (n : ℝ) = -(1 / n) := by ring
      have h3 : 2 / (n : ℝ) = 2 * (1 / n) := by ring
      linarith
    rw [div_pow, le_div_iff₀ (by positivity)] at h2
    have h3 : (n + 1) / (2 * (n : ℝ)) = (2 + 2 / n) / 4 := by field_simp; ring
    rw [h3]
    linarith
  have h2 := (arcsin_le_arcsin h1).trans_eq (arcsin_sin (by linarith) hd1)
  linarith [dist_le_diam_of_mem hS.isBounded hx.1 hy.1]

/-- **Dekster's theorem on the sphere** (B. V. Dekster, *The Jung theorem for spherical and
hyperbolic spaces* (1995), Theorem 2 (ii)). Let `S` be a compact set in `Sⁿ`, `n ≥ 2`, of diameter
`D` and circumradius `R`, and let `c` be the center of a ball of radius `R` that contains `S`. If
`D < 2 arcsin(√(n/(2(n - 1))) sin R)`, then `S` contains `n + 1` points `z i` at distance `R` from
`c` such that no closed hemisphere of directions at `c` contains all directions to them, and their
pairwise distances lie between `2 arcsin((sin R / 2) λₙ(2 sin(D/2) / sin R))` and `D`. -/
theorem exists_simplex_of_diam_lt_arcsin {n : ℕ} (hn : 2 ≤ n) (hE : finrank ℝ E = n + 1)
    {S : Set (AngSphere E)} (hS : IsCompact S) {c : AngSphere E} (hc : IsCircumcenter S c)
    (hD : diam S < 2 * arcsin (√(n / (2 * (n - 1))) * sin (circumradius S))) :
    ∃ z : Fin (n + 1) → AngSphere E, Function.Injective z ∧ (∀ i, z i ∈ S) ∧
      (∀ i, dist (z i) c = circumradius S) ∧
      (∀ u : E, u ≠ 0 → ⟪u, (c : E)⟫ = 0 → ∃ i, 0 < ⟪u, (z i : E)⟫) ∧
      ∀ i j, i ≠ j →
        2 * arcsin (sin (circumradius S) / 2 *
          shortEdge n (2 * sin (diam S / 2) / sin (circumradius S))) ≤ dist (z i) (z j) ∧
        dist (z i) (z j) ≤ diam S := by
  set R := circumradius S with hRdef
  set D := diam S
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hRπ : R ≤ π := circumradius_le_pi hc
  have hD0 : 0 ≤ D := diam_nonneg
  have hD2 : D / 2 < arcsin (√(n / (2 * (n - 1))) * sin R) := by linarith
  have hDπ : D / 2 < π / 2 := hD2.trans_le (arcsin_le_pi_div_two _)
  have hsD : sin (D / 2) < √(n / (2 * (n - 1))) * sin R :=
    (lt_arcsin_iff_sin_lt' ⟨by linarith, hDπ⟩).1 hD2
  have hsD0 : 0 ≤ sin (D / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs : 0 < sin R := pos_of_mul_pos_right (hsD0.trans_lt hsD) (sqrt_nonneg _)
  have hR : 0 < R := (circumradius_nonneg S).lt_of_ne fun h ↦ by
    rw [hRdef, ← h, sin_zero] at hs; exact lt_irrefl _ hs
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    refine hR.ne' (le_antisymm ?_ hR.le)
    rw [hRdef, h]
    exact (circumradius_le_radiusAt _ c).trans (radiusAt_le le_rfl (by simp))
  have hD0' : 0 < D := hR.trans_le (circumradius_le_diam hS.isBounded hne)
  have hsD0' : 0 < sin (D / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hD' : (n - 1) * (2 * sin (D / 2) / sin R) ^ 2 < 2 * n := by
    have h1 := pow_lt_pow_left₀ hsD hsD0 two_ne_zero
    rw [mul_pow, sq_sqrt (div_nonneg (by linarith) (by linarith)), div_mul_eq_mul_div,
      lt_div_iff₀ (by linarith)] at h1
    rw [div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  -- distances in terms of chords
  have hmono {x y : AngSphere E} (hx : x ∈ S) (hy : y ∈ S) :
      (2 * sin (dist x y / 2) / sin R) ^ 2 ≤ (2 * sin (D / 2) / sin R) ^ 2 := by
    have h1 : dist x y ≤ D := dist_le_diam_of_mem hS.isBounded hx hy
    have h2 : 0 ≤ sin (dist x y / 2) := sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by linarith [x.dist_le_pi y, pi_pos])
    have h3 : sin (dist x y / 2) ≤ sin (D / 2) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [dist_nonneg (x := x) (y := y), pi_pos])
        hDπ.le (by linarith)
    gcongr
  obtain ⟨z, w, hzT, hai, hw, hw1, hsum, hedge⟩ := exists_simplex_of_neg_le_bilin (n := n)
    (β := dirForm E (sin R)) (a := (2 * sin (D / 2) / sin R) ^ 2 / 2 - 1)
    (fun x y ↦ by rw [dirForm_apply, dirForm_apply, real_inner_comm]) (card_le_of_dist_eq hE)
    (by rintro _ ⟨x, hx, rfl⟩; exact dirForm_self hs.ne' hx.2)
    (cos_smul_mem_convexHull hS hc hR)
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have h1 := dirForm_sub hs.ne' hx.2 hy.2
      have h2 := hmono hx.1 hy.1
      linarith)
    (by linarith)
  choose z' hz' hzz' using hzT
  have hcc : ⟪(c : E), c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, c.coe_norm, one_pow]
  refine ⟨z', fun i j hij ↦ hai.injective ?_, fun i ↦ (hz' i).1, fun i ↦ (hz' i).2,
    fun u hu huc ↦ ?_, fun i j hij ↦ ⟨?_, dist_le_diam_of_mem hS.isBounded (hz' i).1 (hz' j).1⟩⟩
  · rw [← hzz' i, ← hzz' j, hij]
  · by_contra! h
    have hφ : innerₗ E (c : E) ≠ 0 := fun h ↦ by
      have h1 := LinearMap.congr_fun h (c : E)
      rw [innerₗ_apply_apply, hcc] at h1
      norm_num at h1
    have h1 := apply_eq_zero_of_forall_apply_le hE (φ := innerₗ E (c : E)) (ψ := innerₗ E u) hφ
      (h := cos R) (z := z) (w := w) (p := cos R • (c : E))
      (fun i ↦ by
        rw [innerₗ_apply_apply, ← hzz' i, real_inner_comm, inner_eq_cos_dist, (hz' i).2])
      hai hw hw1 hsum
      (fun i ↦ by
        rw [innerₗ_apply_apply, innerₗ_apply_apply, real_inner_smul_right, huc, mul_zero, ← hzz' i]
        exact h i)
      (u := u) (by rw [innerₗ_apply_apply, real_inner_comm, huc])
    rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq] at h1
    exact hu (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))
  · have hd0 : 0 ≤ dist (z' i) (z' j) / 2 := by positivity
    have hd1 : dist (z' i) (z' j) / 2 ≤ π / 2 := by linarith [(z' i).dist_le_pi (z' j)]
    have hsd : 0 ≤ sin (dist (z' i) (z' j) / 2) :=
      sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith [pi_pos])
    have h1 := shortEdge_le (n := n) (D := 2 * sin (D / 2) / sin R)
      (ℓ := 2 * sin (dist (z' i) (z' j) / 2) / sin R) (by positivity) (by positivity)
      (sub_two_mul_lt_two (by omega) (by positivity) hD')
      (dirForm_sub hs.ne' (hz' i).2 (hz' j).2) (by
        have h2 := hedge i j hij
        rwa [← hzz' i, ← hzz' j] at h2)
    have h2 : sin R / 2 * shortEdge n (2 * sin (D / 2) / sin R) ≤
        sin (dist (z' i) (z' j) / 2) := by
      rw [le_div_iff₀ hs] at h1
      linarith
    have h3 := (arcsin_le_arcsin h2).trans_eq (arcsin_sin (by linarith) hd1)
    linarith

/-- **The equality case** (B. V. Dekster, *The Jung theorem for spherical and hyperbolic spaces*
(1995), Theorem 2 (ii), formula (1.10)). If a compact set `S` in `Sⁿ`, `n ≥ 2`, of circumradius
`R ∈ (0, π)` has the least possible diameter `D = 2 arcsin(√((n + 1)/(2n)) sin R)`, then it contains
`n + 1` points at distance `R` from the circumcenter with all pairwise distances equal to `D`. -/
theorem exists_equidistant_of_diam_eq_arcsin {n : ℕ} (hn : 2 ≤ n) (hE : finrank ℝ E = n + 1)
    {S : Set (AngSphere E)} (hS : IsCompact S) {c : AngSphere E} (hc : IsCircumcenter S c)
    (hR : 0 < sin (circumradius S))
    (hD : diam S = 2 * arcsin (√((n + 1) / (2 * n)) * sin (circumradius S))) :
    ∃ z : Fin (n + 1) → AngSphere E, (∀ i, z i ∈ S) ∧ (∀ i, dist (z i) c = circumradius S) ∧
      ∀ i j, i ≠ j → dist (z i) (z j) = diam S := by
  set s := sin (circumradius S)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlt : ((n : ℝ) + 1) / (2 * n) < n / (2 * (n - 1)) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hs1 : √(n / (2 * ((n : ℝ) - 1))) * s ≤ 1 := by
    refine (mul_le_mul (Real.sqrt_le_one.2 ?_) (sin_le_one _) hR.le zero_le_one).trans_eq
      (one_mul 1)
    rw [div_le_one (by linarith)]; linarith
  have hlt' : √((n + 1) / (2 * n)) * s < √(n / (2 * ((n : ℝ) - 1))) * s :=
    mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (by positivity) hlt) hR
  have hs0 : 0 ≤ √(((n : ℝ) + 1) / (2 * n)) * s := by positivity
  obtain ⟨z, -, h1, h2, -, h3⟩ := exists_simplex_of_diam_lt_arcsin hn hE hS hc (by
    rw [hD]
    exact mul_lt_mul_of_pos_left
      (strictMonoOn_arcsin ⟨by linarith, by linarith⟩ ⟨by linarith, hs1⟩ hlt') two_pos)
  refine ⟨z, h1, h2, fun i j hij ↦ le_antisymm (h3 i j hij).2 (le_of_eq_of_le ?_ (h3 i j hij).1)⟩
  have h4 : sin (diam S / 2) = √((n + 1) / (2 * n)) * s := by
    rw [hD, mul_div_cancel_left₀ _ two_ne_zero, sin_arcsin (by linarith) (by linarith)]
  rw [shortEdge_of_mul_sq_eq (by omega)]
  · rw [show s / 2 * (2 * sin (diam S / 2) / s) = sin (diam S / 2) by field_simp, h4, ← hD]
  · rw [h4, show 2 * (√(((n : ℝ) + 1) / (2 * n)) * s) / s = 2 * √((n + 1) / (2 * n)) by
      field_simp, mul_pow, sq_sqrt (by positivity)]
    field_simp

/-! ### Sharpness -/

omit [FiniteDimensional ℝ E] in
/-- **The bounds are attained for `R ≤ π/2`** (B. V. Dekster, *The Jung theorem for spherical and
hyperbolic spaces* (1995), Remarks 1 and 2). For `n ≥ 2`, `0 < R ≤ π/2` and
`2 arcsin(√((n + 1)/(2n)) sin R) ≤ D < 2 arcsin(√(n/(2(n - 1))) sin R)` the sphere `Sⁿ` contains a
set of `n + 1` points of circumradius `R` and diameter `D`, two of which have distance
`2 arcsin((sin R / 2) λₙ(2 sin(D/2) / sin R))`. -/
theorem exists_sphere_circumradius_eq_diam_eq {n : ℕ} (hn : 2 ≤ n) (hE : finrank ℝ E = n + 1)
    {R D : ℝ} (hR0 : 0 < R) (hR : R ≤ π / 2)
    (hD1 : 2 * arcsin (√((n + 1) / (2 * n)) * sin R) ≤ D)
    (hD2 : D < 2 * arcsin (√(n / (2 * (n - 1))) * sin R)) :
    ∃ z : Fin (n + 1) → AngSphere E, circumradius (range z) = R ∧ diam (range z) = D ∧
      ∃ i₀ i₁, i₀ ≠ i₁ ∧
        dist (z i₀) (z i₁) = 2 * arcsin (sin R / 2 * shortEdge n (2 * sin (D / 2) / sin R)) := by
  have hπ := pi_pos
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < sin R := sin_pos_of_pos_of_lt_pi hR0 (by linarith)
  have hcR : 0 ≤ cos R := cos_nonneg_of_mem_Icc ⟨by linarith, hR⟩
  have hD2' : D / 2 < arcsin (√(n / (2 * (n - 1))) * sin R) := by linarith
  have hDπ : D / 2 < π / 2 := hD2'.trans_le (arcsin_le_pi_div_two _)
  have hD0 : 0 < D := lt_of_lt_of_le (mul_pos two_pos (arcsin_pos.2 (by positivity))) hD1
  have hsD : 0 < sin (D / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1 : √((n + 1) / (2 * n)) * sin R ≤ sin (D / 2) :=
    (arcsin_le_iff_le_sin' ⟨by linarith, hDπ⟩).1 (by linarith)
  have h2 : sin (D / 2) < √(n / (2 * (n - 1))) * sin R :=
    (lt_arcsin_iff_sin_lt' ⟨by linarith, hDπ⟩).1 hD2'
  -- a point `c` of the sphere and its orthogonal complement
  have : Fact (finrank ℝ E = n + 1) := ⟨hE⟩
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let c : AngSphere E := .normalize v₀ hv₀
  have hcc : ⟪(c : E), c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, c.coe_norm, one_pow]
  let F := (ℝ ∙ (c : E))ᗮ
  have hF : finrank ℝ F = n := Submodule.finrank_orthogonal_span_singleton c.coe_ne_zero
  obtain ⟨v, w, hw, hw1, hsum, hunit, hle, i₀, i₁, h01, hd, hother⟩ :=
    exists_simplex_edge_eq_shortEdge (E := F) hn hF (D := 2 * sin (D / 2) / sin R) (by positivity)
      (by
        have h3 := pow_le_pow_left₀ (by positivity) h1 2
        rw [mul_pow, sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h3
        rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
        linarith)
      (by
        have h3 := pow_lt_pow_left₀ h2 hsD.le two_ne_zero
        rw [mul_pow, sq_sqrt (div_nonneg (by linarith) (by linarith)), div_mul_eq_mul_div,
          lt_div_iff₀ (by linarith)] at h3
        rw [div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)]
        linarith)
  have hcv (i) : ⟪(c : E), v i⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (v i).2
  have hzz (i j) : ⟪cos R • (c : E) + sin R • (v i : E), cos R • (c : E) + sin R • (v j : E)⟫ =
      cos R ^ 2 + sin R ^ 2 * ⟪v i, v j⟫ := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hcc, hcv,
      real_inner_comm, hcv, Submodule.coe_inner]
    ring
  let z : Fin (n + 1) → AngSphere E := fun i ↦ ⟨cos R • (c : E) + sin R • (v i : E), by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      ← real_inner_self_eq_norm_sq, hzz, real_inner_self_eq_norm_sq, hunit]
    rw [one_pow, mul_one, cos_sq_add_sin_sq]⟩
  -- the angular distance in terms of the distance in the orthogonal complement
  have hdist (i j) : dist (z i) (z j) = 2 * arcsin (sin R / 2 * dist (v i) (v j)) := by
    have hd0 : 0 ≤ dist (z i) (z j) / 2 := by positivity
    have hd1 : dist (z i) (z j) / 2 ≤ π / 2 := by linarith [(z i).dist_le_pi (z j)]
    have h3 : 0 ≤ sin (dist (z i) (z j) / 2) := sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith)
    have h4 : 2 * sin (dist (z i) (z j) / 2) = sin R * dist (v i) (v j) := by
      rw [← sq_eq_sq₀ (by positivity) (by positivity), two_mul_sin_dist_half_sq, mul_pow,
        dist_eq_norm, norm_sub_sq_real, hunit, hunit]
      change 2 - 2 * ⟪cos R • (c : E) + sin R • (v i : E), cos R • (c : E) + sin R • (v j : E)⟫ = _
      rw [hzz, cos_sq']
      ring
    rw [show sin R / 2 * dist (v i) (v j) = sin (dist (z i) (z j) / 2) by linarith,
      arcsin_sin (by linarith) hd1]
    ring
  have hfin : (range z).Finite := finite_range z
  have hDeq : 2 * arcsin (sin R / 2 * (2 * sin (D / 2) / sin R)) = D := by
    rw [show sin R / 2 * (2 * sin (D / 2) / sin R) = sin (D / 2) by field_simp,
      arcsin_sin (by linarith) hDπ.le]
    ring
  refine ⟨z, le_antisymm ?_ ?_, le_antisymm ?_ ?_, i₀, i₁, h01, by rw [hdist, hd]⟩
  · refine (circumradius_le_radiusAt _ c).trans (radiusAt_le hR0.le ?_)
    rintro _ ⟨i, rfl⟩
    rw [AngSphere.dist_eq_arccos]
    refine (arccos_le_arccos ?_).trans_eq (arccos_cos hR0.le (by linarith))
    change cos R ≤ ⟪cos R • (c : E) + sin R • (v i : E), (c : E)⟫
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hcc, real_inner_comm, hcv]
    linarith
  · have : Nonempty (AngSphere E) := ⟨c⟩
    refine le_ciInf fun c' ↦ ?_
    obtain ⟨i, hi⟩ : ∃ i, ⟪(z i : E), c'⟫ ≤ cos R := by
      by_contra! h
      have h3 : ∑ i, w i * ⟪(z i : E), c'⟫ = cos R * ⟪(c : E), c'⟫ := by
        have h4 (i) : w i * ⟪(z i : E), c'⟫ =
            w i * (cos R * ⟪(c : E), c'⟫) + sin R * ⟪((w i • v i : F) : E), (c' : E)⟫ := by
          change w i * ⟪cos R • (c : E) + sin R • (v i : E), (c' : E)⟫ = _
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, Submodule.coe_smul,
            real_inner_smul_left]
          ring
        rw [Finset.sum_congr rfl fun i _ ↦ h4 i, Finset.sum_add_distrib, ← Finset.sum_mul, hw1,
          ← Finset.mul_sum, ← sum_inner, ← Submodule.coe_sum, hsum]
        simp
      have h5 : ⟪(c : E), c'⟫ ≤ 1 := by rw [inner_eq_cos_dist]; exact cos_le_one _
      have h6 : ∑ i, w i * cos R < ∑ i, w i * ⟪(z i : E), c'⟫ :=
        Finset.sum_lt_sum_of_nonempty univ_nonempty fun i _ ↦ mul_lt_mul_of_pos_left (h i) (hw i)
      rw [← Finset.sum_mul, hw1, h3] at h6
      nlinarith
    refine le_trans ?_ (dist_le_radiusAt hfin.isBounded ⟨i, rfl⟩ c')
    rw [AngSphere.dist_eq_arccos]
    exact (arccos_cos hR0.le (by linarith)).symm.trans_le (arccos_le_arccos hi)
  · refine diam_le_of_forall_dist_le hD0.le ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hdist, ← hDeq]
    have h3 : dist (v i) (v j) ≤ 2 * sin (D / 2) / sin R := by
      by_cases hij : i = j
      · rw [hij, dist_self]; positivity
      by_cases hs : s(i, j) = s(i₀, i₁)
      · rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hd.trans_le hle
        · exact (dist_comm _ _).trans_le (hd.trans_le hle)
      · exact (hother i j hij hs).le
    exact mul_le_mul_of_nonneg_left
      (arcsin_le_arcsin (mul_le_mul_of_nonneg_left h3 (by positivity))) zero_le_two
  · obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), k ∉ ({i₀, i₁} : Finset (Fin (n + 1))) := by
      by_contra! h
      have h3 := Finset.card_le_card fun k (_ : k ∈ Finset.univ) ↦ h k
      have h4 := Finset.card_le_two (a := i₀) (b := i₁)
      rw [Finset.card_univ, Fintype.card_fin] at h3
      omega
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have h3 : dist (v k) (v i₀) = 2 * sin (D / 2) / sin R := hother k i₀ hk.1 fun h ↦ by
      rcases Sym2.eq_iff.1 h with h | h
      · exact hk.1 h.1
      · exact hk.2 h.1
    rw [← h3, ← hdist] at hDeq
    exact hDeq.symm.trans_le (dist_le_diam_of_mem hfin.isBounded ⟨k, rfl⟩ ⟨i₀, rfl⟩)

end TopComb.Jung
