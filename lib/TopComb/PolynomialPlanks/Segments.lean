module

public import TopComb.PolynomialPlanks.Sphere
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Spherical segments that cover the sphere

A spherical segment of width `2δ` on the unit sphere of a Euclidean space is the closed
`δ`-neighbourhood, in the angular metric, of the section of the sphere by an affine hyperplane
`{x | ⟪v, x⟫ = c}`. If the hyperplane contains the origin, the segment is a zone.

The main result is that finitely or countably many spherical segments that cover the unit sphere of
a Euclidean space of dimension at least two have total width at least `π`. This is Corollary 1.15 of
A. Glazyrin, R. Karasev, A. Polyanskii, *Covering by planks and avoiding zeros of polynomials*,
Int. Math. Res. Not. IMRN 2023, no. 13, 11684–11700, arXiv:2112.05382. For zones it was conjectured
by L. Fejes Tóth and proved by Z. Jiang and A. Polyanskii.

The angle to the vector `v` describes the segments: the segment above consists of the unit vectors
`x` with `|angle v x - θ| ≤ δ`, where `θ` is the angle between `v` and the points of the section, if
the section is not empty (`exists_angle_eq_iff_abs_angle_sub_le`). For `n` segments of equal width
the statement follows from the theorem on the zeros of a polynomial that attains its maximal
absolute value on the sphere at a given point, applied to the product of `n` affine functions. For
arbitrary widths each interval of angles is covered by intervals of a small equal length.

## Main results

* `pi_le_sum_width_of_forall_abs_angle_sub_le`: the statement in terms of angles
* `pi_le_sum_width_of_sphere_subset`: finitely many spherical segments
* `pi_le_tsum_width_of_sphere_subset`: countably many spherical segments
* `pi_le_sum_arccos_sub_arccos_of_sphere_subset`: the parts of the sphere between two parallel
  hyperplanes
* `pi_le_sum_width_of_sphere_subset_zones`, `pi_div_card_le_width_of_sphere_subset_zones`: zones
-/

@[expose] public section

open Module InnerProductGeometry MvPolynomial
open scoped RealInnerProductSpace

namespace TopComb.PolynomialPlanks

section Angles

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- In dimension at least two every vector has an orthogonal unit vector. -/
theorem exists_norm_eq_one_inner_eq_zero (hV : 2 ≤ finrank ℝ V) (v : V) :
    ∃ u : V, ‖u‖ = 1 ∧ ⟪v, u⟫ = 0 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hne : (Submodule.span ℝ {v})ᗮ ≠ ⊥ := by
    intro h
    rw [Submodule.orthogonal_eq_bot_iff] at h
    have h1 := finrank_span_le_card (R := ℝ) ({v} : Set V)
    rw [h, finrank_top] at h1
    simp at h1
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
  · rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw, mul_zero]

/-- On the great circle through a unit vector `x` and the direction of `v` there is, for every angle
`θ ∈ [0, π]`, a unit vector whose angle to `v` is `θ` and whose angle to `x` is
`|angle v x - θ|`. -/
theorem exists_angle_eq_and_angle_eq_abs_sub (hV : 2 ≤ finrank ℝ V) {v x : V} (hv : v ≠ 0)
    (hx : ‖x‖ = 1) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    ∃ y : V, ‖y‖ = 1 ∧ angle v y = θ ∧ angle x y = |angle v x - θ| := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨e, he⟩ : ∃ e : V, e = ‖v‖⁻¹ • v := ⟨_, rfl⟩
  have hen : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'.ne']
  have hang : ∀ z : V, angle e z = angle v z := fun z => by
    rw [he, angle_smul_left_of_pos _ _ (by positivity)]
  set φ : ℝ := angle v x with hφ
  have hc : ⟪e, x⟫ = Real.cos φ := by
    rw [hφ, ← hang x, inner_eq_cos_angle_of_norm_eq_one hen hx]
  -- decompose `x` along `e`
  obtain ⟨u, hu, heu, hxu⟩ : ∃ u : V, ‖u‖ = 1 ∧ ⟪e, u⟫ = 0 ∧
      x = Real.cos φ • e + Real.sin φ • u := by
    have hs : ‖x - Real.cos φ • e‖ = Real.sin φ := by
      have h1 : ‖x - Real.cos φ • e‖ ^ 2 = Real.sin φ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, hc, norm_smul, hx, hen, mul_one,
          Real.norm_eq_abs, sq_abs, Real.sin_sq]
        ring
      exact (pow_left_inj₀ (norm_nonneg _) (sin_angle_nonneg _ _) two_ne_zero).1 h1
    rcases eq_or_ne (x - Real.cos φ • e) 0 with hw | hw
    · obtain ⟨u, hu, heu⟩ := exists_norm_eq_one_inner_eq_zero hV e
      refine ⟨u, hu, heu, ?_⟩
      rw [← hs, hw, norm_zero, zero_smul, add_zero]
      exact sub_eq_zero.1 hw
    · have hs0 : Real.sin φ ≠ 0 := hs ▸ norm_ne_zero_iff.2 hw
      refine ⟨(Real.sin φ)⁻¹ • (x - Real.cos φ • e), ?_, ?_, ?_⟩
      · rw [norm_smul, hs, norm_inv, Real.norm_of_nonneg (sin_angle_nonneg _ _),
          inv_mul_cancel₀ hs0]
      · rw [inner_smul_right, inner_sub_right, hc, inner_smul_right, real_inner_self_eq_norm_sq,
          hen]
        ring
      · rw [smul_inv_smul₀ hs0]
        abel
  have hyn := norm_cos_smul_add_sin_smul hen hu heu θ
  refine ⟨Real.cos θ • e + Real.sin θ • u, hyn, ?_, ?_⟩
  · have hin := inner_cos_smul_add_sin_smul hen hu heu 0 θ
    rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, zero_sub, Real.cos_neg] at hin
    rw [← hang, angle, hyn, hen, hin, one_mul, div_one, Real.arccos_cos h0 hπ]
  · have hin := inner_cos_smul_add_sin_smul hen hu heu φ θ
    rw [← hxu, ← Real.cos_abs (φ - θ)] at hin
    have h1 : 0 ≤ φ := angle_nonneg _ _
    have h2 : φ ≤ Real.pi := angle_le_pi _ _
    rw [angle, hyn, hx, hin, one_mul, div_one,
      Real.arccos_cos (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)]

/-- The angles to a third vector differ by at most the angle between two vectors. -/
theorem abs_angle_sub_angle_le (v x y : V) : |angle v x - angle v y| ≤ angle x y := by
  have h1 := angle_le_angle_add_angle v x y
  have h2 := angle_le_angle_add_angle v y x
  rw [angle_comm y x] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- For a unit vector `y` the equation `⟪v, y⟫ = c` of a hyperplane prescribes the angle to `v`. -/
theorem angle_eq_arccos_of_inner_eq {v y : V} {c : ℝ} (hy : ‖y‖ = 1) (h : ⟪v, y⟫ = c) :
    angle v y = Real.arccos (c / ‖v‖) := by
  rw [angle, hy, mul_one, h]

/-- **Spherical segments in terms of angles.** Suppose that the hyperplane `{y | ⟪v, y⟫ = c}` meets
the unit sphere. A unit vector `x` has angular distance at most `δ` from some point of the section
if and only if the angle between `v` and `x` differs by at most `δ` from the angle between `v` and
the points of the section. -/
theorem exists_angle_eq_iff_abs_angle_sub_le (hV : 2 ≤ finrank ℝ V) {v x : V} (hv : v ≠ 0)
    (hx : ‖x‖ = 1) {c δ : ℝ} (hc : |c| ≤ ‖v‖) :
    (∃ y : V, ‖y‖ = 1 ∧ ⟪v, y⟫ = c ∧ angle x y ≤ δ) ↔
      |angle v x - Real.arccos (c / ‖v‖)| ≤ δ := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  constructor
  · rintro ⟨y, hy, hyc, hxy⟩
    rw [← angle_eq_arccos_of_inner_eq hy hyc]
    exact (abs_angle_sub_angle_le v x y).trans hxy
  · intro h
    obtain ⟨y, hy, hvy, hxy⟩ := exists_angle_eq_and_angle_eq_abs_sub hV hv hx
      (Real.arccos_nonneg (c / ‖v‖)) (Real.arccos_le_pi _)
    refine ⟨y, hy, ?_, hxy ▸ h⟩
    have h1 := abs_le.1 hc
    rw [← cos_angle_mul_norm_mul_norm, hvy, hy, mul_one, Real.cos_arccos, div_mul_cancel₀ _ hv'.ne']
    · rw [le_div_iff₀ hv']; linarith
    · rw [div_le_iff₀ hv']; linarith

end Angles

section EqualWidths

variable {ι : Type*} [Fintype ι]

/-- The affine function `x ↦ ⟪v, x⟫ - c` as a polynomial. -/
noncomputable def affinePolynomial (v : EuclideanSpace ℝ ι) (c : ℝ) : MvPolynomial ι ℝ :=
  ∑ i, C (v i) * X i - C c

@[simp]
theorem eval_affinePolynomial (v x : EuclideanSpace ℝ ι) (c : ℝ) :
    eval (fun i => x i) (affinePolynomial v c) = ⟪v, x⟫ - c := by
  simp [affinePolynomial, PiLp.inner_apply, mul_comm]

theorem totalDegree_affinePolynomial_le (v : EuclideanSpace ℝ ι) (c : ℝ) :
    (affinePolynomial v c).totalDegree ≤ 1 := by
  refine (totalDegree_sub _ _).trans (max_le (totalDegree_finsetSum_le fun i _ => ?_) (by simp))
  exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])

/-- In dimension at least two finitely many affine hyperplanes do not cover the unit sphere. -/
theorem exists_norm_eq_one_forall_inner_ne (hd : 2 ≤ Fintype.card ι) {κ : Type*} [Fintype κ]
    (v : κ → EuclideanSpace ℝ ι) (hv : ∀ k, v k ≠ 0) (c : κ → ℝ) :
    ∃ x : EuclideanSpace ℝ ι, ‖x‖ = 1 ∧ ∀ k, ⟪v k, x⟫ ≠ c k := by
  -- a point outside of the quadratic cones over the sections, and one coordinate nonzero
  have hι : 0 < Fintype.card ι := by omega
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.1 hι
  have hfin : 2 ≤ finrank ℝ (EuclideanSpace ℝ ι) := by simpa using hd
  let q : κ → MvPolynomial ι ℝ := fun k =>
    affinePolynomial (v k) 0 ^ 2 - C (c k ^ 2) * ∑ i, X i ^ 2
  have hq : ∀ k (x : EuclideanSpace ℝ ι),
      eval (fun i => x i) (q k) = ⟪v k, x⟫ ^ 2 - c k ^ 2 * ‖x‖ ^ 2 := by
    intro k x
    simp [q, EuclideanSpace.real_norm_sq_eq]
  have hq0 : ∀ k, q k ≠ 0 := by
    intro k h
    obtain ⟨u, hu, hvu⟩ := exists_norm_eq_one_inner_eq_zero hfin (v k)
    have h1 := hq k u
    have h2 := hq k (v k)
    have hn : 0 < ‖v k‖ := norm_pos_iff.2 (hv k)
    rw [h, map_zero, hvu, hu] at h1
    have hc : c k ^ 2 = 0 := by linarith
    rw [h, map_zero, hc, real_inner_self_eq_norm_sq] at h2
    have : 0 < (‖v k‖ ^ 2) ^ 2 := by positivity
    linarith
  have hprod : X i₀ * ∏ k, q k ≠ 0 :=
    mul_ne_zero (X_ne_zero i₀) (Finset.prod_ne_zero_iff.2 fun k _ => hq0 k)
  obtain ⟨z, hz⟩ : ∃ z : ι → ℝ, eval z (X i₀ * ∏ k, q k) ≠ 0 := by
    by_contra! h
    exact hprod (MvPolynomial.funext fun z => by rw [h z, map_zero])
  rw [map_mul, map_prod, eval_X] at hz
  set w : EuclideanSpace ℝ ι := WithLp.toLp 2 z with hw
  have hw0 : w ≠ 0 := by
    intro h
    exact left_ne_zero_of_mul hz (by simpa [hw] using congrArg (fun y => y.ofLp i₀) h)
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  refine ⟨‖w‖⁻¹ • w, ?_, fun k hk => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn]
  · refine Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hz) k (Finset.mem_univ k) ?_
    rw [inner_smul_right] at hk
    have h1 : ⟪v k, w⟫ = c k * ‖w‖ := by
      rw [← hk]; field_simp
    have h2 := hq k w
    rw [h1] at h2
    exact h2.trans (by ring)

/-- **A point of the sphere far from finitely many hyperplane sections.** For `n ≥ 1` affine
hyperplanes in a Euclidean space of dimension at least two there is a point of the unit sphere whose
angular distance from the section of the sphere by each hyperplane is at least `π / (2n)`. This is
the case of equal widths of Corollary 1.15 of A. Glazyrin, R. Karasev, A. Polyanskii, *Covering by
planks and avoiding zeros of polynomials*, arXiv:2112.05382. The argument, which maximizes the
product of the affine functions, is due to O. Ortega-Moreno and Y. Zhao for hyperplanes through the
origin. -/
theorem exists_forall_pi_div_card_le_angle (hd : 2 ≤ Fintype.card ι)
    {κ : Type*} [Fintype κ] [Nonempty κ] (v : κ → EuclideanSpace ℝ ι)
    (hv : ∀ k, v k ≠ 0) (c : κ → ℝ) :
    ∃ x : EuclideanSpace ℝ ι, ‖x‖ = 1 ∧ ∀ k (y : EuclideanSpace ℝ ι), ‖y‖ = 1 → ⟪v k, y⟫ = c k →
      Real.pi / (2 * Fintype.card κ) ≤ angle x y := by
  classical
  let P : MvPolynomial ι ℝ := ∏ k, affinePolynomial (v k) (c k)
  have hP : ∀ x : EuclideanSpace ℝ ι, eval (fun i => x i) P = ∏ k, (⟪v k, x⟫ - c k) := by
    intro x
    simp [P, map_prod]
  have hdeg : P.totalDegree ≤ Fintype.card κ := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => totalDegree_affinePolynomial_le (v k) (c k)).trans ?_
    simp
  obtain ⟨x₀, hx₀, hne₀⟩ := exists_norm_eq_one_forall_inner_ne hd v hv c
  obtain ⟨p, hp, -, -, hfar⟩ := exists_forall_pi_div_le_angle Fintype.card_pos hdeg hx₀ (by
    rw [hP]
    exact Finset.prod_ne_zero_iff.2 fun k _ => sub_ne_zero.2 (hne₀ k))
  refine ⟨p, hp, fun k y hy hky => hfar y hy ?_⟩
  rw [hP]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_eq_zero.2 hky)

end EqualWidths

section Segments

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Intervals of angles of equal half-width `ε` that cover the unit sphere have total length at
least `π`. -/
private theorem pi_le_card_mul_of_forall_abs_angle_sub_le (hV : 2 ≤ finrank ℝ V)
    {κ : Type*} [Fintype κ] (v : κ → V) (hv : ∀ k, v k ≠ 0) (θ : κ → ℝ) (ε : ℝ)
    (hcov : ∀ x : V, ‖x‖ = 1 → ∃ k, |angle (v k) x - θ k| ≤ ε) :
    Real.pi ≤ Fintype.card κ * (2 * ε) := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have : Nonempty κ := by
    obtain ⟨x, hx, -⟩ := exists_norm_eq_one_inner_eq_zero hV 0
    exact ⟨(hcov x hx).choose⟩
  let f := (stdOrthonormalBasis ℝ V).repr
  -- replace `θ k` by the nearest point of `[0, π]`
  let ψ : κ → ℝ := fun k => max 0 (min Real.pi (θ k))
  have hψ0 : ∀ k, 0 ≤ ψ k := fun k => le_max_left _ _
  have hψπ : ∀ k, ψ k ≤ Real.pi := fun k => max_le Real.pi_pos.le (min_le_left _ _)
  have hψ : ∀ k x, |angle (v k) x - ψ k| ≤ |angle (v k) x - θ k| := by
    intro k x
    have h0 := angle_nonneg (v k) x
    have h1 := angle_le_pi (v k) x
    have hp := Real.pi_pos
    simp only [ψ]
    rcases le_total Real.pi (θ k) with h | h
    · rw [min_eq_left h, max_eq_right hp.le, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right h]
      rcases le_total 0 (θ k) with h' | h'
      · rw [max_eq_right h']
      · rw [max_eq_left h', abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
  obtain ⟨x, hx, hfar⟩ := exists_forall_pi_div_card_le_angle (ι := Fin (finrank ℝ V))
    (by simpa using hV) (fun k => f (v k)) (fun k => by simpa using hv k)
    (fun k => ‖v k‖ * Real.cos (ψ k))
  have hx' : ‖f.symm x‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hx]
  obtain ⟨k, hk⟩ := hcov _ hx'
  obtain ⟨y, hy, hvy, hxy⟩ := exists_angle_eq_and_angle_eq_abs_sub hV (hv k) hx' (hψ0 k) (hψπ k)
  have h1 := hfar k (f y) (by rw [LinearIsometryEquiv.norm_map, hy]) (by
    rw [LinearIsometryEquiv.inner_map_map, ← cos_angle_mul_norm_mul_norm, hvy, hy]
    ring)
  have h2 : angle x (f y) = angle (f.symm x) y := by
    have := f.toLinearIsometry.angle_map (f.symm x) y
    simpa using this
  have hc : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos (α := κ)
  have h3 : Real.pi / (2 * Fintype.card κ) ≤ ε := by
    rw [h2, hxy] at h1
    exact h1.trans ((hψ k _).trans hk)
  rw [div_le_iff₀ (by positivity)] at h3
  linarith

/-- **Covering the sphere by spherical segments, in terms of angles.** Let `V` be a Euclidean space
of dimension at least two with nonzero vectors `v k` and real numbers `θ k` and `δ k ≥ 0`, for `k`
in a finite set. If every unit vector `x` satisfies `|angle (v k) x - θ k| ≤ δ k` for some `k`, then
`∑ k, 2 * δ k ≥ π`. This is Corollary 1.15 of A. Glazyrin, R. Karasev, A. Polyanskii, *Covering by
planks and avoiding zeros of polynomials*, arXiv:2112.05382; `pi_le_sum_width_of_sphere_subset` is
the statement in terms of hyperplanes. -/
theorem pi_le_sum_width_of_forall_abs_angle_sub_le (hV : 2 ≤ finrank ℝ V)
    {κ : Type*} [Fintype κ] (v : κ → V) (hv : ∀ k, v k ≠ 0) (θ δ : κ → ℝ) (hδ : ∀ k, 0 ≤ δ k)
    (hcov : ∀ x : V, ‖x‖ = 1 → ∃ k, |angle (v k) x - θ k| ≤ δ k) :
    Real.pi ≤ ∑ k, 2 * δ k := by
  -- cover each interval of angles by `m k` intervals of half-width `ε`
  have key : ∀ ε : ℝ, 0 < ε → Real.pi ≤ ∑ k, 2 * δ k + Fintype.card κ * (2 * ε) := by
    intro ε hε
    let m : κ → ℕ := fun k => ⌊δ k / ε⌋₊ + 1
    have hm : ∀ k, m k * ε ≤ δ k + ε := by
      intro k
      have h1 : (⌊δ k / ε⌋₊ : ℝ) ≤ δ k / ε := Nat.floor_le (div_nonneg (hδ k) hε.le)
      rw [le_div_iff₀ hε] at h1
      simp only [m]
      push_cast
      linarith
    have h := pi_le_card_mul_of_forall_abs_angle_sub_le hV (κ := Σ k, Fin (m k))
      (fun j => v j.1) (fun j => hv j.1) (fun j => θ j.1 - δ j.1 + (2 * (j.2 : ℕ) + 1) * ε) ε ?_
    · refine h.trans ?_
      rw [Fintype.card_sigma]
      push_cast
      simp only [Fintype.card_fin]
      calc (∑ k, (m k : ℝ)) * (2 * ε) = ∑ k, 2 * (m k * ε) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ ∑ k, 2 * (δ k + ε) := Finset.sum_le_sum fun k _ => by linarith [hm k]
        _ = ∑ k, 2 * δ k + Fintype.card κ * (2 * ε) := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul]
    · intro x hx
      obtain ⟨k, hk⟩ := hcov x hx
      have hk' := abs_le.1 hk
      set s : ℝ := angle (v k) x - θ k + δ k with hs
      have hs0 : 0 ≤ s := by linarith
      have h2ε : 0 < 2 * ε := by linarith
      have hj1 : (⌊s / (2 * ε)⌋₊ : ℝ) * (2 * ε) ≤ s :=
        (le_div_iff₀ h2ε).1 (Nat.floor_le (div_nonneg hs0 h2ε.le))
      have hj2 : s < (⌊s / (2 * ε)⌋₊ + 1 : ℝ) * (2 * ε) :=
        (div_lt_iff₀ h2ε).1 (Nat.lt_floor_add_one _)
      have hj : ⌊s / (2 * ε)⌋₊ < m k := by
        refine Nat.lt_succ_of_le (Nat.floor_le_floor ?_)
        rw [div_le_div_iff₀ h2ε hε]
        nlinarith
      refine ⟨⟨k, ⟨_, hj⟩⟩, ?_⟩
      rw [abs_le]
      constructor <;> simp only <;> linarith
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hc : (0 : ℝ) < Fintype.card κ + 1 := by positivity
  refine (key (η / (2 * (Fintype.card κ + 1))) (by positivity)).trans ?_
  gcongr
  rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero, mul_div_assoc', div_le_iff₀ hc]
  nlinarith

/-- **Covering the sphere by finitely many spherical segments.** Let `V` be a Euclidean space of
dimension at least two. If each unit vector has, for some `k` in a finite set, angular distance at
most `δ k` from a point of the section of the unit sphere by the hyperplane `{y | ⟪v k, y⟫ = c k}`,
then the total width `∑ k, 2 * δ k` of these spherical segments is at least `π`. This is
Corollary 1.15 of A. Glazyrin, R. Karasev, A. Polyanskii, *Covering by planks and avoiding zeros of
polynomials*, Int. Math. Res. Not. IMRN 2023, no. 13, 11684–11700, arXiv:2112.05382. A hyperplane
that does not meet the sphere has an empty segment. -/
theorem pi_le_sum_width_of_forall_exists_angle_le (hV : 2 ≤ finrank ℝ V)
    {κ : Type*} [Fintype κ] (v : κ → V) (c δ : κ → ℝ) (hv : ∀ k, v k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hcov : ∀ x : V, ‖x‖ = 1 → ∃ k, ∃ y, ‖y‖ = 1 ∧ ⟪v k, y⟫ = c k ∧ angle x y ≤ δ k) :
    Real.pi ≤ ∑ k, 2 * δ k := by
  refine pi_le_sum_width_of_forall_abs_angle_sub_le hV v hv
    (fun k => Real.arccos (c k / ‖v k‖)) δ hδ fun x hx => ?_
  obtain ⟨k, y, hy, hyc, hxy⟩ := hcov x hx
  refine ⟨k, ?_⟩
  rw [← angle_eq_arccos_of_inner_eq hy hyc]
  exact (abs_angle_sub_angle_le (v k) x y).trans hxy

/-- **Covering the sphere by finitely many spherical segments**, for the standard Euclidean space of
dimension `d ≥ 2`: closed neighbourhoods of radius `δ k` of the sections of the unit sphere by the
hyperplanes `{y | ⟪v k, y⟫ = c k}` that cover the sphere have total width `∑ k, 2 * δ k ≥ π`. This
is Corollary 1.15 of A. Glazyrin, R. Karasev, A. Polyanskii, *Covering by planks and avoiding zeros
of polynomials*, Int. Math. Res. Not. IMRN 2023, no. 13, 11684–11700, arXiv:2112.05382. -/
theorem pi_le_sum_width_of_sphere_subset {d : ℕ} (hd : 2 ≤ d) {κ : Type*} [Fintype κ]
    (v : κ → EuclideanSpace ℝ (Fin d)) (c δ : κ → ℝ) (hv : ∀ k, v k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hcov : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 →
      ∃ k, ∃ y, ‖y‖ = 1 ∧ ⟪v k, y⟫ = c k ∧ angle x y ≤ δ k) :
    Real.pi ≤ ∑ k, 2 * δ k :=
  pi_le_sum_width_of_forall_exists_angle_le (by simpa using hd) v c δ hv hδ hcov

/-- **Covering the sphere by countably many spherical segments.** The statement of
`pi_le_sum_width_of_forall_exists_angle_le` for a countable family whose widths have a finite sum.
It follows from the finite case by compactness of the sphere, after a slight enlargement of the
segments. -/
theorem pi_le_tsum_width_of_sphere_subset (hV : 2 ≤ finrank ℝ V)
    {κ : Type*} [Countable κ] (v : κ → V) (c δ : κ → ℝ) (hv : ∀ k, v k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hs : Summable δ)
    (hcov : ∀ x : V, ‖x‖ = 1 → ∃ k, ∃ y, ‖y‖ = 1 ∧ ⟪v k, y⟫ = c k ∧ angle x y ≤ δ k) :
    Real.pi ≤ ∑' k, 2 * δ k := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨e, he, a, hea, haε⟩ : ∃ e : κ → ℝ, (∀ k, 0 < e k) ∧ ∃ a, HasSum e a ∧ a < ε / 2 := by
    obtain ⟨e, he, a, hea, haε⟩ := NNReal.exists_pos_sum_of_countable
      (Real.toNNReal_pos.2 (half_pos hε)).ne' κ
    exact ⟨fun k => e k, fun k => NNReal.coe_pos.2 (he k), a, NNReal.hasSum_coe.2 hea,
      Real.lt_toNNReal_iff_coe_lt.1 haε⟩
  let θ : κ → ℝ := fun k => Real.arccos (c k / ‖v k‖)
  let U : κ → Set V := fun k => {x | x ≠ 0 ∧ |angle (v k) x - θ k| < δ k + e k}
  have hU : ∀ k, IsOpen (U k) := by
    intro k
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx0, hx⟩
    have hca : ContinuousAt (fun x : V => |angle (v k) x - θ k|) x :=
      ((ContinuousAt.comp (f := fun x : V => (v k, x)) (g := fun y : V × V => angle y.1 y.2)
        (continuousAt_angle (hv k) hx0) (by fun_prop)).sub continuousAt_const).abs
    exact Filter.inter_mem (isOpen_ne.mem_nhds hx0) (hca (Iio_mem_nhds hx))
  obtain ⟨t, ht⟩ := (isCompact_sphere (0 : V) 1).elim_finite_subcover U hU (by
    intro x hx
    have hx1 : ‖x‖ = 1 := by simpa using hx
    obtain ⟨k, y, hy, hyc, hxy⟩ := hcov x hx1
    refine Set.mem_iUnion.2 ⟨k, norm_ne_zero_iff.1 (by rw [hx1]; exact one_ne_zero), ?_⟩
    have h1 := (abs_angle_sub_angle_le (v k) x y).trans hxy
    rw [angle_eq_arccos_of_inner_eq hy hyc] at h1
    exact h1.trans_lt (lt_add_of_pos_right _ (he k)))
  have hfin := pi_le_sum_width_of_forall_abs_angle_sub_le hV (κ := t) (fun k => v k)
    (fun k => hv k) (fun k => θ k) (fun k => δ k + e k)
    (fun k => add_nonneg (hδ k) (he k).le) (by
      intro x hx
      obtain ⟨k, hkt, hk⟩ := Set.mem_iUnion₂.1
        (ht (show x ∈ Metric.sphere (0 : V) 1 by simpa using hx))
      exact ⟨⟨k, hkt⟩, hk.2.le⟩)
  rw [Finset.sum_coe_sort t (fun k => 2 * (δ k + e k))] at hfin
  have hsum : HasSum (fun k => 2 * (δ k + e k)) (2 * (∑' k, δ k + a)) :=
    (hs.hasSum.add hea).mul_left 2
  have h1 := sum_le_hasSum t (fun k _ => mul_nonneg zero_le_two (add_nonneg (hδ k) (he k).le)) hsum
  rw [tsum_mul_left]
  linarith

/-- **Covering the sphere by parts between parallel hyperplanes.** If the unit sphere of a Euclidean
space of dimension at least two is covered by finitely many sets `{x | a k ≤ ⟪v k, x⟫ ≤ b k}` with
unit vectors `v k`, then the sum of their angular widths `arccos (a k) - arccos (b k)` is at least
`π`. This is a form of Corollary 1.15 of A. Glazyrin, R. Karasev, A. Polyanskii, *Covering by planks
and avoiding zeros of polynomials*, arXiv:2112.05382. The sets can be caps, and the values `a k` and
`b k` can lie outside of `[-1, 1]`. -/
theorem pi_le_sum_arccos_sub_arccos_of_sphere_subset (hV : 2 ≤ finrank ℝ V)
    {κ : Type*} [Fintype κ] (v : κ → V) (a b : κ → ℝ) (hv : ∀ k, ‖v k‖ = 1) (hab : ∀ k, a k ≤ b k)
    (hcov : ∀ x : V, ‖x‖ = 1 → ∃ k, a k ≤ ⟪v k, x⟫ ∧ ⟪v k, x⟫ ≤ b k) :
    Real.pi ≤ ∑ k, (Real.arccos (a k) - Real.arccos (b k)) := by
  have h := pi_le_sum_width_of_forall_abs_angle_sub_le hV v
    (fun k => norm_ne_zero_iff.1 (by rw [hv k]; exact one_ne_zero))
    (fun k => (Real.arccos (a k) + Real.arccos (b k)) / 2)
    (fun k => (Real.arccos (a k) - Real.arccos (b k)) / 2)
    (fun k => div_nonneg (sub_nonneg.2 (Real.antitone_arccos (hab k))) zero_le_two) (by
      intro x hx
      obtain ⟨k, hka, hkb⟩ := hcov x hx
      refine ⟨k, ?_⟩
      rw [angle_eq_arccos_of_inner_eq hx rfl, hv k, div_one]
      have h1 := Real.antitone_arccos hka
      have h2 := Real.antitone_arccos hkb
      rw [abs_le]
      constructor <;> linarith)
  refine h.trans_eq (Finset.sum_congr rfl fun k _ => by ring)

/-- **The zone theorem.** If zones of half-widths `δ k` cover the unit sphere of a Euclidean space
of dimension at least two, then their total width `∑ k, 2 * δ k` is at least `π`. A zone is the
closed neighbourhood, in the angular metric, of the great sphere orthogonal to a nonzero vector.
This was conjectured by L. Fejes Tóth and proved by Z. Jiang and A. Polyanskii. It is the case of
hyperplanes through the origin in Corollary 1.15 of A. Glazyrin, R. Karasev, A. Polyanskii,
*Covering by planks and avoiding zeros of polynomials*, arXiv:2112.05382. -/
theorem pi_le_sum_width_of_sphere_subset_zones (hV : 2 ≤ finrank ℝ V)
    {κ : Type*} [Fintype κ] (v : κ → V) (δ : κ → ℝ) (hv : ∀ k, v k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hcov : ∀ x : V, ‖x‖ = 1 → ∃ k, ∃ y, ‖y‖ = 1 ∧ ⟪v k, y⟫ = 0 ∧ angle x y ≤ δ k) :
    Real.pi ≤ ∑ k, 2 * δ k :=
  pi_le_sum_width_of_forall_exists_angle_le hV v (fun _ => 0) δ hv hδ hcov

/-- **The zone theorem for equal widths.** If `n` zones of the same width `w` cover the unit sphere
of a Euclidean space of dimension at least two, then `w ≥ π / n`. This was conjectured by L. Fejes
Tóth and proved by Z. Jiang and A. Polyanskii; other proofs are due to O. Ortega-Moreno and to Y.
Zhao. -/
theorem pi_div_card_le_width_of_sphere_subset_zones (hV : 2 ≤ finrank ℝ V)
    {κ : Type*} [Fintype κ] (v : κ → V) (w : ℝ) (hv : ∀ k, v k ≠ 0)
    (hcov : ∀ x : V, ‖x‖ = 1 → ∃ k, ∃ y, ‖y‖ = 1 ∧ ⟪v k, y⟫ = 0 ∧ angle x y ≤ w / 2) :
    Real.pi / Fintype.card κ ≤ w := by
  obtain ⟨x, hx, -⟩ := exists_norm_eq_one_inner_eq_zero hV 0
  obtain ⟨k, y, -, -, hxy⟩ := hcov x hx
  have hw : 0 ≤ w / 2 := (angle_nonneg _ _).trans hxy
  have hc : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos_iff.2 ⟨k⟩
  have h := pi_le_sum_width_of_sphere_subset_zones hV v (fun _ => w / 2) hv (fun _ => hw) hcov
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ two_ne_zero] at h
  rw [div_le_iff₀ hc]
  linarith

end Segments

end TopComb.PolynomialPlanks

end
