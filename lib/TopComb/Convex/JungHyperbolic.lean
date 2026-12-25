module

public import TopComb.Convex.JungExtension
public import TopComb.Geometry.HyperbolicSpace
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Jung's theorem in hyperbolic space

Let `S` be a compact set in hyperbolic space `Hⁿ` of diameter `D` and circumradius `R`. B. V.
Dekster (*The Jung theorem for spherical and hyperbolic spaces*, Acta Math. Hungar. 67 (1995),
315–331, Theorem 2) proves

`D ≥ φₙ(R) = 2 arsinh(√((n + 1)/(2n)) sinh R)`,

and for `D < φₙ₋₁(R)` finds `n + 1` points of `S` on the boundary of the smallest ball that contains
`S` whose directions from the center do not fit into a closed hemisphere, with pairwise distances
between `ηₙ(R, D) = 2 arsinh((sinh R / 2) λₙ(2 sinh(D/2) / sinh R))` and `D`. The function `λₙ` is
`TopComb.Jung.shortEdge`.

Hyperbolic space is the hyperboloid model `TopComb.HyperbolicSpace E` over a Euclidean space `E` of
dimension `n`. A closed hemisphere of directions at a point `c` is given by a vector `u ≠ 0` with
`L(c, u) = 0` for the Lorentz form `L`.

## Main results

* `TopComb.Jung.two_mul_arsinh_le_diam`: the inequality `φₙ(R) ≤ D`.
* `TopComb.Jung.exists_simplex_of_diam_lt_arsinh`: the `n + 1` points for `D < φₙ₋₁(R)`.
* `TopComb.Jung.exists_equidistant_of_diam_eq_arsinh`: for `D = φₙ(R)` they are equidistant.
* `TopComb.Jung.exists_hyperbolic_circumradius_eq_diam_eq`: the bounds are attained.
-/

@[expose] public section

open Bornology Metric Set Finset Module Real TauCeti
open scoped InnerProductSpace RealInnerProductSpace

namespace TopComb.Jung

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The chord `2 sinh(d/2)` of two points of the hyperboloid at distance `d`, squared. -/
theorem two_mul_sinh_dist_half_sq (x y : HyperbolicSpace E) :
    (2 * sinh (dist x y / 2)) ^ 2 = -2 - 2 * lorentz E x y := by
  have h := cosh_two_mul (dist x y / 2)
  rw [mul_div_cancel₀ _ two_ne_zero, HyperbolicSpace.cosh_dist, cosh_sq] at h
  linarith

variable [FiniteDimensional ℝ E]

/-- Let `c` be a circumcenter of a compact set `S` in hyperbolic space and `R` the circumradius. The
point `(cosh R) c` of `ℝ × E` lies in the convex hull of the points of `S` at distance `R` from
`c`. -/
theorem cosh_smul_mem_convexHull {S : Set (HyperbolicSpace E)} (hS : IsCompact S)
    {c : HyperbolicSpace E} (hc : IsCircumcenter S c) (hR : 0 < circumradius S) :
    cosh (circumradius S) • (c : ℝ × E) ∈ convexHull ℝ
      ((fun x : HyperbolicSpace E ↦ (x : ℝ × E)) '' {x ∈ S | dist x c = circumradius S}) := by
  set R := circumradius S with hRdef
  set F := {x ∈ S | dist x c = R}
  have hF : IsCompact F := hS.inter_right (isClosed_eq (continuous_id.dist continuous_const)
    continuous_const)
  by_contra h0
  obtain ⟨φ, s, hφp, hφ⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((hF.image HyperbolicSpace.continuous_coe).convexHull (𝕜 := ℝ)).isClosed h0
  -- the vector that represents `φ` for the Lorentz form
  let u₀ : ℝ × E := (-φ (1, 0),
    (InnerProductSpace.toDual ℝ E).symm (φ.comp (ContinuousLinearMap.inr ℝ ℝ E)))
  have hu₀ (x : ℝ × E) : lorentz E u₀ x = φ x := by
    rw [lorentz_apply]
    change ⟪(InnerProductSpace.toDual ℝ E).symm (φ.comp (ContinuousLinearMap.inr ℝ ℝ E)), x.2⟫ -
      -φ (1, 0) * x.1 = φ x
    rw [InnerProductSpace.toDual_symm_apply]
    have h1 : x = x.1 • ((1, 0) : ℝ × E) + (0, x.2) := by ext <;> simp
    conv_rhs => rw [h1, map_add, map_smul]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, smul_eq_mul]
    ring
  have hcc := lorentz_self_of_mem c.coe_mem
  -- its component orthogonal to `c`, scaled to be short
  let u₁ := u₀ + lorentz E u₀ c • (c : ℝ × E)
  have hu₁c : lorentz E c u₁ = 0 := by
    rw [map_add, map_smul, hcc, lorentz_comm]; simp
  have hU := lorentz_self_nonneg c.coe_mem hu₁c
  set U := lorentz E u₁ u₁
  let ε := (1 + U)⁻¹
  have hε : 0 < ε := by positivity
  have hεU : ε ^ 2 * U ≤ 1 / 4 := by
    simp only [ε]
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1 - U)]
  have hle (x : HyperbolicSpace E) (hx : x ∈ S) : dist x c ≤ R :=
    (dist_le_radiusAt hS.isBounded hx c).trans_eq hc
  obtain ⟨t, ht0, ht1, ht⟩ := exists_pos_forall_lt_add_mul hS (f := fun x ↦ lorentz E c x)
    (g := fun x ↦ lorentz E (ε • u₁) x) (h := -cosh R)
    ((continuous_lorentz _).comp HyperbolicSpace.continuous_coe).continuousOn
    ((continuous_lorentz _).comp HyperbolicSpace.continuous_coe).continuousOn
    (fun x hx ↦ by
      have h1 := HyperbolicSpace.cosh_dist x c
      have h2 : cosh (dist x c) ≤ cosh R := by
        rw [cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hR]; exact hle x hx
      rw [lorentz_comm]
      linarith)
    (fun x hx hxR ↦ by
      have hxc : dist x c = R := by
        refine cosh_injOn dist_nonneg hR.le ?_
        rw [HyperbolicSpace.cosh_dist, lorentz_comm, hxR, neg_neg]
      have h1 := hφ x (subset_convexHull ℝ _ ⟨x, ⟨hx, hxc⟩, rfl⟩)
      have h2 : φ (cosh R • (c : ℝ × E)) = cosh R * lorentz E u₀ c := by rw [hu₀]; simp
      rw [h2] at hφp
      have h3 : lorentz E (ε • u₁) x = ε * (φ x - cosh R * lorentz E u₀ c) := by
        rw [map_smul, LinearMap.smul_apply, map_add, map_smul, LinearMap.add_apply,
          LinearMap.smul_apply, hxR, hu₀ x, smul_eq_mul, smul_eq_mul]
        ring
      rw [h3]
      exact mul_pos hε (by linarith))
    (cosh R * (ε ^ 2 * U))
  -- the point `c + t ε u₁`, normalized, is the center of a smaller ball
  let v := (c : ℝ × E) + t • ε • u₁
  have hv : minkowskiNormSq v = 1 - t ^ 2 * (ε ^ 2 * U) := by
    have h1 : minkowskiNormSq v = -lorentz E v v := by
      rw [lorentz_self, minkowskiNormSq_def]; ring
    rw [h1]
    simp only [v, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hcc, hu₁c,
      lorentz_comm u₁ c, smul_eq_mul]
    ring
  have hq0 : 0 ≤ t ^ 2 * (ε ^ 2 * U) := by positivity
  have hq1 : t ^ 2 * (ε ^ 2 * U) ≤ 1 / 4 :=
    (mul_le_of_le_one_left (by positivity) (by nlinarith)).trans hεU
  have hvmem : v ∈ futureCone E := by
    have h1 : lorentz E c v = -1 := by
      simp only [v, map_add, map_smul, hcc, hu₁c, smul_zero, add_zero]
    have h2 := hyperboloid_subset_futureCone c.coe_mem
    rw [mem_futureCone] at h2 ⊢
    rw [minkowskiNormSq_def] at hv
    refine lt_of_not_ge fun h3 ↦ ?_
    have h4 : v.1 < 0 := by
      by_contra! h5
      nlinarith [norm_nonneg v.2]
    have h5 : ‖v.2‖ < -v.1 := by
      by_contra! h6
      nlinarith [norm_nonneg v.2]
    have h6 := neg_le_of_abs_le (abs_real_inner_le_norm (c : ℝ × E).2 v.2)
    have h7 : ‖(c : ℝ × E).2‖ * ‖v.2‖ ≤ (c : ℝ × E).1 * -v.1 :=
      mul_le_mul h2.le h5.le (norm_nonneg _) ((norm_nonneg _).trans h2.le)
    rw [lorentz_apply] at h1
    nlinarith
  let N := √(minkowskiNormSq v)
  have hN : N ^ 2 = 1 - t ^ 2 * (ε ^ 2 * U) := by rw [← hv]; exact sq_sqrt (by rw [hv]; linarith)
  have hN0 : 0 < N := sqrt_pos.2 (by rw [hv]; linarith)
  have hN1 : 1 - t ^ 2 * (ε ^ 2 * U) ≤ N := by nlinarith
  let c' : HyperbolicSpace E := .ofHyperboloid ⟨_, hyperboloidNormalize_mem hvmem⟩
  have hc' : (c' : ℝ × E) = N⁻¹ • v := hyperboloidNormalize_def v
  have hlt : radiusAt S c' < R := by
    refine radiusAt_lt hS hR fun x hx ↦ ?_
    have h1 := HyperbolicSpace.cosh_dist x c'
    rw [← abs_of_nonneg (dist_nonneg (x := x) (y := c')), ← abs_of_pos hR, ← cosh_lt_cosh, h1,
      lorentz_comm, hc', map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_neg,
      inv_mul_lt_iff₀ hN0]
    have h2 := ht x hx
    have h3 : lorentz E v x = lorentz E c x + t * lorentz E (ε • u₁) x := by
      simp only [v, map_add, LinearMap.add_apply]
      rw [map_smul (lorentz E) t, LinearMap.smul_apply, smul_eq_mul]
    have h4 : cosh R - t ^ 2 * (ε ^ 2 * U) * cosh R ≤ N * cosh R := by
      nlinarith [cosh_pos R]
    rw [h3]
    linarith
  exact absurd (circumradius_le_radiusAt S c') (not_le.2 hlt)

/-- The bilinear form that measures directions at the center of a ball of radius `R`. -/
private noncomputable def hypDirForm (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) : (ℝ × E) →ₗ[ℝ] (ℝ × E) →ₗ[ℝ] ℝ := (r ^ 2)⁻¹ • lorentz E

omit [FiniteDimensional ℝ E] in
private theorem hypDirForm_apply (r : ℝ) (x y : ℝ × E) :
    hypDirForm E r x y = (r ^ 2)⁻¹ * lorentz E x y := rfl

omit [FiniteDimensional ℝ E] in
private theorem hypDirForm_sub {R : ℝ} (hR : sinh R ≠ 0) {c x y : HyperbolicSpace E}
    (hx : dist x c = R) (hy : dist y c = R) :
    (2 * sinh (dist x y / 2) / sinh R) ^ 2 =
      2 - 2 * hypDirForm E (sinh R) (x - cosh R • (c : ℝ × E)) (y - cosh R • (c : ℝ × E)) := by
  have hcc := lorentz_self_of_mem c.coe_mem
  have hx' : lorentz E x c = -cosh R := by rw [← hx, HyperbolicSpace.cosh_dist, neg_neg]
  have hy' : lorentz E c y = -cosh R := by
    rw [lorentz_comm, ← hy, HyperbolicSpace.cosh_dist, neg_neg]
  rw [hypDirForm_apply, div_pow, two_mul_sinh_dist_half_sq]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hx', hy',
    hcc]
  field_simp
  rw [sinh_sq]
  ring

omit [FiniteDimensional ℝ E] in
private theorem hypDirForm_self {R : ℝ} (hR : sinh R ≠ 0) {c x : HyperbolicSpace E}
    (hx : dist x c = R) :
    hypDirForm E (sinh R) (x - cosh R • (c : ℝ × E)) (x - cosh R • (c : ℝ × E)) = 1 := by
  have h := hypDirForm_sub hR hx hx
  rw [dist_self, zero_div, sinh_zero, mul_zero, zero_div] at h
  linarith

omit [FiniteDimensional ℝ E] in
private theorem lorentz_ne_zero (c : HyperbolicSpace E) : lorentz E c ≠ 0 := fun h ↦ by
  have h1 := LinearMap.congr_fun h c
  rw [lorentz_self_of_mem c.coe_mem] at h1
  norm_num at h1

private theorem card_le_of_dist_eq_hyperbolic {n : ℕ} (hE : finrank ℝ E = n)
    {S : Set (HyperbolicSpace E)} {c : HyperbolicSpace E} {R : ℝ} (ι : Type u) [Fintype ι]
    (z : ι → ℝ × E)
    (hz : ∀ i, z i ∈ (fun x : HyperbolicSpace E ↦ (x : ℝ × E)) '' {x ∈ S | dist x c = R})
    (hai : AffineIndependent ℝ z) : Fintype.card ι ≤ n + 1 := by
  refine card_le_of_affineIndependent_of_apply_eq
    (by rw [finrank_prod, finrank_self, hE, add_comm]) (lorentz_ne_zero c) (h := -cosh R)
    (fun i ↦ ?_) hai
  obtain ⟨x, hx, hxz⟩ := hz i
  rw [← hxz, lorentz_comm, ← hx.2, HyperbolicSpace.cosh_dist, neg_neg]

/-- **Jung's theorem in hyperbolic space** (B. V. Dekster, *The Jung theorem for spherical and
hyperbolic spaces* (1995), Theorem 2 (i)). A compact set `S` in `Hⁿ`, `n ≥ 1`, of circumradius `R`
has diameter at least `2 arsinh(√((n + 1)/(2n)) sinh R)`. -/
theorem two_mul_arsinh_le_diam {n : ℕ} (hn : 1 ≤ n) (hE : finrank ℝ E = n)
    {S : Set (HyperbolicSpace E)} (hS : IsCompact S) :
    2 * arsinh (√((n + 1) / (2 * n)) * sinh (circumradius S)) ≤ diam S := by
  rcases (circumradius_nonneg S).eq_or_lt with hR | hR
  · rw [← hR, sinh_zero, mul_zero, arsinh_zero, mul_zero]; exact diam_nonneg
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    refine hR.ne' (le_antisymm ?_ hR.le)
    rw [h]
    exact (circumradius_le_radiusAt _ .origin).trans (radiusAt_le le_rfl (by simp))
  obtain ⟨c, hc⟩ := exists_isCircumcenter_of_proper hS.isBounded hne
  set R := circumradius S with hRdef
  have hs : 0 < sinh R := sinh_pos_iff.2 hR
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ := exists_bilin_le_neg_one_div hn
    (card_le_of_dist_eq_hyperbolic hE) (β := hypDirForm E (sinh R))
    (by rintro _ ⟨x, hx, rfl⟩; exact hypDirForm_self hs.ne' hx.2)
    (cosh_smul_mem_convexHull hS hc hR)
  have hd := hypDirForm_sub hs.ne' hx.2 hy.2
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsd : 0 ≤ sinh (dist x y / 2) := sinh_nonneg_iff.2 (by positivity)
  have h1 : √((n + 1) / (2 * n)) * sinh R ≤ sinh (dist x y / 2) := by
    refine le_of_sq_le_sq ?_ hsd
    rw [mul_pow, sq_sqrt (by positivity)]
    have h2 : 2 + 2 / (n : ℝ) ≤ (2 * sinh (dist x y / 2) / sinh R) ^ 2 := by
      rw [hd]
      have : -1 / (n : ℝ) = -(1 / n) := by ring
      have h3 : 2 / (n : ℝ) = 2 * (1 / n) := by ring
      linarith
    rw [div_pow, le_div_iff₀ (by positivity)] at h2
    have h3 : (n + 1) / (2 * (n : ℝ)) = (2 + 2 / n) / 4 := by field_simp; ring
    rw [h3]
    linarith
  have h2 := (arsinh_le_arsinh.2 h1).trans_eq (arsinh_sinh _)
  linarith [dist_le_diam_of_mem hS.isBounded hx.1 hy.1]

/-- **Dekster's theorem in hyperbolic space** (B. V. Dekster, *The Jung theorem for spherical and
hyperbolic spaces* (1995), Theorem 2 (ii)). Let `S` be a compact set in `Hⁿ`, `n ≥ 2`, of diameter
`D` and circumradius `R`, and let `c` be the center of the ball of radius `R` that contains `S`. If
`D < 2 arsinh(√(n/(2(n - 1))) sinh R)`, then `S` contains `n + 1` points `z i` at distance `R` from
`c` such that no closed hemisphere of directions at `c` contains all directions to them, and their
pairwise distances lie between `2 arsinh((sinh R / 2) λₙ(2 sinh(D/2) / sinh R))` and `D`. -/
theorem exists_simplex_of_diam_lt_arsinh {n : ℕ} (hn : 2 ≤ n) (hE : finrank ℝ E = n)
    {S : Set (HyperbolicSpace E)} (hS : IsCompact S) {c : HyperbolicSpace E}
    (hc : IsCircumcenter S c)
    (hD : diam S < 2 * arsinh (√(n / (2 * (n - 1))) * sinh (circumradius S))) :
    ∃ z : Fin (n + 1) → HyperbolicSpace E, Function.Injective z ∧ (∀ i, z i ∈ S) ∧
      (∀ i, dist (z i) c = circumradius S) ∧
      (∀ u : ℝ × E, u ≠ 0 → lorentz E c u = 0 → ∃ i, 0 < lorentz E u (z i)) ∧
      ∀ i j, i ≠ j →
        2 * arsinh (sinh (circumradius S) / 2 *
          shortEdge n (2 * sinh (diam S / 2) / sinh (circumradius S))) ≤ dist (z i) (z j) ∧
        dist (z i) (z j) ≤ diam S := by
  set R := circumradius S with hRdef
  set D := diam S
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hD0 : 0 ≤ D := diam_nonneg
  have hsD : sinh (D / 2) < √(n / (2 * (n - 1))) * sinh R := by
    rw [← arsinh_lt_arsinh, arsinh_sinh]; linarith
  have hsD0 : 0 ≤ sinh (D / 2) := sinh_nonneg_iff.2 (by linarith)
  have hs : 0 < sinh R := pos_of_mul_pos_right (hsD0.trans_lt hsD) (sqrt_nonneg _)
  have hR : 0 < R := sinh_pos_iff.1 hs
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    refine hR.ne' (le_antisymm ?_ hR.le)
    rw [hRdef, h]
    exact (circumradius_le_radiusAt _ c).trans (radiusAt_le le_rfl (by simp))
  have hD0' : 0 < D := hR.trans_le (circumradius_le_diam hS.isBounded hne)
  have hsD0' : 0 < sinh (D / 2) := sinh_pos_iff.2 (by linarith)
  have hD' : (n - 1) * (2 * sinh (D / 2) / sinh R) ^ 2 < 2 * n := by
    have h1 := pow_lt_pow_left₀ hsD hsD0 two_ne_zero
    rw [mul_pow, sq_sqrt (div_nonneg (by linarith) (by linarith)), div_mul_eq_mul_div,
      lt_div_iff₀ (by linarith)] at h1
    rw [div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  -- distances in terms of chords
  have hmono {x y : HyperbolicSpace E} (hx : x ∈ S) (hy : y ∈ S) :
      (2 * sinh (dist x y / 2) / sinh R) ^ 2 ≤ (2 * sinh (D / 2) / sinh R) ^ 2 := by
    have h1 : dist x y ≤ D := dist_le_diam_of_mem hS.isBounded hx hy
    have h2 : 0 ≤ sinh (dist x y / 2) := sinh_nonneg_iff.2 (by positivity)
    have h3 : sinh (dist x y / 2) ≤ sinh (D / 2) := sinh_le_sinh.2 (by linarith)
    gcongr
  obtain ⟨z, w, hzT, hai, hw, hw1, hsum, hedge⟩ := exists_simplex_of_neg_le_bilin (n := n)
    (β := hypDirForm E (sinh R)) (a := (2 * sinh (D / 2) / sinh R) ^ 2 / 2 - 1)
    (fun x y ↦ by rw [hypDirForm_apply, hypDirForm_apply, lorentz_comm])
    (card_le_of_dist_eq_hyperbolic hE)
    (by rintro _ ⟨x, hx, rfl⟩; exact hypDirForm_self hs.ne' hx.2)
    (cosh_smul_mem_convexHull hS hc hR)
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have h1 := hypDirForm_sub hs.ne' hx.2 hy.2
      have h2 := hmono hx.1 hy.1
      linarith)
    (by linarith)
  choose z' hz' hzz' using hzT
  refine ⟨z', fun i j hij ↦ hai.injective ?_, fun i ↦ (hz' i).1, fun i ↦ (hz' i).2,
    fun u hu huc ↦ ?_, fun i j hij ↦ ⟨?_, dist_le_diam_of_mem hS.isBounded (hz' i).1 (hz' j).1⟩⟩
  · rw [← hzz' i, ← hzz' j, hij]
  · by_contra! h
    have h1 := apply_eq_zero_of_forall_apply_le (n := n) (V := ℝ × E)
      (by rw [finrank_prod, finrank_self, hE, add_comm]) (φ := lorentz E c) (ψ := lorentz E u)
      (lorentz_ne_zero c) (h := -cosh R) (z := z) (w := w) (p := cosh R • (c : ℝ × E))
      (fun i ↦ by
        have h2 := HyperbolicSpace.cosh_dist (z' i) c
        rw [(hz' i).2] at h2
        rw [← hzz' i, lorentz_comm, ← neg_neg (lorentz E _ _), ← h2])
      hai hw hw1 hsum
      (fun i ↦ by
        rw [map_smul, lorentz_comm u c, huc, smul_zero, ← hzz' i]
        exact h i)
      (u := u) huc
    exact (lorentz_self_pos c.coe_mem huc hu).ne' h1
  · have hsd : 0 ≤ sinh (dist (z' i) (z' j) / 2) := sinh_nonneg_iff.2 (by positivity)
    have h1 := shortEdge_le (n := n) (D := 2 * sinh (D / 2) / sinh R)
      (ℓ := 2 * sinh (dist (z' i) (z' j) / 2) / sinh R) (by positivity) (by positivity)
      (sub_two_mul_lt_two (by omega) (by positivity) hD')
      (hypDirForm_sub hs.ne' (hz' i).2 (hz' j).2) (by
        have h2 := hedge i j hij
        rwa [← hzz' i, ← hzz' j] at h2)
    have h2 : sinh R / 2 * shortEdge n (2 * sinh (D / 2) / sinh R) ≤
        sinh (dist (z' i) (z' j) / 2) := by
      rw [le_div_iff₀ hs] at h1
      linarith
    have h3 := (arsinh_le_arsinh.2 h2).trans_eq (arsinh_sinh _)
    linarith

/-- **The equality case** (B. V. Dekster, *The Jung theorem for spherical and hyperbolic spaces*
(1995), Theorem 2 (ii), formula (1.9)). If a compact set `S` in `Hⁿ`, `n ≥ 2`, of circumradius
`R > 0` has the least possible diameter `D = 2 arsinh(√((n + 1)/(2n)) sinh R)`, then it contains
`n + 1` points at distance `R` from the circumcenter with all pairwise distances equal to `D`. -/
theorem exists_equidistant_of_diam_eq_arsinh {n : ℕ} (hn : 2 ≤ n) (hE : finrank ℝ E = n)
    {S : Set (HyperbolicSpace E)} (hS : IsCompact S) {c : HyperbolicSpace E}
    (hc : IsCircumcenter S c) (hR : 0 < circumradius S)
    (hD : diam S = 2 * arsinh (√((n + 1) / (2 * n)) * sinh (circumradius S))) :
    ∃ z : Fin (n + 1) → HyperbolicSpace E, (∀ i, z i ∈ S) ∧
      (∀ i, dist (z i) c = circumradius S) ∧ ∀ i j, i ≠ j → dist (z i) (z j) = diam S := by
  have hs := sinh_pos_iff.2 hR
  set s := sinh (circumradius S)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlt : ((n : ℝ) + 1) / (2 * n) < n / (2 * (n - 1)) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hlt' : √((n + 1) / (2 * n)) * s < √(n / (2 * ((n : ℝ) - 1))) * s :=
    mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (by positivity) hlt) hs
  obtain ⟨z, -, h1, h2, -, h3⟩ := exists_simplex_of_diam_lt_arsinh hn hE hS hc (by
    rw [hD]
    exact mul_lt_mul_of_pos_left (arsinh_lt_arsinh.2 hlt') two_pos)
  refine ⟨z, h1, h2, fun i j hij ↦ le_antisymm (h3 i j hij).2 (le_of_eq_of_le ?_ (h3 i j hij).1)⟩
  have h4 : sinh (diam S / 2) = √((n + 1) / (2 * n)) * s := by
    rw [hD, mul_div_cancel_left₀ _ two_ne_zero, sinh_arsinh]
  rw [shortEdge_of_mul_sq_eq (by omega)]
  · rw [show s / 2 * (2 * sinh (diam S / 2) / s) = sinh (diam S / 2) by field_simp, h4, ← hD]
  · rw [h4, show 2 * (√(((n : ℝ) + 1) / (2 * n)) * s) / s = 2 * √((n + 1) / (2 * n)) by
      field_simp, mul_pow, sq_sqrt (by positivity)]
    field_simp

/-! ### Sharpness -/

/-- **The bounds are attained** (B. V. Dekster, *The Jung theorem for spherical and hyperbolic
spaces* (1995), Remarks 1 and 2). For `n ≥ 2`, `R > 0` and
`2 arsinh(√((n + 1)/(2n)) sinh R) ≤ D < 2 arsinh(√(n/(2(n - 1))) sinh R)` hyperbolic space `Hⁿ`
contains a set of `n + 1` points of circumradius `R` and diameter `D`, two of which have distance
`2 arsinh((sinh R / 2) λₙ(2 sinh(D/2) / sinh R))`. -/
theorem exists_hyperbolic_circumradius_eq_diam_eq {n : ℕ} (hn : 2 ≤ n) (hE : finrank ℝ E = n)
    {R D : ℝ} (hR0 : 0 < R) (hD1 : 2 * arsinh (√((n + 1) / (2 * n)) * sinh R) ≤ D)
    (hD2 : D < 2 * arsinh (√(n / (2 * (n - 1))) * sinh R)) :
    ∃ z : Fin (n + 1) → HyperbolicSpace E, circumradius (range z) = R ∧ diam (range z) = D ∧
      ∃ i₀ i₁, i₀ ≠ i₁ ∧ dist (z i₀) (z i₁) =
        2 * arsinh (sinh R / 2 * shortEdge n (2 * sinh (D / 2) / sinh R)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < sinh R := sinh_pos_iff.2 hR0
  have hD0 : 0 < D := lt_of_lt_of_le (mul_pos two_pos (arsinh_pos_iff.2 (by positivity))) hD1
  have hsD : 0 < sinh (D / 2) := sinh_pos_iff.2 (by linarith)
  have h1 : √((n + 1) / (2 * n)) * sinh R ≤ sinh (D / 2) := by
    rw [← arsinh_le_arsinh, arsinh_sinh]; linarith
  have h2 : sinh (D / 2) < √(n / (2 * (n - 1))) * sinh R := by
    rw [← arsinh_lt_arsinh, arsinh_sinh]; linarith
  obtain ⟨v, w, hw, hw1, hsum, hunit, hle, i₀, i₁, h01, hd, hother⟩ :=
    exists_simplex_edge_eq_shortEdge (E := E) hn hE (D := 2 * sinh (D / 2) / sinh R)
      (by positivity)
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
  let z : Fin (n + 1) → HyperbolicSpace E := fun i ↦ .ofHyperboloid ⟨(cosh R, sinh R • v i), by
    rw [mem_hyperboloid, minkowskiNormSq_def, norm_smul, hunit, mul_one, norm_eq_abs, sq_abs,
      cosh_sq]
    exact ⟨cosh_pos R, by ring⟩⟩
  have hz (i) : (z i : ℝ × E) = (cosh R, sinh R • v i) := rfl
  -- the hyperbolic distance in terms of the Euclidean distance
  have hdist (i j) : dist (z i) (z j) = 2 * arsinh (sinh R / 2 * dist (v i) (v j)) := by
    have h3 : 0 ≤ sinh (dist (z i) (z j) / 2) := sinh_nonneg_iff.2 (by positivity)
    have h4 : 2 * sinh (dist (z i) (z j) / 2) = sinh R * dist (v i) (v j) := by
      rw [← sq_eq_sq₀ (by positivity) (by positivity), two_mul_sinh_dist_half_sq, mul_pow,
        dist_eq_norm, norm_sub_sq_real, hunit, hunit, hz, hz, lorentz_apply]
      simp only [real_inner_smul_left, real_inner_smul_right]
      linear_combination 2 * cosh_sq R
    rw [show sinh R / 2 * dist (v i) (v j) = sinh (dist (z i) (z j) / 2) by linarith, arsinh_sinh]
    ring
  have hfin : (range z).Finite := finite_range z
  have hDeq : 2 * arsinh (sinh R / 2 * (2 * sinh (D / 2) / sinh R)) = D := by
    rw [show sinh R / 2 * (2 * sinh (D / 2) / sinh R) = sinh (D / 2) by field_simp, arsinh_sinh]
    ring
  refine ⟨z, le_antisymm ?_ ?_, le_antisymm ?_ ?_, i₀, i₁, h01, by rw [hdist, hd]⟩
  · refine (circumradius_le_radiusAt _ .origin).trans (radiusAt_le hR0.le ?_)
    rintro _ ⟨i, rfl⟩
    have h3 := HyperbolicSpace.fst_eq_cosh_dist (z i)
    rw [hz] at h3
    rw [dist_comm]
    exact (cosh_injOn dist_nonneg hR0.le h3.symm).le
  · refine le_ciInf fun c' ↦ ?_
    obtain ⟨i, hi⟩ : ∃ i, cosh R ≤ -lorentz E (z i) c' := by
      by_contra! h
      have h3 : ∑ i, w i * -lorentz E (z i) c' = cosh R * (c' : ℝ × E).1 := by
        have h4 (i) : w i * -lorentz E (z i) c' =
            w i * (cosh R * (c' : ℝ × E).1) - sinh R * ⟪w i • v i, (c' : ℝ × E).2⟫ := by
          rw [hz, lorentz_apply, real_inner_smul_left, real_inner_smul_left]
          ring
        rw [Finset.sum_congr rfl fun i _ ↦ h4 i, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1,
          ← Finset.mul_sum, ← sum_inner, hsum]
        simp
      have h5 : 1 ≤ (c' : ℝ × E).1 := by
        rw [HyperbolicSpace.fst_eq_cosh_dist]; exact one_le_cosh _
      have h6 : ∑ i, w i * -lorentz E (z i) c' < ∑ i, w i * cosh R :=
        Finset.sum_lt_sum_of_nonempty univ_nonempty fun i _ ↦ mul_lt_mul_of_pos_left (h i) (hw i)
      rw [← Finset.sum_mul, hw1, h3] at h6
      nlinarith [cosh_pos R]
    refine le_trans ?_ (dist_le_radiusAt hfin.isBounded ⟨i, rfl⟩ c')
    rwa [← HyperbolicSpace.cosh_dist, cosh_le_cosh, abs_of_pos hR0, abs_of_nonneg dist_nonneg]
      at hi
  · refine diam_le_of_forall_dist_le hD0.le ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hdist, ← hDeq]
    have h3 : dist (v i) (v j) ≤ 2 * sinh (D / 2) / sinh R := by
      by_cases hij : i = j
      · rw [hij, dist_self]; positivity
      by_cases hs : s(i, j) = s(i₀, i₁)
      · rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hd.trans_le hle
        · exact (dist_comm _ _).trans_le (hd.trans_le hle)
      · exact (hother i j hij hs).le
    exact mul_le_mul_of_nonneg_left
      (arsinh_le_arsinh.2 (mul_le_mul_of_nonneg_left h3 (by positivity))) zero_le_two
  · obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), k ∉ ({i₀, i₁} : Finset (Fin (n + 1))) := by
      by_contra! h
      have h3 := Finset.card_le_card fun k (_ : k ∈ Finset.univ) ↦ h k
      have h4 := Finset.card_le_two (a := i₀) (b := i₁)
      rw [Finset.card_univ, Fintype.card_fin] at h3
      omega
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have h3 : dist (v k) (v i₀) = 2 * sinh (D / 2) / sinh R := hother k i₀ hk.1 fun h ↦ by
      rcases Sym2.eq_iff.1 h with h | h
      · exact hk.1 h.1
      · exact hk.2 h.1
    rw [← h3, ← hdist] at hDeq
    exact hDeq.symm.trans_le (dist_le_diam_of_mem hfin.isBounded ⟨k, rfl⟩ ⟨i₀, rfl⟩)

end TopComb.Jung
