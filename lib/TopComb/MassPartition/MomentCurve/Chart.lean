module

public import TopComb.MassPartition.MomentCurve.Windows

/-!
# The reference map is a local homeomorphism at its zeros

Near the zero of a set `S`, the reference map in Walsh coordinates (`Dihedral.coordMap`) has an
explicit inverse. A point `x` of the chart source `chartSrc` (the polynomials have the signs of
the reference at the test points) has one root `ρ_{l,j}` in each window; the measures of the
regions are the gaps between the roots, so the Walsh coordinates are
`|u₀| |u₁|` times an invertible affine function of the roots, and `refG x = (v₀, v₁)`. Conversely,
from Walsh coordinates `w` and `g = (v₀, v₁)` the inverse Walsh transform (`invW`) of
`w / (|u₀| |u₁|)`, with `|uᵢ| = √(1 − |vᵢ|²)`, gives the gaps, hence the roots
(`chartRoots`), and the polynomials `∏ (X − ρ_{l,j})` scaled to `|uᵢ|` give the point
(`chartInv`). This needs no inverse function theorem.

* `exists_chart`: an open partial homeomorphism with source `chartSrc` and function `coordMap`;
* `isLocalHomeomorphOn_ref`: `coordMap` is a local homeomorphism on the zeros.
-/

@[expose] public section

noncomputable section

open Finset Polynomial MeasureTheory Topology
open TopComb.Dihedral TopComb.Products

namespace TopComb.MassPartition

variable {c e m : ℕ}

/-! ### The part `ℝ^e` -/

/-- The point of `ℝ^{c+1} × ℝ^e` with polynomial part `0` and part `v ∈ ℝ^e`. -/
def vEmbed (c e : ℕ) (v : Fin e → ℝ) : EuclideanSpace ℝ (Fin (c + e + 1)) :=
  WithLp.toLp 2 fun i => if h : c + 1 ≤ (i : ℕ) then v ⟨i - (c + 1), by omega⟩ else 0

@[simp] theorem vEmbed_uIdx (v : Fin e → ℝ) (j : Fin (c + 1)) : vEmbed c e v (uIdx c e j) = 0 := by
  have : ¬(c + 1 ≤ (uIdx c e j : ℕ)) := by rw [uIdx_val]; omega
  simp only [vEmbed, PiLp.toLp_apply, this, dite_false]

@[simp] theorem vEmbed_vIdx (v : Fin e → ℝ) (k : Fin e) : vEmbed c e v (vIdx c e k) = v k := by
  have : c + 1 ≤ (vIdx c e k : ℕ) := by rw [vIdx_val]; omega
  simp only [vEmbed, PiLp.toLp_apply, this, dite_true]
  congr 1
  ext
  simp

theorem continuous_vEmbed : Continuous (vEmbed c e) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

/-- The `v`-coordinates of a point. -/
def vPart (c e : ℕ) (x : EuclideanSpace ℝ (Fin (c + e + 1))) (k : Fin e) : ℝ := x (vIdx c e k)

theorem eq_embedPoly_add_vEmbed (x : EuclideanSpace ℝ (Fin (c + e + 1))) :
    x = embedPoly c e (refPoly c e x) + vEmbed c e (vPart c e x) := by
  ext i
  simp only [embedPoly, vEmbed, vPart, PiLp.add_apply]
  by_cases h : (i : ℕ) ≤ c
  · have h' : ¬(c + 1 ≤ (i : ℕ)) := by omega
    simp only [h, h', ite_true, dite_false, add_zero]
    exact (coeff_refPoly (c := c) (e := e) x ⟨i, Nat.lt_succ_of_le h⟩).symm
  · have h' : c + 1 ≤ (i : ℕ) := by omega
    simp only [h, h', ite_false, dite_true, zero_add]
    refine congrArg (fun j => x j) (Fin.ext ?_)
    rw [vIdx_val]
    simp only
    omega

theorem refPoly_add_vEmbed (x : EuclideanSpace ℝ (Fin (c + e + 1))) (v : Fin e → ℝ) :
    refPoly c e (x + vEmbed c e v) = refPoly c e x := by
  simp [refPoly]

theorem refPoly_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin (c + e + 1))) :
    refPoly c e (r • x) = C r * refPoly c e x := by
  simp only [refPoly, PiLp.smul_apply, smul_eq_mul, C_mul, mul_sum, mul_assoc]

theorem uNorm_add_vEmbed (x : EuclideanSpace ℝ (Fin (c + e + 1))) (v : Fin e → ℝ) :
    uNorm c e (x + vEmbed c e v) = uNorm c e x := by
  simp [uNorm]

theorem uNorm_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin (c + e + 1))) :
    uNorm c e (r • x) = |r| * uNorm c e x := by
  simp only [uNorm, PiLp.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
  rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

theorem uNorm_eq_coefNorm (x : EuclideanSpace ℝ (Fin (c + e + 1))) :
    uNorm c e x = coefNorm c (refPoly c e x) := by
  simp only [uNorm, coefNorm, coeff_refPoly]

theorem coefNorm_C_mul (r : ℝ) (P : ℝ[X]) : coefNorm c (C r * P) = |r| * coefNorm c P := by
  simp only [coefNorm, coeff_C_mul, mul_pow, ← mul_sum]
  rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

theorem uNorm_pos_of_refPoly_ne_zero {x : EuclideanSpace ℝ (Fin (c + e + 1))}
    (h : refPoly c e x ≠ 0) : 0 < uNorm c e x := by
  rw [uNorm_eq_coefNorm]
  exact coefNorm_pos h (natDegree_refPoly_le x)

/-- `|v|²`. -/
def gNormSq (v : Fin e → ℝ) : ℝ := ∑ k, v k ^ 2

theorem gNormSq_nonneg (v : Fin e → ℝ) : 0 ≤ gNormSq v := sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_gNormSq : Continuous (gNormSq (e := e)) := by
  unfold gNormSq
  fun_prop

/-- On the sphere, `|u|² = 1 − |v|²`. -/
theorem uNorm_sq_of_norm {x : EuclideanSpace ℝ (Fin (c + e + 1))} (hx : ‖x‖ = 1) :
    uNorm c e x ^ 2 = 1 - gNormSq (vPart c e x) := by
  have := uNorm_sq_add (c := c) (e := e) x
  rw [hx] at this
  simp only [gNormSq, vPart]
  linarith

theorem sqrt_one_sub_gNormSq {x : EuclideanSpace ℝ (Fin (c + e + 1))} (hx : ‖x‖ = 1) :
    √(1 - gNormSq (vPart c e x)) = uNorm c e x := by
  rw [← uNorm_sq_of_norm hx, Real.sqrt_sq (uNorm_nonneg x)]

/-! ### Inverse Walsh transform on `(ℤ/2)²` -/

/-- The function on `(ℤ/2)²` with sum zero and Walsh coordinates `z` at `{0}`, `{1}`, `{0,1}`. -/
def invW (z : Fin 3 → ℝ) (γ : Fin 2 → ZMod 2) : ℝ :=
  (1 / 4) * ∑ j, walshSign (∑ i ∈ walshSet j, γ i) * z j

theorem walsh_invW (z : Fin 3 → ℝ) (j : Fin 3) : walsh (invW z) (walshSet j) = z j := by
  simp only [walsh, invW, sum_pattern, Fin.sum_univ_three]
  fin_cases j <;>
    simp [walshSet, walshSign_add, walshSign_zero, walshSign_one, Fin.sum_univ_two] <;> ring

theorem sum_invW (z : Fin 3 → ℝ) : ∑ γ, invW z γ = 0 := by
  simp only [invW, sum_pattern, Fin.sum_univ_three]
  simp [walshSet, walshSign_add, walshSign_zero, walshSign_one, Fin.sum_univ_two]
  ring

theorem walsh_sub (y y' : (Fin 2 → ZMod 2) → ℝ) (T : Finset (Fin 2)) :
    walsh (y - y') T = walsh y T - walsh y' T := by
  simp only [walsh, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem walsh_smul (r : ℝ) (y : (Fin 2 → ZMod 2) → ℝ) (T : Finset (Fin 2)) :
    walsh (r • y) T = r * walsh y T := by
  simp only [walsh, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- Walsh inversion on `(ℤ/2)²` for functions with sum zero. -/
theorem invW_walsh {y : (Fin 2 → ZMod 2) → ℝ} (hy : ∑ γ, y γ = 0) :
    invW (fun j => walsh y (walshSet j)) = y := by
  have h := eq_zero_of_walsh (y := y - invW fun j => walsh y (walshSet j))
    (by simp only [Pi.sub_apply, sum_sub_distrib, hy, sum_invW, sub_zero]) fun T hT => by
      have hT' : T = walshSet 0 ∨ T = walshSet 1 ∨ T = walshSet 2 := by
        revert hT; revert T; decide
      rw [walsh_sub]
      rcases hT' with rfl | rfl | rfl <;> rw [walsh_invW, sub_self]
  exact (sub_eq_zero.mp h).symm

/-! ### Roots from gaps -/

/-- The roots `a_l + len₀`, `a_l + len₀ + len₁`, `a_l + len₀ + len₁ + len₂`. -/
def rootsOfLen (a₀ : ℝ) (len : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![a₀ + len 0, a₀ + len 0 + len 1, a₀ + len 0 + len 1 + len 2]

/-- The lengths of the four gaps of `I_l` cut by `r`. -/
def lenOf (a b : Fin m → ℝ) (l : Fin m) (r : Fin 3 → ℝ) (k : Fin 4) : ℝ :=
  gapHi b l r k - gapLo a l r k

theorem lenOf_rootsOfLen (a b : Fin m → ℝ) (l : Fin m) {len : Fin 4 → ℝ}
    (h : ∑ k, len k = b l - a l) : lenOf a b l (rootsOfLen (a l) len) = len := by
  rw [Fin.sum_univ_four] at h
  funext k
  fin_cases k <;> simp [lenOf, rootsOfLen, gapHi, gapLo]
  linarith

theorem rootsOfLen_lenOf (a b : Fin m → ℝ) (l : Fin m) (r : Fin 3 → ℝ) :
    rootsOfLen (a l) (lenOf a b l r) = r := by
  funext j
  fin_cases j <;> simp [lenOf, rootsOfLen, gapHi, gapLo]

/-! ### Lifting polynomials to the sphere -/

/-- The point with polynomial part `σ √(1 − |v|²) P / |P|` and part `v`. -/
def liftPt (c e : ℕ) (σ : ℝ) (P : ℝ[X]) (v : Fin e → ℝ) : EuclideanSpace ℝ (Fin (c + e + 1)) :=
  (σ * √(1 - gNormSq v) / coefNorm c P) • embedPoly c e P + vEmbed c e v

theorem vPart_liftPt (σ : ℝ) (P : ℝ[X]) (v : Fin e → ℝ) : vPart c e (liftPt c e σ P v) = v := by
  funext k
  simp [vPart, liftPt]

theorem refPoly_liftPt (σ : ℝ) {P : ℝ[X]} (hd : P.natDegree ≤ c) (v : Fin e → ℝ) :
    refPoly c e (liftPt c e σ P v) = C (σ * √(1 - gNormSq v) / coefNorm c P) * P := by
  rw [liftPt, refPoly_add_vEmbed, refPoly_smul, refPoly_embedPoly hd]

theorem uNorm_liftPt {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {P : ℝ[X]} (hP : P ≠ 0)
    (hd : P.natDegree ≤ c) (v : Fin e → ℝ) :
    uNorm c e (liftPt c e σ P v) = √(1 - gNormSq v) := by
  have hpos := coefNorm_pos hP hd
  rw [liftPt, uNorm_add_vEmbed, uNorm_smul, uNorm_embedPoly, abs_div, abs_mul,
    abs_of_pos hpos, abs_of_nonneg (Real.sqrt_nonneg _), div_mul_cancel₀ _ hpos.ne']
  rcases hσ with rfl | rfl <;> simp

theorem norm_liftPt {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {P : ℝ[X]} (hP : P ≠ 0)
    (hd : P.natDegree ≤ c) {v : Fin e → ℝ} (hv : gNormSq v ≤ 1) : ‖liftPt c e σ P v‖ = 1 := by
  have h := uNorm_sq_add (c := c) (e := e) (liftPt c e σ P v)
  rw [uNorm_liftPt hσ hP hd, Real.sq_sqrt (by linarith)] at h
  have hv' : ∑ k, liftPt c e σ P v (vIdx c e k) ^ 2 = gNormSq v := by
    simp only [gNormSq]
    exact sum_congr rfl fun k _ => by
      have := congrFun (vPart_liftPt (c := c) σ P v) k
      simp only [vPart] at this
      rw [this]
  rw [hv'] at h
  nlinarith [norm_nonneg (liftPt c e σ P v)]

/-- A point of norm one as a point of the sphere (a fixed point otherwise). -/
def toSphere {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1))) : Examples.Sphere n :=
  if h : ‖u‖ = 1 then ⟨u, by simpa using h⟩ else ⟨EuclideanSpace.single 0 1, by simp⟩

theorem toSphere_val {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1))} (h : ‖u‖ = 1) :
    (toSphere u : EuclideanSpace ℝ (Fin (n + 1))) = u := by
  simp [toSphere, h]

/-! ### The chart -/

/-- `|u₀| |u₁| = √(1 − |v₀|²) √(1 − |v₁|²)`. -/
def sNorm (g : Fin 2 → Fin e → ℝ) : ℝ := √(1 - gNormSq (g 0)) * √(1 - gNormSq (g 1))

/-- The roots with gaps `|I_l| (invW (w_l / s) (refPat l k) + 1/4)`. -/
def chartRoots (a b : Fin m → ℝ) (S : Finset (Fin m)) (σ₀ σ₁ : ℝ) (w : Fin m → Fin 3 → ℝ)
    (s : ℝ) (l : Fin m) : Fin 3 → ℝ :=
  rootsOfLen (a l) fun k =>
    (b l - a l) * (invW (fun j => w l j / s) (refPat a b S σ₀ σ₁ l k) + 1 / 4)

/-- The inverse of the chart. -/
def chartInv (c e : ℕ) (a b : Fin m → ℝ) (S : Finset (Fin m)) (σ₀ σ₁ : ℝ)
    (y : (Fin m → Fin 3 → ℝ) × (Fin 2 → Fin e → ℝ)) : Pt (c + e) :=
  ![toSphere (liftPt c e σ₀ (rootsPoly (chartRoots a b S σ₀ σ₁ y.1 (sNorm y.2)) (own S)) (y.2 0)),
    toSphere (liftPt c e σ₁ (rootsPoly (chartRoots a b S σ₀ σ₁ y.1 (sNorm y.2)) (own Sᶜ)) (y.2 1))]

/-- The chart source: the polynomials have the signs of the reference at the test points. -/
def chartSrc (c e : ℕ) (a b : Fin m → ℝ) (S : Finset (Fin m)) (σ₀ σ₁ : ℝ) : Set (Pt (c + e)) :=
  {x | InChart a b S σ₀ (refPoly c e (x 0)) ∧ InChart a b Sᶜ σ₁ (refPoly c e (x 1))}

/-- The chart target: `|vᵢ| < 1` and the roots lie in their windows. -/
def chartTgt (a b : Fin m → ℝ) (S : Finset (Fin m)) (σ₀ σ₁ : ℝ) :
    Set ((Fin m → Fin 3 → ℝ) × (Fin 2 → Fin e → ℝ)) :=
  {y | (∀ i, gNormSq (y.2 i) < 1) ∧
    ∀ p : Fin m × Fin 3, chartRoots a b S σ₀ σ₁ y.1 (sNorm y.2) p.1 p.2 ∈ window a b p}

theorem refG_eq_vPart (x : Pt (c + e)) (i : Fin 2) :
    refG c e x i = vPart c e (x i : EuclideanSpace ℝ (Fin (c + e + 1))) := rfl

theorem sNorm_refG (x : Pt (c + e)) :
    sNorm (refG c e x) = uNorm c e (x 0 : EuclideanSpace ℝ (Fin (c + e + 1))) *
      uNorm c e (x 1 : EuclideanSpace ℝ (Fin (c + e + 1))) := by
  rw [sNorm, refG_eq_vPart, refG_eq_vPart, sqrt_one_sub_gNormSq (by simp),
    sqrt_one_sub_gNormSq (by simp)]

theorem refPat_sum {a b : Fin m → ℝ} (hI : Intervals a b) (S : Finset (Fin m)) {σ₀ σ₁ : ℝ}
    (h₀ : σ₀ ≠ 0) (h₁ : σ₁ ≠ 0) (l : Fin m) (f : (Fin 2 → ZMod 2) → ℝ) :
    ∑ k, f (refPat a b S σ₀ σ₁ l k) = ∑ β, f β :=
  (Equiv.ofBijective _ (refPat_bijective hI S h₀ h₁ l)).sum_comp f

theorem eq_of_refPat {a b : Fin m → ℝ} (hI : Intervals a b) (S : Finset (Fin m)) {σ₀ σ₁ : ℝ}
    (h₀ : σ₀ ≠ 0) (h₁ : σ₁ ≠ 0) (l : Fin m) {f f' : (Fin 2 → ZMod 2) → ℝ}
    (h : ∀ k, f (refPat a b S σ₀ σ₁ l k) = f' (refPat a b S σ₀ σ₁ l k)) : f = f' := by
  funext β
  obtain ⟨k, rfl⟩ := (refPat_bijective hI S h₀ h₁ l).2 β
  exact h k

/-- On a root family, `refF` is `|u₀| |u₁|` times the normalized gap lengths minus `1/4`. -/
theorem refF_refPat {a b : Fin m → ℝ} (hI : Intervals a b) {S : Finset (Fin m)} {σ₀ σ₁ : ℝ}
    {x : Pt (c + e)} {ρ : Fin m → Fin 3 → ℝ}
    (h : RootFamily a b S (refPoly c e (x 0)) (refPoly c e (x 1)) ρ)
    (h₀ : 0 < (refPoly c e (x 0)).leadingCoeff * σ₀)
    (h₁ : 0 < (refPoly c e (x 1)).leadingCoeff * σ₁) (l : Fin m) (k : Fin 4) :
    refF c e a b x l (refPat a b S σ₀ σ₁ l k) =
      uNorm c e (x 0 : EuclideanSpace ℝ (Fin (c + e + 1))) *
        uNorm c e (x 1 : EuclideanSpace ℝ (Fin (c + e + 1))) *
          (lenOf a b l (ρ l) k / (b l - a l) - 1 / 4) := by
  rw [refF, h.measureReal_refRegion hI h₀ h₁ l k]
  rfl

theorem sigma_ne_zero_of_pos {r σ : ℝ} (h : 0 < r * σ) : σ ≠ 0 := by
  rintro rfl
  rw [mul_zero] at h
  exact lt_irrefl 0 h

/-- From the Walsh coordinates of a point of the source, `chartRoots` recovers its roots. -/
theorem chartRoots_coordMap {a b : Fin m → ℝ} (hI : Intervals a b) {S : Finset (Fin m)}
    {σ₀ σ₁ : ℝ} {x : Pt (c + e)} {ρ : Fin m → Fin 3 → ℝ}
    (h : RootFamily a b S (refPoly c e (x 0)) (refPoly c e (x 1)) ρ)
    (h₀ : 0 < (refPoly c e (x 0)).leadingCoeff * σ₀)
    (h₁ : 0 < (refPoly c e (x 1)).leadingCoeff * σ₁) :
    chartRoots a b S σ₀ σ₁ (coordMap (refF c e a b) (refG c e) x).1
      (sNorm (coordMap (refF c e a b) (refG c e) x).2) = ρ := by
  have hP : refPoly c e (x 0) ≠ 0 := fun h0 => h.lc_P (by rw [h0, leadingCoeff_zero])
  have hQ : refPoly c e (x 1) ≠ 0 := fun h0 => h.lc_Q (by rw [h0, leadingCoeff_zero])
  have hs : 0 < uNorm c e (x 0 : EuclideanSpace ℝ (Fin (c + e + 1))) *
      uNorm c e (x 1 : EuclideanSpace ℝ (Fin (c + e + 1))) :=
    mul_pos (uNorm_pos_of_refPoly_ne_zero hP) (uNorm_pos_of_refPoly_ne_zero hQ)
  have hσ₀ := sigma_ne_zero_of_pos h₀
  have hσ₁ := sigma_ne_zero_of_pos h₁
  funext l
  simp only [coordMap, chartRoots, sNorm_refG]
  set s := uNorm c e (x 0 : EuclideanSpace ℝ (Fin (c + e + 1))) *
    uNorm c e (x 1 : EuclideanSpace ℝ (Fin (c + e + 1)))
  have hy : (fun j => walsh (refF c e a b x l) (walshSet j) / s) =
      fun j => walsh (s⁻¹ • refF c e a b x l) (walshSet j) := by
    funext j; rw [walsh_smul]; field_simp
  have hsum : ∑ β, (s⁻¹ • refF c e a b x l) β = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, sum_refF a b hI.lt x l, mul_zero]
  rw [hy, invW_walsh hsum]
  conv_rhs => rw [← rootsOfLen_lenOf a b l (ρ l)]
  congr 1
  funext k
  rw [Pi.smul_apply, refF_refPat hI h h₀ h₁ l k, smul_eq_mul]
  have hL := sub_pos.mpr (hI.lt l)
  field_simp
  ring

/-- A point of the sphere is the lift of its polynomial divided by its leading coefficient. -/
theorem liftPt_eq_self {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : EuclideanSpace ℝ (Fin (c + e + 1))}
    (hx : ‖x‖ = 1) {R : ℝ[X]} (hR0 : R ≠ 0)
    (hR : refPoly c e x = C (refPoly c e x).leadingCoeff * R)
    (hpos : 0 < (refPoly c e x).leadingCoeff * σ) : liftPt c e σ R (vPart c e x) = x := by
  set lc := (refPoly c e x).leadingCoeff
  have hlc : lc ≠ 0 := fun h0 => by rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hdeg : R.natDegree ≤ c := by
    have := natDegree_refPoly_le (c := c) (e := e) x
    rwa [hR, natDegree_C_mul hlc] at this
  have hRc := coefNorm_pos hR0 hdeg
  have hu : √(1 - gNormSq (vPart c e x)) = |lc| * coefNorm c R := by
    rw [sqrt_one_sub_gNormSq hx, uNorm_eq_coefNorm, hR, coefNorm_C_mul]
  have hsc : σ * √(1 - gNormSq (vPart c e x)) / coefNorm c R = lc := by
    rw [hu, mul_div_assoc, mul_div_assoc, div_self hRc.ne', mul_one]
    rcases hσ with rfl | rfl
    · rw [one_mul, abs_of_pos (by linarith)]
    · rw [abs_of_neg (by linarith)]; ring
  conv_rhs => rw [eq_embedPoly_add_vEmbed x, hR, embedPoly_C_mul]
  rw [liftPt, hsc]

/-- **Left inverse.** -/
theorem chartInv_coordMap {a b : Fin m → ℝ} (hI : Intervals a b) (hm : 0 < m)
    (hc : 2 * c = 3 * m) {S : Finset (Fin m)} (hS : 2 * S.card = m) {σ₀ σ₁ : ℝ}
    (hσ₀ : σ₀ = 1 ∨ σ₀ = -1) (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) {x : Pt (c + e)}
    (hx : x ∈ chartSrc c e a b S σ₀ σ₁) :
    chartInv c e a b S σ₀ σ₁ (coordMap (refF c e a b) (refG c e) x) = x := by
  obtain ⟨ρ, hF, h₀, h₁⟩ := hI.rootFamily_of_inChart hm hc hS hx.1 hx.2
    (natDegree_refPoly_le _) (natDegree_refPoly_le _)
  have hρ := chartRoots_coordMap hI hF h₀ h₁
  funext i
  apply Subtype.ext
  fin_cases i
  · simp only [chartInv, hρ, Fin.zero_eta, Matrix.cons_val_zero]
    have hlift := liftPt_eq_self hσ₀ (x := (x 0 : EuclideanSpace ℝ (Fin (c + e + 1))))
      (by simp) (rootsPoly_monic ρ (own S)).ne_zero hF.eq_P h₀
    rw [show (coordMap (refF c e a b) (refG c e) x).2 0 = vPart c e (x 0 :
      EuclideanSpace ℝ (Fin (c + e + 1))) from rfl, hlift, toSphere_val (by simp)]
  · simp only [chartInv, hρ, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hlift := liftPt_eq_self hσ₁ (x := (x 1 : EuclideanSpace ℝ (Fin (c + e + 1))))
      (by simp) (rootsPoly_monic ρ (own Sᶜ)).ne_zero hF.eq_Q h₁
    rw [show (coordMap (refF c e a b) (refG c e) x).2 1 = vPart c e (x 1 :
      EuclideanSpace ℝ (Fin (c + e + 1))) from rfl, hlift, toSphere_val (by simp)]

/-- **The source maps to the target.** -/
theorem coordMap_mem_chartTgt {a b : Fin m → ℝ} (hI : Intervals a b) (hm : 0 < m)
    (hc : 2 * c = 3 * m) {S : Finset (Fin m)} (hS : 2 * S.card = m) {σ₀ σ₁ : ℝ}
    {x : Pt (c + e)} (hx : x ∈ chartSrc c e a b S σ₀ σ₁) :
    coordMap (refF c e a b) (refG c e) x ∈ chartTgt a b S σ₀ σ₁ := by
  obtain ⟨ρ, hF, h₀, h₁⟩ := hI.rootFamily_of_inChart hm hc hS hx.1 hx.2
    (natDegree_refPoly_le _) (natDegree_refPoly_le _)
  have hρ := chartRoots_coordMap hI hF h₀ h₁
  refine ⟨fun i => ?_, fun p => ?_⟩
  · have hPi : refPoly c e (x i : EuclideanSpace ℝ (Fin (c + e + 1))) ≠ 0 := by
      fin_cases i
      · exact fun h0 => hF.lc_P (by simp only [Fin.zero_eta] at h0 ⊢; rw [h0, leadingCoeff_zero])
      · exact fun h0 => hF.lc_Q (by simp only [Fin.mk_one] at h0 ⊢; rw [h0, leadingCoeff_zero])
    have h1 := uNorm_sq_of_norm (c := c) (e := e) (x := (x i : EuclideanSpace ℝ (Fin (c + e + 1))))
      (by simp)
    have h2 := uNorm_pos_of_refPoly_ne_zero hPi
    change gNormSq (vPart c e (x i : EuclideanSpace ℝ (Fin (c + e + 1)))) < 1
    nlinarith
  · rw [hρ]
    exact hF.mem p

theorem liftPt_facts {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {R : ℝ[X]} (hR : R.Monic)
    (hd : R.natDegree ≤ c) {v : Fin e → ℝ} (hv : gNormSq v < 1) :
    ‖liftPt c e σ R v‖ = 1 ∧
      refPoly c e (liftPt c e σ R v) =
        C (refPoly c e (liftPt c e σ R v)).leadingCoeff * R ∧
      0 < (refPoly c e (liftPt c e σ R v)).leadingCoeff * σ := by
  have hR0 := hR.ne_zero
  have hpos := coefNorm_pos hR0 hd
  have hsq : 0 < √(1 - gNormSq v) := Real.sqrt_pos.mpr (by linarith)
  have hlc : (refPoly c e (liftPt c e σ R v)).leadingCoeff =
      σ * √(1 - gNormSq v) / coefNorm c R := by
    rw [refPoly_liftPt σ hd, leadingCoeff_mul, leadingCoeff_C, hR.leadingCoeff, mul_one]
  refine ⟨norm_liftPt hσ hR0 hd hv.le, ?_, ?_⟩
  · rw [hlc, refPoly_liftPt σ hd]
  · rw [hlc]
    have : σ * √(1 - gNormSq v) / coefNorm c R * σ = σ ^ 2 * √(1 - gNormSq v) / coefNorm c R := by
      ring
    rw [this]
    rcases hσ with rfl | rfl <;> norm_num <;> positivity

theorem natDegree_rootsPoly_own {a b : Fin m → ℝ} (hI : Intervals a b) (hc : 2 * c = 3 * m)
    {S : Finset (Fin m)} (hS : 2 * S.card = m) (ρ : Fin m → Fin 3 → ℝ) :
    (rootsPoly ρ (own S)).natDegree ≤ c := by
  rw [natDegree_rootsPoly, hI.card_own hc hS]

/-- The point `chartInv y` of a point `y` of the target, and its root family. -/
theorem chartInv_spec {a b : Fin m → ℝ} (hI : Intervals a b) (hc : 2 * c = 3 * m)
    {S : Finset (Fin m)} (hS : 2 * S.card = m) {σ₀ σ₁ : ℝ} (hσ₀ : σ₀ = 1 ∨ σ₀ = -1)
    (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) {y : (Fin m → Fin 3 → ℝ) × (Fin 2 → Fin e → ℝ)}
    (hy : y ∈ chartTgt a b S σ₀ σ₁) :
    RootFamily a b S (refPoly c e (chartInv c e a b S σ₀ σ₁ y 0))
        (refPoly c e (chartInv c e a b S σ₀ σ₁ y 1)) (chartRoots a b S σ₀ σ₁ y.1 (sNorm y.2)) ∧
      0 < (refPoly c e (chartInv c e a b S σ₀ σ₁ y 0)).leadingCoeff * σ₀ ∧
      0 < (refPoly c e (chartInv c e a b S σ₀ σ₁ y 1)).leadingCoeff * σ₁ ∧
      (∀ i, vPart c e (chartInv c e a b S σ₀ σ₁ y i : EuclideanSpace ℝ (Fin (c + e + 1))) =
        y.2 i) ∧
      uNorm c e (chartInv c e a b S σ₀ σ₁ y 0 : EuclideanSpace ℝ (Fin (c + e + 1))) *
        uNorm c e (chartInv c e a b S σ₀ σ₁ y 1 : EuclideanSpace ℝ (Fin (c + e + 1))) =
          sNorm y.2 := by
  set ρ := chartRoots a b S σ₀ σ₁ y.1 (sNorm y.2)
  have hd0 := natDegree_rootsPoly_own hI hc hS ρ
  have hd1 := natDegree_rootsPoly_own hI hc (two_mul_card_compl hS) ρ
  obtain ⟨n0, e0, p0⟩ := liftPt_facts (c := c) hσ₀ (rootsPoly_monic ρ (own S)) hd0 (hy.1 0)
  obtain ⟨n1, e1, p1⟩ := liftPt_facts (c := c) hσ₁ (rootsPoly_monic ρ (own Sᶜ)) hd1 (hy.1 1)
  have hx0 : (chartInv c e a b S σ₀ σ₁ y 0 : EuclideanSpace ℝ (Fin (c + e + 1))) =
      liftPt c e σ₀ (rootsPoly ρ (own S)) (y.2 0) := by
    simp only [chartInv, Matrix.cons_val_zero]
    exact toSphere_val n0
  have hx1 : (chartInv c e a b S σ₀ σ₁ y 1 : EuclideanSpace ℝ (Fin (c + e + 1))) =
      liftPt c e σ₁ (rootsPoly ρ (own Sᶜ)) (y.2 1) := by
    simp only [chartInv, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact toSphere_val n1
  have hlc : ∀ {σ : ℝ} {P : ℝ[X]}, 0 < P.leadingCoeff * σ → P.leadingCoeff ≠ 0 :=
    fun h h0 => by rw [h0, zero_mul] at h; exact lt_irrefl 0 h
  rw [hx0, hx1]
  refine ⟨⟨fun p => hy.2 p, hlc p0, hlc p1, e0, e1⟩, p0, p1, fun i => ?_, ?_⟩
  · fin_cases i
    · simp only [Fin.zero_eta, hx0, vPart_liftPt]
    · simp only [Fin.mk_one, hx1, vPart_liftPt]
  · rw [uNorm_liftPt hσ₀ (rootsPoly_monic ρ (own S)).ne_zero hd0,
      uNorm_liftPt hσ₁ (rootsPoly_monic ρ (own Sᶜ)).ne_zero hd1, sNorm]

theorem chartInv_mem_chartSrc {a b : Fin m → ℝ} (hI : Intervals a b) (hc : 2 * c = 3 * m)
    {S : Finset (Fin m)} (hS : 2 * S.card = m) {σ₀ σ₁ : ℝ} (hσ₀ : σ₀ = 1 ∨ σ₀ = -1)
    (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) {y : (Fin m → Fin 3 → ℝ) × (Fin 2 → Fin e → ℝ)}
    (hy : y ∈ chartTgt a b S σ₀ σ₁) : chartInv c e a b S σ₀ σ₁ y ∈ chartSrc c e a b S σ₀ σ₁ := by
  obtain ⟨hF, h₀, h₁, -, -⟩ := chartInv_spec (c := c) (e := e) hI hc hS hσ₀ hσ₁ hy
  exact ⟨hF.inChart_P hI h₀, hF.inChart_Q hI h₁⟩

/-- **Right inverse.** -/
theorem coordMap_chartInv {a b : Fin m → ℝ} (hI : Intervals a b) (hc : 2 * c = 3 * m)
    {S : Finset (Fin m)} (hS : 2 * S.card = m) {σ₀ σ₁ : ℝ} (hσ₀ : σ₀ = 1 ∨ σ₀ = -1)
    (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) {y : (Fin m → Fin 3 → ℝ) × (Fin 2 → Fin e → ℝ)}
    (hy : y ∈ chartTgt a b S σ₀ σ₁) :
    coordMap (refF c e a b) (refG c e) (chartInv c e a b S σ₀ σ₁ y) = y := by
  obtain ⟨hF, h₀, h₁, hv, hs⟩ := chartInv_spec (c := c) (e := e) hI hc hS hσ₀ hσ₁ hy
  have hσ₀' := sigma_ne_zero_of_pos h₀
  have hσ₁' := sigma_ne_zero_of_pos h₁
  have hspos : 0 < sNorm y.2 := mul_pos (Real.sqrt_pos.mpr (by linarith [hy.1 0]))
    (Real.sqrt_pos.mpr (by linarith [hy.1 1]))
  refine Prod.ext (funext fun l => funext fun j => ?_) (funext fun i => hv i)
  set s := sNorm y.2
  set x := chartInv c e a b S σ₀ σ₁ y
  have hL := sub_pos.mpr (hI.lt l)
  have hsum : ∑ k, (b l - a l) * (invW (fun j => y.1 l j / s) (refPat a b S σ₀ σ₁ l k) + 1 / 4)
      = b l - a l := by
    rw [← mul_sum, sum_add_distrib, refPat_sum hI S hσ₀' hσ₁' l (invW _), sum_invW]
    simp
  have hlen := lenOf_rootsOfLen a b l hsum
  have hFx : refF c e a b x l = s • invW (fun j => y.1 l j / s) := by
    refine eq_of_refPat hI S hσ₀' hσ₁' l fun k => ?_
    rw [refF_refPat hI hF h₀ h₁ l k, hs, Pi.smul_apply, smul_eq_mul]
    have : lenOf a b l (chartRoots a b S σ₀ σ₁ y.1 s l) k =
        (b l - a l) * (invW (fun j => y.1 l j / s) (refPat a b S σ₀ σ₁ l k) + 1 / 4) :=
      congrFun hlen k
    rw [this]
    field_simp
    ring
  change walsh (refF c e a b x l) (walshSet j) = y.1 l j
  rw [hFx, walsh_smul, walsh_invW]
  field_simp

/-! ### Continuity and openness -/

theorem continuous_coordMap_ref (a b : Fin m → ℝ) (hab : ∀ l, a l < b l) :
    Continuous (coordMap (n := c + e) (refF c e a b) (refG c e)) := by
  have hD := isD4Map_ref (c := c) (e := e) a b hab
  refine Continuous.prodMk (continuous_pi fun l => continuous_pi fun j => ?_) hD.continuous_G
  simp only [walsh]
  exact continuous_finsetSum _ fun β _ =>
    continuous_const.mul ((continuous_apply β).comp ((continuous_apply l).comp hD.continuous_F))

theorem continuous_coeff_rootsPoly (O : Finset (Fin m × Fin 3)) (n : ℕ) :
    Continuous fun ρ : Fin m → Fin 3 → ℝ => (rootsPoly ρ O).coeff n := by
  classical
  induction O using Finset.induction_on generalizing n with
  | empty => simp only [rootsPoly, prod_empty]; exact continuous_const
  | insert p O hp ih =>
    simp only [rootsPoly, prod_insert hp, coeff_mul]
    refine continuous_finsetSum _ fun q _ => Continuous.mul ?_ (ih q.2)
    simp only [coeff_sub, coeff_X, coeff_C]
    refine continuous_const.sub ?_
    split_ifs
    · exact (continuous_apply p.2).comp (continuous_apply p.1)
    · exact continuous_const

theorem continuousOn_embedPoly {X : Type*} [TopologicalSpace X] {s : Set X} {f : X → ℝ[X]}
    (hf : ∀ n, ContinuousOn (fun x => (f x).coeff n) s) :
    ContinuousOn (fun x => embedPoly c e (f x)) s := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
  split_ifs
  · exact hf i
  · exact continuousOn_const

theorem continuousOn_coefNorm {X : Type*} [TopologicalSpace X] {s : Set X} {f : X → ℝ[X]}
    (hf : ∀ n, ContinuousOn (fun x => (f x).coeff n) s) :
    ContinuousOn (fun x => coefNorm c (f x)) s := by
  unfold coefNorm
  exact Real.continuous_sqrt.comp_continuousOn
    (continuousOn_finsetSum _ fun j _ => (hf j).pow 2)

theorem continuous_sNorm : Continuous (sNorm (e := e)) := by
  unfold sNorm
  have h : ∀ i : Fin 2, Continuous fun g : Fin 2 → Fin e → ℝ => √(1 - gNormSq (g i)) := fun i =>
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_gNormSq.comp (continuous_apply i)))
  exact (h 0).mul (h 1)

theorem sNorm_pos {g : Fin 2 → Fin e → ℝ} (hg : ∀ i, gNormSq (g i) < 1) : 0 < sNorm g :=
  mul_pos (Real.sqrt_pos.mpr (by linarith [hg 0])) (Real.sqrt_pos.mpr (by linarith [hg 1]))

/-- The set `|vᵢ| < 1`. -/
def gBall (m e : ℕ) : Set ((Fin m → Fin 3 → ℝ) × (Fin 2 → Fin e → ℝ)) :=
  {y | ∀ i, gNormSq (y.2 i) < 1}

theorem isOpen_gBall : IsOpen (gBall m e) := by
  simp only [gBall, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt
    (continuous_gNormSq.comp ((continuous_apply i).comp continuous_snd)) continuous_const

theorem continuousOn_chartRoots (a b : Fin m → ℝ) (S : Finset (Fin m)) (σ₀ σ₁ : ℝ) :
    ContinuousOn (fun y : (Fin m → Fin 3 → ℝ) × (Fin 2 → Fin e → ℝ) =>
      chartRoots a b S σ₀ σ₁ y.1 (sNorm y.2)) (gBall m e) := by
  have hdiv : ∀ l j, ContinuousOn (fun y : (Fin m → Fin 3 → ℝ) × (Fin 2 → Fin e → ℝ) =>
      y.1 l j / sNorm y.2) (gBall m e) := fun l j =>
    ContinuousOn.div
      ((continuous_apply j).comp ((continuous_apply l).comp continuous_fst)).continuousOn
      (continuous_sNorm.comp continuous_snd).continuousOn fun y hy => (sNorm_pos hy).ne'
  have hlen : ∀ l (k : Fin 4), ContinuousOn (fun y : (Fin m → Fin 3 → ℝ) × (Fin 2 → Fin e → ℝ) =>
      (b l - a l) * (invW (fun j => y.1 l j / sNorm y.2) (refPat a b S σ₀ σ₁ l k) + 1 / 4))
      (gBall m e) := fun l k => by
    unfold invW
    exact continuousOn_const.mul ((continuousOn_const.mul (continuousOn_finsetSum _
      fun j _ => continuousOn_const.mul (hdiv l j))).add continuousOn_const)
  refine continuousOn_pi.mpr fun l => continuousOn_pi.mpr fun j => ?_
  fin_cases j <;> simp only [chartRoots, rootsOfLen, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, Fin.isValue]
  · exact continuousOn_const.add (hlen l 0)
  · exact (continuousOn_const.add (hlen l 0)).add (hlen l 1)
  · exact ((continuousOn_const.add (hlen l 0)).add (hlen l 1)).add (hlen l 2)

theorem isOpen_chartTgt (a b : Fin m → ℝ) (S : Finset (Fin m)) (σ₀ σ₁ : ℝ) :
    IsOpen (chartTgt (e := e) a b S σ₀ σ₁) := by
  have hB : IsOpen {ρ : Fin m → Fin 3 → ℝ | ∀ p : Fin m × Fin 3, ρ p.1 p.2 ∈ window a b p} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun p => isOpen_Ioo.preimage
      (f := fun ρ : Fin m → Fin 3 → ℝ => ρ p.1 p.2)
      ((continuous_apply p.2).comp (continuous_apply p.1))
  exact (continuousOn_chartRoots a b S σ₀ σ₁).isOpen_inter_preimage isOpen_gBall hB

theorem isOpen_chartSrc (a b : Fin m → ℝ) (S : Finset (Fin m)) (σ₀ σ₁ : ℝ) :
    IsOpen (chartSrc c e a b S σ₀ σ₁) := by
  have h : ∀ (i : Fin 2) (r t : ℝ), IsOpen {x : Pt (c + e) | 0 < r *
      (refPoly c e (x i : EuclideanSpace ℝ (Fin (c + e + 1)))).eval t} := fun i r t =>
    isOpen_lt continuous_const (continuous_const.mul
      ((continuous_eval_refPoly t).comp (continuous_subtype_val.comp (continuous_apply i))))
  simp only [chartSrc, InChart, Set.ofPred_and, Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun k => h 0 _ _).inter
    (isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun k => h 1 _ _)

theorem continuousOn_liftPt {a b : Fin m → ℝ} (hI : Intervals a b) (hc : 2 * c = 3 * m)
    (S : Finset (Fin m)) (σ₀ σ₁ σ : ℝ) (T : Finset (Fin m))
    (hT : 2 * T.card = m) (i : Fin 2) :
    ContinuousOn (fun y : (Fin m → Fin 3 → ℝ) × (Fin 2 → Fin e → ℝ) =>
      liftPt c e σ (rootsPoly (chartRoots a b S σ₀ σ₁ y.1 (sNorm y.2)) (own T)) (y.2 i))
      (chartTgt a b S σ₀ σ₁) := by
  have hρ : ContinuousOn (fun y : (Fin m → Fin 3 → ℝ) × (Fin 2 → Fin e → ℝ) =>
      chartRoots a b S σ₀ σ₁ y.1 (sNorm y.2)) (chartTgt a b S σ₀ σ₁) :=
    (continuousOn_chartRoots a b S σ₀ σ₁).mono fun y hy => hy.1
  have hcoef : ∀ n, ContinuousOn (fun y : (Fin m → Fin 3 → ℝ) × (Fin 2 → Fin e → ℝ) =>
      (rootsPoly (chartRoots a b S σ₀ σ₁ y.1 (sNorm y.2)) (own T)).coeff n)
      (chartTgt a b S σ₀ σ₁) := fun n =>
    (continuous_coeff_rootsPoly (own T) n).comp_continuousOn hρ
  have hv : Continuous fun y : (Fin m → Fin 3 → ℝ) × (Fin 2 → Fin e → ℝ) => y.2 i :=
    (continuous_apply i).comp continuous_snd
  unfold liftPt
  refine ContinuousOn.add (ContinuousOn.smul (ContinuousOn.div ?_ (continuousOn_coefNorm hcoef)
    fun y _ => (coefNorm_pos (rootsPoly_monic _ _).ne_zero
      (natDegree_rootsPoly_own hI hc hT _)).ne') (continuousOn_embedPoly hcoef))
    (continuous_vEmbed.comp hv).continuousOn
  exact (continuous_const.mul (Real.continuous_sqrt.comp
    (continuous_const.sub (continuous_gNormSq.comp hv)))).continuousOn

theorem continuousOn_chartInv {a b : Fin m → ℝ} (hI : Intervals a b) (hc : 2 * c = 3 * m)
    {S : Finset (Fin m)} (hS : 2 * S.card = m) {σ₀ σ₁ : ℝ} (hσ₀ : σ₀ = 1 ∨ σ₀ = -1)
    (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) :
    ContinuousOn (chartInv c e a b S σ₀ σ₁) (chartTgt a b S σ₀ σ₁) := by
  refine continuousOn_pi.mpr fun i => Topology.IsInducing.subtypeVal.continuousOn_iff.mpr ?_
  fin_cases i
  · refine (continuousOn_liftPt hI hc S σ₀ σ₁ σ₀ S hS 0).congr fun y hy => ?_
    simp only [Function.comp_apply, chartInv, Fin.zero_eta, Matrix.cons_val_zero]
    exact toSphere_val (liftPt_facts hσ₀ (rootsPoly_monic _ _)
      (natDegree_rootsPoly_own hI hc hS _) (hy.1 0)).1
  · refine (continuousOn_liftPt hI hc S σ₀ σ₁ σ₁ Sᶜ (two_mul_card_compl hS) 1).congr
      fun y hy => ?_
    simp only [Function.comp_apply, chartInv, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    exact toSphere_val (liftPt_facts hσ₁ (rootsPoly_monic _ _)
      (natDegree_rootsPoly_own hI hc (two_mul_card_compl hS) _) (hy.1 1)).1

/-- **The chart.** Near the zero of `S`, `coordMap` is an open partial homeomorphism with source
`chartSrc` and the explicit inverse `chartInv`. -/
theorem exists_chart {a b : Fin m → ℝ} (hI : Intervals a b) (hm : 0 < m) (hc : 2 * c = 3 * m)
    {S : Finset (Fin m)} (hS : 2 * S.card = m) {σ₀ σ₁ : ℝ} (hσ₀ : σ₀ = 1 ∨ σ₀ = -1)
    (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) :
    ∃ φ : OpenPartialHomeomorph (Pt (c + e)) ((Fin m → Fin 3 → ℝ) × (Fin 2 → Fin e → ℝ)),
      φ.source = chartSrc c e a b S σ₀ σ₁ ∧ ⇑φ = coordMap (refF c e a b) (refG c e) :=
  ⟨{ toFun := coordMap (refF c e a b) (refG c e)
     invFun := chartInv c e a b S σ₀ σ₁
     source := chartSrc c e a b S σ₀ σ₁
     target := chartTgt a b S σ₀ σ₁
     map_source' := fun _ hx => coordMap_mem_chartTgt hI hm hc hS hx
     map_target' := fun _ hy => chartInv_mem_chartSrc hI hc hS hσ₀ hσ₁ hy
     left_inv' := fun _ hx => chartInv_coordMap hI hm hc hS hσ₀ hσ₁ hx
     right_inv' := fun _ hy => coordMap_chartInv hI hc hS hσ₀ hσ₁ hy
     open_source := isOpen_chartSrc a b S σ₀ σ₁
     open_target := isOpen_chartTgt a b S σ₀ σ₁
     continuousOn_toFun := (continuous_coordMap_ref a b hI.lt).continuousOn
     continuousOn_invFun := continuousOn_chartInv hI hc hS hσ₀ hσ₁ }, rfl, rfl⟩

/-- A zero lies in the chart of its set `S` and the signs of its leading coefficients. -/
theorem zero_mem_chartSrc {a b : Fin m → ℝ} (hI : Intervals a b) (hc : 2 * c = 3 * m)
    {x : Pt (c + e)} (hx : x ∈ zeroSet (refF c e a b) (refG c e)) :
    x ∈ chartSrc c e a b (midSet a b (refPoly c e (x 0)))
      (if 0 < (refPoly c e (x 0)).leadingCoeff then 1 else -1)
      (if 0 < (refPoly c e (x 1)).leadingCoeff then 1 else -1) := by
  obtain ⟨hcard, h0, h1⟩ := zero_normalForm hI hc hx
  set S := midSet a b (refPoly c e (x 0))
  have hdeg : ∀ T : Finset (Fin m), 2 * T.card = m →
      (rootPoly (cutSet a b T)).natDegree ≤ c := fun T hT => by
    rw [hI.rootPoly_cutSet]; exact natDegree_rootsPoly_own hI hc hT _
  have hP : ∀ (i : Fin 2) (T : Finset (Fin m)), 2 * T.card = m →
      (x i : EuclideanSpace ℝ (Fin (c + e + 1))) =
        (refPoly c e (x i)).leadingCoeff • embedPoly c e (rootPoly (cutSet a b T)) →
      refPoly c e (x i) = C (refPoly c e (x i)).leadingCoeff *
        rootsPoly (quarterRoots a b) (own T) := fun i T hT h => by
    conv_lhs => rw [h, refPoly_smul, refPoly_embedPoly (hdeg T hT)]
    rw [hI.rootPoly_cutSet]
  have hP0 := hP 0 S hcard h0
  have hP1 := hP 1 Sᶜ (two_mul_card_compl hcard) h1
  have hne : ∀ i : Fin 2, refPoly c e (x i) ≠ 0 := fun i =>
    refPoly_ne_zero (by rw [zeroSet_uNorm hx i]; norm_num)
  have hF : RootFamily a b S (refPoly c e (x 0)) (refPoly c e (x 1)) (quarterRoots a b) :=
    ⟨hI.quarterRoots_mem, leadingCoeff_ne_zero.mpr (hne 0), leadingCoeff_ne_zero.mpr (hne 1),
      hP0, hP1⟩
  have hsgn : ∀ r : ℝ, r ≠ 0 → 0 < r * (if 0 < r then 1 else -1) := fun r hr => by
    split_ifs with h
    · linarith
    · have := lt_of_le_of_ne (not_lt.mp h) hr; linarith
  exact ⟨hF.inChart_P hI (hsgn _ hF.lc_P), hF.inChart_Q hI (hsgn _ hF.lc_Q)⟩

/-- **Regularity of the reference map** (the zeros are regular, arXiv:1509.02959, Section 4):
`coordMap` is a local homeomorphism on the zeros, for `2c = 3m > 0`. -/
theorem isLocalHomeomorphOn_ref {a b : Fin m → ℝ} (hI : Intervals a b) (hm : 0 < m)
    (hc : 2 * c = 3 * m) :
    IsLocalHomeomorphOn (coordMap (refF c e a b) (refG c e))
      (zeroSet (refF c e a b) (refG c e)) := by
  intro x hx
  have hsgn : ∀ r : ℝ, (if 0 < r then (1 : ℝ) else -1) = 1 ∨ (if 0 < r then (1 : ℝ) else -1) = -1 :=
    fun r => by split_ifs <;> simp
  obtain ⟨φ, hsrc, hφ⟩ := exists_chart (e := e) hI hm hc (zero_normalForm hI hc hx).1
    (hsgn (refPoly c e (x 0)).leadingCoeff) (hsgn (refPoly c e (x 1)).leadingCoeff)
  exact ⟨φ, hsrc ▸ zero_mem_chartSrc hI hc hx, hφ.symm⟩

end TopComb.MassPartition
