module

public import TopComb.Rips.Plateau.Basic
public import TopComb.Rips.Plateau.RotationFamily
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Odd maps from spheres to the space of inscribed regular simplices

Let `F_m` be the space of regular `(m+1)`-simplices inscribed in `S^m`, `J_m = S^m ∗ F_m`, and
`R_m = ρ(2^⌊log₂(m+1)⌋)`, for `m ≥ 1`.

* `coindexGE_simplexSpace`: there is an odd map `S^{R_m - 1} → F_m`, the lower bound
  `coind(F_m) ≥ R_m - 1` of Theorem 3.1;
* `coindexGE_simplexJoin`: there is an odd map `S^{m + R_m} → J_m`, so `coind(J_m) ≥ m + R_m`;
* `two_mul_log_le_radonNumber`, `radonNumber_le`, `tendsto_radonNumber`:
  `2 ⌊log₂(m+1)⌋ ≤ R_m ≤ 2 ⌊log₂(m+1)⌋ + 2`, and `R_m → ∞`;
* `tendsto_simplexAngle`: `(m + 1) (ζ_m - π/2) → 1` for `ζ_m = arccos (-1/(m+1))`.

The numbers are those of S. Lim, F. Mémoli, Q. Wang, *The First Plateau for the Vietoris–Rips
Coindex of Spheres*, arXiv:2612.10355.
-/

@[expose] public section

noncomputable section

open TopComb.Discontinuity TopComb.AlexandrovSpaces Real Filter
open TauCeti (radonHurwitz)
open scoped Topology

namespace TopComb.Rips.Plateau

open Examples CriticalSphere CriticalSphere.RegularFrame

/-- An odd map from a continuous family of rotations `g` with `g(-x) v_i = -g(x) v_{σ i}` for the
vertices `v_i` of the reference simplex `P₀`: the map `x ↦ g(x) P₀`. -/
theorem coindexGE_simplexSpace_of_rotationFamily {m n : ℕ} (g : C(Sphere n, Rotation m))
    (σ : Equiv.Perm (Vertices m))
    (hg : ∀ x i, Matrix.toEuclideanLin (g (-x)).1 ((reference m).ambient i) =
      -Matrix.toEuclideanLin (g x).1 ((reference m).ambient (σ i))) :
    Z2.CoindexGE (SimplexSpace m) n := by
  classical
  refine ⟨⟨fun x => rotateLaw (g x) (referenceUniformLaw m),
    (continuous_rotateLaw_fixed _).comp g.continuous⟩, fun x => ?_⟩
  change rotateLaw (g (-x)) (referenceUniformLaw m) =
    (-1 : ℤˣ) • rotateLaw (g x) (referenceUniformLaw m)
  have hu : (referenceUniformLaw m).1.1.weights.support =
      Finset.univ.image (reference m).vertex := support_regularUniformLawOfFace _ _ _ _
  have hv : ∀ i, rotatePoint (g (-x)) ((reference m).vertex i) =
      (-1 : ℤˣ) • rotatePoint (g x) ((reference m).vertex (σ i)) := fun i => by
    rw [neg_one_units_smul]
    exact AngSphere.ext (hg x i)
  apply zeroMean_eq_of_support_eq
  rw [support_smul_zeroMeanLaws, support_rotateLaw, support_rotateLaw, hu]
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and, hv]
  exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩

/-- For `2t ≤ m + 2` and `1 ≤ n < ρ(m + 1 - t)` there is an odd map `Sⁿ → F_m`. -/
theorem coindexGE_simplexSpace_of_lt {m n t : ℕ} (hn : 1 ≤ n) (ht : 2 * t ≤ m + 2)
    (h : n < radonHurwitz (m + 1 - t)) : Z2.CoindexGE (SimplexSpace m) n := by
  obtain ⟨g, σ, hg⟩ := exists_rotationFamily hn ht h
  exact coindexGE_simplexSpace_of_rotationFamily g σ hg

/-! ### The numbers `R_m` -/

theorem two_mul_log_le_radonNumber (m : ℕ) : 2 * Nat.log 2 (m + 1) ≤ radonNumber m := by
  have hv := Nat.mod_lt (Nat.log 2 (m + 1)) (by norm_num : 0 < 4)
  rw [radonNumber_eq hv (Nat.div_add_mod _ 4).symm]
  generalize hw : Nat.log 2 (m + 1) % 4 = v at hv ⊢
  have h : 2 * v ≤ 2 ^ v := by interval_cases v <;> norm_num
  omega

theorem radonNumber_le (m : ℕ) : radonNumber m ≤ 2 * Nat.log 2 (m + 1) + 2 := by
  have hv := Nat.mod_lt (Nat.log 2 (m + 1)) (by norm_num : 0 < 4)
  rw [radonNumber_eq hv (Nat.div_add_mod _ 4).symm]
  generalize hw : Nat.log 2 (m + 1) % 4 = v at hv ⊢
  have h : 2 ^ v ≤ 2 * v + 2 := by interval_cases v <;> norm_num
  omega

theorem two_le_radonNumber {m : ℕ} (hm : 1 ≤ m) : 2 ≤ radonNumber m := by
  have h := two_mul_log_le_radonNumber m
  have h1 : 0 < Nat.log 2 (m + 1) := Nat.log_pos (by norm_num) (by omega)
  omega

/-- `2 log₂(m+1) - 2 < R_m`. -/
theorem two_mul_logb_sub_lt_radonNumber (m : ℕ) :
    2 * Real.logb 2 (m + 1) - 2 < radonNumber m := by
  have h1 : (2 * Nat.log 2 (m + 1) : ℝ) ≤ radonNumber m := by
    exact_mod_cast two_mul_log_le_radonNumber m
  have h2 : Real.logb 2 (m + 1) < Nat.log 2 (m + 1) + 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) (m + 1)
  linarith

theorem tendsto_radonNumber : Tendsto radonNumber atTop atTop := by
  refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨2 ^ b, fun m hm => ?_⟩
  have h : b ≤ Nat.log 2 (m + 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have := two_mul_log_le_radonNumber m
  omega

/-! ### The lower bounds -/

/-- **There is an odd map `S^{R_m - 1} → F_m`**, for `m ≥ 1`: the lower bound `coind(F_m) ≥ R_m - 1`
of Theorem 3.1 of arXiv:2612.10355. -/
theorem coindexGE_simplexSpace {m : ℕ} (hm : 1 ≤ m) :
    Z2.CoindexGE (SimplexSpace m) (radonNumber m - 1) := by
  have h1 := Nat.pow_log_le_self 2 (show m + 1 ≠ 0 by omega)
  have h2 : m + 1 < 2 ^ Nat.log 2 (m + 1) * 2 :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two (m + 1)
  have h3 := two_le_radonNumber hm
  refine coindexGE_simplexSpace_of_lt (t := m + 1 - 2 ^ Nat.log 2 (m + 1)) (by omega) (by omega) ?_
  rw [Nat.sub_sub_self h1]
  change _ < radonNumber m
  omega

/-- The identity is an odd map `S^m → S^m`, with values in the sphere with the geodesic metric. -/
theorem coindexGE_angSphere (m : ℕ) : Z2.CoindexGE (AngSphere (SphereAmbient m)) m :=
  ⟨⟨AngSphere.homeomorph.symm, AngSphere.homeomorph.symm.continuous⟩, fun x => by
    refine Eq.trans ?_ (neg_one_units_smul _).symm
    rfl⟩

/-- An odd map `Sᵏ → F_m` gives the odd map `S^{m+k+1} ≅ S^m ∗ Sᵏ → J_m`, its join with the
identity. -/
theorem coindexGE_simplexJoin_of_simplexSpace {m k : ℕ} (h : Z2.CoindexGE (SimplexSpace m) k) :
    Z2.CoindexGE (SimplexJoin m) (m + k + 1) :=
  Z2.coindexGE_quotientJoin (coindexGE_angSphere m) h

/-- **There is an odd map `S^{m + R_m} → J_m`**, for `m ≥ 1`: the bound `coind(J_m) ≥ m + R_m` in the
proof of Corollary 3.3 of arXiv:2612.10355. -/
theorem coindexGE_simplexJoin {m : ℕ} (hm : 1 ≤ m) :
    Z2.CoindexGE (SimplexJoin m) (m + radonNumber m) := by
  have h := coindexGE_simplexJoin_of_simplexSpace (coindexGE_simplexSpace hm)
  have h1 := radonNumber_pos m
  rwa [show m + (radonNumber m - 1) + 1 = m + radonNumber m by omega] at h

/-! ### The critical scale -/

theorem simplexAngle_sub_pi_div_two (m : ℕ) :
    simplexAngle m - π / 2 = arcsin (1 / ((m : ℝ) + 1)) := by
  rw [simplexAngle, arccos_eq_pi_div_two_sub_arcsin, neg_div, arcsin_neg]
  ring

/-- `(m + 1) (ζ_m - π/2) → 1`. -/
theorem tendsto_simplexAngle :
    Tendsto (fun m : ℕ => ((m : ℝ) + 1) * (simplexAngle m - π / 2)) atTop (𝓝 1) := by
  have h1 : HasDerivAt arcsin 1 0 := by
    simpa using hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
  have h2 := hasDerivAt_iff_tendsto_slope_zero.1 h1
  have h3 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun m => (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)).ne'⟩
  refine (h2.comp h3).congr fun m => ?_
  simp only [Function.comp_apply, zero_add, arcsin_zero, sub_zero, smul_eq_mul, one_div, inv_inv]
  rw [simplexAngle_sub_pi_div_two, one_div]

end TopComb.Rips.Plateau
