module

public import TopComb.KTheory.ComplexProjective
public import TopComb.KTheory.RealProjectiveGeometry
public import TopComb.KTheory.ProjectiveAlgebra
public import TopComb.KTheory.OddMap
public import TopComb.KTheory.Thom
public import TopComb.KTheory.ComplexProjectiveRing

@[expose] public section

/-!
# `K(ℝP^{2k+1})` as the K-theory of the circle bundle of `H²` over `ℂPᵏ`

Let `π : ℝP^{2k+1} → ℂPᵏ`, `±u ↦ [u]` (with `ℝ^{2k+2} = ℂ^{k+1}`). Through the homeomorphism
`ℝP^{2k+1} ≃ S(H²)` over `ℂPᵏ` (`TopComb.KTheory.rpSphereBundleHomeomorph`), `π` is the
projection of the sphere bundle of `H² = H ⊗ H`, and `π^* H = L_ℂ`, the complexified
tautological line bundle (Atiyah, *K-Theory*, §2.7; Adams, *Vector fields on spheres*, §7).

* the pullback of a line bundle to its own sphere bundle is trivial, because the point of the
  sphere bundle is a unit vector of the fibre; so `π^* [H²] = 1`, i.e. `[L_ℂ]² = 1`;
* together with `y^{k+1} = 0` in `K(ℂPᵏ)` this gives `2ᵏ ([L_ℂ] − 1) = 0`;
* the Gysin sequence of `H²` (half-exactness for `(D(H²), S(H²))` and generation by the Thom
  class) identifies the kernel of `π^*` with the ideal `(1 − [H²]) = (2y + y²)`; so if
  `π^* a · ([L_ℂ] − 1) = 0`, then `a y = (2y + y²) b` in `K(ℂPᵏ)`;
* with `K(ℂPᵏ) ≅ ℤ[y]/(y^{k+1})` and the ring homomorphism `y ↦ −2` to `ℤ/2^{k+1}`, `n y` a
  multiple of `2y + y²` forces `2ᵏ ∣ n`; so `[L_ℂ] − 1` has additive order exactly `2ᵏ`.

* `TopComb.KTheory.Proj.pull_sphereProj_toK_of_rankOne`: a line bundle pulled back to its sphere
  bundle is trivial;
* `TopComb.KTheory.toK_cpLineSq`: `[H²] = [H]²`;
* `TopComb.KTheory.pull_rpToCP_cpLine`: `π^* [H] = [L_ℂ]`, and `pull_rpToCP_cpY`:
  `π^* y = [L_ℂ] − 1`;
* `TopComb.KTheory.pull_rpToCP_eq_zero_iff`: the kernel of `π^*` is the image of
  `K(D(H²), S(H²)) → K(ℂPᵏ)`;
* `TopComb.KTheory.exists_toKZero_eq_mul_cpY`: the reduced Gysin statement;
* `TopComb.Adams.OddGL.exists_toKZero_eq_natCast_mul_cpY`: for an odd family
  `S^{2k+1} → GL_a(ℂ)`, `a y` is in that image;
* `TopComb.KTheory.pull_rpToCP_eq_zero_iff_exists_mul`: with the Thom class of `H²`
  (`TopComb.KTheory.pull_sphereProj_eq_zero_iff_of_isLine`), the kernel of `π^*` is the ideal
  `(2y + y²)`; hence `exists_mul_cpY_eq_of_mul_rpLineC_sub_one`: if `π^* a · ([L_ℂ] − 1) = 0`
  then `a y = (2y + y²) b`, and `TopComb.Adams.OddGL.exists_natCast_mul_cpY_eq` for odd families;
* `TopComb.KTheory.two_pow_dvd_of_intCast_mul_rpLineC_sub_one`: with
  `K(ℂPᵏ) ≅ ℤ[y]/(y^{k+1})` (`TopComb.KTheory.cpRingEquiv`), `n ([L_ℂ] − 1) = 0` forces
  `2ᵏ ∣ n`, and `addOrderOf_rpLineC_sub_one`: **the additive order of `[L_ℂ] − 1` is `2ᵏ`**;
* `TopComb.KTheory.toK_rpLineC_sq`: `[L_ℂ]² = 1` in `K(ℝP^{2k+1})`;
* `TopComb.KTheory.two_pow_nsmul_rpLineC_sub_one`, `addOrderOf_rpLineC_sub_one_dvd`:
  `2ᵏ ([L_ℂ] − 1) = 0`, so the additive order of `[L_ℂ] − 1` divides `2ᵏ`.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix WithLp

/-! ### A line bundle is trivial on its own sphere bundle -/

/-- If `w` is a unit vector and `v` is a unit vector of the line spanned by `w`, the two lines
agree. -/
theorem rankOne_eq_of_rankOne_mulVec {N : ℕ} {v w : Fin N → ℂ} (hw : w ⬝ᵥ star w = 1)
    (hv : v ⬝ᵥ star v = 1) (hvw : rankOne w *ᵥ v = v) : rankOne v = rankOne w := by
  rw [rankOne_mulVec] at hvw
  set c := star w ⬝ᵥ v
  have hc : c * star c = 1 := by
    have h1 := hv
    rw [← hvw, star_smul, smul_dotProduct, dotProduct_smul, hw] at h1
    simpa [smul_eq_mul, mul_comm] using h1
  rw [← hvw, rankOne_smul c hc]

namespace Proj

variable {X : Type*} [TopologicalSpace X] {N : ℕ}

theorem dotProduct_star_sphereBundle (P : Proj X N) (s : P.sphereBundle) :
    ofLp s.1.2 ⬝ᵥ star (ofLp s.1.2) = 1 :=
  dotProduct_star_of_mem_sphere ⟨s.1.2, by simpa using s.2.2⟩

/-- The tautological section of the pullback of `V` to its sphere bundle, as a row matrix. -/
def sphereRow (P : Proj X N) : C(P.sphereBundle, Matrix (Fin 1) (Fin N) ℂ) :=
  ⟨fun s => (unitCol (ofLp s.1.2))ᴴ, (continuous_unitCol.comp ((PiLp.continuous_ofLp 2 _).comp
    (continuous_snd.comp continuous_subtype_val))).matrix_conjTranspose⟩

/-- A line bundle pulled back to its sphere bundle is trivial. -/
theorem mvnEquiv_comp_sphereProj_of_rankOne (P : Proj X N)
    (hP : ∀ x, ∃ w : Fin N → ℂ, w ⬝ᵥ star w = 1 ∧ P x = rankOne w) :
    MvNEquiv (P.comp P.sphereProj) (Proj.one P.sphereBundle 1) := by
  refine ⟨fun _ => P.mul_self _, fun x => (Proj.one _ 1).mul_self x, P.sphereRow,
    P.sphereRow.continuous, fun s => ?_, fun s => ?_⟩
  · change (unitCol _)ᴴᴴ * (unitCol _)ᴴ = P s.1.1
    rw [conjTranspose_conjTranspose, unitCol_mul_conjTranspose]
    obtain ⟨w, hw, hPw⟩ := hP s.1.1
    have hs : P s.1.1 *ᵥ ofLp s.1.2 = ofLp s.1.2 := s.2.1
    rw [hPw] at hs ⊢
    exact rankOne_eq_of_rankOne_mulVec hw (P.dotProduct_star_sphereBundle s) hs
  · change (unitCol _)ᴴ * (unitCol _)ᴴᴴ = 1
    rw [conjTranspose_conjTranspose, conjTranspose_unitCol_mul (P.dotProduct_star_sphereBundle s)]

/-- **A line bundle pulled back to its sphere bundle is trivial**: `[V] = 1` in `K(S(V))`. -/
theorem pull_sphereProj_toK_of_rankOne (P : Proj X N)
    (hP : ∀ x, ∃ w : Fin N → ℂ, w ⬝ᵥ star w = 1 ∧ P x = rankOne w) :
    pull P.sphereProj P.toK = 1 := by
  rw [pull_toK, Proj.toK_eq_of_mvnEquiv (P.mvnEquiv_comp_sphereProj_of_rankOne hP), Proj.toK_one,
    Nat.cast_one]

end Proj

/-! ### `H²` -/

variable (k : ℕ)

theorem cpLineSq_eq_rankOne (x : TauCeti.ComplexProjectiveSpace k) :
    ∃ w : Fin ((k + 1) * (k + 1)) → ℂ, w ⬝ᵥ star w = 1 ∧ cpLineSq k x = rankOne w := by
  induction x using TauCeti.ComplexProjectiveSpace.inductionOn with | h z => ?_
  exact ⟨_, by rw [kronVec_dotProduct, dotProduct_star_of_mem_sphere, one_mul], cpLineSq_mk k z⟩

theorem cpLineSq_eq_kron : cpLineSq k = (cpLine k).kron (cpLine k) :=
  Proj.ext fun x => cpLineSq_eq_kronecker k x

/-- `[H²] = [H]²`. -/
theorem toK_cpLineSq : (cpLineSq k).toK = (cpLine k).toK ^ 2 := by
  rw [cpLineSq_eq_kron, Proj.toK_kron, sq]

/-- `1 − [H²] = −(2y + y²)`. -/
theorem one_sub_toK_cpLineSq : 1 - (cpLineSq k).toK = -(2 * cpY k + cpY k ^ 2) := by
  rw [toK_cpLineSq, cpY]
  ring

/-- `H²` is trivial on its sphere bundle. -/
theorem pull_sphereProj_cpLineSq : pull (cpLineSq k).sphereProj (cpLineSq k).toK = 1 :=
  (cpLineSq k).pull_sphereProj_toK_of_rankOne (cpLineSq_eq_rankOne k)

/-! ### The projection `ℝP^{2k+1} → ℂPᵏ` -/

/-- The homeomorphism `ℝP^{2k+1} ≃ₜ S(H²)` as a continuous map. -/
def rpSphereMap : C(TauCeti.RealProjectiveSpace (2 * k + 1), (cpLineSq k).sphereBundle) :=
  ⟨rpSphereBundleHomeomorph k, (rpSphereBundleHomeomorph k).continuous⟩

/-- The inverse homeomorphism `S(H²) ≃ₜ ℝP^{2k+1}` as a continuous map. -/
def rpSphereMapInv : C((cpLineSq k).sphereBundle, TauCeti.RealProjectiveSpace (2 * k + 1)) :=
  ⟨(rpSphereBundleHomeomorph k).symm, (rpSphereBundleHomeomorph k).symm.continuous⟩

theorem sphereProj_comp_rpSphereMap : (cpLineSq k).sphereProj.comp (rpSphereMap k) = rpToCP k :=
  ContinuousMap.ext fun x => sphereProj_rpSphereBundleHomeomorph k x

theorem pull_rpSphereMap_injective : Function.Injective (pull (rpSphereMap k)) := by
  intro a b h
  have hid : (rpSphereMap k).comp (rpSphereMapInv k) = ContinuousMap.id _ :=
    ContinuousMap.ext fun s => (rpSphereBundleHomeomorph k).apply_symm_apply s
  have key : ∀ c, pull (rpSphereMapInv k) (pull (rpSphereMap k) c) = c := fun c => by
    rw [← RingHom.comp_apply, ← pull_comp, hid, pull_id, RingHom.id_apply]
  rw [← key a, ← key b, h]

theorem pull_rpToCP (x : K (TauCeti.ComplexProjectiveSpace k)) :
    pull (rpToCP k) x = pull (rpSphereMap k) (pull (cpLineSq k).sphereProj x) := by
  rw [← sphereProj_comp_rpSphereMap, pull_comp, RingHom.comp_apply]

/-- `L_ℂ` is Murray–von Neumann equivalent to the pullback of `H` along `ℝP^{2k+1} → ℂPᵏ`. -/
theorem mvnEquiv_rpLineC_cpLine_comp_rpToCP :
    MvNEquiv (rpLineC (2 * k + 1)) ((cpLine k).comp (rpToCP k)) :=
  ⟨(rpLineC (2 * k + 1)).mul_self, fun _ => (cpLine k).mul_self _, rpLinePartialIsometry k,
    (rpLinePartialIsometry k).continuous, conjTranspose_mul_rpLinePartialIsometry k,
    rpLinePartialIsometry_mul_conjTranspose k⟩

/-- `π^* [H] = [L_ℂ]`. -/
theorem pull_rpToCP_cpLine : pull (rpToCP k) (cpLine k).toK = (rpLineC (2 * k + 1)).toK := by
  rw [pull_toK]
  exact (Proj.toK_eq_of_mvnEquiv (mvnEquiv_rpLineC_cpLine_comp_rpToCP k)).symm

/-- `π^* y = [L_ℂ] − 1`. -/
theorem pull_rpToCP_cpY : pull (rpToCP k) (cpY k) = (rpLineC (2 * k + 1)).toK - 1 := by
  rw [cpY, map_sub, map_one, pull_rpToCP_cpLine]

/-- `π^* [H²] = 1`. -/
theorem pull_rpToCP_cpLineSq : pull (rpToCP k) (cpLineSq k).toK = 1 := by
  rw [pull_rpToCP, pull_sphereProj_cpLineSq, map_one]

/-- `[L_ℂ]² = 1` in `K(ℝP^{2k+1})`. -/
theorem toK_rpLineC_sq : (rpLineC (2 * k + 1)).toK ^ 2 = 1 := by
  rw [← pull_rpToCP_cpLine, ← map_pow, ← toK_cpLineSq, pull_rpToCP_cpLineSq]

/-- `2 ([L_ℂ] − 1) + ([L_ℂ] − 1)² = 0` in `K(ℝP^{2k+1})`. -/
theorem two_mul_rpLineC_sub_one_add_sq :
    2 * ((rpLineC (2 * k + 1)).toK - 1) + ((rpLineC (2 * k + 1)).toK - 1) ^ 2 = 0 := by
  linear_combination toK_rpLineC_sq k

/-- `([L_ℂ] − 1)^{k+1} = 0` in `K(ℝP^{2k+1})`. -/
theorem rpLineC_sub_one_pow_succ : ((rpLineC (2 * k + 1)).toK - 1) ^ (k + 1) = 0 := by
  rw [← pull_rpToCP_cpY, ← map_pow, cpY_pow_eq_zero, map_zero]

/-- `2ᵏ ([L_ℂ] − 1) = 0` in `K(ℝP^{2k+1})`. -/
theorem two_pow_nsmul_rpLineC_sub_one : 2 ^ k • ((rpLineC (2 * k + 1)).toK - 1) = 0 :=
  two_pow_nsmul_eq_zero k (rpLineC_sub_one_pow_succ k) (two_mul_rpLineC_sub_one_add_sq k)

/-- The additive order of `[L_ℂ] − 1` in `K(ℝP^{2k+1})` divides `2ᵏ`. -/
theorem addOrderOf_rpLineC_sub_one_dvd : addOrderOf ((rpLineC (2 * k + 1)).toK - 1) ∣ 2 ^ k :=
  addOrderOf_dvd_of_nsmul_eq_zero (two_pow_nsmul_rpLineC_sub_one k)

/-! ### The kernel of `π^*` -/

/-- **The kernel of `π^* : K(ℂPᵏ) → K(ℝP^{2k+1})`** is the image of
`K(D(H²), S(H²)) → K(ℂPᵏ)`. -/
theorem pull_rpToCP_eq_zero_iff (x : K (TauCeti.ComplexProjectiveSpace k)) :
    pull (rpToCP k) x = 0 ↔ ∃ z, (cpLineSq k).toKZero z = x := by
  rw [← Proj.pull_sphereProj_eq_zero_iff, pull_rpToCP, ← map_zero (pull (rpSphereMap k))]
  exact (pull_rpSphereMap_injective k).eq_iff

/-- `1 − [H²]` is in the image of `K(D(H²), S(H²)) → K(ℂPᵏ)`. -/
theorem exists_toKZero_eq_one_sub_cpLineSq :
    ∃ z, (cpLineSq k).toKZero z = 1 - (cpLineSq k).toK := by
  rw [← pull_rpToCP_eq_zero_iff, map_sub, map_one, pull_rpToCP_cpLineSq, sub_self]

/-- **Gysin, reduced form.** If `π^* a · ([L_ℂ] − 1) = 0` in `K(ℝP^{2k+1})`, then `a y` is in the
image of `K(D(H²), S(H²)) → K(ℂPᵏ)`. -/
theorem exists_toKZero_eq_mul_cpY (a : K (TauCeti.ComplexProjectiveSpace k))
    (h : pull (rpToCP k) a * ((rpLineC (2 * k + 1)).toK - 1) = 0) :
    ∃ z, (cpLineSq k).toKZero z = a * cpY k := by
  rw [← pull_rpToCP_eq_zero_iff, map_mul, pull_rpToCP_cpY, h]

/-- **Gysin, reduced form, for integers.** If `n ([L_ℂ] − 1) = 0` in `K(ℝP^{2k+1})`, then `n y`
is in the image of `K(D(H²), S(H²)) → K(ℂPᵏ)`. -/
theorem exists_toKZero_eq_intCast_mul_cpY (n : ℤ)
    (h : (n : K (TauCeti.RealProjectiveSpace (2 * k + 1))) * ((rpLineC (2 * k + 1)).toK - 1) = 0) :
    ∃ z, (cpLineSq k).toKZero z = n * cpY k :=
  exists_toKZero_eq_mul_cpY k n (by rwa [map_intCast])

/-! ### The Gysin sequence -/

theorem cpLineSq_isLine : (cpLineSq k).IsLine := cpLineSq_eq_rankOne k

/-- **The kernel of `π^* : K(ℂPᵏ) → K(ℝP^{2k+1})`** consists of the multiples of `2y + y²`
(Gysin sequence of `H²`, with `1 − [H²] = −(2y + y²)`). -/
theorem pull_rpToCP_eq_zero_iff_exists_mul (x : K (TauCeti.ComplexProjectiveSpace k)) :
    pull (rpToCP k) x = 0 ↔ ∃ b, x = (2 * cpY k + cpY k ^ 2) * b := by
  rw [pull_rpToCP, ← map_zero (pull (rpSphereMap k)), (pull_rpSphereMap_injective k).eq_iff,
    pull_sphereProj_eq_zero_iff_of_isLine (cpLineSq_isLine k), one_sub_toK_cpLineSq]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨-b, by ring⟩
  · rintro ⟨b, rfl⟩
    exact ⟨-b, by ring⟩

/-- **Gysin.** If `π^* a · ([L_ℂ] − 1) = 0` in `K(ℝP^{2k+1})`, then `a y = (2y + y²) b` in
`K(ℂPᵏ)` for some `b`. -/
theorem exists_mul_cpY_eq_of_mul_rpLineC_sub_one (a : K (TauCeti.ComplexProjectiveSpace k))
    (h : pull (rpToCP k) a * ((rpLineC (2 * k + 1)).toK - 1) = 0) :
    ∃ b, a * cpY k = (2 * cpY k + cpY k ^ 2) * b := by
  rw [← pull_rpToCP_eq_zero_iff_exists_mul, map_mul, pull_rpToCP_cpY, h]

/-- **Gysin, for integers.** If `n ([L_ℂ] − 1) = 0` in `K(ℝP^{2k+1})`, then `n y = (2y + y²) b`
in `K(ℂPᵏ)` for some `b`. -/
theorem exists_intCast_mul_cpY_eq (n : ℤ)
    (h : (n : K (TauCeti.RealProjectiveSpace (2 * k + 1))) * ((rpLineC (2 * k + 1)).toK - 1) = 0) :
    ∃ b, (n : K (TauCeti.ComplexProjectiveSpace k)) * cpY k = (2 * cpY k + cpY k ^ 2) * b :=
  exists_mul_cpY_eq_of_mul_rpLineC_sub_one k n (by rwa [map_intCast])

/-! ### The order of `[L_ℂ] − 1` -/

/-- **`2ᵏ ∣ n` if `n ([L_ℂ] − 1) = 0` in `K(ℝP^{2k+1})`.** -/
theorem two_pow_dvd_of_intCast_mul_rpLineC_sub_one (n : ℤ)
    (h : (n : K (TauCeti.RealProjectiveSpace (2 * k + 1))) * ((rpLineC (2 * k + 1)).toK - 1) = 0) :
    (2 : ℤ) ^ k ∣ n := by
  obtain ⟨b, hb⟩ := exists_intCast_mul_cpY_eq k n h
  exact two_pow_dvd_of_intCast_mul_eq_of_ringEquiv k (cpRingEquiv k).symm
    (cpRingEquiv_symm_cpY k) hb

/-- **The additive order of `[L_ℂ] − 1` in `K(ℝP^{2k+1})` is `2ᵏ`** (Adams, *Vector fields on
spheres* (1962), §7; Atiyah, *K-Theory*, §2.7). -/
theorem addOrderOf_rpLineC_sub_one : addOrderOf ((rpLineC (2 * k + 1)).toK - 1) = 2 ^ k := by
  refine Nat.dvd_antisymm (addOrderOf_rpLineC_sub_one_dvd k) ?_
  have h : ((addOrderOf ((rpLineC (2 * k + 1)).toK - 1) : ℤ) :
      K (TauCeti.RealProjectiveSpace (2 * k + 1))) * ((rpLineC (2 * k + 1)).toK - 1) = 0 := by
    rw [Int.cast_natCast, ← nsmul_eq_mul, addOrderOf_nsmul_eq_zero]
  exact_mod_cast two_pow_dvd_of_intCast_mul_rpLineC_sub_one k _ h

end TopComb.KTheory

namespace TopComb.Adams.OddGL

open TopComb.KTheory

/-- An odd family `S^{2k+1} → GL_a(ℂ)` makes `a y` an element of the image of
`K(D(H²), S(H²)) → K(ℂPᵏ)`. -/
theorem exists_toKZero_eq_natCast_mul_cpY {k a : ℕ} (M : OddGL ℂ (2 * k + 1) a) :
    ∃ z, (cpLineSq k).toKZero z = a * cpY k := by
  have h := exists_toKZero_eq_intCast_mul_cpY k a (by
    rw [Int.cast_natCast]
    exact M.natCast_mul_rpLineC_sub_one)
  rwa [Int.cast_natCast] at h

/-- An odd family `S^{2k+1} → GL_a(ℂ)` gives `a y = (2y + y²) b` in `K(ℂPᵏ)` for some `b`. -/
theorem exists_natCast_mul_cpY_eq {k a : ℕ} (M : OddGL ℂ (2 * k + 1) a) :
    ∃ b, (a : K (TauCeti.ComplexProjectiveSpace k)) * cpY k = (2 * cpY k + cpY k ^ 2) * b := by
  have h := exists_intCast_mul_cpY_eq k a (by
    rw [Int.cast_natCast]
    exact M.natCast_mul_rpLineC_sub_one)
  rwa [Int.cast_natCast] at h

end TopComb.Adams.OddGL
