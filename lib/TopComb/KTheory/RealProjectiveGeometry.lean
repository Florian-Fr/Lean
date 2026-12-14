module

public import TopComb.KTheory.LineBundles
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

/-!
# `ℝP^{2k+1}` as the circle bundle of `H²` over `ℂPᵏ`

Identify `ℝ^{2k+2}` with `ℂ^{k+1}` (`TopComb.KTheory.realToComplex`). The map
`±u ↦ ([z], z ⊗ z)`, `z = u` read in `ℂ^{k+1}`, is a homeomorphism from `ℝP^{2k+1}` onto the
sphere bundle `S(H²)` of the square of the tautological line bundle over `ℂPᵏ`: `z ⊗ z = w ⊗ w`
forces `w = ±z`, and every unit vector `c (z ⊗ z)` of the fibre over `[z]` is `s z ⊗ s z` for a
square root `s` of `c`. Over this homeomorphism the pullback of `H` is the complexified
tautological line bundle `L_ℂ` of `ℝP^{2k+1}`: the partial isometry `z uᵀ` maps the line `ℂu`
onto the line `ℂz` (Atiyah, *K-Theory*, §2.7; Adams, *Vector fields on spheres*, §7).

* `TopComb.KTheory.realToComplex k`: the isometry `ℝ^{2k+2} ≃ ℂ^{k+1}`;
* `TopComb.KTheory.kronVec_self_eq_kronVec_self_iff`: `z ⊗ z = w ⊗ w` iff `w = ±z` (`z ≠ 0`);
* `TopComb.KTheory.rpToCP k`: the map `ℝP^{2k+1} → ℂPᵏ`, `±u ↦ [z]`;
* `TopComb.KTheory.rpSphereBundleHomeomorph k`: `ℝP^{2k+1} ≃ₜ S(H²)`, over `ℂPᵏ`
  (`sphereProj_rpSphereBundleHomeomorph`);
* `TopComb.KTheory.rpLinePartialIsometry k`: the family `z uᵀ`, with
  `Vᴴ V = L_ℂ` and `V Vᴴ = H ∘ rpToCP` (`conjTranspose_mul_rpLinePartialIsometry`,
  `rpLinePartialIsometry_mul_conjTranspose`), a Murray–von Neumann equivalence between `L_ℂ` and
  the pullback of `H`;
* `TopComb.KTheory.cpLine_comp_sphereProj_rpSphereBundleHomeomorph`: the pullback of `H` along
  `S(H²) → ℂPᵏ`, composed with the homeomorphism, is `H ∘ rpToCP`.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix Metric WithLp

/-- The isometry `ℝ^{2k+2} ≃ ℂ^{k+1}` (real and imaginary parts of each coordinate adjacent). -/
def realToComplex (k : ℕ) :
    EuclideanSpace ℝ (Fin (2 * k + 1 + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (k + 1)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by ring))).trans
    (TauCeti.complexEuclideanRealLinearIsometryEquiv (k + 1)).symm

/-- A unit vector of `ℝ^{2k+2}` read as a unit vector of `ℂ^{k+1}`. -/
def sphereToComplex (k : ℕ) (u : sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1 + 1))) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1 :=
  ⟨realToComplex k u.1, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere u]⟩

theorem continuous_sphereToComplex (k : ℕ) : Continuous (sphereToComplex k) :=
  ((realToComplex k).continuous.comp continuous_subtype_val).subtype_mk _

/-- The unit complex number `-1`. -/
def negOneSphere : sphere (0 : ℂ) 1 := ⟨-1, by simp⟩

theorem sphereToComplex_neg (k : ℕ) (u : sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1 + 1))) 1) :
    sphereToComplex k (-u) = negOneSphere • sphereToComplex k u := by
  apply Subtype.ext
  change realToComplex k (-u.1) = (-1 : ℂ) • realToComplex k u.1
  rw [map_neg, neg_one_smul]

/-- `z ⊗ z = w ⊗ w` forces `w = ±z`. -/
theorem kronVec_self_eq_kronVec_self_iff {N : ℕ} {z w : Fin N → ℂ} (hz : z ≠ 0) :
    kronVec z z = kronVec w w ↔ w = z ∨ w = -z := by
  constructor
  · intro h
    have hij (i j : Fin N) : z i * z j = w i * w j := by
      have := congrFun h (finProdFinEquiv (i, j))
      rwa [kronVec_finProdFinEquiv, kronVec_finProdFinEquiv] at this
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra hc
      exact hz (funext fun i => by_contra fun h => hc ⟨i, h⟩)
    have hii : (w i - z i) * (w i + z i) = 0 := by linear_combination -(hij i i)
    rcases mul_eq_zero.1 hii with h1 | h1
    · left
      funext j
      have := hij i j
      rw [sub_eq_zero.1 h1] at this
      exact (mul_left_cancel₀ hi this).symm
    · right
      funext j
      have := hij i j
      rw [eq_neg_of_add_eq_zero_left h1] at this
      apply mul_left_cancel₀ hi
      simp only [Pi.neg_apply]
      linear_combination this
  · rintro (rfl | rfl)
    · rfl
    · rw [← neg_one_smul ℂ z, kronVec_smul]
      norm_num

theorem ofLp_ne_zero_of_mem_sphere {N : ℕ} (z : sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    ofLp z.1 ≠ 0 := by
  intro h
  have := ne_zero_of_mem_unit_sphere z
  exact this (by rw [← toLp_ofLp 2 z.1, h, toLp_zero])

/-- The point `([z], z ⊗ z)` of `S(H²)` for a unit vector `z` of `ℂ^{k+1}`. -/
def toSphereBundleSq (k : ℕ) (z : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    (cpLineSq k).sphereBundle :=
  ⟨(TauCeti.ComplexProjectiveSpace.mk k z, toLp 2 (kronVec (ofLp z.1) (ofLp z.1))), by
    have hd : kronVec (ofLp z.1) (ofLp z.1) ⬝ᵥ star (kronVec (ofLp z.1) (ofLp z.1)) = 1 := by
      rw [kronVec_dotProduct, dotProduct_star_of_mem_sphere, one_mul]
    refine ⟨?_, norm_toLp_eq_one hd⟩
    change cpLineSq k (TauCeti.ComplexProjectiveSpace.mk k z) *ᵥ
      ofLp (toLp 2 (kronVec (ofLp z.1) (ofLp z.1))) = ofLp (toLp 2 _)
    rw [cpLineSq_mk, ofLp_toLp, rankOne_mulVec_self hd]⟩

theorem continuous_toSphereBundleSq (k : ℕ) : Continuous (toSphereBundleSq k) := by
  refine Continuous.subtype_mk ?_ _
  refine (TauCeti.ComplexProjectiveSpace.continuous_mk k).prodMk ?_
  exact (PiLp.continuous_toLp 2 _).comp (continuous_kronVec.comp
    ((((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).prodMk
      ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)))

theorem toSphereBundleSq_smul (k : ℕ) (c : sphere (0 : ℂ) 1)
    (z : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :
    (toSphereBundleSq k (c • z) : TauCeti.ComplexProjectiveSpace k ×
        EuclideanSpace ℂ (Fin ((k + 1) * (k + 1)))) =
      ((toSphereBundleSq k z).1.1, ((c : ℂ) ^ 2) • (toSphereBundleSq k z).1.2) := by
  change (TauCeti.ComplexProjectiveSpace.mk k (c • z),
      toLp 2 (kronVec ((c : ℂ) • ofLp z.1) ((c : ℂ) • ofLp z.1))) = _
  rw [TauCeti.ComplexProjectiveSpace.mk_smul, kronVec_smul, toLp_smul, sq]
  rfl

/-- The map `S^{2k+1} → S(H²)`, `u ↦ ([z], z ⊗ z)`. -/
def sphereToSphereBundleSq (k : ℕ) (u : sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1 + 1))) 1) :
    (cpLineSq k).sphereBundle :=
  toSphereBundleSq k (sphereToComplex k u)

theorem sphereToSphereBundleSq_neg (k : ℕ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1 + 1))) 1) :
    sphereToSphereBundleSq k (-u) = sphereToSphereBundleSq k u := by
  apply Subtype.ext
  rw [sphereToSphereBundleSq, sphereToSphereBundleSq, sphereToComplex_neg, toSphereBundleSq_smul]
  change (_, ((-1 : ℂ) ^ 2) • _) = _
  rw [neg_one_sq, one_smul]

/-- The map `ℝP^{2k+1} → S(H²)`, `±u ↦ ([z], z ⊗ z)`. -/
def rpToSphereBundleSq (k : ℕ) :
    TauCeti.RealProjectiveSpace (2 * k + 1) → (cpLineSq k).sphereBundle :=
  TauCeti.RealProjectiveSpace.lift (2 * k + 1) (sphereToSphereBundleSq k)
    (sphereToSphereBundleSq_neg k)

theorem rpToSphereBundleSq_mk (k : ℕ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1 + 1))) 1) :
    rpToSphereBundleSq k (TauCeti.RealProjectiveSpace.mk (2 * k + 1) u) =
      sphereToSphereBundleSq k u :=
  TauCeti.RealProjectiveSpace.lift_mk _ _ _ u

theorem continuous_rpToSphereBundleSq (k : ℕ) : Continuous (rpToSphereBundleSq k) :=
  continuous_rpLift _ ((continuous_toSphereBundleSq k).comp (continuous_sphereToComplex k))

theorem rpToSphereBundleSq_injective (k : ℕ) : Function.Injective (rpToSphereBundleSq k) := by
  intro x y hxy
  induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u => ?_
  induction y using TauCeti.RealProjectiveSpace.inductionOn with | h u' => ?_
  rw [rpToSphereBundleSq_mk, rpToSphereBundleSq_mk] at hxy
  have h2 := congrArg (fun p : (cpLineSq k).sphereBundle => ofLp p.1.2) hxy
  simp only [sphereToSphereBundleSq, toSphereBundleSq, ofLp_toLp] at h2
  rcases (kronVec_self_eq_kronVec_self_iff (ofLp_ne_zero_of_mem_sphere _)).1 h2 with h | h
  · rw [TauCeti.RealProjectiveSpace.mk_eq_mk_iff]
    left
    apply Subtype.ext
    apply (realToComplex k).injective
    exact (WithLp.ofLp_injective 2 h).symm
  · rw [TauCeti.RealProjectiveSpace.mk_eq_mk_iff]
    right
    apply Subtype.ext
    apply (realToComplex k).injective
    have h' : realToComplex k u'.1 = -realToComplex k u.1 :=
      WithLp.ofLp_injective 2 (by rw [ofLp_neg]; exact h)
    change realToComplex k u.1 = realToComplex k (-u'.1)
    rw [map_neg, h', neg_neg]

theorem rpToSphereBundleSq_surjective (k : ℕ) : Function.Surjective (rpToSphereBundleSq k) := by
  rintro ⟨⟨x, v⟩, hv⟩
  obtain ⟨z, rfl⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective k x
  set w := kronVec (ofLp z.1) (ofLp z.1) with hw
  have hd : w ⬝ᵥ star w = 1 := by
    rw [hw, kronVec_dotProduct, dotProduct_star_of_mem_sphere, one_mul]
  have h1 : (star w ⬝ᵥ ofLp v) • w = ofLp v := by
    have := hv.1
    simp only [cpLineSq_mk] at this
    rwa [rankOne_mulVec] at this
  set c := star w ⬝ᵥ ofLp v
  have hvc : v = c • toLp 2 w := by
    rw [← toLp_ofLp 2 v, ← h1, toLp_smul]
  have hc : ‖c‖ = 1 := by
    have := hv.2
    simp only at this
    rwa [hvc, norm_smul, norm_toLp_eq_one hd, mul_one] at this
  set s := c ^ (2⁻¹ : ℂ)
  have hs2 : s ^ 2 = c := Complex.cpow_ofNat_inv_pow c 2
  have hs : ‖s‖ = 1 := by
    have : ‖s‖ ^ 2 = 1 := by rw [← norm_pow, hs2, hc]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  let s' : sphere (0 : ℂ) 1 := ⟨s, by simpa using hs⟩
  let u : sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1 + 1))) 1 :=
    ⟨(realToComplex k).symm (s' • z).1, by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩
  have hu : sphereToComplex k u = s' • z := by
    apply Subtype.ext
    exact (realToComplex k).apply_symm_apply _
  refine ⟨TauCeti.RealProjectiveSpace.mk _ u, ?_⟩
  apply Subtype.ext
  rw [rpToSphereBundleSq_mk, sphereToSphereBundleSq, hu, toSphereBundleSq_smul]
  change ((TauCeti.ComplexProjectiveSpace.mk k z), (s ^ 2) • toLp 2 w) = _
  rw [hs2, ← hvc]

/-- **`ℝP^{2k+1}` is the circle bundle of `H²` over `ℂPᵏ`.** -/
def rpSphereBundleHomeomorph (k : ℕ) :
    TauCeti.RealProjectiveSpace (2 * k + 1) ≃ₜ (cpLineSq k).sphereBundle :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨rpToSphereBundleSq_injective k, rpToSphereBundleSq_surjective k⟩)
    (continuous_rpToSphereBundleSq k)

theorem rpSphereBundleHomeomorph_apply (k : ℕ) (x : TauCeti.RealProjectiveSpace (2 * k + 1)) :
    rpSphereBundleHomeomorph k x = rpToSphereBundleSq k x := rfl

/-- The map `ℝP^{2k+1} → ℂPᵏ`, `±u ↦ [z]`. -/
def rpToCP (k : ℕ) : C(TauCeti.RealProjectiveSpace (2 * k + 1), TauCeti.ComplexProjectiveSpace k) :=
  ⟨TauCeti.RealProjectiveSpace.lift (2 * k + 1)
      (fun u => TauCeti.ComplexProjectiveSpace.mk k (sphereToComplex k u)) fun u => by
        rw [sphereToComplex_neg, TauCeti.ComplexProjectiveSpace.mk_smul],
    continuous_rpLift _ ((TauCeti.ComplexProjectiveSpace.continuous_mk k).comp
      (continuous_sphereToComplex k))⟩

theorem rpToCP_mk (k : ℕ) (u : sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1 + 1))) 1) :
    rpToCP k (TauCeti.RealProjectiveSpace.mk (2 * k + 1) u) =
      TauCeti.ComplexProjectiveSpace.mk k (sphereToComplex k u) :=
  TauCeti.RealProjectiveSpace.lift_mk _ _ _ u

/-- The homeomorphism `ℝP^{2k+1} ≃ₜ S(H²)` lies over `ℂPᵏ`. -/
theorem sphereProj_rpSphereBundleHomeomorph (k : ℕ) (x : TauCeti.RealProjectiveSpace (2 * k + 1)) :
    (cpLineSq k).sphereProj (rpSphereBundleHomeomorph k x) = rpToCP k x := by
  induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u => ?_
  rw [rpSphereBundleHomeomorph_apply, rpToSphereBundleSq_mk, rpToCP_mk]
  rfl

/-- The pullback of `H` along `S(H²) → ℂPᵏ`, read on `ℝP^{2k+1}` through the homeomorphism, is
the pullback of `H` along `rpToCP`. -/
theorem cpLine_comp_sphereProj_rpSphereBundleHomeomorph (k : ℕ) :
    ((cpLine k).comp (cpLineSq k).sphereProj).comp
        (rpSphereBundleHomeomorph k : C(TauCeti.RealProjectiveSpace (2 * k + 1),
          (cpLineSq k).sphereBundle)) =
      (cpLine k).comp (rpToCP k) :=
  Proj.ext fun x => by
    simp only [Proj.comp_apply]
    change cpLine k ((cpLineSq k).sphereProj (rpSphereBundleHomeomorph k x)) = _
    rw [sphereProj_rpSphereBundleHomeomorph]

/-- The partial isometry `z uᵀ : ℂ^{2k+2} → ℂ^{k+1}` from the line `ℂu` onto the line `ℂz`. -/
def rpLinePartialIsometry (k : ℕ) :
    C(TauCeti.RealProjectiveSpace (2 * k + 1), Matrix (Fin (k + 1)) (Fin (2 * k + 1 + 1)) ℂ) :=
  ⟨TauCeti.RealProjectiveSpace.lift (2 * k + 1)
      (fun u => vecMulVec (ofLp (sphereToComplex k u).1) (star (complexifyVec u))) fun u => by
        rw [complexifyVec_neg, sphereToComplex_neg]
        change vecMulVec ((-1 : ℂ) • ofLp (sphereToComplex k u).1) (star (-complexifyVec u)) = _
        rw [neg_one_smul, star_neg, neg_vecMulVec, vecMulVec_neg, neg_neg],
    continuous_rpLift _ <|
      (((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).comp
        (continuous_sphereToComplex k)).matrix_vecMulVec
        (continuous_star.comp (continuous_complexifyVec _))⟩

theorem rpLinePartialIsometry_mk (k : ℕ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1 + 1))) 1) :
    rpLinePartialIsometry k (TauCeti.RealProjectiveSpace.mk (2 * k + 1) u) =
      vecMulVec (ofLp (sphereToComplex k u).1) (star (complexifyVec u)) :=
  TauCeti.RealProjectiveSpace.lift_mk _ _ _ u

/-- `Vᴴ V = L_ℂ`. -/
theorem conjTranspose_mul_rpLinePartialIsometry (k : ℕ)
    (x : TauCeti.RealProjectiveSpace (2 * k + 1)) :
    (rpLinePartialIsometry k x)ᴴ * rpLinePartialIsometry k x = rpLineC (2 * k + 1) x := by
  induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u => ?_
  rw [rpLinePartialIsometry_mk, rpLineC_mk, conjTranspose_vecMulVec, star_star,
    vecMulVec_mul_vecMulVec, dotProduct_comm, dotProduct_star_of_mem_sphere, one_smul]
  rfl

/-- `V Vᴴ = H ∘ rpToCP`. -/
theorem rpLinePartialIsometry_mul_conjTranspose (k : ℕ)
    (x : TauCeti.RealProjectiveSpace (2 * k + 1)) :
    rpLinePartialIsometry k x * (rpLinePartialIsometry k x)ᴴ = cpLine k (rpToCP k x) := by
  induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u => ?_
  rw [rpLinePartialIsometry_mk, rpToCP_mk, cpLine_mk, conjTranspose_vecMulVec, star_star,
    vecMulVec_mul_vecMulVec, dotProduct_comm, complexifyVec_dotProduct, one_smul]
  rfl

end TopComb.KTheory
