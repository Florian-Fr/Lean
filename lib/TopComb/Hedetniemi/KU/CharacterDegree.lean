module

public import TopComb.Hedetniemi.KU.Divisibility
public import TopComb.Hedetniemi.KU.Landweber
public import TopComb.Hedetniemi.KU.SignRepresentation

/-!
# Fixed point degrees from the representation ring

The model sphere `S^{1+2kσ}` is the unit sphere of the representation `ℂ ⊕ kℂσ` of the group of
order two (`modelCoord`). The element of the representation ring of an equivariant map
`S^{1+2(k+s)σ} → S^{1+2kσ}`, `s > 0`, is a multiple of `1 - σ`; hence its degree on the fixed
circles is divisible by `2 ^ (s + 1)` (`two_pow_dvd_fixedCircleDegree`).

* `nullFamilyObstruction_two_mul`: for `r ≥ 1` there is no odd map `S^{K+2r-1} → P_r(K)`, for all
  `K`. This is Lemma 11 of *Counterexamples to the topological Hedetniemi conjecture* for `a = 2r`,
  for maps. The proof there uses the theorem of Landweber with the exponent `ν(2r)`; the exponent
  `r + 1` is sufficient, and complex K-theory gives it. The case `r = 3`, `a = 4` needs one more
  factor two; it is `nullFamilyObstruction_three` in `TopComb.Hedetniemi.KU.QuaternionicIndex`.
* `landweberDivisibility_two_mul`: for `s ≥ 1` the degrees of the equivariant maps
  `S^{1+(q+2s)σ} → S^{1+qσ}` are divisible by `2 ^ (s + 1)`, for all `q`.
* `landweberDivisibility_of_mod_eight`: this is the exponent `ν(a)` of Landweber for all `a ≥ 2`
  that are congruent to `0`, `1`, `2`, `6` or `7` modulo `8`.
-/

@[expose] public section

noncomputable section
open Set hiding inclusion
open Metric Topology
open TopComb.Hedetniemi.Height
open TopComb.Hedetniemi.KU
open TauCeti.EuclideanSpace (sphereHomeomorphCircle)

namespace TopComb.Hedetniemi.NullFamily

/-- The coordinates `ℝ² × ℝ^{2k} ≃ ℂ ⊕ kℂσ`. -/
def modelCoord {n k : ℕ} (h : n = 2 * k) :
    (Height.V × Height.W n) ≃L[ℝ] EuclideanSpace ℂ (Fin (k + 1)) :=
  let M : Height.W n ≃ₗ[ℝ] (Fin k → ℂ) := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_pi_fintype, finrank_euclideanSpace_fin, h]
    simp [Complex.finrank_real_complex, mul_comm])
  ((planeCoord.toLinearEquiv.prodCongr M).trans
    ((Fin.consLinearEquiv ℝ (fun _ : Fin (k + 1) => ℂ)).trans
      (WithLp.linearEquiv 2 ℝ (Fin (k + 1) → ℂ)).symm)).toContinuousLinearEquiv

theorem modelCoord_apply_zero {n k : ℕ} (h : n = 2 * k) (x : Height.V × Height.W n) :
    modelCoord h x 0 = planeCoord x.1 := rfl

theorem modelCoord_inclusion {n k : ℕ} (h : n = 2 * k) (v : Height.V) :
    modelCoord h (v, 0) = firstVector k (planeCoord v) := by
  refine PiLp.ext fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [modelCoord_apply_zero, firstVector, PiLp.single_eq_same]
  · rw [firstVector, PiLp.single_eq_of_ne _ (Fin.succ_ne_zero i)]
    change (LinearEquiv.ofFinrankEq _ _ _ (0 : Height.W n) : Fin k → ℂ) i = 0
    rw [map_zero]
    rfl

theorem modelCoord_neg {n k : ℕ} (h : n = 2 * k) (v : Height.V) (w : Height.W n) :
    modelCoord h (v, -w) = signRep k (-1) (modelCoord h (v, w)) := by
  refine PiLp.ext fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [signRep_apply_zero, modelCoord_apply_zero, modelCoord_apply_zero]
  · rw [signRep_neg_one_apply_succ]
    change (LinearEquiv.ofFinrankEq _ _ _ (-w) : Fin k → ℂ) i =
      -(LinearEquiv.ofFinrankEq _ _ _ w : Fin k → ℂ) i
    rw [map_neg]
    rfl

theorem modelCoord_reflect {n k : ℕ} (h : n = 2 * k) (x : ModelSphere n) :
    (sphereTransport (modelCoord h) (reflect x)).val =
      signRep k (-1) (sphereTransport (modelCoord h) x).val := by
  change NormedSpace.normalize (modelCoord h (x.val.1, -x.val.2)) =
    signRep k (-1) (NormedSpace.normalize (modelCoord h x.val))
  rw [modelCoord_neg, NormedSpace.normalize, NormedSpace.normalize,
    LinearIsometryEquiv.norm_map]
  exact ((realIsometry (signRep k (-1))).map_smul _ _).symm

theorem sphereTransport_modelCoord_inclusion {n k : ℕ} (h : n = 2 * k) (x : FixedCircle) :
    (sphereTransport (modelCoord h) (inclusion x)).val =
      firstVector k (sphereHomeomorphCircle x) := by
  change NormedSpace.normalize (modelCoord h (x.val, 0)) = _
  rw [modelCoord_inclusion, NormedSpace.normalize, norm_firstVector, LinearIsometryEquiv.norm_map,
    norm_eq_of_mem_sphere x, inv_one, one_smul,
    TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_apply]

/-- For `s > 0` an equivariant map `S^{1+2(k+s)σ} → S^{1+2kσ}` has a degree on the fixed circles
that is divisible by `2 ^ (s + 1)`. -/
theorem two_pow_dvd_fixedCircleDegree {n K k s : ℕ} (hn : n = 2 * (k + s)) (hK : K = 2 * k)
    (hs : 0 < s) (f : C(ModelSphere n, ModelSphere K)) (hf : ∀ x, f (reflect x) = reflect (f x))
    (g : C(FixedCircle, FixedCircle)) (hg : ∀ x, f (inclusion x) = inclusion (g x)) :
    (2 : ℤ) ^ (s + 1) ∣ fixedCircleDegree g := by
  let A := sphereTransport (modelCoord hn)
  let A' := sphereTransport (modelCoord hn).symm
  have hA : ∀ y, A (A' y) = y := fun y => sphereTransport_inverse (modelCoord hn).symm y
  have hA' : ∀ x, A' (A x) = x := fun x => sphereTransport_inverse (modelCoord hn) x
  refine two_pow_dvd_circleDegree (k := k) hs
    ((sphereTransport (modelCoord hK)).comp (f.comp A')) (fun x y hxy => ?_) (toCircleMap g)
    (fun z x hx => ?_)
  · have h1 : A' y = reflect (A' x) := by
      rw [← hA' (reflect (A' x))]
      refine congrArg A' (Subtype.ext ?_)
      rw [hxy, modelCoord_reflect, hA]
    change (sphereTransport (modelCoord hK) (f (A' y))).val = _
    rw [h1, hf, modelCoord_reflect]
    rfl
  · have h1 : A' x = inclusion (sphereHomeomorphCircle.symm z) := by
      rw [← hA' (inclusion _)]
      refine congrArg A' (Subtype.ext ?_)
      rw [hx, sphereTransport_modelCoord_inclusion, Homeomorph.apply_symm_apply]
    change (sphereTransport (modelCoord hK) (f (A' x))).val = _
    rw [h1, hg, sphereTransport_modelCoord_inclusion]
    rfl

end TopComb.Hedetniemi.NullFamily

namespace TopComb.Hedetniemi
open NullFamily

/-- For all `r ≥ 1` and `K` there is no odd map from the sphere of dimension `K + 2r - 1` to the
space of based nullhomotopies of the map of degree `2 ^ r` onto the fixed circle of `S^{1+Kσ}`. This
is Lemma 11 of *Counterexamples to the topological Hedetniemi conjecture* for `a = 2r`, for maps.
The divisibility of the fixed point degrees by `2 ^ (r + 1)` is sufficient, and it follows from
complex K-theory; the theorem of Landweber is not used. -/
theorem nullFamilyObstruction_two_mul {r : ℕ} (hr : 1 ≤ r) : NullFamilyObstruction r (2 * r) := by
  refine nullFamilyObstruction_of_large fun K => ⟨K, ?_⟩
  rintro ⟨f, hf⟩
  have hd := two_pow_dvd_fixedCircleDegree (k := K) (s := r) (by omega) (by omega) hr
    (familySphereMap f) (familySphereMap_reflect f hf) (iterateCircle circleSquare r)
    (familySphereMap_inclusion f)
  rw [fixedCircleDegree_iterateCircle_square] at hd
  have hd' : (2 : ℕ) ^ (r + 1) ∣ 2 ^ r := by exact_mod_cast hd
  exact absurd ((Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp hd') (by omega)

/-- For `s ≥ 1` the fixed point degrees of all equivariant maps `S^{1+(q+2s)σ} → S^{1+qσ}` are
divisible by `2 ^ (s + 1)`. -/
theorem landweberDivisibility_two_mul {s : ℕ} (hs : 1 ≤ s) :
    LandweberDivisibility (2 * s) (s + 1) := by
  refine landweberDivisibility_of_nullFamilyObstruction fun r hr => ?_
  rcases Nat.eq_zero_or_pos r with rfl | h
  · exact (nullFamilyObstruction_two_mul_add_two 0).mono (by omega)
  · exact (nullFamilyObstruction_two_mul h).mono (by omega)

/-- The divisibility by `2 ^ ν` for `a` implies the divisibility by a smaller power of two for every
larger number. -/
theorem LandweberDivisibility.mono {a a' ν ν' : ℕ} (h : LandweberDivisibility a ν) (ha : a ≤ a')
    (hν : ν' ≤ ν) : LandweberDivisibility a' ν' :=
  landweberDivisibility_of_nullFamilyObstruction fun _ hr =>
    (h.nullFamilyObstruction (hr.trans_le hν)).mono ha

/-- The divisibility statement in the theorem of Landweber with the exponent `ν(a)`, for all `a ≥ 2`
that are congruent to `0`, `1`, `2`, `6` or `7` modulo `8`. -/
theorem landweberDivisibility_of_mod_eight {a : ℕ} (ha : 2 ≤ a) (h3 : a % 8 ≠ 3) (h4 : a % 8 ≠ 4)
    (h5 : a % 8 ≠ 5) : LandweberDivisibility a (landweberExponent a) := by
  refine (landweberDivisibility_two_mul (s := a / 2) (by omega)).mono (by omega) ?_
  unfold landweberExponent
  split_ifs <;> omega

end TopComb.Hedetniemi
