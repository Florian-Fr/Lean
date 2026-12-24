module

public import TopComb.CechBorel.CayleyPlane.Octonions

/-!
# The action of the unit quaternions on the Cayley projective plane

A unit quaternion `τ` acts on the Cayley numbers by the automorphism `(a, b) ↦ (τaτ⁻¹, τbτ⁻¹)`,
hence on `Cay P²`. The fixed algebra of `τ ≠ ±1` consists of the pairs `(a, b)` of quaternions which
commute with `τ`; it is isomorphic to the quaternions, and the fixed point set of `τ` on `Cay P²`
is the mapping cone of the Hopf construction of the product of quaternions.

* `conjAction`: the action of `S³`;
* `nonempty_homeomorph_fixedPoints_conjAction`: the fixed point set of `τ ≠ ±1`;
* `conjCyclicAction`: the action of `ℤ_p` for `τᵖ = ±1`.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Section VII.4 (p. 389).
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TopComb.Cech TauCeti
open scoped Quaternion InnerProductSpace

namespace TopComb.KTheory

theorem norm_unitary (t : unitary ℍ) : ‖(t : ℍ)‖ = 1 := CStarRing.norm_coe_unitary t

/-- The conjugation `(a, b) ↦ (τaτ⁻¹, τbτ⁻¹)` of the Cayley numbers by a unit quaternion `τ`. -/
def conjCayley (t : unitary ℍ) (c : Cayley) : Cayley :=
  ⟨t * c.fst * star (t : ℍ), t * c.snd * star (t : ℍ)⟩

theorem conjCayley_mul (t : unitary ℍ) (c d : Cayley) :
    conjCayley t (c * d) = conjCayley t c * conjCayley t d := by
  have h : star (t : ℍ) * t = 1 := Unitary.star_mul_self_of_mem t.2
  have h' (x y : ℍ) : (t : ℍ) * x * star (t : ℍ) * (t * y * star (t : ℍ)) =
      t * (x * y) * star (t : ℍ) := by
    calc _ = t * x * (star (t : ℍ) * t) * y * star (t : ℍ) := by simp only [mul_assoc]
      _ = _ := by rw [h, mul_one]; simp only [mul_assoc]
  have h2 (x : ℍ) : star ((t : ℍ) * x * star (t : ℍ)) = t * star x * star (t : ℍ) := by
    rw [star_mul, star_mul, star_star, mul_assoc]
  refine CayleyDickson.ext ?_ ?_
  · change (t : ℍ) * (c.fst * d.fst - star d.snd * c.snd) * star (t : ℍ) =
      t * c.fst * star (t : ℍ) * (t * d.fst * star (t : ℍ)) -
        star (t * d.snd * star (t : ℍ)) * (t * c.snd * star (t : ℍ))
    rw [h2, h', h', mul_sub, sub_mul]
  · change (t : ℍ) * (d.snd * c.fst + c.snd * star d.fst) * star (t : ℍ) =
      t * d.snd * star (t : ℍ) * (t * c.fst * star (t : ℍ)) +
        t * c.snd * star (t : ℍ) * star (t * d.fst * star (t : ℍ))
    rw [h2, h', h', mul_add, add_mul]

theorem conjCayley_conjCayley (s t : unitary ℍ) (c : Cayley) :
    conjCayley s (conjCayley t c) = conjCayley (s * t) c := by
  refine CayleyDickson.ext ?_ ?_
  · change (s : ℍ) * (t * c.fst * star (t : ℍ)) * star (s : ℍ) =
      (s * t : ℍ) * c.fst * star (s * t : ℍ)
    rw [star_mul]
    simp only [mul_assoc]
  · change (s : ℍ) * (t * c.snd * star (t : ℍ)) * star (s : ℍ) =
      (s * t : ℍ) * c.snd * star (s * t : ℍ)
    rw [star_mul]
    simp only [mul_assoc]

theorem conjCayley_one (c : Cayley) : conjCayley 1 c = c := by
  refine CayleyDickson.ext ?_ ?_
  · change (1 : ℍ) * c.fst * star (1 : ℍ) = c.fst
    rw [star_one, one_mul, mul_one]
  · change (1 : ℍ) * c.snd * star (1 : ℍ) = c.snd
    rw [star_one, one_mul, mul_one]

theorem norm_conjCayley (t : unitary ℍ) (c : Cayley) : ‖conjCayley t c‖ = ‖c‖ := by
  have h (x : ℍ) : ‖(t : ℍ) * x * star (t : ℍ)‖ = ‖x‖ := by
    rw [norm_mul, norm_mul, norm_star, norm_unitary, one_mul, mul_one]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), CayleyDickson.norm_sq_eq,
    CayleyDickson.norm_sq_eq]
  change ‖(t : ℍ) * c.fst * star (t : ℍ)‖ ^ 2 + ‖(t : ℍ) * c.snd * star (t : ℍ)‖ ^ 2 = _
  rw [h, h]

/-- The orthogonal representation of the group of unit quaternions on the Cayley numbers by the
automorphisms `(a, b) ↦ (τaτ⁻¹, τbτ⁻¹)`. -/
def conjRep : unitary ℍ →* (Cayley ≃ₗᵢ[ℝ] Cayley) where
  toFun t :=
    { toFun := conjCayley t
      invFun := conjCayley t⁻¹
      map_add' := fun c d => CayleyDickson.ext
        ((congrArg (· * _) (mul_add _ _ _)).trans (add_mul _ _ _))
        ((congrArg (· * _) (mul_add _ _ _)).trans (add_mul _ _ _))
      map_smul' := fun r c => CayleyDickson.ext
        ((congrArg (· * _) (mul_smul_comm _ _ _)).trans (smul_mul_assoc _ _ _))
        ((congrArg (· * _) (mul_smul_comm _ _ _)).trans (smul_mul_assoc _ _ _))
      left_inv := fun c => by rw [conjCayley_conjCayley, inv_mul_cancel, conjCayley_one]
      right_inv := fun c => by rw [conjCayley_conjCayley, mul_inv_cancel, conjCayley_one]
      norm_map' := norm_conjCayley t }
  map_one' := LinearIsometryEquiv.ext conjCayley_one
  map_mul' s t := LinearIsometryEquiv.ext fun c => (conjCayley_conjCayley s t c).symm

theorem conjRep_apply (t : unitary ℍ) (c : Cayley) : conjRep t c = conjCayley t c := rfl

theorem continuous_conjRep : Continuous fun p : unitary ℍ × Cayley => conjRep p.1 p.2 := by
  have h1 : Continuous fun p : unitary ℍ × Cayley => p.2.fst :=
    CayleyDickson.continuous_fst.comp continuous_snd
  have h2 : Continuous fun p : unitary ℍ × Cayley => p.2.snd :=
    CayleyDickson.continuous_snd.comp continuous_snd
  have h3 : Continuous fun p : unitary ℍ × Cayley => (p.1 : ℍ) := by fun_prop
  exact (CayleyDickson.linearIsometryEquivWithLp (𝕜 := ℝ) (A := ℍ)).symm.continuous.comp
    ((WithLp.prod_continuous_toLp 2 ℍ ℍ).comp
      (((h3.mul h1).mul h3.star).prodMk ((h3.mul h2).mul h3.star)))

/-- **The action of the unit quaternions on `Cay P²`** (Bredon, *Introduction to Compact
Transformation Groups*, p. 389), induced by the automorphisms `(a, b) ↦ (τaτ⁻¹, τbτ⁻¹)` of the
Cayley numbers. -/
def conjAction : IsometricAction (unitary ℍ) cayleyMul where
  left := conjRep
  right := conjRep
  target := conjRep
  map_toFun t a b := (conjCayley_mul t a b).symm

/-! ### The fixed algebra -/

/-- The embedding `x + yi + zj + wk ↦ (x + yu, z + wu)` of the quaternions in the Cayley numbers,
for a quaternion `u`. -/
def quaternionEmb (u q : ℍ) : Cayley :=
  ⟨algebraMap ℝ ℍ q.re + q.imI • u, algebraMap ℝ ℍ q.imJ + q.imK • u⟩

theorem quaternionEmb_mul {u : ℍ} (hu : u.re = 0)
    (hu' : u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1) (p q : ℍ) :
    quaternionEmb u (p * q) = quaternionEmb u p * quaternionEmb u q := by
  refine CayleyDickson.ext ?_ ?_
  · ext
    · simp [quaternionEmb, hu]
      linear_combination (p.imI * q.imI + p.imK * q.imK) * hu'
    all_goals simp [quaternionEmb, hu]
    all_goals ring
  · ext
    · simp [quaternionEmb, hu]
      linear_combination (p.imI * q.imK - p.imK * q.imI) * hu'
    all_goals simp [quaternionEmb, hu]
    all_goals ring

theorem norm_quaternionEmb {u : ℍ} (hu : u.re = 0)
    (hu' : u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1) (q : ℍ) : ‖quaternionEmb u q‖ = ‖q‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), CayleyDickson.norm_sq_eq_normSq,
    CayleyDickson.normSq_def, sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
    Quaternion.normSq_def', Quaternion.normSq_def']
  simp [quaternionEmb, hu]
  linear_combination (q.imI ^ 2 + q.imK ^ 2) * hu'

/-- The isometric embedding of the quaternions in the Cayley numbers given by a quaternion `u` with
`u² = -1`. -/
def quaternionIsometry {u : ℍ} (hu : u.re = 0)
    (hu' : u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1) : ℍ →ₗᵢ[ℝ] Cayley where
  toFun := quaternionEmb u
  map_add' p q := by
    refine CayleyDickson.ext ?_ ?_
    · change algebraMap ℝ ℍ (p.re + q.re) + (p.imI + q.imI) • u = _
      rw [map_add, add_smul, add_add_add_comm]
      rfl
    · change algebraMap ℝ ℍ (p.imJ + q.imJ) + (p.imK + q.imK) • u = _
      rw [map_add, add_smul, add_add_add_comm]
      rfl
  map_smul' r q := by
    refine CayleyDickson.ext ?_ ?_
    · change algebraMap ℝ ℍ (r * q.re) + (r * q.imI) • u = r • (algebraMap ℝ ℍ q.re + q.imI • u)
      rw [smul_add, mul_smul, map_mul, Algebra.smul_def r (algebraMap ℝ ℍ q.re)]
    · change algebraMap ℝ ℍ (r * q.imJ) + (r * q.imK) • u = r • (algebraMap ℝ ℍ q.imJ + q.imK • u)
      rw [smul_add, mul_smul, map_mul, Algebra.smul_def r (algebraMap ℝ ℍ q.imJ)]
  norm_map' := norm_quaternionEmb hu hu'

/-- A quaternion commutes with a non-real quaternion `t` if and only if it lies in the plane spanned
by `1` and the direction of the imaginary part of `t`. -/
theorem commute_iff_exists {t u : ℍ} (hu : u.re = 0)
    (hu' : u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1) {r : ℝ} (hr : r ≠ 0)
    (ht : t = algebraMap ℝ ℍ t.re + r • u) (a : ℍ) :
    t * a = a * t ↔ ∃ x y : ℝ, a = algebraMap ℝ ℍ x + y • u := by
  have h0 : t * a = a * t ↔ u * a = a * u := by
    rw [ht, add_mul, mul_add, Algebra.commutes, add_right_inj, smul_mul_assoc, mul_smul_comm]
    exact (smul_right_injective ℍ hr).eq_iff
  rw [h0]
  constructor
  · intro h
    have h1 := congrArg QuaternionAlgebra.imI h
    have h2 := congrArg QuaternionAlgebra.imJ h
    have h3 := congrArg QuaternionAlgebra.imK h
    simp [hu] at h1 h2 h3
    refine ⟨a.re, a.imI * u.imI + a.imJ * u.imJ + a.imK * u.imK, ?_⟩
    ext
    · simp [hu]
    · simp
      linear_combination (-a.imI) * hu' + u.imK / 2 * h2 - u.imJ / 2 * h3
    · simp
      linear_combination (-a.imJ) * hu' - u.imK / 2 * h1 + u.imI / 2 * h3
    · simp
      linear_combination (-a.imK) * hu' + u.imJ / 2 * h1 - u.imI / 2 * h2
  · rintro ⟨x, y, rfl⟩
    rw [mul_add, add_mul, Algebra.commutes, mul_smul_comm, smul_mul_assoc]

theorem conjCayley_eq_self_iff (t : unitary ℍ) (c : Cayley) :
    conjCayley t c = c ↔ (t : ℍ) * c.fst = c.fst * t ∧ (t : ℍ) * c.snd = c.snd * t := by
  have h : star (t : ℍ) * t = 1 := Unitary.star_mul_self_of_mem t.2
  have h' : (t : ℍ) * star (t : ℍ) = 1 := Unitary.mul_star_self_of_mem t.2
  have key (a : ℍ) : (t : ℍ) * a * star (t : ℍ) = a ↔ (t : ℍ) * a = a * t := by
    constructor
    · intro h1
      calc (t : ℍ) * a = t * a * (star (t : ℍ) * t) := by rw [h, mul_one]
        _ = t * a * star (t : ℍ) * t := (mul_assoc _ _ _).symm
        _ = _ := by rw [h1]
    · intro h1
      rw [h1, mul_assoc, h', mul_one]
  rw [← key, ← key]
  exact ⟨fun h1 => ⟨congrArg CayleyDickson.fst h1, congrArg CayleyDickson.snd h1⟩,
    fun h1 => CayleyDickson.ext h1.1 h1.2⟩

/-- The normalized imaginary part of a unit quaternion `τ ≠ ±1`. -/
theorem exists_direction {t : unitary ℍ} (h1 : t ≠ 1) (h2 : t ≠ -1) : ∃ (u : ℍ) (r : ℝ),
    u.re = 0 ∧ u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1 ∧ r ≠ 0 ∧
      (t : ℍ) = algebraMap ℝ ℍ (t : ℍ).re + r • u := by
  have hn : (t : ℍ).re ^ 2 + (t : ℍ).imI ^ 2 + (t : ℍ).imJ ^ 2 + (t : ℍ).imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, norm_unitary, one_mul]
  set s := (t : ℍ).imI ^ 2 + (t : ℍ).imJ ^ 2 + (t : ℍ).imK ^ 2 with hs
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne (by positivity) fun h0 => ?_
    have q1 := sq_nonneg ((t : ℍ).imI)
    have q2 := sq_nonneg ((t : ℍ).imJ)
    have q3 := sq_nonneg ((t : ℍ).imK)
    have e1 : (t : ℍ).imI = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have e2 : (t : ℍ).imJ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have e3 : (t : ℍ).imK = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have e4 : (t : ℍ).re ^ 2 = 1 := by linarith
    rcases (sq_eq_sq_iff_eq_or_eq_neg.1 (e4.trans (one_pow 2).symm)) with e | e
    · refine h1 (Subtype.ext ?_)
      ext <;> simp [e, e1, e2, e3]
    · refine h2 (Subtype.ext ?_)
      change (t : ℍ) = -1
      ext <;> simp [e, e1, e2, e3]
  have hr : √s ≠ 0 := (Real.sqrt_pos.2 hs0).ne'
  refine ⟨(√s)⁻¹ • ⟨0, (t : ℍ).imI, (t : ℍ).imJ, (t : ℍ).imK⟩, √s, ?_, ?_, hr, ?_⟩
  · simp
  · simp
    rw [mul_pow, mul_pow, mul_pow, ← mul_add, ← mul_add, inv_pow, Real.sq_sqrt hs0.le, ← hs,
      inv_mul_cancel₀ hs0.ne']
  · rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
    ext <;> simp

/-- The fixed algebra of a unit quaternion `τ ≠ ±1` is the image of the quaternions. -/
theorem conjCayley_eq_self_iff_mem_range {t : unitary ℍ} {u : ℍ} (hu : u.re = 0)
    (hu' : u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1) {r : ℝ} (hr : r ≠ 0)
    (ht : (t : ℍ) = algebraMap ℝ ℍ (t : ℍ).re + r • u) (c : Cayley) :
    conjCayley t c = c ↔ c ∈ range (quaternionIsometry hu hu') := by
  rw [conjCayley_eq_self_iff, commute_iff_exists hu hu' hr ht, commute_iff_exists hu hu' hr ht]
  constructor
  · rintro ⟨⟨x, y, h⟩, ⟨z, w, h'⟩⟩
    exact ⟨⟨x, y, z, w⟩, CayleyDickson.ext h.symm h'.symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨⟨q.re, q.imI, rfl⟩, ⟨q.imJ, q.imK, rfl⟩⟩

/-- The embedding of the mapping cones given by `quaternionIsometry`. -/
def quaternionHom {u : ℍ} (hu : u.re = 0) (hu' : u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1) :
    BiradialMap.IsometricHom quaternionMul cayleyMul where
  left := quaternionIsometry hu hu'
  right := quaternionIsometry hu hu'
  target := quaternionIsometry hu hu'
  map_toFun a b := (quaternionEmb_mul hu hu' a b).symm

theorem forall_zpowers_iff {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : G →* (V ≃ₗᵢ[ℝ] V)) (t : G) (a : V) :
    (∀ g : Subgroup.zpowers t, f g a = a) ↔ f t a = a := by
  refine ⟨fun h => h ⟨t, Subgroup.mem_zpowers t⟩, fun h g => ?_⟩
  let S : Subgroup G :=
    { carrier := {g | f g a = a}
      mul_mem' := fun {x y} hx hy => by
        change f (x * y) a = a
        rw [map_mul]
        exact (congrArg (f x) hy).trans hx
      one_mem' := by
        change f 1 a = a
        rw [map_one]
        rfl
      inv_mem' := fun {x} hx => by
        change f x⁻¹ a = a
        rw [map_inv]
        exact (f x).symm_apply_eq.2 (Eq.symm hx) }
  exact (Subgroup.zpowers_le (H := S)).2 h g.2

/-- The restriction of the action of the unit quaternions on `Cay P²` to the subgroup generated by
an element `τ`. -/
abbrev conjActionZPowers (t : unitary ℍ) :
    IsometricAction (Subgroup.zpowers t) cayleyMul := conjAction.comp (Subgroup.zpowers t).subtype

/-- **The fixed points of a unit quaternion on `Cay P²`** (Bredon, *Introduction to Compact
Transformation Groups*, p. 389): for `τ ≠ ±1` the fixed point set of the group generated by `τ` is
homeomorphic to the mapping cone of the Hopf construction of the product of quaternions. -/
theorem nonempty_homeomorph_fixedPoints_conjAction {t : unitary ℍ} (h1 : t ≠ 1) (h2 : t ≠ -1) :
    letI := (conjActionZPowers t).mulAction
    Nonempty (QuaternionPlane ≃ₜ MulAction.fixedPoints (Subgroup.zpowers t) CayleyPlane) := by
  obtain ⟨u, r, hu, hu', hr, ht⟩ := exists_direction h1 h2
  have h (a : Cayley) : (∀ g : Subgroup.zpowers t, conjRep g a = a) ↔
      a ∈ range (quaternionIsometry hu hu') :=
    (forall_zpowers_iff conjRep t a).trans (conjCayley_eq_self_iff_mem_range hu hu' hr ht a)
  exact ⟨(conjActionZPowers t).fixedPointsHomeomorph (quaternionHom hu hu') h h h⟩

/-! ### Cyclic groups -/

theorem conjRep_neg_one : conjRep (-1) = 1 := LinearIsometryEquiv.ext fun c => by
  refine CayleyDickson.ext ?_ ?_
  · change (-1 : ℍ) * c.fst * star (-1 : ℍ) = c.fst
    rw [star_neg, star_one, neg_one_mul, mul_neg_one, neg_neg]
  · change (-1 : ℍ) * c.snd * star (-1 : ℍ) = c.snd
    rw [star_neg, star_one, neg_one_mul, mul_neg_one, neg_neg]

/-- The quaternion `-1` acts trivially on `Cay P²`. -/
theorem neg_one_smul_cayleyPlane (x : CayleyPlane) :
    letI := conjAction.mulAction
    (-1 : unitary ℍ) • x = x := by
  let := conjAction.mulAction
  have h (a : Cayley) : conjRep (-1) a = a := by rw [conjRep_neg_one]; rfl
  rcases HopfSpace.eq_cell_or_eq_infty cayleyMul x with ⟨a, b, rfl⟩ | hx
  · refine (conjAction.smul_cell (-1) a b).trans ?_
    exact congrArg₂ (HopfSpace.cell cayleyMul) (h a) (h b)
  · exact HopfSpace.ext (((conjAction.smul_mem_base_iff (-1) x).2 hx).trans hx.symm)
      ((IsometricAction.isometryCone_eq_self_iff _ _).2 (h _))

theorem conjRep_pow {t : unitary ℍ} {p : ℕ} (h : t ^ p = 1 ∨ t ^ p = -1) :
    conjRep t ^ p = 1 := by
  rw [← map_pow]
  rcases h with h | h
  · rw [h, map_one]
  · rw [h, conjRep_neg_one]

/-- The action of `ℤ_p` on `Cay P²` generated by a unit quaternion `τ` with `τᵖ = ±1`. -/
def conjCyclicAction (p : ℕ) [NeZero p] (t : unitary ℍ) (h : t ^ p = 1 ∨ t ^ p = -1) :
    IsometricAction (Multiplicative (ZMod p)) cayleyMul :=
  .cyclic (conjRep t) (conjRep t) (conjRep t) (conjRep_pow h) (conjRep_pow h) (conjRep_pow h)
    fun a b => (conjCayley_mul t a b).symm

/-- **The action of `ℤ_p` on `Cay P²` with `F = ℚP²`** (Bredon, *Introduction to Compact
Transformation Groups*, p. 389): if `τᵖ = ±1` and `τ ≠ ±1`, then the fixed point set of the action
of `ℤ_p` generated by `τ` is homeomorphic to the mapping cone of the Hopf construction of the
product of quaternions. -/
theorem nonempty_homeomorph_fixedPoints_conjCyclicAction (p : ℕ) [NeZero p] {t : unitary ℍ}
    (h : t ^ p = 1 ∨ t ^ p = -1) (h1 : t ≠ 1) (h2 : t ≠ -1) :
    letI := (conjCyclicAction p t h).mulAction
    Nonempty (QuaternionPlane ≃ₜ
      MulAction.fixedPoints (Multiplicative (ZMod p)) CayleyPlane) := by
  obtain ⟨u, r, hu, hu', hr, ht⟩ := exists_direction h1 h2
  have h' (a : Cayley) := (cyclicHom_fixed_iff (conjRep t) (conjRep_pow h) a).trans
    (conjCayley_eq_self_iff_mem_range hu hu' hr ht a)
  exact ⟨(conjCyclicAction p t h).fixedPointsHomeomorph (quaternionHom hu hu') h' h' h'⟩

/-- For `p ≥ 2` there is a unit quaternion `τ ≠ ±1` with `τᵖ = -1`. -/
theorem exists_unitary_pow_eq_neg_one {p : ℕ} (hp : 2 ≤ p) :
    ∃ t : unitary ℍ, t ^ p = -1 ∧ t ≠ 1 ∧ t ≠ -1 := by
  let z : ℂ := Complex.exp ((Real.pi / p : ℝ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have h0 : 0 < Real.pi / p := by positivity
  have h1 : Real.pi / p < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast hp)
  have him : 0 < z.im := by
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hzp : z ^ p = -1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    have : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
    field_simp
  have hu : Quaternion.ofComplex z ∈ unitary ℍ := by
    have h : star (Quaternion.ofComplex z) * Quaternion.ofComplex z = 1 := by
      have h' : z.re * z.re + z.im * z.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
      rw [Quaternion.star_mul_self, Quaternion.normSq_def']
      change ((z.re ^ 2 + z.im ^ 2 + 0 ^ 2 + 0 ^ 2 : ℝ) : ℍ) = 1
      rw [← Quaternion.coe_one]
      congr 1
      linarith
    rw [Unitary.mem_iff]
    exact ⟨h, mul_eq_one_comm.1 h⟩
  refine ⟨⟨Quaternion.ofComplex z, hu⟩, Subtype.ext ?_, fun h => ?_, fun h => ?_⟩
  · change Quaternion.ofComplex z ^ p = -1
    rw [← map_pow, hzp, map_neg, map_one]
  · have h2 := congrArg (fun x : unitary ℍ => (x : ℍ).imI) h
    have h3 : z.im = 0 := h2.trans rfl
    exact him.ne' h3
  · have h2 := congrArg (fun x : unitary ℍ => (x : ℍ).imI) h
    have h3 : z.im = 0 := h2.trans (neg_zero (G := ℝ))
    exact him.ne' h3

end TopComb.KTheory
