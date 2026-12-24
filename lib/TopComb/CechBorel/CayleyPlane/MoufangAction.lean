module

public import TopComb.CechBorel.CayleyPlane.QuaternionAction

/-!
# The action `c ↦ ωcω` on the Cayley projective plane

Let `ω` be a Cayley number of prime order `p`. By the Moufang identity `(ωa)(bω) = ω(ab)ω` the maps
`a ↦ ωa`, `b ↦ bω`, `c ↦ ωcω` induce an action of `ℤ_p` on `Cay P²`. Its fixed point set is the
disjoint union of a point and a sphere, of dimension `8` for `p = 2` and `6` for odd `p`.

* `moufangAction`: the action of `ℤ_p`;
* `mul_mul_eq_self_iff`: for `|ω| = 1`, `ω ∉ ℝ`, one has `ωcω = c` if and only if `c` is orthogonal
  to `1` and `ω`;
* `nonempty_homeomorph_fixedPoints_moufangAction_two` and
  `nonempty_homeomorph_fixedPoints_moufangAction_odd`: the fixed point sets.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Section VII.4 (pp. 389–390).
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TopComb.Cech TauCeti
open scoped Quaternion InnerProductSpace

namespace TopComb.KTheory

/-! ### Powers -/

/-- The powers of a Cayley number, `ω⁰ = 1` and `ωⁿ⁺¹ = ωⁿ ω`. -/
def cayleyPow (w : Cayley) : ℕ → Cayley
  | 0 => 1
  | n + 1 => cayleyPow w n * w

theorem cayleyPow_mem (w c : Cayley) (n : ℕ) :
    cayleyPow w n ∈ NonUnitalAlgebra.adjoin ℝ ({1, w, c} : Set Cayley) := by
  induction n with
  | zero => exact NonUnitalAlgebra.subset_adjoin ℝ (mem_insert _ _)
  | succ n ih => exact mul_mem ih (NonUnitalAlgebra.subset_adjoin ℝ (by simp))

theorem cayleyPow_succ_mul (w c : Cayley) (n : ℕ) :
    cayleyPow w (n + 1) * c = cayleyPow w n * (w * c) :=
  CayleyDickson.mul_assoc_of_mem_adjoin (x := w) (y := c) (cayleyPow_mem w c n)
    (NonUnitalAlgebra.subset_adjoin ℝ (by simp)) (NonUnitalAlgebra.subset_adjoin ℝ (by simp))

theorem cayleyPow_succ' (w : Cayley) (n : ℕ) : cayleyPow w (n + 1) = w * cayleyPow w n := by
  induction n with
  | zero => exact (one_mul w).trans (mul_one w).symm
  | succ n ih =>
    change cayleyPow w (n + 1) * w = w * (cayleyPow w n * w)
    rw [ih]
    exact CayleyDickson.mul_assoc_of_mem_adjoin (x := w) (y := 1)
      (NonUnitalAlgebra.subset_adjoin ℝ (by simp)) (cayleyPow_mem w 1 n)
      (NonUnitalAlgebra.subset_adjoin ℝ (by simp))

theorem mul_cayleyPow_succ (w c : Cayley) (n : ℕ) :
    c * cayleyPow w (n + 1) = c * w * cayleyPow w n := by
  rw [cayleyPow_succ']
  exact (CayleyDickson.mul_assoc_of_mem_adjoin (x := w) (y := c)
    (NonUnitalAlgebra.subset_adjoin ℝ (by simp)) (NonUnitalAlgebra.subset_adjoin ℝ (by simp))
    (cayleyPow_mem w c n)).symm

theorem norm_cayleyPow (w : Cayley) (n : ℕ) : ‖cayleyPow w n‖ = ‖w‖ ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact norm_cayley_one
  | succ n ih =>
    change ‖cayleyPow w n * w‖ = _
    rw [norm_mul, ih, pow_succ]

theorem norm_eq_one_of_cayleyPow {w : Cayley} {p : ℕ} (hp : p ≠ 0) (h : cayleyPow w p = 1) :
    ‖w‖ = 1 := by
  have h1 := norm_cayleyPow w p
  rw [h, norm_cayley_one] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp).1 h1.symm

/-! ### Multiplications by a unit vector -/

/-- The multiplication `c ↦ ωc` by a Cayley number of norm one. -/
def leftMul (w : Cayley) (hw : ‖w‖ = 1) : Cayley ≃ₗᵢ[ℝ] Cayley :=
  .ofSurjective
    { toFun := fun c => w * c
      map_add' := mul_add w
      map_smul' := fun r c => mul_smul_comm r w c
      norm_map' := fun c => (norm_mul w c).trans (by rw [hw, one_mul]) } fun c =>
    ⟨star w * c, (CayleyDickson.mul_star_mul_left w c).trans (by
      rw [← CayleyDickson.norm_sq_eq_normSq, hw, one_pow, one_smul])⟩

/-- The multiplication `c ↦ cω` by a Cayley number of norm one. -/
def rightMul (w : Cayley) (hw : ‖w‖ = 1) : Cayley ≃ₗᵢ[ℝ] Cayley :=
  .ofSurjective
    { toFun := fun c => c * w
      map_add' := fun a b => add_mul a b w
      map_smul' := fun r c => smul_mul_assoc r c w
      norm_map' := fun c => (norm_mul c w).trans (by rw [hw, mul_one]) } fun c =>
    ⟨c * star w, (CayleyDickson.mul_star_mul_right c w).trans (by
      rw [← CayleyDickson.norm_sq_eq_normSq, hw, one_pow, one_smul])⟩

/-- The map `c ↦ ωcω` for a Cayley number of norm one. -/
def sandwich (w : Cayley) (hw : ‖w‖ = 1) : Cayley ≃ₗᵢ[ℝ] Cayley := rightMul w hw * leftMul w hw

theorem leftMul_apply (w : Cayley) (hw : ‖w‖ = 1) (c : Cayley) : leftMul w hw c = w * c := rfl

theorem rightMul_apply (w : Cayley) (hw : ‖w‖ = 1) (c : Cayley) : rightMul w hw c = c * w := rfl

theorem sandwich_apply (w : Cayley) (hw : ‖w‖ = 1) (c : Cayley) :
    sandwich w hw c = w * c * w := rfl

theorem leftMul_pow_apply (w : Cayley) (hw : ‖w‖ = 1) (n : ℕ) (c : Cayley) :
    (leftMul w hw ^ n) c = cayleyPow w n * c := by
  induction n generalizing c with
  | zero => exact (one_mul c).symm
  | succ n ih =>
    rw [pow_succ, cayleyPow_succ_mul]
    exact ih (w * c)

theorem rightMul_pow_apply (w : Cayley) (hw : ‖w‖ = 1) (n : ℕ) (c : Cayley) :
    (rightMul w hw ^ n) c = c * cayleyPow w n := by
  induction n generalizing c with
  | zero => exact (mul_one c).symm
  | succ n ih =>
    rw [pow_succ, mul_cayleyPow_succ]
    exact ih (c * w)

theorem commute_rightMul_leftMul (w : Cayley) (hw : ‖w‖ = 1) :
    Commute (rightMul w hw) (leftMul w hw) :=
  LinearIsometryEquiv.ext fun c => CayleyDickson.mul_assoc_of_mem_adjoin (x := w) (y := c)
    (NonUnitalAlgebra.subset_adjoin ℝ (by simp)) (NonUnitalAlgebra.subset_adjoin ℝ (by simp))
    (NonUnitalAlgebra.subset_adjoin ℝ (by simp))

section Order

variable {w : Cayley} {p : ℕ} [NeZero p] (h : cayleyPow w p = 1)

include h in
theorem leftMul_pow_eq_one : leftMul w (norm_eq_one_of_cayleyPow (NeZero.ne p) h) ^ p = 1 :=
  LinearIsometryEquiv.ext fun c => by
    rw [leftMul_pow_apply, h]
    exact one_mul c

include h in
theorem rightMul_pow_eq_one : rightMul w (norm_eq_one_of_cayleyPow (NeZero.ne p) h) ^ p = 1 :=
  LinearIsometryEquiv.ext fun c => by
    rw [rightMul_pow_apply, h]
    exact mul_one c

include h in
theorem sandwich_pow_eq_one : sandwich w (norm_eq_one_of_cayleyPow (NeZero.ne p) h) ^ p = 1 := by
  rw [sandwich, (commute_rightMul_leftMul w _).mul_pow, rightMul_pow_eq_one h,
    leftMul_pow_eq_one h, one_mul]

/-- **The action of `ℤ_p` on `Cay P²` given by a Cayley number `ω` with `ωᵖ = 1`** (Bredon,
*Introduction to Compact Transformation Groups*, p. 389), induced by the maps `a ↦ ωa`, `b ↦ bω`,
`c ↦ ωcω`, which satisfy the Moufang identity `(ωa)(bω) = ω(ab)ω`. -/
def moufangAction : IsometricAction (Multiplicative (ZMod p)) cayleyMul :=
  .cyclic (leftMul w (norm_eq_one_of_cayleyPow (NeZero.ne p) h))
    (rightMul w (norm_eq_one_of_cayleyPow (NeZero.ne p) h))
    (sandwich w (norm_eq_one_of_cayleyPow (NeZero.ne p) h))
    (leftMul_pow_eq_one h) (rightMul_pow_eq_one h) (sandwich_pow_eq_one h)
    fun a b => CayleyDickson.moufang_middle a b w

end Order

/-! ### Fixed vectors -/

theorem eq_zero_of_mul_eq_self {w c : Cayley} (hw : w ≠ 1) (h : w * c = c) : c = 0 := by
  have h1 : (w - 1) * c = 0 := by rw [sub_mul, h, one_mul, sub_self]
  have h2 := congrArg norm h1
  rw [norm_mul, norm_zero] at h2
  exact norm_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (norm_ne_zero_iff.2 (sub_ne_zero.2 hw)))

theorem eq_zero_of_mul_eq_self' {w c : Cayley} (hw : w ≠ 1) (h : c * w = c) : c = 0 := by
  have h1 : c * (w - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
  have h2 := congrArg norm h1
  rw [norm_mul, norm_zero] at h2
  exact norm_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (norm_ne_zero_iff.2 (sub_ne_zero.2 hw)))

theorem inner_one_eq_re (c : Cayley) : ⟪(1 : Cayley), c⟫_ℝ = c.fst.re := by
  rw [real_inner_comm, CayleyDickson.real_inner_eq_re_mul_star, star_one, mul_one]

/-- `c + c̄ = 2 Re c`. -/
theorem star_cayley (c : Cayley) : star c = (2 * c.fst.re) • (1 : Cayley) - c := by
  rw [CayleyDickson.star_eq_trace_smul_one_sub, CayleyDickson.trace_apply]

/-- **Fixed vectors of `c ↦ ωcω`** (Bredon, *Introduction to Compact Transformation Groups*,
p. 389): for a Cayley number `ω` of norm one which is not real, `ωcω = c` if and only if `c` is
orthogonal to `1` and `ω`. -/
theorem mul_mul_eq_self_iff {w : Cayley} (hw : ‖w‖ = 1) (hw' : ∀ r : ℝ, w ≠ r • (1 : Cayley))
    (c : Cayley) : w * c * w = c ↔ ⟪(1 : Cayley), c⟫_ℝ = 0 ∧ ⟪w, c⟫_ℝ = 0 := by
  have hn : CayleyDickson.normSq w = 1 := by
    rw [← CayleyDickson.norm_sq_eq_normSq, hw, one_pow]
  have h0 : w * c * w = c ↔ w * c = c * star w := by
    constructor
    · intro h
      have h1 := congrArg (· * star w) h
      simp only [CayleyDickson.mul_mul_star_right, hn, one_smul] at h1
      exact h1
    · intro h
      rw [h, CayleyDickson.mul_star_mul_right, hn, one_smul]
  have h1 : star (w * c) = (2 * c.fst.re) • star w - c * star w := by
    rw [star_mul, star_cayley c, sub_mul, smul_mul_assoc, one_mul]
  have h2 : star (w * c) = (2 * (w * c).fst.re) • (1 : Cayley) - w * c := star_cayley _
  have hwne : ∀ r s : ℝ, r • star w = s • (1 : Cayley) → r = 0 := fun r s h => by
    by_contra hr
    refine hw' (r⁻¹ * s) ?_
    have h3 := congrArg star h
    rw [CayleyDickson.star_smul, CayleyDickson.star_smul, star_star, star_one] at h3
    rw [mul_smul, ← h3, smul_smul, inv_mul_cancel₀ hr, one_smul]
  have hin : ⟪w, c⟫_ℝ = 2 * c.fst.re * w.fst.re - (w * c).fst.re := by
    rw [CayleyDickson.real_inner_eq_re_mul_star, star_cayley c, mul_sub, mul_smul_comm, mul_one]
    rfl
  rw [h0, inner_one_eq_re, hin]
  constructor
  · intro h
    rw [h1, ← h] at h2
    have h3 : (2 * c.fst.re) • star w = (2 * (w * c).fst.re) • (1 : Cayley) := sub_left_injective h2
    have h4 := hwne _ _ h3
    have h5 : c.fst.re = 0 := by linarith
    refine ⟨h5, ?_⟩
    rw [h4, zero_smul] at h3
    have h6 := (smul_eq_zero.1 h3.symm).resolve_right
      (norm_ne_zero_iff.1 (norm_cayley_one.trans_ne one_ne_zero))
    rw [h5]
    linarith
  · rintro ⟨h3, h4⟩
    rw [h3] at h4
    have h5 : (w * c).fst.re = 0 := by linarith
    rw [h1, h3, h5, mul_zero, zero_smul, zero_smul, zero_sub, zero_sub] at h2
    exact (neg_injective h2).symm

/-! ### Fixed points -/

/-- The orthogonal complement of the plane spanned by `1` and `ω`. -/
abbrev planeCompl (w : Cayley) : Submodule ℝ Cayley := (Submodule.span ℝ {1, w})ᗮ

theorem mem_planeCompl_iff (w c : Cayley) :
    c ∈ planeCompl w ↔ ⟪(1 : Cayley), c⟫_ℝ = 0 ∧ ⟪w, c⟫_ℝ = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · exact fun h => ⟨h 1 (Submodule.subset_span (by simp)), h w (Submodule.subset_span (by simp))⟩
  · rintro ⟨h1, h2⟩ u hu
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hu
    rw [inner_add_left, inner_smul_left, inner_smul_left, h1, h2, mul_zero, mul_zero, add_zero]

theorem finrank_planeCompl {w : Cayley} (hw : ∀ r : ℝ, w ≠ r • (1 : Cayley)) :
    finrank ℝ (planeCompl w) = 6 := by
  have h1 : LinearIndependent ℝ ![(1 : Cayley), w] := by
    refine (LinearIndependent.pair_iff' (norm_ne_zero_iff.1 (norm_cayley_one.trans_ne
      one_ne_zero))).2 fun r h => hw r h.symm
  have h2 := finrank_span_eq_card h1
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
    singleton_union, Fintype.card_fin] at h2
  have h3 := (Submodule.span ℝ {(1 : Cayley), w}).finrank_add_finrank_orthogonal
  rw [finrank_cayley, h2] at h3
  change finrank ℝ (Submodule.span ℝ {(1 : Cayley), w})ᗮ = 6
  omega

theorem cayleyPow_neg_one_two : cayleyPow (-1) 2 = 1 := by
  change 1 * -1 * -1 = (1 : Cayley)
  rw [one_mul, neg_mul_neg, mul_one]

/-- A Cayley number `ω ≠ 1` with `ω² = 1` is `-1`. -/
theorem eq_neg_one_of_cayleyPow_two {w : Cayley} (h : cayleyPow w 2 = 1) (hw : w ≠ 1) :
    w = -1 := by
  have h1 : (w - 1) * (w + 1) = 0 := by
    have h2 : w * w = 1 := (congrArg (· * w) (one_mul w)).symm.trans h
    rw [sub_mul, mul_add, h2, mul_one, one_mul, add_comm, sub_self]
  have h3 := congrArg norm h1
  rw [norm_mul, norm_zero] at h3
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1
    ((mul_eq_zero.1 h3).resolve_left (norm_ne_zero_iff.2 (sub_ne_zero.2 hw))))

/-- A Cayley number of odd order is not real. -/
theorem ne_smul_one_of_cayleyPow {w : Cayley} {p : ℕ} (hp : Odd p) (h : cayleyPow w p = 1)
    (hw : w ≠ 1) (r : ℝ) : w ≠ r • (1 : Cayley) := by
  rintro rfl
  have h1 (n : ℕ) : cayleyPow (r • (1 : Cayley)) n = r ^ n • (1 : Cayley) := by
    induction n with
    | zero =>
      rw [pow_zero, one_smul]
      rfl
    | succ n ih =>
      change cayleyPow _ n * r • (1 : Cayley) = _
      rw [ih, smul_mul_smul_comm, one_mul, pow_succ]
  have h2 : (r ^ p - 1) • (1 : Cayley) = 0 := by rw [sub_smul, ← h1, h, one_smul, sub_self]
  have h3 := (smul_eq_zero.1 h2).resolve_right
    (norm_ne_zero_iff.1 (norm_cayley_one.trans_ne one_ne_zero))
  have h4 : r = 1 := hp.strictMono_pow.injective ((sub_eq_zero.1 h3).trans (one_pow p).symm)
  exact hw (by rw [h4, one_smul])

section Fixed

variable {w : Cayley}

theorem fixed_left_eq_zero {p : ℕ} [NeZero p] (h : cayleyPow w p = 1) (hw : w ≠ 1) (a : Cayley)
    (ha : ∀ g, (moufangAction h).left g a = a) : a = 0 :=
  eq_zero_of_mul_eq_self hw
    ((cyclicHom_fixed_iff (leftMul w _) (leftMul_pow_eq_one h) a).1 ha)

theorem fixed_right_eq_zero {p : ℕ} [NeZero p] (h : cayleyPow w p = 1) (hw : w ≠ 1) (a : Cayley)
    (ha : ∀ g, (moufangAction h).right g a = a) : a = 0 :=
  eq_zero_of_mul_eq_self' hw
    ((cyclicHom_fixed_iff (rightMul w _) (rightMul_pow_eq_one h) a).1 ha)

/-- **The fixed points of `ω` for `p = 2`** (Bredon, *Introduction to Compact Transformation
Groups*, p. 390): for a Cayley number `ω` of order `2` the fixed point set of the action of `ℤ₂` on
`Cay P²` is the disjoint union of a point and `S⁸`. -/
theorem nonempty_homeomorph_fixedPoints_moufangAction_two (h : cayleyPow w 2 = 1) (hw : w ≠ 1) :
    letI := (moufangAction h).mulAction
    Nonempty (MulAction.fixedPoints (Multiplicative (ZMod 2)) CayleyPlane ≃ₜ
      PUnit.{1} ⊕ sphere (0 : EuclideanSpace ℝ (Fin 9)) 1) := by
  have h3 (a : Cayley) : (∀ g, (moufangAction h).target g a = a) ↔
      a ∈ range (LinearIsometry.id (R := ℝ) (E := Cayley)) := by
    refine (cyclicHom_fixed_iff (sandwich w _) (sandwich_pow_eq_one h) a).trans
      (iff_of_true ?_ ⟨a, rfl⟩)
    rw [sandwich_apply, eq_neg_one_of_cayleyPow_two h hw, neg_one_mul, mul_neg_one, neg_neg]
  exact ⟨((moufangAction h).fixedPointsHomeomorphSum .id (fixed_left_eq_zero h hw)
    (fixed_right_eq_zero h hw) h3).symm.trans ((Homeomorph.refl _).sumCongr
      (sphereHomeomorphOfFinrankEq (by
        rw [(WithLp.linearEquiv 2 ℝ (Cayley × ℝ)).finrank_eq, finrank_prod, finrank_cayley,
          finrank_self, finrank_euclideanSpace_fin])))⟩

/-- **The fixed points of `ω` for odd `p`** (Bredon, *Introduction to Compact Transformation
Groups*, p. 390): for a Cayley number `ω ≠ 1` with `ωᵖ = 1`, `p` odd, the fixed point set of the
action of `ℤ_p` on `Cay P²` is the disjoint union of a point and `S⁶`. -/
theorem nonempty_homeomorph_fixedPoints_moufangAction_odd {p : ℕ} [NeZero p] (hp : Odd p)
    (h : cayleyPow w p = 1) (hw : w ≠ 1) :
    letI := (moufangAction h).mulAction
    Nonempty (MulAction.fixedPoints (Multiplicative (ZMod p)) CayleyPlane ≃ₜ
      PUnit.{1} ⊕ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) := by
  have hw' := ne_smul_one_of_cayleyPow hp h hw
  have h3 (a : Cayley) : (∀ g, (moufangAction h).target g a = a) ↔
      a ∈ range (planeCompl w).subtypeₗᵢ := by
    refine (cyclicHom_fixed_iff (sandwich w _) (sandwich_pow_eq_one h) a).trans ?_
    rw [sandwich_apply, mul_mul_eq_self_iff (norm_eq_one_of_cayleyPow (NeZero.ne p) h) hw',
      ← mem_planeCompl_iff]
    exact ⟨fun h => ⟨⟨a, h⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩
  exact ⟨((moufangAction h).fixedPointsHomeomorphSum (planeCompl w).subtypeₗᵢ
    (fixed_left_eq_zero h hw) (fixed_right_eq_zero h hw) h3).symm.trans
      ((Homeomorph.refl _).sumCongr (sphereHomeomorphOfFinrankEq (by
        rw [(WithLp.linearEquiv 2 ℝ (planeCompl w × ℝ)).finrank_eq, finrank_prod,
          finrank_planeCompl hw', finrank_self, finrank_euclideanSpace_fin])))⟩

end Fixed

/-- For `p ≥ 2` there is a Cayley number `ω ≠ 1` with `ωᵖ = 1`. -/
theorem exists_cayleyPow_eq_one {p : ℕ} (hp : 2 ≤ p) :
    ∃ w : Cayley, cayleyPow w p = 1 ∧ w ≠ 1 := by
  obtain ⟨t, h, h1, h2⟩ := exists_unitary_pow_eq_neg_one hp
  have key (q : ℍ) (n : ℕ) : cayleyPow ⟨q, 0⟩ n = ⟨q ^ n, 0⟩ := by
    induction n with
    | zero => exact CayleyDickson.ext (pow_zero q).symm rfl
    | succ n ih =>
      change cayleyPow ⟨q, 0⟩ n * ⟨q, 0⟩ = _
      rw [ih, cayley_mk_mul_mk, star_zero, zero_mul, zero_mul, zero_mul, sub_zero, add_zero,
        pow_succ]
  have hu : ((t : ℍ) ^ 2) ^ p = 1 := by
    have h3 : (t : ℍ) ^ p = -1 := congrArg Subtype.val h
    rw [← pow_mul, mul_comm, pow_mul, h3, neg_one_sq]
  refine ⟨⟨(t : ℍ) ^ 2, 0⟩, by rw [key, hu]; rfl, fun h3 => ?_⟩
  have h4 : (t : ℍ) ^ 2 = 1 := congrArg CayleyDickson.fst h3
  rcases mul_self_eq_one_iff.1 ((pow_two _).symm.trans h4) with h5 | h5
  · exact h1 (Subtype.ext h5)
  · exact h2 (Subtype.ext h5)

end TopComb.KTheory
