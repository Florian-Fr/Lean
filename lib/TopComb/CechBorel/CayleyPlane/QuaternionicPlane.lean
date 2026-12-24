module

public import TauCeti.Topology.QuaternionicProjectiveSpace.Basic
public import TopComb.CechBorel.ProjectivePGroup
public import TopComb.CechBorel.CayleyPlane.QuaternionAction

/-!
# The quaternionic projective plane as a mapping cone

The quaternionic projective plane, the quotient of `S¹¹` by the unit quaternions, is homeomorphic to
the mapping cone of the Hopf construction `S⁷ → S⁴` of the product of quaternions, by
`[a : b : r] ↦ [a : b̄ : r]` for `r ≥ 0`. Hence `ℚP² ∼_R P²(4)`, and `ℤ_p` acts on `Cay P²` with
`F ≃ ℚP²`.

* `quaternionPlaneHomeomorph`: the homeomorphism;
* `isCohomologyProjectiveSpace_quaternionicProjectiveSpace_two`: the cohomology ring of `ℚP²`;
* `exists_conjCyclicAction_homeomorph`: the action of `ℤ_p` on `Cay P²` with `F ≃ ℚP²`.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Section VII.4 (p. 389).
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TopComb.Cech TauCeti
open scoped Quaternion RightActions OnePoint

namespace TopComb.KTheory

/-- The homogeneous coordinates `(a, b, r)` with `|a|² + |b|² + r² = 1` and `r ≥ 0`. -/
abbrev QuaternionCoordinates : Type :=
  {q : (ℍ × ℍ) × ℝ // ‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2 + q.2 ^ 2 = 1 ∧ 0 ≤ q.2}

instance : CompactSpace QuaternionCoordinates := by
  refine isCompact_iff_compactSpace.1 (IsCompact.of_isClosed_subset
    (((isCompact_closedBall (0 : ℍ) 1).prod (isCompact_closedBall (0 : ℍ) 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_le continuous_const continuous_snd)) ?_)
  rintro ⟨⟨a, b⟩, r⟩ ⟨h1, h2⟩
  change ‖a‖ ^ 2 + ‖b‖ ^ 2 + r ^ 2 = 1 at h1
  change 0 ≤ r at h2
  have := norm_nonneg a
  have := norm_nonneg b
  exact ⟨⟨mem_closedBall_zero_iff.2 (by nlinarith), mem_closedBall_zero_iff.2 (by nlinarith)⟩, h2,
    by nlinarith⟩

/-- The point `[a : b : r]` of the mapping cone. -/
def quaternionPoint (q : QuaternionCoordinates) : QuaternionPlane :=
  HopfSpace.point quaternionMul q.1.1.1 q.1.1.2 q.1.2 (zero_lt_one.trans_eq q.2.1.symm) q.2.2

theorem continuous_quaternionPoint : Continuous quaternionPoint :=
  HopfSpace.continuous_point quaternionMul (by fun_prop) (by fun_prop) (by fun_prop) _ _

/-- The point `[a : b̄ : r]` of the quaternionic projective plane. -/
def quaternionLine (q : QuaternionCoordinates) : QuaternionicProjectiveSpace 2 :=
  QuaternionicProjectiveSpace.mk 2 ⟨WithLp.toLp 2 ![q.1.1.1, star q.1.1.2, (q.1.2 : ℍ)], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_three]
    change ‖q.1.1.1‖ ^ 2 + ‖star q.1.1.2‖ ^ 2 + ‖(q.1.2 : ℍ)‖ ^ 2 = 1 ^ 2
    rw [norm_star, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs, q.2.1, one_pow]⟩

theorem continuous_quaternionLine : Continuous quaternionLine := by
  refine (QuaternionicProjectiveSpace.continuous_mk 2).comp (Continuous.subtype_mk ?_ _)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · change Continuous fun q : QuaternionCoordinates => q.1.1.1
    fun_prop
  · change Continuous fun q : QuaternionCoordinates => star q.1.1.2
    fun_prop
  · change Continuous fun q : QuaternionCoordinates => ((q.1.2 : ℝ) : ℍ)
    exact Quaternion.continuous_coe.comp (by fun_prop)

theorem quaternionLine_eq_iff (q q' : QuaternionCoordinates) :
    quaternionLine q = quaternionLine q' ↔ ∃ u : ℍ, ‖u‖ = 1 ∧ q.1.1.1 = q'.1.1.1 * u ∧
      star q.1.1.2 = star q'.1.1.2 * u ∧ (q.1.2 : ℍ) = q'.1.2 * u := by
  rw [quaternionLine, quaternionLine, QuaternionicProjectiveSpace.mk_eq_mk_iff]
  constructor
  · rintro ⟨u, hu⟩
    have h (i : Fin 3) := congrArg (fun x : sphere (0 : PiLp 2 fun _ : Fin 3 ↦ ℍ) 1 => x.1 i) hu
    exact ⟨u, mem_sphere_zero_iff_norm.1 u.2, (h 0).symm, (h 1).symm, (h 2).symm⟩
  · rintro ⟨u, hu, h0, h1, h2⟩
    refine ⟨⟨u, mem_sphere_zero_iff_norm.2 hu⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
    fin_cases i
    exacts [h0.symm, h1.symm, h2.symm]

theorem surjective_quaternionLine : Function.Surjective quaternionLine := by
  intro x
  induction x using QuaternionicProjectiveSpace.inductionOn with | h x => ?_
  have hx : ‖x.1 0‖ ^ 2 + ‖x.1 1‖ ^ 2 + ‖x.1 2‖ ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.1 x.2
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three,
      one_pow] at h
    exact h
  -- a unit quaternion `u` with `x₂ = |x₂| u`
  obtain ⟨u, hu, hu'⟩ : ∃ u : ℍ, ‖u‖ = 1 ∧ x.1 2 = (‖x.1 2‖ : ℍ) * u := by
    by_cases h : x.1 2 = 0
    · exact ⟨1, norm_one, by rw [h, norm_zero, Quaternion.coe_zero, zero_mul]⟩
    · have h' : ‖x.1 2‖ ≠ 0 := norm_ne_zero_iff.2 h
      refine ⟨‖x.1 2‖⁻¹ • x.1 2, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h'], ?_⟩
      rw [Quaternion.coe_mul_eq_smul, smul_smul, mul_inv_cancel₀ h', one_smul]
  have huu : star u * u = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hu, one_mul,
      Quaternion.coe_one]
  refine ⟨⟨((x.1 0 * star u, star (x.1 1 * star u)), ‖x.1 2‖), ?_, norm_nonneg _⟩, ?_⟩
  · change ‖x.1 0 * star u‖ ^ 2 + ‖star (x.1 1 * star u)‖ ^ 2 + ‖x.1 2‖ ^ 2 = 1
    rw [norm_star, norm_mul, norm_mul, norm_star, hu, mul_one, mul_one, hx]
  · symm
    refine (QuaternionicProjectiveSpace.mk_eq_mk_iff 2 _ _).2
      ⟨⟨u, mem_sphere_zero_iff_norm.2 hu⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
    fin_cases i
    · change x.1 0 * star u * u = x.1 0
      rw [mul_assoc, huu, mul_one]
    · change star (star (x.1 1 * star u)) * u = x.1 1
      rw [star_star, mul_assoc, huu, mul_one]
    · exact hu'.symm

theorem surjective_quaternionPoint : Function.Surjective quaternionPoint := by
  intro x
  rcases HopfSpace.eq_cell_or_eq_infty quaternionMul x with ⟨a, b, rfl⟩ | hx
  · have h : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 + 1 := by positivity
    have ht : 0 < (√(‖a‖ ^ 2 + ‖b‖ ^ 2 + 1))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 h)
    set t := (√(‖a‖ ^ 2 + ‖b‖ ^ 2 + 1))⁻¹ with ht'
    have h2 : t ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + 1) = 1 := by
      rw [ht', inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']
    refine ⟨⟨((t • a, t • b), t * 1), ?_, by linarith⟩,
      HopfSpace.point_smul quaternionMul a b 1 ht _ _ _ _⟩
    change ‖t • a‖ ^ 2 + ‖t • b‖ ^ 2 + (t * 1) ^ 2 = 1
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.le]
    linarith
  · have hn := HopfSpace.norm_sq_of_mem_base hx
    set v := x.1.2.fst with hv
    set t := x.1.2.snd with ht
    -- it suffices to find `a, b` with `|a|² + |b|² = 1`, `2ab = v` and `|b|² - |a|² = t`
    suffices h : ∃ a b : ℍ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧ (2 : ℝ) • (a * b) = v ∧
        ‖b‖ ^ 2 - ‖a‖ ^ 2 = t by
      obtain ⟨a, b, h1, h2, h3⟩ := h
      refine ⟨⟨((a, b), 0), by simpa using h1, le_rfl⟩, HopfSpace.ext ?_ ?_⟩
      · exact (homPoint_zero _).trans (Eq.symm hx)
      · change (‖a‖ ^ 2 + ‖b‖ ^ 2 + 0 ^ 2)⁻¹ • quaternionMul.hopf a b = x.1.2
        have h4 : ‖a‖ ^ 2 + ‖b‖ ^ 2 + (0 : ℝ) ^ 2 = 1 := by rw [h1]; norm_num
        rw [h4, inv_one, one_smul]
        exact WithLp.ofLp_injective 2 (Prod.ext h2 h3)
    by_cases ht1 : t = 1
    · refine ⟨0, 1, by simp, ?_, by simp [ht1]⟩
      have h0 : ‖v‖ ^ 2 = 0 := by rw [ht1] at hn; linarith
      rw [zero_mul, smul_zero]
      exact (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)).symm
    · have h1 : 0 < (1 - t) / 2 := by
        have : t ≤ 1 := by nlinarith [sq_nonneg ‖v‖]
        have := lt_of_le_of_ne this ht1
        linarith
      set α := √((1 - t) / 2) with hα
      have hα0 : 0 < α := Real.sqrt_pos.2 h1
      have hα2 : α ^ 2 = (1 - t) / 2 := Real.sq_sqrt h1.le
      have hna : ‖(α : ℍ)‖ ^ 2 = (1 - t) / 2 := by
        rw [Quaternion.norm_coe, Real.norm_eq_abs, sq_abs, hα2]
      have hnb : ‖(2 * α)⁻¹ • v‖ ^ 2 = (1 + t) / 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, mul_pow, hα2]
        have h3 : ‖v‖ ^ 2 = (1 - t) * (1 + t) := by linarith
        have h4 : 1 - t ≠ 0 := by linarith
        rw [h3]
        field_simp
      refine ⟨(α : ℍ), (2 * α)⁻¹ • v, by rw [hna, hnb]; ring, ?_, by rw [hna, hnb]; ring⟩
      rw [Quaternion.coe_mul_eq_smul, smul_smul, smul_smul]
      have : 2 * α * (2 * α)⁻¹ = 1 := by field_simp
      rw [this, one_smul]

/-- The two parametrizations by homogeneous coordinates have the same fibres. -/
theorem quaternionPoint_eq_iff (q q' : QuaternionCoordinates) :
    quaternionPoint q = quaternionPoint q' ↔ quaternionLine q = quaternionLine q' := by
  obtain ⟨⟨⟨a, b⟩, r⟩, h1, h0⟩ := q
  obtain ⟨⟨⟨a', b'⟩, r'⟩, h1', h0'⟩ := q'
  rw [quaternionLine_eq_iff]
  change ‖a‖ ^ 2 + ‖b‖ ^ 2 + r ^ 2 = 1 at h1
  change ‖a'‖ ^ 2 + ‖b'‖ ^ 2 + r' ^ 2 = 1 at h1'
  change 0 ≤ r at h0
  change 0 ≤ r' at h0'
  change _ ↔ ∃ u : ℍ, ‖u‖ = 1 ∧ a = a' * u ∧ star b = star b' * u ∧ (r : ℍ) = r' * u
  constructor
  · intro h
    have e1 : homPoint (pair a b) r = homPoint (pair a' b') r' :=
      congrArg (fun x : QuaternionPlane => x.1.1) h
    have e2 : quaternionMul.homValue a b r = quaternionMul.homValue a' b' r' :=
      congrArg (fun x : QuaternionPlane => x.1.2) h
    unfold BiradialMap.homValue at e2
    rw [h1, h1', inv_one, one_smul, one_smul] at e2
    have e3 := WithLp.toLp_injective 2 e2
    have e4 : a * b = a' * b' := smul_right_injective ℍ (two_ne_zero (α := ℝ))
      (congrArg (fun x : ℍ × ℝ => x.1) e3)
    have e5 : ‖b‖ ^ 2 - ‖a‖ ^ 2 = ‖b'‖ ^ 2 - ‖a'‖ ^ 2 := congrArg (fun x : ℍ × ℝ => x.2) e3
    by_cases hr : r = 0
    · subst hr
      rw [homPoint_zero] at e1
      obtain rfl := HopfSpace.homPoint_eq_infty_iff.1 e1.symm
      have n1 : ‖a‖ = ‖a'‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        linarith
      have n2 : ‖b‖ = ‖b'‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        linarith
      by_cases ha : a' = 0
      · subst ha
        obtain rfl := norm_eq_zero.1 (n1.trans norm_zero)
        have hb : star b' ≠ 0 := by
          rw [star_ne_zero]
          rintro rfl
          simp at h1'
        refine ⟨(star b')⁻¹ * star b, ?_, by rw [zero_mul], ?_, by simp⟩
        · rw [norm_mul, norm_inv, norm_star, norm_star, n2,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 (star_ne_zero.1 hb))]
        · rw [mul_inv_cancel_left₀ hb]
      · have ha0 : a ≠ 0 := norm_ne_zero_iff.1 (n1.trans_ne (norm_ne_zero_iff.2 ha))
        refine ⟨a'⁻¹ * a, ?_, by rw [mul_inv_cancel_left₀ ha], ?_, by simp⟩
        · rw [norm_mul, norm_inv, n1, inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)]
        · -- `b = a⁻¹ a' b'` and `a⁻¹ a' = (a'⁻¹ a)⋆`
          have k1 : a * star a = a' * star a' := by
            rw [Quaternion.self_mul_star, Quaternion.self_mul_star,
              Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_eq_norm_mul_self, n1]
          have k2 : star (a'⁻¹ * a) = a⁻¹ * a' := by
            rw [star_mul, star_inv₀, eq_inv_mul_iff_mul_eq₀ ha0, ← mul_assoc, k1,
              mul_inv_cancel_right₀ (star_ne_zero.2 ha)]
          have k4 : b = star (a'⁻¹ * a) * b' := by
            rw [k2, mul_assoc, ← e4, inv_mul_cancel_left₀ ha0]
          conv_lhs => rw [k4]
          rw [star_mul, star_star]
    · have hr' : r' ≠ 0 := fun h' => hr (HopfSpace.homPoint_eq_infty_iff.1
        (e1.trans (h' ▸ homPoint_zero _)))
      rw [homPoint_of_ne _ hr, homPoint_of_ne _ hr'] at e1
      have e6 := WithLp.toLp_injective 2 (OnePoint.coe_injective e1)
      have e7 : r⁻¹ • a = r'⁻¹ • a' := congrArg (fun x : ℍ × ℍ => x.1) e6
      have e8 : r⁻¹ • b = r'⁻¹ • b' := congrArg (fun x : ℍ × ℍ => x.2) e6
      have e9 : a = (r * r'⁻¹) • a' := by
        rw [mul_smul, ← e7, smul_inv_smul₀ hr]
      have e10 : b = (r * r'⁻¹) • b' := by
        rw [mul_smul, ← e8, smul_inv_smul₀ hr]
      have hc : 0 ≤ r * r'⁻¹ := mul_nonneg h0 (inv_nonneg.2 h0')
      have e11 : r = (r * r'⁻¹) * r' := (inv_mul_cancel_right₀ hr' r).symm
      have e12 : (r * r'⁻¹) ^ 2 = 1 := by
        rw [e9, e10, norm_smul, norm_smul, Real.norm_of_nonneg hc] at h1
        calc (r * r'⁻¹) ^ 2 = (r * r'⁻¹) ^ 2 * (‖a'‖ ^ 2 + ‖b'‖ ^ 2 + r' ^ 2) := by
              rw [h1', mul_one]
          _ = (r * r'⁻¹ * ‖a'‖) ^ 2 + (r * r'⁻¹ * ‖b'‖) ^ 2 + (r * r'⁻¹ * r') ^ 2 := by ring
          _ = 1 := by rw [← e11, h1]
      have e13 : r * r'⁻¹ = 1 := (sq_eq_sq₀ hc zero_le_one).1 (e12.trans (one_pow 2).symm)
      rw [e13, one_smul] at e9 e10
      rw [e13, one_mul] at e11
      exact ⟨1, norm_one, by rw [mul_one, e9], by rw [mul_one, e10], by rw [mul_one, e11]⟩
  · rintro ⟨u, hu, rfl, h3, h4⟩
    have huu : star u * u = 1 := by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hu, one_mul,
        Quaternion.coe_one]
    have huu' : u * star u = 1 := mul_eq_one_comm.1 huu
    have hb : b = star u * b' := by
      rw [← star_star b, h3, star_mul, star_star]
    by_cases hr : r' = 0
    · subst hr
      rw [Quaternion.coe_zero, zero_mul, ← Quaternion.coe_zero, Quaternion.coe_inj] at h4
      subst h4
      refine HopfSpace.ext ((homPoint_zero _).trans (homPoint_zero _).symm) ?_
      change quaternionMul.homValue (a' * u) b 0 = quaternionMul.homValue a' b' 0
      have hnb : ‖b‖ = ‖b'‖ := by rw [hb, norm_mul, norm_star, hu, one_mul]
      have hab : quaternionMul.toFun (a' * u, b) = quaternionMul.toFun (a', b') := by
        change a' * u * b = a' * b'
        rw [hb, mul_assoc, ← mul_assoc u, huu', one_mul]
      unfold BiradialMap.homValue BiradialMap.hopf
      rw [hab, hnb, norm_mul, hu, mul_one]
    · have h5 : r = r' := by
        have h6 := congrArg norm h4
        rwa [norm_mul, hu, mul_one, Quaternion.norm_coe, Quaternion.norm_coe,
          Real.norm_of_nonneg h0, Real.norm_of_nonneg h0'] at h6
      have h7 : (r' : ℍ) ≠ 0 := fun h => hr (Quaternion.coe_injective (h.trans
        Quaternion.coe_zero.symm))
      obtain rfl : u = 1 := mul_left_cancel₀ h7 (by rw [← h4, h5, mul_one])
      have h8 : b = b' := by rw [hb, star_one, one_mul]
      subst h5 h8
      exact congrArg quaternionPoint
        (Subtype.ext (congrArg (fun c : ℍ => ((c, b), r)) (mul_one a')))

/-- **The quaternionic projective plane as a mapping cone**: `[a : b : r] ↦ [a : b̄ : r]`, `r ≥ 0`,
is a homeomorphism of the mapping cone of the Hopf construction of the product of quaternions onto
`ℚP²`. -/
def quaternionPlaneHomeomorph : QuaternionPlane ≃ₜ QuaternionicProjectiveSpace 2 := by
  have hq : IsQuotientMap quaternionPoint :=
    continuous_quaternionPoint.isClosedMap.isQuotientMap continuous_quaternionPoint
      surjective_quaternionPoint
  let π : C(QuaternionCoordinates, QuaternionPlane) := ⟨_, continuous_quaternionPoint⟩
  let l : C(QuaternionCoordinates, QuaternionicProjectiveSpace 2) := ⟨_, continuous_quaternionLine⟩
  have hπ : IsQuotientMap π := hq
  have hl : ∀ q q', π q = π q' → l q = l q' := fun q q' h => (quaternionPoint_eq_iff q q').1 h
  let f : C(QuaternionPlane, QuaternionicProjectiveSpace 2) := hπ.lift l hl
  have hf (q : QuaternionCoordinates) : f (quaternionPoint q) = quaternionLine q :=
    congrArg (fun g : C(QuaternionCoordinates, QuaternionicProjectiveSpace 2) => g q)
      (hπ.lift_comp l hl)
  have hb : Function.Bijective f := by
    constructor
    · intro x y h
      obtain ⟨q, rfl⟩ := surjective_quaternionPoint x
      obtain ⟨q', rfl⟩ := surjective_quaternionPoint y
      rw [hf, hf] at h
      exact (quaternionPoint_eq_iff q q').2 h
    · intro y
      obtain ⟨q, rfl⟩ := surjective_quaternionLine y
      exact ⟨quaternionPoint q, hf q⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) f.continuous

/-- **The cohomology ring of the quaternionic projective plane**: `ℚP² ∼_R P²(4)` for every
commutative ring `R`. -/
theorem isCohomologyProjectiveSpace_quaternionicProjectiveSpace_two (R : Type) [CommRing R] :
    IsCohomologyProjectiveSpace R (QuaternionicProjectiveSpace 2) 2 4 :=
  Cech.IsCohomologyProjectiveSpace.of_homeomorph
    (isCohomologyProjectiveSpace_quaternionPlane R) quaternionPlaneHomeomorph.symm

/-- **The action of `ℤ_p` on `Cay P²` with `F ≃ ℚP²`** (Bredon, *Introduction to Compact
Transformation Groups*, p. 389): for every `p ≥ 2` there is a unit quaternion `τ` with `τᵖ = -1`,
`τ ≠ ±1`, and the fixed point set of the action of `ℤ_p` on `Cay P²` generated by `τ` is
homeomorphic to the quaternionic projective plane. -/
theorem exists_conjCyclicAction_homeomorph (p : ℕ) [NeZero p] (hp : 2 ≤ p) :
    ∃ (t : unitary ℍ) (h : t ^ p = 1 ∨ t ^ p = -1),
      letI := (conjCyclicAction p t h).mulAction
      Nonempty (MulAction.fixedPoints (Multiplicative (ZMod p)) CayleyPlane ≃ₜ
        QuaternionicProjectiveSpace 2) := by
  obtain ⟨t, h, h1, h2⟩ := exists_unitary_pow_eq_neg_one hp
  obtain ⟨e⟩ := nonempty_homeomorph_fixedPoints_conjCyclicAction p (Or.inr h) h1 h2
  exact ⟨t, Or.inr h, ⟨e.symm.trans quaternionPlaneHomeomorph⟩⟩

end TopComb.KTheory
