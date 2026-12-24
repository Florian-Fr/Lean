module

public import TauCeti.Topology.QuaternionicProjectiveSpace.Basic
public import TopComb.CechBorel.InvolutionExamples.QuaternionFrames
public import TopComb.CechBorel.QuaternionicLinear
public import TopComb.TransformationGroups.ProjectiveActions.ComplexLinear

/-!
# Linear actions on quaternionic projective spaces

The space `ℚPʰ` is the right projective space: `(q₀ : ⋯ : q_h) = (q₀ q : ⋯ : q_h q)` for `q ≠ 0`.

* `TopComb.linearQuaternionicAction`: the action
  `z (q₀ : ⋯ : q_h) = (z^{a₀} q₀ : ⋯ : z^{a_h} q_h)` of the circle on `ℚPʰ`;
* `TopComb.absResidue`: the least absolute residue `c` of `a_i` modulo `m`, that is,
  `a_i ≡ ±c mod m`, `0 ≤ c ≤ m / 2`; for `m = 0` it is `|a_i|`;
* `TopComb.nonempty_fixedPoints_linearQuaternionicAction`: the fixed point set of the group of the
  `m`-th roots of unity is the disjoint union of the spaces `ℚP^{n_c - 1}` for the values `c` with
  `2 c ≡ 0 mod m` and the spaces `ℂP^{n_c - 1}` for the other values `c`, where `n_c` is the number
  of the `i` with `a_i ≡ ±c mod m`;
* `TopComb.nonempty_fixedPoints_circle_linearQuaternionicAction`: the same for the circle;
* `TopComb.leftIMap`, `TopComb.nonempty_fixed_leftIMap`: the involution
  `(q₀ : ⋯ : q_h) ↦ (i q₀ : ⋯ : i q_h)` of `ℚPʰ` and its fixed point set `ℂPʰ`.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, Section VII.4 (p. 388).
-/

@[expose] public section

noncomputable section

open Metric Set Topology Function MulAction
open TauCeti (ComplexProjectiveSpace QuaternionicProjectiveSpace)
open scoped Quaternion RightActions

namespace TopComb

/-! ### Complex numbers in the quaternions -/

section Quaternions

theorem continuous_coeComplex : Continuous fun u : ℂ => (u : ℍ[ℝ]) :=
  Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional

/-- The number `z ^ n` of the circle, as a quaternion. -/
def circleQuat (z : Circle) (n : ℤ) : ℍ[ℝ] := ((z ^ n : Circle) : ℂ)

theorem norm_circleQuat (z : Circle) (n : ℤ) : ‖circleQuat z n‖ = 1 := by
  rw [circleQuat, CechBorel.norm_coeComplex, Circle.norm_coe]

theorem coeComplex_mul_comm (u v : ℂ) : (u : ℍ[ℝ]) * v = v * u := by
  rw [← Quaternion.coeComplex_mul, mul_comm, Quaternion.coeComplex_mul]

/-- Unit complex numbers with the same real part are equal or conjugate. -/
theorem circle_eq_or_eq_inv {z w : Circle} (h : (z : ℂ).re = (w : ℂ).re) : z = w ∨ z = w⁻¹ := by
  have h1 : (z : ℂ).im ^ 2 = (w : ℂ).im ^ 2 := by
    have hz := Complex.normSq_apply (z : ℂ)
    have hw := Complex.normSq_apply (w : ℂ)
    rw [Circle.normSq_coe] at hz hw
    rw [h] at hz
    nlinarith
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 h1).imp (fun h2 => Circle.ext (Complex.ext h h2)) fun h2 =>
    Circle.ext ?_
  rw [Circle.coe_inv_eq_conj]
  exact Complex.ext h h2

/-- A quaternion that commutes with a complex number which is not real is a complex number. -/
theorem exists_coeComplex_eq {t : ℍ[ℝ]} {u : ℂ} (hu : u.im ≠ 0) (h : t * u = u * t) :
    ∃ v : ℂ, (v : ℍ[ℝ]) = t := by
  have h1 := congrArg (fun q : ℍ[ℝ] => q.imJ) h
  have h2 := congrArg (fun q : ℍ[ℝ] => q.imK) h
  simp only [Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_coeComplex,
    Quaternion.imI_coeComplex, Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex] at h1 h2
  have h3 : t.imK = 0 := by
    have : u.im * t.imK = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hu
  have h4 : t.imJ = 0 := by
    have : u.im * t.imJ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hu
  exact ⟨⟨t.re, t.imI⟩, by ext <;> simp [h3, h4]⟩

/-- `ū j = j u` for complex numbers `u`. -/
theorem star_coeComplex_mul_quatJ (u : ℂ) : ((star u : ℂ) : ℍ[ℝ]) * quatJ = quatJ * u := by
  ext <;> simp [quatJ]

end Quaternions

/-! ### The linear actions -/

section Action

variable {h : ℕ} (a : Fin (h + 1) → ℤ)

/-- The map `(q₀, …, q_h) ↦ (z^{a₀} q₀, …, z^{a_h} q_h)` of the unit sphere of `ℍʰ⁺¹`. -/
def quaternionScale (z : Circle) : sphere (0 : PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) 1 →
    sphere (0 : PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) 1 :=
  coordMap (fun i v => circleQuat z (a i) * v) fun i v => by
    rw [norm_mul, norm_circleQuat, one_mul]

theorem quaternionScale_apply (z : Circle) (x : sphere (0 : PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) 1)
    (i : Fin (h + 1)) : (quaternionScale a z x).1 i = circleQuat z (a i) * x.1 i :=
  rfl

/-- **The linear actions of the circle on `ℚPʰ`** (Bredon, *Introduction to Compact Transformation
Groups*, Section VII.4, p. 388): `z (q₀ : ⋯ : q_h) = (z^{a₀} q₀ : ⋯ : z^{a_h} q_h)`, for integers
`a₀, …, a_h`. -/
@[reducible] def linearQuaternionicAction : MulAction Circle (QuaternionicProjectiveSpace h) where
  smul z := QuaternionicProjectiveSpace.lift h
    (fun x => QuaternionicProjectiveSpace.mk h (quaternionScale a z x)) fun q x =>
      (QuaternionicProjectiveSpace.mk_eq_mk_iff h _ _).2 ⟨q, Subtype.ext (PiLp.ext fun i =>
        mul_assoc _ _ _)⟩
  one_smul p := by
    obtain ⟨x, rfl⟩ := QuaternionicProjectiveSpace.mk_surjective h p
    refine (QuaternionicProjectiveSpace.lift_mk h _ _ x).trans (congrArg _ (Subtype.ext
      (PiLp.ext fun i => ?_)))
    rw [quaternionScale_apply, circleQuat, one_zpow, Circle.coe_one, Quaternion.coeComplex_one,
      one_mul]
  mul_smul z w p := by
    obtain ⟨x, rfl⟩ := QuaternionicProjectiveSpace.mk_surjective h p
    refine (QuaternionicProjectiveSpace.lift_mk h _ _ x).trans (Eq.symm ?_)
    refine (congrArg (QuaternionicProjectiveSpace.lift h _ _)
      (QuaternionicProjectiveSpace.lift_mk h _ _ x)).trans ?_
    refine (QuaternionicProjectiveSpace.lift_mk h _ _ _).trans (congrArg _ (Subtype.ext
      (PiLp.ext fun i => ?_)))
    rw [quaternionScale_apply, quaternionScale_apply, quaternionScale_apply, ← mul_assoc,
      circleQuat, circleQuat, circleQuat, mul_zpow, Circle.coe_mul, Quaternion.coeComplex_mul]

theorem linearQuaternionicAction_smul_mk (z : Circle)
    (x : sphere (0 : PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) 1) :
    letI := linearQuaternionicAction a
    z • QuaternionicProjectiveSpace.mk h x =
      QuaternionicProjectiveSpace.mk h (quaternionScale a z x) :=
  QuaternionicProjectiveSpace.lift_mk h _ _ x

/-- The linear actions of the circle on `ℚPʰ` are continuous. -/
theorem continuousSMul_linearQuaternionicAction :
    letI := linearQuaternionicAction a
    ContinuousSMul Circle (QuaternionicProjectiveSpace h) := by
  let _ := linearQuaternionicAction a
  refine ⟨((IsOpenQuotientMap.id (X := Circle)).prodMap
    (QuaternionicProjectiveSpace.isOpenQuotientMap_mk h)).isQuotientMap.continuous_iff.2 ?_⟩
  have hc : ∀ n : ℤ, Continuous fun z : Circle => circleQuat z n := fun n =>
    continuous_coeComplex.comp
      ((continuous_subtype_val : Continuous fun z : Circle => (z : ℂ)).comp (continuous_zpow n))
  have h1 := continuous_coordMap (h := h) (T := Circle) (f := fun z i v => circleQuat z (a i) * v)
    (fun z i v => by rw [norm_mul, norm_circleQuat, one_mul]) fun i =>
      ((hc (a i)).comp continuous_fst).mul continuous_snd
  exact ((QuaternionicProjectiveSpace.continuous_mk h).comp h1).congr fun p =>
    (linearQuaternionicAction_smul_mk a p.1 p.2).symm

/-- `[x]` is fixed by `z` if and only if there is a unit quaternion `u` with `x_i u = z^{a_i} x_i`
for all `i`. -/
theorem linearQuaternionicAction_smul_eq_iff (z : Circle)
    (x : sphere (0 : PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) 1) :
    letI := linearQuaternionicAction a
    z • QuaternionicProjectiveSpace.mk h x = QuaternionicProjectiveSpace.mk h x ↔
      ∃ u : ℍ[ℝ], ‖u‖ = 1 ∧ ∀ i, x.1 i * u = circleQuat z (a i) * x.1 i := by
  let _ := linearQuaternionicAction a
  rw [linearQuaternionicAction_smul_mk, QuaternionicProjectiveSpace.mk_eq_mk_iff]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u.1, mem_sphere_zero_iff_norm.1 u.2, fun i =>
      congrArg (fun y : sphere (0 : PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) 1 => y.1 i) hu⟩
  · rintro ⟨u, hu, hx⟩
    exact ⟨⟨u, mem_sphere_zero_iff_norm.2 hu⟩, Subtype.ext (PiLp.ext hx)⟩

/-- The points of a line of `ℍʰ⁺¹` have the same nonzero coordinates. -/
theorem quaternionicProjective_ne_zero {n : ℕ}
    (y y' : sphere (0 : PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]) 1)
    (hy : QuaternionicProjectiveSpace.mk n y = QuaternionicProjectiveSpace.mk n y')
    (i : Fin (n + 1)) (hi : y.1 i ≠ 0) : y'.1 i ≠ 0 := fun h0 => hi (by
  obtain ⟨q, rfl⟩ := (QuaternionicProjectiveSpace.mk_eq_mk_iff n y y').1 hy
  change y'.1 i * q.1 = 0
  rw [h0, zero_mul])

end Action

/-! ### The residues -/

section Residues

/-- **The least absolute residue** of `n` modulo `m`: the number `c` with `n ≡ ±c mod m` and
`0 ≤ c ≤ m / 2`. For `m = 0` it is `|n|`. -/
def absResidue (m : ℕ) (n : ℤ) : ℕ := (n : ZMod m).valMinAbs.natAbs

theorem absResidue_zero (n : ℤ) : absResidue 0 n = n.natAbs := rfl

theorem absResidue_eq_iff {m : ℕ} {n n' : ℤ} : absResidue m n = absResidue m n' ↔
    (n : ZMod m) = (n' : ℤ) ∨ (n : ZMod m) = (-n' : ℤ) := by
  rw [absResidue, absResidue, ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs, Int.cast_neg]

theorem eq_absResidue_or {m : ℕ} (n : ℤ) :
    (n : ZMod m) = ((absResidue m n : ℕ) : ℤ) ∨ (n : ZMod m) = (-(absResidue m n : ℕ) : ℤ) := by
  have h1 : (((n : ZMod m).valMinAbs : ℤ) : ZMod m) = n := ZMod.coe_valMinAbs _
  rcases Int.natAbs_eq (n : ZMod m).valMinAbs with h2 | h2
  · exact Or.inl (h1.symm.trans (congrArg _ h2))
  · exact Or.inr (h1.symm.trans (congrArg _ h2))

/-- The quaternion `1` if `n ≡ c mod m` for the least absolute residue `c` of `n`, and `j`
otherwise. -/
def residueUnit (m : ℕ) (n : ℤ) : ℍ[ℝ] :=
  if (n : ZMod m) = ((absResidue m n : ℕ) : ℤ) then 1 else quatJ

theorem norm_residueUnit (m : ℕ) (n : ℤ) : ‖residueUnit m n‖ = 1 := by
  rw [residueUnit]
  split_ifs
  · exact norm_one
  · exact norm_quatJ

/-- `zⁿ ε = ε zᶜ` for the `m`-th roots of unity `z`, where `c` is the least absolute residue of `n`
and `ε = 1` or `ε = j`. -/
theorem circleQuat_mul_residueUnit {m : ℕ} {z : Circle} (hz : z ∈ Cech.circleRoots m) (n : ℤ) :
    circleQuat z n * residueUnit m n = residueUnit m n * circleQuat z (absResidue m n : ℕ) := by
  rw [residueUnit]
  split_ifs with h1
  · rw [mul_one, one_mul, circleQuat, zpow_eq_of_mem_circleRoots hz h1, circleQuat]
  · rw [circleQuat, zpow_eq_of_mem_circleRoots hz ((eq_absResidue_or n).resolve_left h1), zpow_neg,
      Circle.coe_inv_eq_conj]
    exact star_coeComplex_mul_quatJ _

end Residues

/-! ### The fixed points -/

section Fixed

variable {h : ℕ} (a : Fin (h + 1) → ℤ)

/-- **Points with the residue `c`, `2 c ≡ 0 mod m`**, are fixed by the `m`-th roots of unity: these
act on the coordinates as `±1`. -/
theorem mem_fixedPoints_of_two_mul_dvd {m c : ℕ} (hc : (m : ℤ) ∣ 2 * c)
    (x : sphere (0 : PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) 1)
    (hx : ∀ i, absResidue m (a i) ≠ c → x.1 i = 0) :
    letI := linearQuaternionicAction a
    QuaternionicProjectiveSpace.mk h x ∈
      fixedPoints (Cech.circleRoots m) (QuaternionicProjectiveSpace h) := by
  let _ := linearQuaternionicAction a
  rintro ⟨z, hz⟩
  refine (linearQuaternionicAction_smul_eq_iff a z x).2 ⟨circleQuat z (c : ℕ), norm_circleQuat _ _,
    fun i => ?_⟩
  by_cases hi : absResidue m (a i) = c
  · have h1 : z ^ a i = z ^ (c : ℤ) := by
      refine zpow_eq_of_mem_circleRoots hz ?_
      rcases eq_absResidue_or (m := m) (a i) with h2 | h2 <;> rw [h2, hi]
      refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ?_
      rwa [sub_neg_eq_add, ← two_mul]
    have h2 : circleQuat z (c : ℕ) = 1 ∨ circleQuat z (c : ℕ) = -1 := by
      have h3 : (z ^ (c : ℤ)) ^ 2 = 1 := by
        obtain ⟨k, hk⟩ := hc
        rw [← zpow_natCast, ← zpow_mul, mul_comm, Nat.cast_two, hk, zpow_mul, zpow_natCast,
          Cech.mem_circleRoots.1 hz, one_zpow]
      have h4 : ((z ^ (c : ℤ) : Circle) : ℂ) ^ 2 = 1 := by
        rw [← Circle.coe_pow, h3, Circle.coe_one]
      rw [circleQuat]
      rcases mul_self_eq_one_iff.1 ((sq _).symm.trans h4) with h5 | h5 <;> rw [h5]
      · exact Or.inl Quaternion.coeComplex_one
      · exact Or.inr (by ext <;> simp)
    have h3 : circleQuat z (a i) = circleQuat z (c : ℕ) := by rw [circleQuat, h1, circleQuat]
    rw [h3]
    rcases h2 with h2 | h2 <;> rw [h2] <;> simp
  · rw [hx i hi, zero_mul, mul_zero]

/-- **Points with the residue `c` and complex coordinates**, up to the factors `1` and `j`, are
fixed by the `m`-th roots of unity. -/
theorem mem_fixedPoints_of_complex {m c : ℕ}
    (x : sphere (0 : PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) 1)
    (hx : ∀ i, absResidue m (a i) ≠ c → x.1 i = 0)
    (hv : ∀ i, ∃ v : ℂ, residueUnit m (a i) * v = x.1 i) :
    letI := linearQuaternionicAction a
    QuaternionicProjectiveSpace.mk h x ∈
      fixedPoints (Cech.circleRoots m) (QuaternionicProjectiveSpace h) := by
  let _ := linearQuaternionicAction a
  rintro ⟨z, hz⟩
  refine (linearQuaternionicAction_smul_eq_iff a z x).2 ⟨circleQuat z (c : ℕ), norm_circleQuat _ _,
    fun i => ?_⟩
  by_cases hi : absResidue m (a i) = c
  · obtain ⟨v, hv⟩ := hv i
    rw [← hv, ← mul_assoc, circleQuat_mul_residueUnit hz, hi, mul_assoc, mul_assoc]
    exact congrArg _ (coeComplex_mul_comm _ _)
  · rw [hx i hi, zero_mul, mul_zero]

/-- **The fixed points of a generator**: let `g` be an `m`-th root of unity such that `gⁿ = 1` only
for the multiples `n` of `m`, and let `[x]` be fixed by `g`. Then the residues of the numbers `a_i`
of the nonzero coordinates have one value `c`. If `2 c` is not divisible by `m`, then `[x] = [y]`
where the coordinates `y_i` are complex numbers up to the factors `1` and `j`. -/
theorem exists_residue_of_smul_eq {m : ℕ} {g : Circle} (hg : g ∈ Cech.circleRoots m)
    (hgn : ∀ n : ℤ, g ^ n = 1 ↔ (m : ℤ) ∣ n)
    (x : sphere (0 : PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) 1)
    (hx : letI := linearQuaternionicAction a
      g • QuaternionicProjectiveSpace.mk h x = QuaternionicProjectiveSpace.mk h x) :
    ∃ c, (∃ i, absResidue m (a i) = c) ∧ (∀ i, absResidue m (a i) ≠ c → x.1 i = 0) ∧
      (¬(m : ℤ) ∣ 2 * c → ∃ y, QuaternionicProjectiveSpace.mk h x =
        QuaternionicProjectiveSpace.mk h y ∧ (∀ i, absResidue m (a i) ≠ c → y.1 i = 0) ∧
          ∀ i, ∃ v : ℂ, residueUnit m (a i) * v = y.1 i) := by
  let _ := linearQuaternionicAction a
  obtain ⟨u, hu, hxu⟩ := (linearQuaternionicAction_smul_eq_iff a g x).1 hx
  obtain ⟨i₀, h₀⟩ := exists_coordinate_ne_zero x
  have hc : ∀ i, absResidue m (a i) ≠ absResidue m (a i₀) → x.1 i = 0 := fun i hi => by
    by_contra hne
    have h1 : ((g ^ a i : Circle) : ℂ).re = ((g ^ a i₀ : Circle) : ℂ).re :=
      (CechBorel.quaternion_re_eq hne (hxu i)).symm.trans (CechBorel.quaternion_re_eq h₀ (hxu i₀))
    refine hi (absResidue_eq_iff.2 ((circle_eq_or_eq_inv h1).imp (fun h2 => ?_) fun h2 => ?_))
    · refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ((hgn _).1 ?_)
      rw [zpow_sub, h2, mul_inv_cancel]
    · refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ((hgn _).1 ?_)
      rw [zpow_sub, h2, zpow_neg, mul_inv_cancel]
  refine ⟨absResidue m (a i₀), ⟨i₀, rfl⟩, hc, fun hm => ?_⟩
  let c := absResidue m (a i₀)
  -- the factor that takes the coordinate `i₀` into the multiples of `1` or `j`
  let v : ℍ[ℝ] := (‖x.1 i₀‖ : ℝ) • ((x.1 i₀)⁻¹ * residueUnit m (a i₀))
  have hn : ‖x.1 i₀‖ ≠ 0 := norm_ne_zero_iff.2 h₀
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, norm_norm, norm_mul, norm_inv, norm_residueUnit, mul_one, mul_inv_cancel₀ hn]
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (hv ▸ one_ne_zero)
  let y := x <• (⟨v, mem_sphere_zero_iff_norm.2 hv⟩ : sphere (0 : ℍ[ℝ]) 1)
  have hy : ∀ i, y.1 i = x.1 i * v := fun i => rfl
  -- the unit quaternion for `y` is the complex number `g ^ c`
  have hεc := circleQuat_mul_residueUnit hg (a i₀)
  have huv : u * v = v * circleQuat g (c : ℕ) := by
    have h1 : u = (x.1 i₀)⁻¹ * (circleQuat g (a i₀) * x.1 i₀) := by
      rw [← hxu, inv_mul_cancel_left₀ h₀]
    rw [h1]
    simp only [v, mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [mul_inv_cancel_left₀ h₀, hεc]
  have hyc : ∀ i, y.1 i * circleQuat g (c : ℕ) = circleQuat g (a i) * y.1 i := fun i => by
    rw [hy, mul_assoc, ← huv, ← mul_assoc, hxu, mul_assoc]
  have him : ((g ^ (c : ℤ) : Circle) : ℂ).im ≠ 0 := fun h0 => hm ((hgn _).1 (by
    have h1 := Complex.normSq_apply ((g ^ (c : ℤ) : Circle) : ℂ)
    rw [Circle.normSq_coe, h0, mul_zero, add_zero] at h1
    rw [mul_comm, zpow_mul]
    refine Circle.ext ?_
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Circle.coe_pow, Circle.coe_one, sq]
    refine Complex.ext ?_ ?_
    · rw [Complex.mul_re, h0, ← h1, mul_zero, sub_zero, Complex.one_re]
    · rw [Complex.mul_im, h0, mul_zero, zero_mul, add_zero, Complex.one_im]))
  refine ⟨y, (QuaternionicProjectiveSpace.mk_op_smul h _ x).symm, fun i hi => ?_, fun i => ?_⟩
  · rw [hy, hc i hi, zero_mul]
  · by_cases hi : absResidue m (a i) = c
    · have hε0 : residueUnit m (a i) ≠ 0 := norm_ne_zero_iff.1 (norm_residueUnit m (a i) ▸
        one_ne_zero)
      have hεi := circleQuat_mul_residueUnit hg (a i)
      rw [hi] at hεi
      obtain ⟨w, hw⟩ := exists_coeComplex_eq (t := (residueUnit m (a i))⁻¹ * y.1 i) him (by
        have h1 := hyc i
        change _ * circleQuat g (c : ℕ) = circleQuat g (c : ℕ) * _
        have h2 : circleQuat g (a i) =
            residueUnit m (a i) * circleQuat g (c : ℕ) * (residueUnit m (a i))⁻¹ := by
          rw [← hεi, mul_inv_cancel_right₀ hε0]
        rw [mul_assoc, h1, h2, mul_assoc, mul_assoc, inv_mul_cancel_left₀ hε0])
      exact ⟨w, by rw [hw, mul_inv_cancel_left₀ hε0]⟩
    · exact ⟨0, by rw [hy, hc i hi, zero_mul, Quaternion.coeComplex_zero, mul_zero]⟩

/-- Two unit vectors with complex coordinates, up to the factors `ε_i`, `|ε_i| = 1`, span the same
quaternionic line if and only if the complex vectors span the same complex line. -/
theorem quaternionic_mk_placeExtend_iff {K : Type*} [DecidableEq K] {κ : Fin (h + 1) → K} {c : K}
    {n : ℕ} (E : Fin (n + 1) ≃ {i // κ i = c}) {ε : Fin (h + 1) → ℍ[ℝ]} (hε : ∀ i, ‖ε i‖ = 1)
    (hf : ∀ i (v : ℂ), ‖ε i * v‖ = ‖v‖) (x x' : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    QuaternionicProjectiveSpace.mk h (placeExtend E hf x) =
        QuaternionicProjectiveSpace.mk h (placeExtend E hf x') ↔
      ComplexProjectiveSpace.mk n x = ComplexProjectiveSpace.mk n x' := by
  have hε0 : ∀ i, ε i ≠ 0 := fun i => norm_ne_zero_iff.1 (hε i ▸ one_ne_zero)
  rw [QuaternionicProjectiveSpace.mk_eq_mk_iff, ComplexProjectiveSpace.mk_eq_mk_iff]
  constructor
  · rintro ⟨q, hq⟩
    have h1 : ∀ j, (x'.1 j : ℍ[ℝ]) * q.1 = x.1 j := fun j => by
      have h2 := congrArg (fun y : sphere (0 : PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) 1 =>
        y.1 (E j).1) hq
      change (placeExtend E hf x').1 _ * q.1 = _ at h2
      rw [placeExtend_apply, placeExtend_apply, mul_assoc] at h2
      exact mul_left_cancel₀ (hε0 _) h2
    obtain ⟨j₀, h₀⟩ := exists_coordinate_ne_zero x'
    have h₀' : ((x'.1 j₀ : ℂ) : ℍ[ℝ]) ≠ 0 := norm_ne_zero_iff.1 (by
      rw [CechBorel.norm_coeComplex]
      exact norm_ne_zero_iff.2 h₀)
    have hr : q.1 = ((x.1 j₀ / x'.1 j₀ : ℂ) : ℍ[ℝ]) := by
      refine mul_left_cancel₀ h₀' ?_
      rw [h1, ← Quaternion.coeComplex_mul, mul_div_cancel₀ _ h₀]
    refine ⟨⟨x.1 j₀ / x'.1 j₀, mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext (PiLp.ext fun j => ?_)⟩
    · rw [← CechBorel.norm_coeComplex, ← hr]
      exact mem_sphere_zero_iff_norm.1 q.2
    · change x.1 j₀ / x'.1 j₀ * x'.1 j = x.1 j
      have h2 := h1 j
      rw [hr, ← Quaternion.coeComplex_mul, mul_comm] at h2
      exact Complex.ext (congrArg (fun q : ℍ[ℝ] => q.re) h2) (congrArg (fun q : ℍ[ℝ] => q.imI) h2)
  · rintro ⟨u, rfl⟩
    refine ⟨⟨(u : ℂ), mem_sphere_zero_iff_norm.2 ((CechBorel.norm_coeComplex _).trans
      (mem_sphere_zero_iff_norm.1 u.2))⟩, Subtype.ext (PiLp.ext fun i => Eq.symm ?_)⟩
    change (placeExtend E hf (u • x')).1 i = (placeExtend E hf x').1 i * ((u : ℂ) : ℍ[ℝ])
    by_cases hi : κ i = c
    · obtain ⟨j, hj⟩ := E.surjective ⟨i, hi⟩
      obtain rfl : (E j).1 = i := congrArg Subtype.val hj
      rw [placeExtend_apply, placeExtend_apply, mul_assoc, ← Quaternion.coeComplex_mul, mul_comm _
        (u : ℂ)]
      rfl
    · rw [placeExtend_of_ne E hf _ hi, placeExtend_of_ne E hf _ hi, zero_mul]

/-- The fixed point sets of the linear actions on `ℚPʰ`, for a function `κ` which is equal to the
least absolute residue and a predicate `p` which is equivalent to `2 c ≡ 0 mod m`. -/
theorem nonempty_quaternionicPieces (m : ℕ) {κ : Fin (h + 1) → ℕ}
    (hκ : ∀ i, κ i = absResidue m (a i)) {p : ℕ → Prop} (hp : ∀ c, p c ↔ (m : ℤ) ∣ 2 * c) :
    letI := linearQuaternionicAction a
    Nonempty (fixedPoints (Cech.circleRoots m) (QuaternionicProjectiveSpace h) ≃ₜ
      (Σ c : {c // p c ∧ ∃ i, κ i = c},
        QuaternionicProjectiveSpace (Nat.card {i // κ i = c} - 1)) ⊕
      (Σ c : {c // ¬p c ∧ ∃ i, κ i = c},
        ComplexProjectiveSpace (Nat.card {i // κ i = c} - 1))) := by
  let _ := linearQuaternionicAction a
  let j₀ : {c // p c ∧ ∃ i, κ i = c} → range κ := fun c => ⟨c.1, c.2.2⟩
  let j₁ : {c // ¬p c ∧ ∃ i, κ i = c} → range κ := fun c => ⟨c.1, c.2.2⟩
  have hj₀ : Injective j₀ := fun c c' hc =>
    Subtype.ext (congrArg (fun r : range κ => r.1) hc)
  have hj₁ : Injective j₁ := fun c c' hc =>
    Subtype.ext (congrArg (fun r : range κ => r.1) hc)
  have := Finite.of_injective _ hj₀
  have := Finite.of_injective _ hj₁
  have hf₀ : ∀ (_ : Fin (h + 1)) (v : ℍ[ℝ]), ‖v‖ = ‖v‖ := fun _ _ => rfl
  let ε : Fin (h + 1) → ℍ[ℝ] := fun i => residueUnit m (a i)
  have hε : ∀ i, ‖ε i‖ = 1 := fun i => norm_residueUnit _ _
  have hf₁ : ∀ i (v : ℂ), ‖ε i * v‖ = ‖v‖ := fun i v => by
    rw [norm_mul, hε, one_mul, CechBorel.norm_coeComplex]
  have hπ := QuaternionicProjectiveSpace.continuous_mk h
  obtain ⟨g₀, hg₀, hi₀, hr₀⟩ := exists_pieces_map (κ := κ) (f := fun _ v => v) hf₀ hπ
    quaternionicProjective_ne_zero
    (fun n => (QuaternionicProjectiveSpace.isOpenQuotientMap_mk n).isQuotientMap)
    (fun _ => continuous_id) (fun c n E x x' => by
      rw [QuaternionicProjectiveSpace.mk_eq_mk_iff, QuaternionicProjectiveSpace.mk_eq_mk_iff]
      refine exists_congr fun u => ?_
      rw [eq_comm, Subtype.ext_iff, PiLp.ext_iff, eq_comm (b := x), Subtype.ext_iff, PiLp.ext_iff]
      exact placeExtend_eq_iff E hf₀ (φ := fun v => v * u.1) (ψ := fun v => v * u.1)
        (zero_mul _) (fun _ _ => rfl) (fun _ _ _ h => h) x x') hj₀
  obtain ⟨g₁, hg₁, hi₁, hr₁⟩ := exists_pieces_map (κ := κ) (f := fun i (v : ℂ) => ε i * v) hf₁ hπ
    quaternionicProjective_ne_zero
    (fun n => (ComplexProjectiveSpace.isOpenQuotientMap_mk n).isQuotientMap)
    (fun i => continuous_const.mul continuous_coeComplex)
    (fun c n E x x' => quaternionic_mk_placeExtend_iff E hε hf₁ x x') hj₁
  have h₀ := fun y => mem_iUnion_pieces_iff quaternionicProjective_ne_zero j₀ hf₀ (fun _ _ => rfl) y
  refine ⟨(homeomorphRangeEq (Sum.elim g₀ g₁) (hg₀.sumElim hg₁) (hi₀.sumElim hi₁ fun q q' hq => ?_)
    (Eq.trans (Sum.elim_range g₀ g₁) ?_)).symm⟩
  · obtain ⟨y, hy⟩ := QuaternionicProjectiveSpace.mk_surjective h (g₀ q)
    obtain ⟨c, hc⟩ := (h₀ y).1 (hr₀ ▸ hy ▸ mem_range_self q)
    obtain ⟨c', x, hx⟩ := mem_iUnion.1 (hr₁ ▸ mem_range_self q')
    obtain ⟨i, hi⟩ := exists_coordinate_ne_zero y
    have h1 := quaternionicProjective_ne_zero _ _ (hy.trans (hq.trans hx.symm)) i hi
    have h2 : κ i = c.1 := by_contra fun h => hi (hc i h)
    have h3 : κ i = c'.1 := by_contra fun h => h1 (placeExtend_of_ne _ hf₁ _ h)
    exact c'.2.1 (h3 ▸ h2 ▸ c.2.1)
  · rw [hr₀, hr₁]
    refine Subset.antisymm (union_subset (fun q hq => ?_) ?_) fun q hq => ?_
    · obtain ⟨y, rfl⟩ := QuaternionicProjectiveSpace.mk_surjective h q
      obtain ⟨c, hc⟩ := (h₀ y).1 hq
      exact mem_fixedPoints_of_two_mul_dvd a ((hp _).1 c.2.1) y fun i hi => hc i (hκ i ▸ hi)
    · refine iUnion_subset fun c => ?_
      rintro _ ⟨x, rfl⟩
      refine mem_fixedPoints_of_complex a (c := c.1) _
        (fun i hi => placeExtend_of_ne _ hf₁ x (hκ i ▸ hi)) fun i => ?_
      by_cases hi : κ i = c.1
      · obtain ⟨j, hj⟩ := (placesEquiv κ (j₁ c)).surjective ⟨i, hi⟩
        obtain rfl : (placesEquiv κ (j₁ c) j).1 = i := congrArg Subtype.val hj
        exact ⟨x.1 j, (placeExtend_apply _ hf₁ x j).symm⟩
      · exact ⟨0, by rw [Quaternion.coeComplex_zero, mul_zero, placeExtend_of_ne _ hf₁ x hi]⟩
    · obtain ⟨x, rfl⟩ := QuaternionicProjectiveSpace.mk_surjective h q
      obtain ⟨g, hg, hgn⟩ := exists_circleRoots_zpow_eq_one_iff m
      obtain ⟨c, ⟨i, hi⟩, hx, hy⟩ := exists_residue_of_smul_eq a hg hgn x (hq ⟨g, hg⟩)
      by_cases hc : p c
      · exact Or.inl ((h₀ x).2 ⟨⟨c, hc, i, (hκ i).trans hi⟩, fun i hi => hx i (hκ i ▸ hi)⟩)
      · obtain ⟨y, hxy, h1, h2⟩ := hy fun h => hc ((hp c).2 h)
        let c' : {c // ¬p c ∧ ∃ i, κ i = c} := ⟨c, hc, i, (hκ i).trans hi⟩
        obtain ⟨w, hw⟩ := exists_placeExtend_eq (placesEquiv κ (j₁ c')) hf₁ y
          (fun i hi => h1 i (hκ i ▸ hi)) h2
        exact Or.inr (mem_iUnion.2 ⟨c', w, (congrArg _ hw).trans hxy.symm⟩)

/-- **The fixed point sets of the linear actions on `ℚPʰ`** (Bredon, *Introduction to Compact
Transformation Groups*, Section VII.4, p. 388). For a residue `c` let `n_c` be the number of the `i`
with `a_i ≡ ±c mod m`. The fixed point set of the group of the `m`-th roots of unity is the disjoint
union of the spaces `ℚP^{n_c - 1}` for the least absolute residues `c` of the `a_i` with
`2 c ≡ 0 mod m`, and of the spaces `ℂP^{n_c - 1}` for the other least absolute residues. For `m = 0`
the group is the circle. -/
theorem nonempty_fixedPoints_linearQuaternionicAction (m : ℕ) :
    letI := linearQuaternionicAction a
    Nonempty (fixedPoints (Cech.circleRoots m) (QuaternionicProjectiveSpace h) ≃ₜ
      (Σ c : {c : ℕ // (m : ℤ) ∣ 2 * c ∧ ∃ i, absResidue m (a i) = c},
        QuaternionicProjectiveSpace (Nat.card {i // absResidue m (a i) = c} - 1)) ⊕
      (Σ c : {c : ℕ // ¬(m : ℤ) ∣ 2 * c ∧ ∃ i, absResidue m (a i) = c},
        ComplexProjectiveSpace (Nat.card {i // absResidue m (a i) = c} - 1))) :=
  nonempty_quaternionicPieces a m (fun _ => rfl) fun _ => Iff.rfl

/-- **The fixed point sets of the linear circle actions on `ℚPʰ`** (Bredon, *Introduction to Compact
Transformation Groups*, Section VII.4, p. 388): the disjoint union of `ℚP^{n₀ - 1}`, if some `a_i`
is zero, and of the spaces `ℂP^{n_c - 1}` for the values `c > 0` of `|a_i|`, where `n_c` is the
number of the `i` with `|a_i| = c`. -/
theorem nonempty_fixedPoints_circle_linearQuaternionicAction :
    letI := linearQuaternionicAction a
    Nonempty (fixedPoints Circle (QuaternionicProjectiveSpace h) ≃ₜ
      (Σ c : {c : ℕ // c = 0 ∧ ∃ i, (a i).natAbs = c},
        QuaternionicProjectiveSpace (Nat.card {i // (a i).natAbs = c} - 1)) ⊕
      (Σ c : {c : ℕ // ¬c = 0 ∧ ∃ i, (a i).natAbs = c},
        ComplexProjectiveSpace (Nat.card {i // (a i).natAbs = c} - 1))) := by
  let _ := linearQuaternionicAction a
  rw [← fixedPoints_circleRoots_zero]
  exact nonempty_quaternionicPieces a 0 (κ := fun i => (a i).natAbs) (p := fun c => c = 0)
    (fun i => rfl) fun c => by
      rw [Int.natCast_zero, zero_dvd_iff]
      omega

end Fixed

/-! ### The involution with the fixed point set `ℂPʰ` -/

section LeftI

variable (h : ℕ)

/-- **The involution** `(q₀ : ⋯ : q_h) ↦ (i q₀ : ⋯ : i q_h)` of `ℚPʰ`. -/
def leftIMap : QuaternionicProjectiveSpace h → QuaternionicProjectiveSpace h :=
  QuaternionicProjectiveSpace.lift h (fun x => QuaternionicProjectiveSpace.mk h
    (coordMap (fun _ v => quatI * v) (fun _ v => by rw [norm_mul, norm_quatI, one_mul]) x))
      fun q x => (QuaternionicProjectiveSpace.mk_eq_mk_iff h _ _).2 ⟨q, Subtype.ext
        (PiLp.ext fun i => mul_assoc _ _ _)⟩

theorem leftIMap_mk (x : sphere (0 : PiLp 2 fun _ : Fin (h + 1) => ℍ[ℝ]) 1) :
    leftIMap h (QuaternionicProjectiveSpace.mk h x) = QuaternionicProjectiveSpace.mk h
      (coordMap (fun _ v => quatI * v) (fun _ v => by rw [norm_mul, norm_quatI, one_mul]) x) :=
  QuaternionicProjectiveSpace.lift_mk h _ _ x

theorem continuous_leftIMap : Continuous (leftIMap h) := by
  have h1 := continuous_coordMap (h := h) (T := Unit) (A := ℍ[ℝ]) (f := fun _ _ v => quatI * v)
    (fun _ _ v => by rw [norm_mul, norm_quatI, one_mul]) fun i =>
      continuous_const.mul continuous_snd
  exact (QuaternionicProjectiveSpace.isOpenQuotientMap_mk h).isQuotientMap.continuous_iff.2
    (((QuaternionicProjectiveSpace.continuous_mk h).comp
      (h1.comp (Continuous.prodMk_right ()))).congr fun x => (leftIMap_mk h x).symm)

theorem quatI_mul_quatI : quatI * quatI = -1 := by ext <;> simp [quatI]

theorem involutive_leftIMap : Involutive (leftIMap h) := fun p => by
  obtain ⟨x, rfl⟩ := QuaternionicProjectiveSpace.mk_surjective h p
  rw [leftIMap_mk, leftIMap_mk]
  refine (QuaternionicProjectiveSpace.mk_eq_mk_iff h _ _).2 ⟨⟨-1, by simp⟩,
    Subtype.ext (PiLp.ext fun i => ?_)⟩
  change x.1 i * -1 = quatI * (quatI * x.1 i)
  rw [← mul_assoc, quatI_mul_quatI, mul_neg_one, neg_one_mul]

/-- The number `i` of the circle. -/
def circleI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩

theorem circleI_pow_two : circleI ^ 2 = -1 := Circle.ext Complex.I_sq

theorem orderOf_circleI : orderOf circleI = 4 := by
  have h1 : ((-1 : Circle) : ℂ) = -1 := rfl
  refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
  · rw [pow_one, circleI_pow_two]
    intro h2
    have h3 := congrArg (fun z : Circle => (z : ℂ).re) h2
    norm_num [h1] at h3
  · rw [pow_succ, pow_one, pow_mul, circleI_pow_two]
    exact Circle.ext (by simp)

theorem coeComplex_I : (Complex.I : ℍ[ℝ]) = quatI := by
  ext <;> simp [quatI]

theorem circleQuat_circleI : circleQuat circleI 1 = quatI := by
  rw [circleQuat, zpow_one]
  ext <;> simp [circleI, quatI]

/-- The point of `ℚPʰ` with given complex coordinates. -/
def complexPoint (x : sphere (0 : EuclideanSpace ℂ (Fin (h + 1))) 1) :
    QuaternionicProjectiveSpace h :=
  QuaternionicProjectiveSpace.mk h (placeExtend (allPlaces h)
    (f := fun _ (v : ℂ) => (1 : ℍ[ℝ]) * v)
    (fun _ v => by rw [one_mul, CechBorel.norm_coeComplex]) x)

/-- The fixed points of the involution are the points with complex coordinates. -/
theorem range_complexPoint : range (complexPoint h) = {p | leftIMap h p = p} := by
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨x, rfl⟩
    refine (leftIMap_mk h _).trans ((QuaternionicProjectiveSpace.mk_eq_mk_iff h _ _).2
      ⟨⟨quatI, mem_sphere_zero_iff_norm.2 norm_quatI⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩)
    have h1 := placeExtend_apply (allPlaces h) (f := fun _ (v : ℂ) => (1 : ℍ[ℝ]) * v)
      (fun _ v => by rw [one_mul, CechBorel.norm_coeComplex]) x i
    change _ * quatI = quatI * _
    refine (congrArg (· * quatI) h1).trans (Eq.trans ?_ (congrArg (quatI * ·) h1).symm)
    rw [one_mul, ← circleQuat_circleI]
    exact coeComplex_mul_comm _ _
  · obtain ⟨x, rfl⟩ := QuaternionicProjectiveSpace.mk_surjective h p
    let _ := linearQuaternionicAction fun _ : Fin (h + 1) => (1 : ℤ)
    have hx : circleI • QuaternionicProjectiveSpace.mk h x =
        QuaternionicProjectiveSpace.mk h x := by
      refine (linearQuaternionicAction_smul_mk _ _ x).trans (Eq.trans (congrArg _ (Subtype.ext
        (PiLp.ext fun i => ?_))) ((leftIMap_mk h x).symm.trans hp))
      exact congrArg (· * x.1 i) circleQuat_circleI
    have h4 : absResidue 4 1 = 1 := by decide
    obtain ⟨c, ⟨i, hi⟩, -, hy⟩ := exists_residue_of_smul_eq (m := 4) (fun _ => 1)
      (Cech.mem_circleRoots.2 (orderOf_circleI ▸ pow_orderOf_eq_one circleI)) (fun n => by
        rw [← orderOf_circleI]
        exact orderOf_dvd_iff_zpow_eq_one.symm) x hx
    obtain rfl : 1 = c := h4.symm.trans hi
    obtain ⟨y, hxy, -, hv⟩ := hy (by decide)
    have h5 : residueUnit 4 1 = 1 := by
      rw [residueUnit, h4]
      exact ite_eq_left (by decide)
    obtain ⟨w, hw⟩ := exists_placeExtend_eq (allPlaces h) (f := fun _ (v : ℂ) => (1 : ℍ[ℝ]) * v)
      (fun _ v => by rw [one_mul, CechBorel.norm_coeComplex]) y (fun i hi => absurd rfl hi)
      fun i => (hv i).imp fun v hv => h5 ▸ hv
    exact ⟨w, (congrArg _ hw).trans hxy.symm⟩

/-- **The fixed point set of the involution** `(q₀ : ⋯ : q_h) ↦ (i q₀ : ⋯ : i q_h)` of `ℚPʰ` is
`ℂPʰ` (Bredon, *Introduction to Compact Transformation Groups*, Section VII.4, p. 388). -/
theorem nonempty_fixed_leftIMap :
    Nonempty ({p | leftIMap h p = p} ≃ₜ ComplexProjectiveSpace h) :=
  ⟨(quotientHomeomorphRangeEq (ComplexProjectiveSpace.isOpenQuotientMap_mk h).isQuotientMap
    (complexPoint h) ((QuaternionicProjectiveSpace.continuous_mk h).comp (continuous_placeExtend _ _
      fun _ => continuous_const.mul continuous_coeComplex)) (fun x x' =>
        quaternionic_mk_placeExtend_iff (allPlaces h) (fun _ => norm_one) _ x x')
      (range_complexPoint h)).symm⟩

end LeftI

end TopComb
