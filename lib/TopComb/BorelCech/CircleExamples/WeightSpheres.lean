module

public import TopComb.BorelCech.CircleExamples.EquivariantEmbeddings
public import TopComb.BorelCech.CircleExamples.SphereFactors

/-!
# The circle on the three-sphere

Write a unit quaternion as `a + b j` with `a, b ∈ ℂ`. The circle acts on the sphere `S³` of the unit
quaternions by `z (a + b j) = a + zᵐ b j` (`BorelCech.WeightSphere m`). For `m ≠ 0` the fixed point
set is the circle `F` of the unit complex numbers, and for `m = 1` the action is free outside `F`.

* `BorelCech.WeightSphere.bijective_fibre`: `Ȟ³_G(S³; ℤ) → Ȟ³(S³; ℤ) ≅ ℤ` is bijective.
* `BorelCech.WeightSphere.exists_equiv`: there is an isomorphism `δ : Ȟ³(S³; ℤ) ≅ Ȟ¹(S¹; ℤ)` such
  that for all `m` and all `α ∈ Ȟ³_G(S³; ℤ)` over `w ∈ Ȟ³(S³; ℤ)` the restriction of `α` to
  `F = S¹` is `κ_m t ⊗ δ(w)`, where `κ_m` is `m` or `−m`.

**Proof.** For `m = 1` the action is free outside `F` and `Ȟʲ(S³; ℤ) = 0` for `j ≥ 5`, so
`Ȟ³_G(S³; ℤ) → Ȟ³_G(F; ℤ) = t ⊗ Ȟ¹(S¹; ℤ)` is onto; both groups are infinite cyclic. The identity
is a map from the sphere of weight `m` to the sphere of weight `1` that is equivariant along
`z ↦ zᵐ`. It induces the identity on `Ȟ³(S³; ℤ)` and takes `t` to `κ_m t`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech Quaternion Module

namespace TopComb.BorelCech

section Quaternions

theorem normSq_coeComplex (z : ℂ) : normSq (z : ℍ[ℝ]) = Complex.normSq z := by
  rw [Quaternion.normSq_def', Complex.normSq_apply]
  simp only [re_coeComplex, imI_coeComplex, imJ_coeComplex, imK_coeComplex]
  ring

/-- A map to the quaternions is continuous if its four coordinates are continuous. -/
theorem continuous_quaternion_mk {X : Type*} [TopologicalSpace X] {f₀ f₁ f₂ f₃ : X → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) :
    Continuous fun x => (⟨f₀ x, f₁ x, f₂ x, f₃ x⟩ : ℍ[ℝ]) := by
  have e : (fun x => (⟨f₀ x, f₁ x, f₂ x, f₃ x⟩ : ℍ[ℝ])) = fun x =>
      Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x, f₃ x]) := by
    funext x
    ext <;> simp
  rw [e]
  refine (LinearIsometryEquiv.continuous _).comp ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => ?_))
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

theorem continuous_coeComplex : Continuous fun z : ℂ => (z : ℍ[ℝ]) :=
  continuous_quaternion_mk Complex.continuous_re Complex.continuous_im continuous_const
    continuous_const

/-- **The unit complex numbers as unit quaternions.** -/
def circleQuaternion : Circle →* unitary ℍ[ℝ] where
  toFun z := ⟨((z : ℂ) : ℍ[ℝ]), (Quaternion.mem_unitary_iff_normSq_eq_one _).2 (by
    rw [normSq_coeComplex, Circle.normSq_coe])⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)

theorem coe_circleQuaternion (z : Circle) : (circleQuaternion z : ℍ[ℝ]) = ((z : ℂ) : ℍ[ℝ]) := rfl

theorem continuous_circleQuaternion : Continuous circleQuaternion :=
  (continuous_coeComplex.comp continuous_subtype_val).subtype_mk _

theorem injective_circleQuaternion : Function.Injective circleQuaternion := fun _ _ h =>
  Circle.ext (Complex.ext (congrArg (fun q : unitary ℍ[ℝ] => (q : ℍ[ℝ]).re) h)
    (congrArg (fun q : unitary ℍ[ℝ] => (q : ℍ[ℝ]).imI) h))

/-- A unit quaternion `a + b j` is a unit complex number if `b = 0`. -/
theorem mem_range_circleQuaternion {q : unitary ℍ[ℝ]} :
    q ∈ range circleQuaternion ↔ (q : ℍ[ℝ]).imJ = 0 ∧ (q : ℍ[ℝ]).imK = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨hJ, hK⟩
    have h : (((⟨(q : ℍ[ℝ]).re, (q : ℍ[ℝ]).imI⟩ : ℂ)) : ℍ[ℝ]) = q := by
      ext
      · rfl
      · rfl
      · exact hJ.symm
      · exact hK.symm
    have h₁ : Complex.normSq ⟨(q : ℍ[ℝ]).re, (q : ℍ[ℝ]).imI⟩ = 1 := by
      rw [← normSq_coeComplex, h]
      exact (Quaternion.mem_unitary_iff_normSq_eq_one _).1 q.2
    refine ⟨⟨⟨(q : ℍ[ℝ]).re, (q : ℍ[ℝ]).imI⟩, mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext h⟩
    rw [Complex.norm_def, h₁, Real.sqrt_one]

/-- The quaternion `a + w b j` for `q = a + b j`. -/
def turn (w : ℂ) (q : ℍ[ℝ]) : ℍ[ℝ] :=
  ⟨q.re, q.imI, w.re * q.imJ - w.im * q.imK, w.re * q.imK + w.im * q.imJ⟩

theorem turn_one (q : ℍ[ℝ]) : turn 1 q = q := by
  ext <;> simp [turn]

theorem turn_mul (w w' : ℂ) (q : ℍ[ℝ]) : turn (w * w') q = turn w (turn w' q) := by
  ext <;> simp [turn] <;> ring

theorem normSq_turn (w : Circle) (q : ℍ[ℝ]) : normSq (turn w q) = normSq q := by
  have h : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe w
    rw [Complex.normSq_apply] at this
    linarith
  rw [Quaternion.normSq_def', Quaternion.normSq_def']
  simp only [turn]
  linear_combination (q.imJ ^ 2 + q.imK ^ 2) * h

theorem turn_mem_unitary (w : Circle) (q : unitary ℍ[ℝ]) : turn w q ∈ unitary ℍ[ℝ] :=
  (Quaternion.mem_unitary_iff_normSq_eq_one _).2
    ((normSq_turn w q).trans ((Quaternion.mem_unitary_iff_normSq_eq_one _).1 q.2))

/-- The map `(w, q) ↦ a + w b j`, `q = a + b j`, is continuous. -/
theorem _root_.Continuous.quaternionTurn {X : Type*} [TopologicalSpace X] {w : X → ℂ} {q : X → ℍ[ℝ]}
    (hw : Continuous w) (hq : Continuous q) : Continuous fun x => turn (w x) (q x) := by
  have h₃ := Complex.continuous_re.comp hw
  have h₄ := Complex.continuous_im.comp hw
  have k₃ := Quaternion.continuous_imJ.comp hq
  have k₄ := Quaternion.continuous_imK.comp hq
  exact continuous_quaternion_mk (Quaternion.continuous_re.comp hq)
    (Quaternion.continuous_imI.comp hq) ((h₃.mul k₃).sub (h₄.mul k₄)) ((h₃.mul k₄).add (h₄.mul k₃))

/-- `z (a + b j) z⁻¹ = a + z² b j`. -/
theorem circle_conj_eq_turn (z : Circle) (q : ℍ[ℝ]) :
    ((z : ℂ) : ℍ[ℝ]) * q * star ((z : ℂ) : ℍ[ℝ]) = turn ((z ^ 2 : Circle) : ℂ) q := by
  have h : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    linarith
  ext
  · simp [turn]
    linear_combination q.re * h
  · simp [turn]
    linear_combination q.imI * h
  · simp [turn, pow_two]
    ring
  · simp [turn, pow_two]
    ring

end Quaternions

/-- **The three-sphere with the action** `z (a + b j) = a + zᵐ b j` of the circle. -/
def WeightSphere (_ : ℕ) : Type := unitary ℍ[ℝ]

namespace WeightSphere

variable (m : ℕ)

instance : TopologicalSpace (WeightSphere m) := inferInstanceAs (TopologicalSpace (unitary ℍ[ℝ]))

instance : T2Space (WeightSphere m) := inferInstanceAs (T2Space (unitary ℍ[ℝ]))

instance : CompactSpace (WeightSphere m) := EvenThom.compactSpace_unitQuaternion

/-- The unit quaternion of a point. -/
def val {m : ℕ} (q : WeightSphere m) : unitary ℍ[ℝ] := q

/-- The point of a unit quaternion. -/
def mk (q : unitary ℍ[ℝ]) : WeightSphere m := q

variable {m}

theorem ext {q q' : WeightSphere m} (h : (q.val : ℍ[ℝ]) = q'.val) : q = q' := Subtype.ext h

theorem continuous_val : Continuous (val : WeightSphere m → unitary ℍ[ℝ]) := continuous_id

theorem continuous_mk : Continuous (mk m) := continuous_id

instance : MulAction Circle (WeightSphere m) where
  smul z q := ⟨turn ((z ^ m : Circle) : ℂ) q.val, turn_mem_unitary _ _⟩
  one_smul q := ext (by
    change turn ((1 ^ m : Circle) : ℂ) (q.val : ℍ[ℝ]) = q.val
    rw [one_pow, Circle.coe_one, turn_one])
  mul_smul z z' q := ext (by
    change turn (((z * z') ^ m : Circle) : ℂ) (q.val : ℍ[ℝ]) =
      turn ((z ^ m : Circle) : ℂ) (turn ((z' ^ m : Circle) : ℂ) (q.val : ℍ[ℝ]))
    rw [mul_pow, Circle.coe_mul, turn_mul])

theorem val_smul (z : Circle) (q : WeightSphere m) :
    ((z • q).val : ℍ[ℝ]) = turn ((z ^ m : Circle) : ℂ) q.val := rfl

instance : ContinuousSMul Circle (WeightSphere m) :=
  ⟨(Continuous.quaternionTurn (continuous_subtype_val.comp (continuous_fst.pow m))
    (continuous_subtype_val.comp (continuous_val.comp continuous_snd))).subtype_mk _⟩

theorem isRoundSphere_unitary : IsRoundSphere 3 (unitary ℍ[ℝ]) :=
  (IsRoundSphere.sphere Quaternion.finrank_eq_four).of_homeomorph Quaternion.unitaryHomeomorphSphere

theorem isRoundSphere : IsRoundSphere 3 (WeightSphere m) := isRoundSphere_unitary

theorem isRoundSphere_circle : IsRoundSphere 1 Circle :=
  (IsRoundSphere.sphere (E := ℂ) Complex.finrank_real_complex).of_homeomorph circleHomeomorphSphere

/-- The unit complex numbers are fixed. -/
theorem smul_circle (z a : Circle) : z • mk m (circleQuaternion a) = mk m (circleQuaternion a) :=
  ext (by
    rw [val_smul]
    change turn _ ((a : ℂ) : ℍ[ℝ]) = ((a : ℂ) : ℍ[ℝ])
    ext <;> simp [turn])

variable (m) in
/-- **The inclusion** `S¹ → S³` **of the unit complex numbers.** -/
def inclCircle : C(TrivialSpace Circle, WeightSphere m) :=
  ⟨fun a => mk m (circleQuaternion a), continuous_mk.comp continuous_circleQuaternion⟩

theorem inclCircle_smul (z : Circle) (a : TrivialSpace Circle) :
    inclCircle m (z • a) = z • inclCircle m a := (smul_circle z a).symm

/-- **The action of weight** `1` **is free outside the unit complex numbers.** -/
theorem free_of_notMem (z : Circle) (q : WeightSphere 1) (hq : q ∉ range (inclCircle 1))
    (h : z • q = q) : z = 1 := by
  have h₁ : turn (z : ℂ) (q.val : ℍ[ℝ]) = q.val := by
    have := congrArg (fun q : WeightSphere 1 => (q.val : ℍ[ℝ])) h
    rwa [val_smul, pow_one] at this
  have hJ := congrArg QuaternionAlgebra.imJ h₁
  have hK := congrArg QuaternionAlgebra.imK h₁
  simp only [turn] at hJ hK
  have hne : (q.val : ℍ[ℝ]).imJ ^ 2 + (q.val : ℍ[ℝ]).imK ^ 2 ≠ 0 := fun h0 => hq (by
    obtain ⟨a, ha⟩ := (mem_range_circleQuaternion (q := q.val)).2
      ⟨by nlinarith [sq_nonneg (q.val : ℍ[ℝ]).imJ, sq_nonneg (q.val : ℍ[ℝ]).imK],
        by nlinarith [sq_nonneg (q.val : ℍ[ℝ]).imJ, sq_nonneg (q.val : ℍ[ℝ]).imK]⟩
    exact ⟨a, ha⟩)
  refine Circle.ext (Complex.ext ?_ ?_)
  · refine mul_right_cancel₀ hne ?_
    rw [Circle.coe_one, Complex.one_re]
    linear_combination (q.val : ℍ[ℝ]).imJ * hJ + (q.val : ℍ[ℝ]).imK * hK
  · refine mul_right_cancel₀ hne ?_
    rw [Circle.coe_one, Complex.one_im]
    linear_combination (q.val : ℍ[ℝ]).imJ * hK - (q.val : ℍ[ℝ]).imK * hJ

/-! ### The equivariant classes of degree three -/

variable (m) in
/-- **The restriction to the fibre** `Ȟⁿ_G(S³; ℤ) → Ȟⁿ(S³; ℤ)`. -/
def fibre (n : ℕ) :
    CircleGroup ℤ (WeightSphere m) n →ₗ[ℤ] Cech.CohomologyGroup ℤ (unitary ℍ[ℝ]) n :=
  toFibre n

/-- **The restriction to the fibre** `Ȟ³_G(S³; ℤ) → Ȟ³(S³; ℤ)` **is bijective.** -/
theorem bijective_fibre : Function.Bijective (fibre m 3) := by
  have hS := isRoundSphere (m := m)
  refine ⟨injective_toFibre_of_odd (by decide) fun j hj ho => ?_,
    surjective_toFibre_of_odd (x := mk m (circleQuaternion 1)) (fun g => smul_circle g 1)
      (hS.surjective_smul_one three_ne_zero) (by decide) fun j h0 hj he => ?_⟩
  · exact hS.subsingleton three_ne_zero (by rintro rfl; exact absurd ho (by decide)) hj.ne
  · exact hS.subsingleton three_ne_zero h0.ne' hj.ne

/-- For the action of weight `1` every class `t ⊗ u` on the fixed circle is the restriction of a
class of `Ȟ³_G(S³; ℤ)`. -/
theorem surjective_pull_inclCircle :
    Function.Surjective (pull (R := ℤ) (inclCircle 1) inclCircle_smul 3) := by
  refine surjective_pull_of_free (inclCircle 1) inclCircle_smul injective_circleQuaternion
    free_of_notMem (fun k => ?_) fun k n h => injective_tMul_of_trivial TrivialSpace.smul_eq h
  exact isRoundSphere.subsingleton three_ne_zero (by omega) (by omega)

/-- The classes of degree `3` of the fixed circle are the classes `t ⊗ u`. -/
theorem exists_eq_tMul_oneTensor (y : CircleGroup ℤ (TrivialSpace Circle) 3) :
    ∃ u : Cech.CohomologyGroup ℤ Circle 1, tMul rfl (TrivialSpace.oneTensor 1 u) = y := by
  obtain ⟨u, hu⟩ := TrivialSpace.exists_eq_three y
  have h : Subsingleton (Cech.CohomologyGroup ℤ Circle 3) :=
    isRoundSphere_circle.subsingleton one_ne_zero (by decide) (by decide)
  refine ⟨u, ?_⟩
  rw [Subsingleton.elim (TrivialSpace.fibre 3 y) 0, map_zero, zero_add] at hu
  exact hu.symm

/-- **The circle on the three-sphere** (used in Bredon, *Introduction to Compact Transformation
Groups*, Exercises VII.14 and VII.17, p. 430): there is an isomorphism `δ : Ȟ³(S³; ℤ) ≅ Ȟ¹(S¹; ℤ)`
such that for every `m` and every class `α ∈ Ȟ³_G(S³; ℤ)` for the action `z (a + b j) = a + zᵐ b j`
the restriction of `α` to the circle of the unit complex numbers is `κ_m t ⊗ δ(w)`, where
`w ∈ Ȟ³(S³; ℤ)` is the restriction of `α` to the fibre and `κ_m` is `m` or `−m`
(`BorelCech.natAbs_powCoeff`). -/
theorem exists_equiv : ∃ δ : Cech.CohomologyGroup ℤ (unitary ℍ[ℝ]) 3 ≃ₗ[ℤ]
    Cech.CohomologyGroup ℤ Circle 1, ∀ (m : ℕ) (α : CircleGroup ℤ (WeightSphere m) 3),
      pull (inclCircle m) inclCircle_smul 3 α =
        powCoeff m • tMul rfl (TrivialSpace.oneTensor 1 (δ (fibre m 3 α))) := by
  let E : CircleGroup ℤ (WeightSphere 1) 3 ≃ₗ[ℤ] Cech.CohomologyGroup ℤ (unitary ℍ[ℝ]) 3 :=
    LinearEquiv.ofBijective _ (bijective_fibre (m := 1))
  let T : Cech.CohomologyGroup ℤ Circle 1 ≃ₗ[ℤ] CircleGroup ℤ (TrivialSpace Circle) 3 :=
    LinearEquiv.ofBijective ((tMul rfl).comp (TrivialSpace.oneTensor 1))
      ⟨TrivialSpace.injective_tMul_oneTensor rfl, exists_eq_tMul_oneTensor⟩
  let D : Cech.CohomologyGroup ℤ (unitary ℍ[ℝ]) 3 →ₗ[ℤ] Cech.CohomologyGroup ℤ Circle 1 :=
    T.symm.toLinearMap.comp ((pull (R := ℤ) (inclCircle 1) inclCircle_smul 3).comp
      E.symm.toLinearMap)
  have hD : Function.Surjective D :=
    T.symm.surjective.comp (surjective_pull_inclCircle.comp E.symm.surjective)
  obtain ⟨φ⟩ := isRoundSphere_unitary.nonempty_topEquiv three_ne_zero
  obtain ⟨ψ⟩ := isRoundSphere_circle.nonempty_topEquiv one_ne_zero
  have hD' : Function.Injective D := by
    have h := IsNoetherian.injective_of_surjective_endomorphism
      (ψ.toLinearMap.comp (D.comp φ.symm.toLinearMap))
      (ψ.surjective.comp (hD.comp φ.symm.surjective))
    intro x y hxy
    refine φ.injective (h ?_)
    change ψ (D (φ.symm (φ x))) = ψ (D (φ.symm (φ y)))
    rw [φ.symm_apply_apply, φ.symm_apply_apply, hxy]
  refine ⟨LinearEquiv.ofBijective D ⟨hD', hD⟩, fun m α => ?_⟩
  -- the class of weight one over the same class of the fibre
  let β : CircleGroup ℤ (WeightSphere 1) 3 := E.symm (fibre m 3 α)
  have hβ : fibre 1 3 β = fibre m 3 α := E.apply_symm_apply _
  let f : C(WeightSphere m, WeightSphere 1) := ⟨fun q => mk 1 q.val, continuous_id⟩
  have hf : ∀ (g : Circle) q, f (g • q) = g ^ m • f q := fun g q => ext (by
    rw [val_smul, pow_one]
    rfl)
  have hα : powPull m f hf 3 β = α := bijective_fibre.1 ((toFibre_powPull f hf 3 β).trans
    ((Cech.groupMap_eq_self continuous_id (fun _ => rfl) (fibre 1 3 β)).trans hβ))
  let l : C(TrivialSpace Circle, WeightSphere 1) := inclCircle 1
  have hl : ∀ (g : Circle) a, l (g • a) = g ^ m • l a := fun g a =>
    inclCircle_smul (g ^ m) a
  have h₁ : pull (inclCircle m) inclCircle_smul 3 α =
      powPull m (.id (TrivialSpace Circle)) (fun _ _ => rfl) 3
        (pull (inclCircle 1) inclCircle_smul 3 β) := by
    rw [← hα, pull_powPull f hf (inclCircle m) inclCircle_smul l hl (fun _ => rfl),
      powPull_pull (.id _) _ (inclCircle 1) inclCircle_smul l hl (fun _ => rfl)]
  have h₂ : pull (inclCircle 1) inclCircle_smul 3 β =
      tMul rfl (TrivialSpace.oneTensor 1 (D (fibre m 3 α))) :=
    (T.apply_symm_apply _).symm
  rw [h₁, h₂, powPull_tMul, powPull_oneTensor]
  rfl

end WeightSphere

/-! ### Classes on the product of the circle and the three-sphere -/

section Slice

/-- The slice `S¹ → S¹ × S³`, `l ↦ (l, 1)`. -/
def circleSlice : C(Circle, Circle × unitary ℍ[ℝ]) := ⟨fun l => (l, 1), by fun_prop⟩

/-- **The coefficient of** `t`: if a class `1 ⊗ v + t ⊗ u` on `S¹ × S³` with trivial action
restricts to `t ⊗ w` on `S¹ × 1`, then `u = pr₁^*(w)`. -/
theorem eq_groupMap_fst_of_slice {y : CircleGroup ℤ (TrivialSpace (Circle × unitary ℍ[ℝ])) 3}
    {v : Cech.CohomologyGroup ℤ (Circle × unitary ℍ[ℝ]) 3}
    {u : Cech.CohomologyGroup ℤ (Circle × unitary ℍ[ℝ]) 1}
    (hy : y = TrivialSpace.oneTensor 3 v + tMul rfl (TrivialSpace.oneTensor 1 u))
    {w : Cech.CohomologyGroup ℤ Circle 1}
    (hw : pull (TrivialSpace.map circleSlice) (TrivialSpace.map_smul circleSlice) 3 y =
      tMul rfl (TrivialSpace.oneTensor 1 w)) :
    u = Cech.groupMap (R := ℤ) continuous_fst 1 w := by
  obtain ⟨c, rfl⟩ := (IsRoundSphere.bijective_fst one_ne_zero three_ne_zero
    WeightSphere.isRoundSphere_circle WeightSphere.isRoundSphere_unitary one_ne_zero
      (by decide : 1 < 1 + 3) (by decide)).2 u
  have h₁ : Cech.groupMap (R := ℤ) circleSlice.continuous 1
      (Cech.groupMap (R := ℤ) continuous_fst 1 c) = c :=
    (Cech.groupMap_groupMap (f := circleSlice) (g := Prod.fst) circleSlice.continuous continuous_fst
      continuous_id (fun _ => rfl) c).trans (Cech.groupMap_id _ c)
  refine congrArg (Cech.groupMap (R := ℤ) continuous_fst 1) ?_
  rw [hy, map_add, pull_tMul, TrivialSpace.pull_oneTensor, TrivialSpace.pull_oneTensor, h₁] at hw
  exact TrivialSpace.eq_of_oneTensor_add_eq_tMul (i := 1) (n := 3) rfl hw

end Slice

end TopComb.BorelCech
