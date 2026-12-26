module

public import TopComb.Homotopy.TruncatedAux
public import TopComb.SemifreeCorollaries.QuaternionicFamilies
public import TopComb.SemifreeCorollaries.SymplecticRotations

@[expose] public section

/-!
# Families of rotations of a space of dimension five over `S⁵`

* `TopComb.SemifreeCorollaries.exists_comp_homotopic`: a map of `S^k` lifts through an
  `n`-connected map up to homotopy, `k ≤ n`;
* `TopComb.SemifreeCorollaries.StablyConstant`: a family `f` of automorphisms of a real vector
  space such that `f ⊕ 1` is homotopic to a constant family;
* `TopComb.SemifreeCorollaries.stablyConstant_of_rotation`: this holds for the families over `S⁵`
  of rotations of a space of dimension five.

**Proof.** A family `S⁵ → SO(5)` lifts to a map `S⁵ → Sp(2)`, which is homotopic to a map
`x ↦ diag(1, u(x))` with `u(x) ∈ Sp(1)`, since `Sp(2)/Sp(1) = S⁷`. The matrix `diag(1, u)` acts on
`ℝ × ℍ` by `(t, q) ↦ (t, q u*)`. The right multiplication by `u*` commutes with the quaternions that
act from the left, and `TopComb.SemifreeCorollaries.exists_real_homotopy_of_quaternionic` applies.
-/

noncomputable section

open Set Topology Function Matrix Quaternion Module
open Metric (sphere)
open scoped unitInterval

namespace TopComb.SemifreeCorollaries

/-! ### Lifts through connected maps -/

/-- **Maps of spheres lift through `n`-connected maps up to homotopy**: if `f : X → Y` is
`n`-connected and `k ≤ n`, then every map `S^k → Y` is homotopic to `f ∘ g'` for a map
`g' : S^k → X`. -/
theorem exists_comp_homotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
    {n k : ℕ} (hf : f.IsNConnected n) (hkn : k ≤ n)
    (g : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Y)) :
    ∃ g' : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X), (f.comp g').Homotopic g := by
  have hk : Fintype.card (Fin (k + 1)) = k + 1 := Fintype.card_fin _
  let := TauCeti.sphereCWComplex hk
  refine Truncated.lift_low hf (fun m hm => ?_) g
  have hF := TauCeti.finite_sphereCWComplex hk
  have : _root_.Finite (Topology.RelCWComplex.cell
    (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) m) := hF.toFiniteType.finite_cell m
  by_contra hne
  have h0 : Nat.card (Topology.RelCWComplex.cell
      (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) m) = 0 := by
    rw [TauCeti.nat_card_cell_sphereCWComplex hk]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact (Nat.card_pos (α := Topology.RelCWComplex.cell
    (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) m)).ne' h0

/-! ### Stably constant families -/

/-- **Stably constant families.** A family `f` of automorphisms of a real vector space `V` is stably
constant if `f ⊕ 1`, for a trivial summand of a certain dimension, is homotopic through continuous
families of automorphisms to a constant family. -/
def StablyConstant {X V : Type} [TopologicalSpace X] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (f : X → V ≃ₗ[ℝ] V) : Prop :=
  ∃ (m : ℕ) (H : X × I → (V × (Fin m → ℝ)) ≃ₗ[ℝ] V × (Fin m → ℝ))
    (L : (V × (Fin m → ℝ)) ≃ₗ[ℝ] V × (Fin m → ℝ)),
    IsContinuousFamily H ∧ (∀ x, H (x, 0) = L) ∧ ∀ x, H (x, 1) = (f x).prodCongr (.refl ℝ _)

section

variable {X V V' : Type} [TopologicalSpace X] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V']

/-- The definition with an arbitrary trivial summand `W`, in linear coordinates on `V × W`. -/
theorem stablyConstant_of_equiv {W U : Type} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
    [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] {f : X → V ≃ₗ[ℝ] V}
    (e : (V × W) ≃L[ℝ] U) {H : X × I → U ≃ₗ[ℝ] U} {L : U ≃ₗ[ℝ] U} (hH : IsContinuousFamily H)
    (h0 : ∀ x, H (x, 0) = L) (h1 : ∀ x v w, H (x, 1) (e (v, w)) = e (f x v, w)) :
    StablyConstant f := by
  let l : W ≃L[ℝ] Fin (finrank ℝ W) → ℝ := .ofFinrankEq (by simp)
  let e' : (V × (Fin (finrank ℝ W) → ℝ)) ≃L[ℝ] U := ((ContinuousLinearEquiv.refl ℝ V).prodCongr
    l.symm).trans e
  let T : (U ≃ₗ[ℝ] U) → (V × (Fin (finrank ℝ W) → ℝ)) ≃ₗ[ℝ] V × (Fin (finrank ℝ W) → ℝ) :=
    fun F => (e'.toLinearEquiv.trans F).trans e'.symm.toLinearEquiv
  refine ⟨_, fun p => T (H p), T L, ?_, fun x => congrArg T (h0 x), fun x =>
    LinearEquiv.ext fun w => ?_⟩
  · exact e'.symm.continuous.comp (hH.continuous.comp
      (continuous_fst.prodMk (e'.continuous.comp continuous_snd)))
  · refine e'.symm_apply_eq.2 ?_
    refine (h1 x w.1 (l.symm w.2)).trans ?_
    rfl

/-- Conjugates of stably constant families are stably constant. -/
theorem StablyConstant.conj {f : X → V ≃ₗ[ℝ] V} (hf : StablyConstant f) (e : V ≃L[ℝ] V')
    {f' : X → V' ≃ₗ[ℝ] V'} (h : ∀ x v, f' x (e v) = e (f x v)) : StablyConstant f' := by
  obtain ⟨m, H, L, hH, h0, h1⟩ := hf
  refine stablyConstant_of_equiv (e.symm.prodCongr (.refl ℝ (Fin m → ℝ))) hH h0 fun x v w => ?_
  rw [h1]
  refine Prod.ext (e.injective ?_) rfl
  refine (h x _).symm.trans ?_
  change f' x (e (e.symm v)) = e (e.symm (f' x v))
  rw [e.apply_symm_apply, e.apply_symm_apply]

/-- A trivial summand can be omitted. -/
theorem StablyConstant.of_prod {W : Type} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
    {f : X → V ≃ₗ[ℝ] V} (h : StablyConstant fun x => (f x).prodCongr (.refl ℝ W)) :
    StablyConstant f := by
  obtain ⟨m, H, L, hH, h0, h1⟩ := h
  refine stablyConstant_of_equiv (W := W × (Fin m → ℝ))
    (ContinuousLinearEquiv.prodAssoc ℝ V W (Fin m → ℝ)).symm hH h0 fun x v w => ?_
  rw [h1]
  rfl

/-- A trivial summand can be added. -/
theorem StablyConstant.prod_left (W : Type) [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {f : X → V ≃ₗ[ℝ] V} (h : StablyConstant f) :
    StablyConstant fun x => (LinearEquiv.refl ℝ W).prodCongr (f x) := by
  obtain ⟨m, H, L, hH, h0, h1⟩ := h
  refine stablyConstant_of_equiv (W := Fin m → ℝ) (ContinuousLinearEquiv.prodAssoc ℝ W V _)
    (H := fun p => (LinearEquiv.refl ℝ W).prodCongr (H p)) ?_
    (fun x => congrArg (LinearEquiv.prodCongr _) (h0 x)) fun x v w => ?_
  · exact (continuous_fst.comp continuous_snd).prodMk (hH.continuous.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  · change (v.1, H (x, 1) (v.2, w)) = _
    rw [h1]
    rfl

variable [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]

/-- **Homotopy invariance.** -/
theorem StablyConstant.of_homotopy {F : X × I → V ≃ₗ[ℝ] V} (hF : IsContinuousFamily F)
    (h : StablyConstant fun x => F (x, 0)) : StablyConstant fun x => F (x, 1) := by
  obtain ⟨m, H, L, hH, h0, h1⟩ := h
  -- the homotopy `(F(x, t) F(x, 0)⁻¹ ⊕ 1) H(x, t)`
  have hF0 : IsContinuousFamily fun p : X × I => (F (p.1, 0)).symm :=
    (hF.comp (f := fun p : X × I => (p.1, (0 : I))) (by fun_prop)).symm
  refine ⟨m, fun p => (H p).trans (((F (p.1, 0)).symm.trans (F p)).prodCongr (.refl ℝ _)), L,
    hH.trans ((hF0.trans hF).prodCongr (isContinuousFamily_const _)), fun x => ?_, fun x => ?_⟩
  · refine LinearEquiv.ext fun w => ?_
    change ((F (x, 0)) ((F (x, 0)).symm (H (x, 0) w).1), (H (x, 0) w).2) = L w
    rw [LinearEquiv.apply_symm_apply, h0]
  · refine LinearEquiv.ext fun w => ?_
    change ((F (x, 1)) ((F (x, 0)).symm (H (x, 1) w).1), (H (x, 1) w).2) = _
    rw [h1]
    change ((F (x, 1)) ((F (x, 0)).symm (F (x, 0) w.1)), w.2) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl

end

/-! ### Rotations of a space of dimension five -/

section Quaternions

/-- The right multiplication by a unit quaternion. -/
def rightMul (u : unitary ℍ[ℝ]) : ℍ[ℝ] ≃ₗ[ℝ] ℍ[ℝ] where
  toFun q := q * u
  map_add' q r := add_mul q r _
  map_smul' a q := smul_mul_assoc a q _
  invFun q := q * star (u : ℍ[ℝ])
  left_inv q := by
    change q * u * star (u : ℍ[ℝ]) = q
    rw [mul_assoc, Unitary.mul_star_self_of_mem u.2, mul_one]
  right_inv q := by
    change q * star (u : ℍ[ℝ]) * u = q
    rw [mul_assoc, Unitary.star_mul_self_of_mem u.2, mul_one]

/-- **Families of right multiplications by unit quaternions** over `S⁵` are stably constant. -/
theorem stablyConstant_rightMul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {j : ℕ} (hE : finrank ℝ E = 4 * j + 2)
    (u : C(sphere (0 : E) 1, unitary ℍ[ℝ])) : StablyConstant fun x => rightMul (u x) := by
  let _ : Module ℂ ℍ[ℝ] := Module.compHom ℍ[ℝ] (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ[ℝ]).toRingHom
  have hsmul (c : ℂ) (q : ℍ[ℝ]) : c • q = (c : ℍ[ℝ]) * q := rfl
  have : IsScalarTower ℝ ℂ ℍ[ℝ] := ⟨fun a c q => by
    rw [hsmul, hsmul, Complex.real_smul, Quaternion.coeComplex_mul, Quaternion.coeComplex_coe,
      mul_assoc, Quaternion.coe_mul_eq_smul]⟩
  have : ContinuousSMul ℂ ℍ[ℝ] := ⟨((LinearMap.continuous_of_finiteDimensional
    Quaternion.ofComplex.toLinearMap).comp continuous_fst).mul
    continuous_snd⟩
  have : FiniteDimensional ℂ ℍ[ℝ] := Module.Finite.of_restrictScalars_finite ℝ ℂ ℍ[ℝ]
  let J : ℍ[ℝ] →ₛₗ[starRingEnd ℂ] ℍ[ℝ] :=
    { toFun := fun q => ⟨0, 0, 1, 0⟩ * q
      map_add' := fun q r => mul_add _ q r
      map_smul' := fun c q => by
        rw [hsmul, hsmul, ← mul_assoc, ← mul_assoc]
        congr 1
        ext <;> simp }
  let f : sphere (0 : E) 1 → ℍ[ℝ] ≃ₗ[ℂ] ℍ[ℝ] := fun x =>
    (rightMul (u x)).toAddEquiv.toLinearEquiv fun c q => mul_assoc (c : ℍ[ℝ]) q _
  have hf : IsContinuousFamily f :=
    continuous_snd.mul (continuous_subtype_val.comp (u.continuous.comp continuous_fst))
  obtain ⟨m, H, L, hH, h0, h1⟩ := exists_real_homotopy_of_quaternionic hE hf J (fun q => by
    change (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * (⟨0, 0, 1, 0⟩ * q) = -q
    have h : (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ = -1 := by ext <;> simp
    exact (mul_assoc _ _ q).symm.trans ((congrArg (· * q) h).trans (neg_one_mul q)))
    (continuous_const.mul continuous_id) fun x q =>
      mul_assoc (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) q _
  exact ⟨m, H, L, hH, h0, h1⟩

/-- The matrix `diag(1, B)` acts on `ℝ × ℍ` by the right multiplication by `B*` on `ℍ`. -/
theorem sympRotation_unitaryOneBlockSucc (B : unitary (Matrix (Fin 1) (Fin 1) ℍ[ℝ]))
    (u : unitary ℍ[ℝ]) (hu : (u : ℍ[ℝ]) = star (B.1 0 0)) (w : HermSpace) :
    sympRotation (Matrix.unitaryOneBlockSucc ℍ[ℝ] 1 B) w = WithLp.toLp 2 (w.fst, w.snd * u) := by
  refine hermMatrix_injective ?_
  have hd : (Matrix.unitaryOneBlockSucc ℍ[ℝ] 1 B).1 = !![1, 0; 0, B.1 0 0] := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact Matrix.unitaryOneBlockSucc_apply_zero_zero B
    · exact Matrix.unitaryOneBlockSucc_apply_zero_succ B 0
    · exact Matrix.unitaryOneBlockSucc_apply_succ_zero B 0
    · exact (congrFun (congrFun (Matrix.coe_unitaryOneBlockSucc B) _) _).trans
        (Matrix.cornerBlockSucc_succ_succ 1 B.1 0 0)
  rw [hermMatrix_sympRotation, hd]
  have h1 : (B.1 0 0) * star (B.1 0 0) = 1 := by
    have h : B.1 * star B.1 = 1 := Unitary.mul_star_self_of_mem B.2
    simpa [Matrix.mul_apply] using congrFun (congrFun h 0) 0
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · simp [hermMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [hermMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two, hu]
  · simp [hermMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two, hu]
  · simp [hermMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two, ← Quaternion.coe_commutes,
      mul_assoc, h1]

theorem exists_unit_quaternion {X : Type*} [TopologicalSpace X]
    (B : C(X, unitary (Matrix (Fin 1) (Fin 1) ℍ[ℝ]))) :
    ∃ u : C(X, unitary ℍ[ℝ]), ∀ x, (u x : ℍ[ℝ]) = star ((B x).1 0 0) := by
  have h (x : X) : star ((B x).1 0 0) ∈ unitary ℍ[ℝ] := by
    have h1 : star (B x).1 * (B x).1 = 1 := Unitary.star_mul_self_of_mem (B x).2
    have h2 : (B x).1 * star (B x).1 = 1 := Unitary.mul_star_self_of_mem (B x).2
    refine Unitary.star_mem (Unitary.mem_iff.2 ⟨?_, ?_⟩)
    · simpa [Matrix.mul_apply] using congrFun (congrFun h1 0) 0
    · simpa [Matrix.mul_apply] using congrFun (congrFun h2 0) 0
  have h1 : Continuous fun x => (B x).1 := continuous_subtype_val.comp B.continuous
  have h2 : Continuous fun x => star ((B x).1 0 0) := (h1.matrix_elem 0 0).star
  exact ⟨⟨fun x => ⟨_, h x⟩, h2.subtype_mk h⟩, fun _ => rfl⟩

/-- **Families of rotations of a space of dimension five over `S⁵` are stably constant.** -/
theorem stablyConstant_of_rotation {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : finrank ℝ V = 5)
    {f : sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 → V ≃ₗᵢ[ℝ] V}
    (hf : ∀ w, Continuous fun x => f x w)
    (hdet : ∀ x, LinearMap.det (f x).toLinearEquiv.toLinearMap = 1) :
    StablyConstant fun x => (f x).toLinearEquiv := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 6)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (by norm_num)
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 6)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 5)) _
  let e : HermSpace ≃ₗᵢ[ℝ] V := (stdOrthonormalBasis ℝ HermSpace).equiv (stdOrthonormalBasis ℝ V)
    (finCongr (finrank_hermSpace.trans hV.symm))
  -- the lift to `Sp(2)`
  obtain ⟨g, hg⟩ := exists_lift_sympRotation (f := fun x => (e.trans (f x)).trans e.symm)
    (fun w => e.symm.continuous.comp (hf (e w))) fun x => by
      exact (LinearMap.det_conj (f x).toLinearEquiv.toLinearMap e.symm.toLinearEquiv).trans (hdet x)
  -- the homotopy to a map to `Sp(1)`
  obtain ⟨B, ⟨F⟩⟩ := exists_comp_homotopic (k := 5)
    (TauCeti.isNConnected_unitaryOneBlockSucc_quaternion 1) (by norm_num) g
  obtain ⟨u, hu⟩ := exists_unit_quaternion B
  let F' : sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 × I → HermSpace ≃ₗ[ℝ] HermSpace :=
    fun p => (sympRotation (F (p.2, p.1))).toLinearEquiv
  have hF' : IsContinuousFamily F' := by
    have h : Continuous fun p : (sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 × I) × HermSpace =>
        (F (p.1.2, p.1.1), p.2) := by fun_prop
    have h1 := continuous_sympRotation.comp h
    exact h1.congr fun _ => rfl
  have h0 : StablyConstant fun x => F' (x, 0) := by
    refine ((stablyConstant_rightMul (j := 1) (by simp) u).prod_left ℝ).conj
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℍ[ℝ]).symm fun x w => ?_
    change sympRotation (F (0, x)) _ = _
    rw [F.apply_zero]
    exact sympRotation_unitaryOneBlockSucc (B x) (u x) (hu x) _
  refine (h0.of_homotopy hF').conj e.toContinuousLinearEquiv fun x w => ?_
  change f x (e w) = e (sympRotation (F (1, x)) w)
  rw [F.apply_one, hg]
  exact (e.apply_symm_apply _).symm

end Quaternions

end TopComb.SemifreeCorollaries
