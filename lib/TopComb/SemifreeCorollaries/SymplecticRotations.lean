module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Topology.Algebra.Quaternion.Symplectic.SimplyConnected

@[expose] public section

/-!
# The symplectic group `Sp(2)` and the rotations of a space of dimension five

The Hermitian quaternionic matrices of size two with trace zero form a Euclidean space `W` of
dimension five, with coordinates `(t, q) ∈ ℝ × ℍ`. The group `Sp(2)` acts on `W` by
`X ↦ g X g*`.

* `TopComb.SemifreeCorollaries.sympRotation`: the homomorphism `Sp(2) → O(W)`;
* `TopComb.SemifreeCorollaries.exists_sympRotation_eq`: its image contains every isometry with
  determinant one;
* `TopComb.SemifreeCorollaries.exists_lift_sympRotation`: a continuous family of rotations of `W`
  over a simply connected and locally path connected space lifts to `Sp(2)`.

**Proof.** The matrix `X` of a unit vector satisfies `X² = 1`. It is an element of `Sp(2)` that acts
as minus the reflection in the hyperplane orthogonal to `X`, and the reflections generate the
orthogonal group. The kernel is `{±1}`, so `Sp(2)` is a covering group of the group of rotations.
-/

noncomputable section

open Matrix Quaternion Topology Module Function

namespace TopComb.SemifreeCorollaries

/-- The compact symplectic group `Sp(2)`. -/
abbrev SympTwo : Type := unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])

/-- The Euclidean space `ℝ × ℍ` of dimension five. -/
abbrev HermSpace : Type := WithLp 2 (ℝ × ℍ[ℝ])

theorem finrank_hermSpace : finrank ℝ HermSpace = 5 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℍ[ℝ])).finrank_eq, finrank_prod, finrank_self,
    Quaternion.finrank_eq_four]

/-- The Hermitian matrix with trace zero of `(t, q)`. -/
def hermMatrix : HermSpace →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] where
  toFun w := !![(w.fst : ℍ[ℝ]), w.snd; star w.snd, -(w.fst : ℍ[ℝ])]
  map_add' v w := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' a w := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Quaternion.coe_mul_eq_smul]

theorem hermMatrix_apply (w : HermSpace) :
    hermMatrix w = !![(w.fst : ℍ[ℝ]), w.snd; star w.snd, -(w.fst : ℍ[ℝ])] := rfl

theorem hermMatrix_injective : Injective hermMatrix := fun v w h => by
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  simp only [hermMatrix_apply, of_apply, cons_val', cons_val_zero, cons_val_one] at h0 h1
  exact WithLp.ofLp_injective 2 (Prod.ext (Quaternion.coe_injective h0) h1)

theorem star_hermMatrix (w : HermSpace) : star (hermMatrix w) = hermMatrix w := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [hermMatrix_apply]

theorem hermMatrix_mul_self (w : HermSpace) :
    hermMatrix w * hermMatrix w = algebraMap ℝ _ (‖w‖ ^ 2) := by
  have h : ‖w‖ ^ 2 = w.fst * w.fst + normSq w.snd := by
    rw [WithLp.prod_norm_sq_eq_of_L2, Quaternion.normSq_eq_norm_mul_self, sq, sq, ← abs_mul_abs_self
      w.fst]
    rfl
  rw [h]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [hermMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two, Quaternion.self_mul_star,
      Quaternion.star_mul_self, Matrix.algebraMap_matrix_apply, Quaternion.coe_commutes]
  exact add_comm _ _

/-- The Hermitian matrices whose trace has real part zero are the matrices `hermMatrix w`. -/
theorem exists_hermMatrix_eq {M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (h : star M = M)
    (ht : M.trace.re = 0) : hermMatrix (WithLp.toLp 2 ((M 0 0).re, M 0 1)) = M := by
  have h' (i j) : star (M j i) = M i j := congrFun (congrFun h i) j
  have h0 := Quaternion.star_eq_self.1 (h' 0 0)
  have h1 := Quaternion.star_eq_self.1 (h' 1 1)
  have h2 : (M 0 0).re + (M 1 1).re = 0 := by
    rwa [trace_fin_two, Quaternion.re_add] at ht
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact h0.symm
  · rfl
  · exact h' 1 0
  · refine Eq.trans ?_ h1.symm
    rw [eq_neg_of_add_eq_zero_right h2, Quaternion.coe_neg]
    rfl

theorem re_trace_mul_comm (A B : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    (A * B).trace.re = (B * A).trace.re := by
  have h (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
    rw [Quaternion.re_mul, Quaternion.re_mul]
    ring
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Quaternion.re_add]
  rw [h (A 0 0), h (A 0 1), h (A 1 0), h (A 1 1)]
  ring

/-- The linear map `X ↦ g X g*` in the coordinates `(t, q)`. -/
def sympLinear (g : SympTwo) : HermSpace →ₗ[ℝ] HermSpace where
  toFun w :=
    let M := g.1 * hermMatrix w * star g.1
    WithLp.toLp 2 ((M 0 0).re, M 0 1)
  map_add' v w := by
    rw [map_add, mul_add, add_mul]
    rfl
  map_smul' a w := by
    rw [map_smul, mul_smul_comm, smul_mul_assoc]
    rfl

theorem hermMatrix_sympLinear (g : SympTwo) (w : HermSpace) :
    hermMatrix (sympLinear g w) = g.1 * hermMatrix w * star g.1 := by
  refine exists_hermMatrix_eq ?_ ?_
  · rw [star_mul, star_mul, star_star, star_hermMatrix, mul_assoc]
  · rw [re_trace_mul_comm, ← mul_assoc, Unitary.star_mul_self_of_mem g.2, one_mul,
      hermMatrix_apply, trace_fin_two]
    simp

theorem sympLinear_mul (g h : SympTwo) : sympLinear (g * h) = sympLinear g ∘ₗ sympLinear h :=
  LinearMap.ext fun w => hermMatrix_injective (by
    rw [LinearMap.comp_apply, hermMatrix_sympLinear, hermMatrix_sympLinear, hermMatrix_sympLinear,
      Submonoid.coe_mul, star_mul]
    simp only [mul_assoc])

theorem sympLinear_one : sympLinear 1 = .id :=
  LinearMap.ext fun w => hermMatrix_injective (by
    rw [hermMatrix_sympLinear, OneMemClass.coe_one, star_one, one_mul, mul_one, LinearMap.id_apply])

theorem norm_sympLinear (g : SympTwo) (w : HermSpace) : ‖sympLinear g w‖ = ‖w‖ := by
  have h := hermMatrix_mul_self (sympLinear g w)
  rw [hermMatrix_sympLinear, show g.1 * hermMatrix w * star g.1 * (g.1 * hermMatrix w * star g.1) =
      g.1 * (hermMatrix w * (star g.1 * g.1) * hermMatrix w) * star g.1
      by simp only [mul_assoc], Unitary.star_mul_self_of_mem g.2, mul_one, hermMatrix_mul_self,
    ← Algebra.commutes, mul_assoc, Unitary.mul_star_self_of_mem g.2, mul_one] at h
  have h' : ((‖w‖ ^ 2 : ℝ) : ℍ[ℝ]) = ((‖sympLinear g w‖ ^ 2 : ℝ) : ℍ[ℝ]) :=
    congrFun (congrFun h 0) 0
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (Quaternion.coe_injective h')).symm

theorem sympLinear_comp_inv (g : SympTwo) : sympLinear g ∘ₗ sympLinear g⁻¹ = .id := by
  rw [← sympLinear_mul, mul_inv_cancel, sympLinear_one]

theorem sympLinear_inv_comp (g : SympTwo) : sympLinear g⁻¹ ∘ₗ sympLinear g = .id := by
  rw [← sympLinear_mul, inv_mul_cancel, sympLinear_one]

/-- The linear automorphism `X ↦ g X g*`. -/
def sympEquiv (g : SympTwo) : HermSpace ≃ₗ[ℝ] HermSpace :=
  .ofLinearMap (sympLinear g) (sympLinear g⁻¹) (sympLinear_comp_inv g) (sympLinear_inv_comp g)

/-- **The action of `Sp(2)` on the Hermitian matrices with trace zero** by `X ↦ g X g*`. -/
def sympRotation : SympTwo →* HermSpace ≃ₗᵢ[ℝ] HermSpace where
  toFun g := ⟨sympEquiv g, norm_sympLinear g⟩
  map_one' := LinearIsometryEquiv.ext fun w => LinearMap.congr_fun sympLinear_one w
  map_mul' g h := LinearIsometryEquiv.ext fun w => LinearMap.congr_fun (sympLinear_mul g h) w

theorem hermMatrix_sympRotation (g : SympTwo) (w : HermSpace) :
    hermMatrix (sympRotation g w) = g.1 * hermMatrix w * star g.1 :=
  hermMatrix_sympLinear g w

theorem continuous_hermMatrix : Continuous hermMatrix :=
  LinearMap.continuous_of_finiteDimensional _

theorem continuous_sympRotation :
    Continuous fun p : SympTwo × HermSpace => sympRotation p.1 p.2 := by
  have h : Continuous fun p : SympTwo × HermSpace =>
      p.1.1 * hermMatrix p.2 * star p.1.1 := by
    have h1 : Continuous fun p : SympTwo × HermSpace => p.1.1 :=
      continuous_subtype_val.comp continuous_fst
    exact (h1.matrix_mul (continuous_hermMatrix.comp continuous_snd)).matrix_mul h1.star
  exact (WithLp.prod_continuous_toLp 2 _ _).comp ((Quaternion.continuous_re.comp
    ((continuous_apply_apply 0 0).comp h)).prodMk ((continuous_apply_apply 0 1).comp h))

theorem continuous_sympRotation_apply (w : HermSpace) :
    Continuous fun g : SympTwo => sympRotation g w := by
  have h : Continuous fun g : SympTwo => (g, w) := continuous_id.prodMk continuous_const
  have h1 := continuous_sympRotation.comp h
  exact h1.congr fun _ => rfl

/-! ### The image -/

/-- The reflection in the hyperplane orthogonal to `v` is `±` the rotation given by an element of
`Sp(2)`. -/
theorem exists_reflection_eq (v : HermSpace) : ∃ g : SympTwo,
    (∀ w, (ℝ ∙ v)ᗮ.reflection w = sympRotation g w) ∨
      ∀ w, (ℝ ∙ v)ᗮ.reflection w = -sympRotation g w := by
  by_cases hv : v = 0
  · refine ⟨1, .inl fun w => ?_⟩
    rw [map_one, hv]
    exact Submodule.reflection_mem_subspace_eq_self (by simp)
  let u : HermSpace := ‖v‖⁻¹ • v
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv']
  have hu2 : hermMatrix u * hermMatrix u = 1 := by
    rw [hermMatrix_mul_self, hu, one_pow, map_one]
  let g : SympTwo := ⟨hermMatrix u, by
    rw [Unitary.mem_iff, star_hermMatrix]
    exact ⟨hu2, hu2⟩⟩
  refine ⟨g, .inr fun w => hermMatrix_injective ?_⟩
  have h1 : (ℝ ∙ v)ᗮ.reflection w = w - (2 * inner ℝ u w) • u := by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, neg_sub]
    simp only [u, real_inner_smul_left, smul_smul, RCLike.ofReal_real_eq_id, id]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 2
    rw [Nat.cast_ofNat, div_eq_mul_inv]
    ring
  -- polarization of `X² = ‖X‖²`
  have h2 : hermMatrix u * hermMatrix w + hermMatrix w * hermMatrix u =
      algebraMap ℝ _ (2 * inner ℝ u w) := by
    have h3 := hermMatrix_mul_self (u + w)
    rw [map_add, add_mul, mul_add, mul_add, hermMatrix_mul_self u, hermMatrix_mul_self w,
      norm_add_sq_real, map_add, map_add] at h3
    rw [← sub_eq_zero] at h3 ⊢
    rw [← h3]
    abel
  rw [map_neg, hermMatrix_sympRotation, h1, map_sub, map_smul, star_hermMatrix]
  change _ = -(hermMatrix u * hermMatrix w * hermMatrix u)
  rw [eq_sub_of_add_eq h2, sub_mul, mul_assoc, hu2, mul_one, Algebra.smul_def, neg_sub]

/-- A continuous family of isometries over a connected space that contains the identity consists of
isometries with determinant one. -/
theorem det_eq_one_of_continuous {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → V ≃ₗᵢ[ℝ] V} (hf : ∀ w, Continuous fun x => f x w) {x₀ : X} (h₀ : f x₀ = 1) (x : X) :
    LinearMap.det (f x).toLinearEquiv.toLinearMap = 1 := by
  let L : X → V →L[ℝ] V := fun x => (f x).toLinearIsometry.toContinuousLinearMap
  have hL : Continuous L := continuous_clm_apply.2 hf
  have hd : Continuous fun x => (L x).det := ContinuousLinearMap.continuous_det.comp hL
  have h1 (x : X) : (L x).det = 1 ∨ (L x).det = -1 :=
    eq_or_eq_neg_of_abs_eq ((LinearMap.normDet_eq_norm_det _).symm.trans
      (f x).toLinearIsometry.normDet_eq_one)
  have h3 : (L x₀).det = 1 := by
    simp only [L, h₀]
    exact LinearMap.det_id
  change (L x).det = 1
  by_contra h
  have h2 : (L x).det = -1 := (h1 x).resolve_left h
  obtain ⟨y, hy⟩ : (0 : ℝ) ∈ Set.range fun x => (L x).det :=
    mem_range_of_exists_le_of_exists_ge hd ⟨x, by rw [h2]; norm_num⟩ ⟨x₀, by rw [h3]; norm_num⟩
  rcases h1 y with h4 | h4 <;> rw [show (L y).det = 0 from hy] at h4 <;> norm_num at h4

theorem det_sympRotation (g : SympTwo) :
    LinearMap.det (sympRotation g).toLinearEquiv.toLinearMap = 1 := by
  have h1 : ∀ w : HermSpace, Continuous fun g : SympTwo => sympRotation g w :=
    continuous_sympRotation_apply
  have h2 : sympRotation (1 : SympTwo) = 1 := map_one sympRotation
  have h3 : ConnectedSpace SympTwo := inferInstance
  exact det_eq_one_of_continuous (V := HermSpace) h1 h2 g

/-- **The rotations of the space of dimension five come from `Sp(2)`.** -/
theorem exists_sympRotation_eq (φ : HermSpace ≃ₗᵢ[ℝ] HermSpace)
    (h : LinearMap.det φ.toLinearEquiv.toLinearMap = 1) : ∃ g, sympRotation g = φ := by
  have key (l : List HermSpace) : ∃ g : SympTwo,
      (∀ w, (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod w = sympRotation g w) ∨
        ∀ w, (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod w = -sympRotation g w := by
    induction l with
    | nil => exact ⟨1, .inl fun w => by rw [map_one, List.map_nil, List.prod_nil]⟩
    | cons v l ih =>
      obtain ⟨g, hg⟩ := exists_reflection_eq v
      obtain ⟨g', hg'⟩ := ih
      refine ⟨g * g', ?_⟩
      rw [List.map_cons, List.prod_cons, map_mul]
      rcases hg with hg | hg <;> rcases hg' with hg' | hg'
      · exact .inl fun w => (congrArg _ (hg' w)).trans (hg _)
      · exact .inr fun w => (congrArg _ (hg' w)).trans ((hg _).trans (map_neg _ _))
      · exact .inr fun w => (congrArg _ (hg' w)).trans (hg _)
      · exact .inl fun w => (congrArg _ (hg' w)).trans ((hg _).trans
          ((congrArg _ (map_neg _ _)).trans (neg_neg _)))
  obtain ⟨l, -, hl⟩ := φ.reflections_generate_dim
  obtain ⟨g, hg | hg⟩ := key l
  · exact ⟨g, LinearIsometryEquiv.ext fun w => by rw [hl, hg]⟩
  refine absurd h ?_
  have h1 : φ.toLinearEquiv.toLinearMap = (-1 : ℝ) • (sympRotation g).toLinearEquiv.toLinearMap :=
    LinearMap.ext fun w => by
      rw [neg_one_smul]
      exact (congrFun (congrArg _ hl) w).trans (hg w)
  rw [h1, LinearMap.det_smul, finrank_hermSpace, det_sympRotation]
  norm_num

/-! ### Lifts -/

/-- An element of `Sp(2)` that acts trivially is `±1`. -/
theorem eq_one_or_eq_neg_one_of_sympRotation_eq_one {g : SympTwo} (h : sympRotation g = 1) :
    g.1 = 1 ∨ g.1 = -1 := by
  have h1 (w : HermSpace) : g.1 * hermMatrix w = hermMatrix w * g.1 := by
    have h2 := hermMatrix_sympRotation g w
    rw [h] at h2
    change hermMatrix w = _ at h2
    conv_rhs => rw [h2]
    rw [mul_assoc, mul_assoc, Unitary.star_mul_self_of_mem g.2, mul_one]
  have h3 (q : ℍ[ℝ]) : g.1 0 0 * q = q * g.1 1 1 := by
    simpa [hermMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two] using
      congrFun (congrFun (h1 (WithLp.toLp 2 (0, q))) 0) 1
  have h4 := congrFun (congrFun (h1 (WithLp.toLp 2 (1, 0))) 0) 1
  have h5 := congrFun (congrFun (h1 (WithLp.toLp 2 (1, 0))) 1) 0
  simp only [hermMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two] at h4 h5
  simp at h4 h5
  have h01 : g.1 0 1 = 0 := by
    have : (2 : ℝ) • g.1 0 1 = 0 := by rw [two_smul]; nth_rw 1 [← h4]; exact neg_add_cancel _
    simpa using this
  have h10 : g.1 1 0 = 0 := by
    have : (2 : ℝ) • g.1 1 0 = 0 := by rw [two_smul]; nth_rw 1 [h5]; exact neg_add_cancel _
    simpa using this
  have h11 : g.1 0 0 = g.1 1 1 := by simpa using h3 1
  obtain ⟨r, hr⟩ : ∃ r : ℝ, g.1 0 0 = r := by
    refine ⟨(g.1 0 0).re, ?_⟩
    have hi := h3 ⟨0, 1, 0, 0⟩
    have hj := h3 ⟨0, 0, 1, 0⟩
    rw [← h11] at hi hj
    simp only [QuaternionAlgebra.ext_iff, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul] at hi hj
    simp at hi hj
    refine QuaternionAlgebra.ext rfl ?_ ?_ ?_ <;> simp <;> linarith
  have h6 : star (g.1 0 0) * g.1 0 0 + star (g.1 1 0) * g.1 1 0 = 1 := by
    have h : star g.1 * g.1 = 1 := Unitary.star_mul_self_of_mem g.2
    have h' := congrFun (congrFun h 0) 0
    rwa [Matrix.mul_apply, Fin.sum_univ_two] at h'
  rw [h10, hr, star_zero, zero_mul, add_zero, Quaternion.star_coe] at h6
  have h7 : r * r = 1 :=
    Quaternion.coe_injective (by rw [Quaternion.coe_mul, h6, Quaternion.coe_one])
  rcases mul_self_eq_one_iff.1 h7 with rfl | rfl
  · left
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [h01, h10, ← h11, hr]
  · right
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [h01, h10, ← h11, hr]

/-- The rotations as units of the algebra of the continuous linear endomorphisms. -/
def isometryUnits : (HermSpace ≃ₗᵢ[ℝ] HermSpace) →* (HermSpace →L[ℝ] HermSpace)ˣ where
  toFun φ := φ.toContinuousLinearEquiv.toUnit
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

theorem isometryUnits_injective : Injective isometryUnits := fun _ _ h =>
  LinearIsometryEquiv.ext fun w => DFunLike.congr_fun (congrArg Units.val h) w

/-- Continuous families of isometries define continuous maps to the group of units. -/
theorem continuous_isometryUnits {X : Type*} [TopologicalSpace X]
    {f : X → HermSpace ≃ₗᵢ[ℝ] HermSpace} (hf : ∀ w, Continuous fun x => f x w) :
    Continuous fun x => isometryUnits (f x) := by
  have h : Continuous fun x => ((f x).toContinuousLinearEquiv : HermSpace →L[ℝ] HermSpace) :=
    continuous_clm_apply.2 hf
  refine Units.continuous_iff.2 ⟨h, ?_⟩
  -- the inverse of an isometry is its adjoint
  have h' : (fun x => (((isometryUnits (f x))⁻¹ : (HermSpace →L[ℝ] HermSpace)ˣ) :
      HermSpace →L[ℝ] HermSpace)) = fun x =>
        ContinuousLinearMap.adjoint ((f x).toContinuousLinearEquiv : HermSpace →L[ℝ] HermSpace) :=
    funext fun x => ((f x).adjoint_eq_symm).symm
  rw [h']
  exact ContinuousLinearMap.adjoint.continuous.comp h

/-- **Lifts of families of rotations**: let `f(x)` be isometries of the space of dimension five with
determinant one that depend continuously on the point `x` of a simply connected and locally path
connected space. There is a continuous map `g` to `Sp(2)` such that `f(x)` is the rotation
`X ↦ g(x) X g(x)*`. -/
theorem exists_lift_sympRotation {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {f : X → HermSpace ≃ₗᵢ[ℝ] HermSpace}
    (hf : ∀ w, Continuous fun x => f x w)
    (hdet : ∀ x, LinearMap.det (f x).toLinearEquiv.toLinearMap = 1) :
    ∃ g : C(X, SympTwo), ∀ x, sympRotation (g x) = f x := by
  let q := isometryUnits.comp sympRotation
  let p : SympTwo →* q.range := q.rangeRestrict
  have hpc : Continuous p :=
    (continuous_isometryUnits continuous_sympRotation_apply).subtype_mk _
  have hpq : IsQuotientMap p := hpc.isClosedMap.isQuotientMap hpc q.rangeRestrict_surjective
  have hfin : (p.ker : Set SympTwo).Finite := by
    refine Set.Finite.subset (Set.Finite.preimage Subtype.val_injective.injOn
      (Set.toFinite ({1, -1} : Set (Matrix (Fin 2) (Fin 2) ℍ[ℝ])))) fun g hg => ?_
    refine eq_one_or_eq_neg_one_of_sympRotation_eq_one (isometryUnits_injective ?_)
    rw [map_one]
    exact congrArg Subtype.val (MonoidHom.mem_ker.1 hg)
  have hcov : IsCoveringMap p :=
    (hpq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hfin.isDiscrete).isCoveringMap
  have hF (x : X) : isometryUnits (f x) ∈ q.range := by
    obtain ⟨g, hg⟩ := exists_sympRotation_eq (f x) (hdet x)
    exact ⟨g, congrArg isometryUnits hg⟩
  let F : C(X, q.range) := ⟨fun x => ⟨isometryUnits (f x), hF x⟩,
    (continuous_isometryUnits hf).subtype_mk _⟩
  let x₀ : X := Classical.arbitrary X
  obtain ⟨g₀, hg₀⟩ := exists_sympRotation_eq (f x₀) (hdet x₀)
  obtain ⟨g, ⟨-, hg⟩, -⟩ := hcov.existsUnique_continuousMap_lifts F x₀ g₀
    (Subtype.ext (congrArg isometryUnits hg₀))
  exact ⟨g, fun x => isometryUnits_injective (congrArg Subtype.val (congrFun hg x))⟩

end TopComb.SemifreeCorollaries
