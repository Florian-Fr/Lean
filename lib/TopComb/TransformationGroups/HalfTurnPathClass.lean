module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
# The relative path classes `π₁(O(2), O(1) × O(1), e)/ℤ₂ ≅ ℤ₊`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.7.4
(pp. 264–265). For a topological group `N` and a subgroup `S`, `π₁(N, S, e)` is the set of
homotopy classes of paths in `N` starting at `e` and ending in `S`, the end point moving in `S`
during the homotopy: the path components of the space `TopComb.relPathSpace N S` of such paths
(with the compact-open topology), `TopComb.RelPathClass N S`. The group `S` acts on it by
conjugation (`TopComb.RelPathClass.instMulAction`), through `π₀(S)`
(`TopComb.RelPathClass.smul_eq_of_joined`).

For `N = O(2)` and `S = O(1) × O(1)`, the diagonal matrices `diag(±1, ±1)`
(`TopComb.axisSubgroup`), a path from `e` stays in `SO(2) = S¹`, so it ends at `±1 ∈ ℤ₂ ⊆ S¹`;
lifting it through `ℝ → S¹`, `x ↦ e^{ix}`, its end point is `kπ` for an integer `k`, the number of
half turns (`TopComb.halfTurns`). This number classifies the classes in `π₁(O(2), S, e)`;
conjugation by `diag(1, -1)` acts on `SO(2)` by `z ↦ z̄` and changes the sign of `k`, while
`±1` act trivially. So

  `π₁(O(2), O(1) × O(1), e)/π₀(O(1) × O(1)) ≅ π₁(S¹, ℤ₂, e)/ℤ₂ ≅ ℤ₊`

(`TopComb.halfTurnClassEquiv`), the class of the path `t ↦ R(kπt)` going `k/2` times around `S¹`
(`TopComb.halfTurnPath`) corresponding to `|k|`.
-/

@[expose] public section

noncomputable section

open Set Matrix unitInterval

namespace TopComb

/-! ### `π₁(N, S, e)` and the conjugation action of `S` -/

section RelPath

variable (N : Type*) [Group N] [TopologicalSpace N] [IsTopologicalGroup N] (S : Subgroup N)

/-- **The paths in `N` from `e` ending in `S`**, a subspace of `C(I, N)` with the compact-open
topology. -/
def relPathSpace : Set C(I, N) := {γ | γ 0 = 1 ∧ γ 1 ∈ S}

/-- **The relative path classes `π₁(N, S, e)`** (Bredon, p. 264): paths from `e` ending in `S`
modulo homotopies through such paths, the path components of `TopComb.relPathSpace N S`. -/
def RelPathClass : Type _ := ZerothHomotopy (relPathSpace N S)

variable {N S}

/-- The class of a path in `π₁(N, S, e)`. -/
def RelPathClass.mk (γ : relPathSpace N S) : RelPathClass N S := ZerothHomotopy.mk γ

/-- Conjugation of a path by an element of `S`. -/
def relPathConj (s : S) (γ : relPathSpace N S) : relPathSpace N S :=
  ⟨⟨fun t => (s : N) * γ.1 t * (s : N)⁻¹, by fun_prop⟩, by
    refine ⟨?_, S.mul_mem (S.mul_mem s.2 γ.2.2) (S.inv_mem s.2)⟩
    change (s : N) * γ.1 0 * (s : N)⁻¹ = 1
    rw [γ.2.1, mul_one, mul_inv_cancel]⟩

@[simp] theorem relPathConj_apply (s : S) (γ : relPathSpace N S) (t : I) :
    (relPathConj s γ).1 t = (s : N) * γ.1 t * (s : N)⁻¹ :=
  rfl

theorem continuous_relPathConj (s : S) : Continuous (relPathConj (N := N) (S := S) s) := by
  have hc : Continuous fun g : N => (s : N) * g * (s : N)⁻¹ := by fun_prop
  exact ((ContinuousMap.continuous_postcomp ⟨_, hc⟩).comp continuous_subtype_val).subtype_mk _

/-- **The action of `S` on `π₁(N, S, e)` by conjugation.** -/
instance RelPathClass.instMulAction : MulAction S (RelPathClass N S) where
  smul s := Quotient.map (relPathConj s) fun _ _ h => h.map (continuous_relPathConj s)
  one_smul c := by
    induction c using Quotient.inductionOn with | h γ => ?_
    refine congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun t => ?_))
    simp
  mul_smul s s' c := by
    induction c using Quotient.inductionOn with | h γ => ?_
    refine congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun t => ?_))
    simp [mul_assoc]

theorem RelPathClass.smul_mk (s : S) (γ : relPathSpace N S) :
    s • RelPathClass.mk γ = RelPathClass.mk (relPathConj s γ) :=
  rfl

/-- **The conjugation action factors through `π₀(S)`**: elements of `S` joined by a path in `S`
act in the same way. -/
theorem RelPathClass.smul_eq_of_joined {s s' : S} (h : Joined s s') (c : RelPathClass N S) :
    s • c = s' • c := by
  induction c using Quotient.inductionOn with | h γ => ?_
  obtain ⟨ρ⟩ := h
  let F : C(I × I, N) := ⟨fun p => (ρ p.1 : N) * γ.1 p.2 * (ρ p.1 : N)⁻¹, by
    have h1 : Continuous fun p : I × I => (ρ p.1 : N) :=
      continuous_subtype_val.comp (ρ.continuous.comp continuous_fst)
    have h2 : Continuous fun p : I × I => γ.1 p.2 := γ.1.continuous.comp continuous_snd
    exact (h1.mul h2).mul h1.inv⟩
  refine Quotient.sound ⟨⟨⟨fun u => relPathConj (ρ u) γ, ?_⟩, ?_, ?_⟩⟩
  · refine Continuous.subtype_mk ?_ _
    exact (ContinuousMap.curry F).continuous.congr fun u => rfl
  · simp
  · simp

end RelPath

/-! ### `O(2)` and `O(1) × O(1)` -/

section Orthogonal

/-- `O(2)`. -/
abbrev O2 : Type := orthogonalGroup (Fin 2) ℝ

/-- The matrix entry `A_{ij}` of `A ∈ O(2)`. -/
abbrev O2.ent (A : O2) (i j : Fin 2) : ℝ := (A : Matrix (Fin 2) (Fin 2) ℝ) i j

theorem O2.continuous_ent (i j : Fin 2) : Continuous fun A : O2 => A.ent i j :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

theorem O2.transpose_mul_self (A : O2) :
    (A : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (A : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  have h := A.2
  rw [Matrix.mem_orthogonalGroup_iff'] at h
  exact h

/-- The columns of an orthogonal `2 × 2` matrix are orthonormal. -/
theorem O2.col0 (A : O2) : A.ent 0 0 ^ 2 + A.ent 1 0 ^ 2 = 1 := by
  have := congrFun (congrFun A.transpose_mul_self 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply_eq]
    at this
  linear_combination this

theorem O2.col1 (A : O2) : A.ent 0 1 ^ 2 + A.ent 1 1 ^ 2 = 1 := by
  have := congrFun (congrFun A.transpose_mul_self 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply_eq]
    at this
  linear_combination this

theorem O2.col01 (A : O2) : A.ent 0 0 * A.ent 0 1 + A.ent 1 0 * A.ent 1 1 = 0 := by
  have := congrFun (congrFun A.transpose_mul_self 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] at this
  rw [Matrix.one_apply_ne (by decide)] at this
  exact this

/-- The determinant `A₀₀ A₁₁ - A₀₁ A₁₀`. -/
def O2.det (A : O2) : ℝ := A.ent 0 0 * A.ent 1 1 - A.ent 0 1 * A.ent 1 0

theorem O2.continuous_det : Continuous O2.det :=
  ((O2.continuous_ent 0 0).mul (O2.continuous_ent 1 1)).sub
    ((O2.continuous_ent 0 1).mul (O2.continuous_ent 1 0))

theorem O2.det_sq (A : O2) : A.det ^ 2 = 1 := by
  unfold O2.det
  linear_combination (A.ent 0 1 ^ 2 + A.ent 1 1 ^ 2) * A.col0 + A.col1 -
    (A.ent 0 0 * A.ent 0 1 + A.ent 1 0 * A.ent 1 1) * A.col01

/-- An element of `SO(2)` is a rotation matrix `[[a, -b], [b, a]]`. -/
theorem O2.ent01_of_det (A : O2) (h : A.det = 1) : A.ent 0 1 = -A.ent 1 0 := by
  unfold O2.det at h
  linear_combination (-A.ent 0 1) * A.col0 + A.ent 0 0 * A.col01 - A.ent 1 0 * h

theorem O2.ent11_of_det (A : O2) (h : A.det = 1) : A.ent 1 1 = A.ent 0 0 := by
  unfold O2.det at h
  linear_combination (-A.ent 1 1) * A.col0 + A.ent 0 0 * h + A.ent 1 0 * A.col01

theorem O2.det_one : (1 : O2).det = 1 := by
  simp [O2.det, O2.ent]

theorem O2.ext_ent {A B : O2} (h : ∀ i j, A.ent i j = B.ent i j) : A = B :=
  Subtype.ext (Matrix.ext h)

theorem O2.mul_ent (A B : O2) (i j : Fin 2) :
    (A * B).ent i j = A.ent i 0 * B.ent 0 j + A.ent i 1 * B.ent 1 j := by
  simp [O2.ent, Matrix.mul_apply, Fin.sum_univ_two]

theorem O2.inv_ent (A : O2) (i j : Fin 2) : A⁻¹.ent i j = A.ent j i := by
  simp [O2.ent, Matrix.UnitaryGroup.inv_val, Matrix.star_apply]

theorem O2.one_ent (i j : Fin 2) : (1 : O2).ent i j = if i = j then 1 else 0 := by
  simp [O2.ent, Matrix.one_apply]

/-- **`O(1) × O(1) ⊆ O(2)`**, the diagonal matrices `diag(±1, ±1)`. -/
def axisSubgroup : Subgroup O2 where
  carrier := {A | A.ent 0 1 = 0 ∧ A.ent 1 0 = 0}
  mul_mem' {A B} hA hB := by
    obtain ⟨hA1, hA2⟩ := hA
    obtain ⟨hB1, hB2⟩ := hB
    refine ⟨?_, ?_⟩
    · rw [O2.mul_ent, hA1, hB1]
      ring
    · rw [O2.mul_ent, hA2, hB2]
      ring
  one_mem' := ⟨by rw [O2.one_ent]; simp, by rw [O2.one_ent]; simp⟩
  inv_mem' {A} hA := ⟨by rw [O2.inv_ent]; exact hA.2, by rw [O2.inv_ent]; exact hA.1⟩

theorem mem_axisSubgroup {A : O2} : A ∈ axisSubgroup ↔ A.ent 0 1 = 0 ∧ A.ent 1 0 = 0 :=
  Iff.rfl

theorem O2.ent00_sq_of_mem {A : O2} (hA : A ∈ axisSubgroup) : A.ent 0 0 ^ 2 = 1 := by
  have := A.col0
  rw [hA.2] at this
  linear_combination this

theorem O2.ent11_sq_of_mem {A : O2} (hA : A ∈ axisSubgroup) : A.ent 1 1 ^ 2 = 1 := by
  have := A.col1
  rw [hA.1] at this
  linear_combination this

/-- The rotation matrix `R(θ) = [[cos θ, -sin θ], [sin θ, cos θ]] ∈ SO(2)`. -/
def O2.rot (θ : ℝ) : O2 :=
  ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [Real.cos_sq_add_sin_sq θ]⟩

@[simp] theorem O2.rot_ent00 (θ : ℝ) : (O2.rot θ).ent 0 0 = Real.cos θ := rfl
@[simp] theorem O2.rot_ent01 (θ : ℝ) : (O2.rot θ).ent 0 1 = -Real.sin θ := rfl
@[simp] theorem O2.rot_ent10 (θ : ℝ) : (O2.rot θ).ent 1 0 = Real.sin θ := rfl
@[simp] theorem O2.rot_ent11 (θ : ℝ) : (O2.rot θ).ent 1 1 = Real.cos θ := rfl

theorem O2.continuous_rot : Continuous O2.rot := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem O2.rot_zero : O2.rot 0 = 1 :=
  O2.ext_ent fun i j => by fin_cases i <;> fin_cases j <;> simp [O2.one_ent]

theorem O2.rot_int_mul_pi_mem (k : ℤ) : O2.rot (k * Real.pi) ∈ axisSubgroup :=
  ⟨by simp [Real.sin_int_mul_pi], by simp [Real.sin_int_mul_pi]⟩

/-- The point `A₀₀ + i A₁₀` of the circle: the image of `e₀` under `A`. -/
def O2.toCircle (A : O2) : Circle :=
  ⟨(A.ent 0 0 : ℂ) + (A.ent 1 0 : ℂ) * Complex.I, by
    simp [Submonoid.unitSphere, Complex.norm_add_mul_I, A.col0]⟩

theorem O2.toCircle_re (A : O2) : (A.toCircle : ℂ).re = A.ent 0 0 := by
  simp [O2.toCircle]

theorem O2.toCircle_im (A : O2) : (A.toCircle : ℂ).im = A.ent 1 0 := by
  simp [O2.toCircle]

theorem O2.continuous_toCircle : Continuous O2.toCircle :=
  Continuous.subtype_mk ((Complex.continuous_ofReal.comp (O2.continuous_ent 0 0)).add
    ((Complex.continuous_ofReal.comp (O2.continuous_ent 1 0)).mul continuous_const)) _

theorem O2.toCircle_eq_exp_iff (A : O2) (θ : ℝ) :
    A.toCircle = Circle.exp θ ↔ A.ent 0 0 = Real.cos θ ∧ A.ent 1 0 = Real.sin θ := by
  rw [Circle.ext_iff, Complex.ext_iff, O2.toCircle_re, O2.toCircle_im, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem O2.toCircle_rot (θ : ℝ) : (O2.rot θ).toCircle = Circle.exp θ :=
  (O2.toCircle_eq_exp_iff _ _).2 ⟨rfl, rfl⟩

/-- An element of `SO(2)` is the rotation by its angle. -/
theorem O2.eq_rot {A : O2} (hA : A.det = 1) {θ : ℝ} (h : A.toCircle = Circle.exp θ) :
    A = O2.rot θ := by
  obtain ⟨h0, h1⟩ := (O2.toCircle_eq_exp_iff A θ).1 h
  refine O2.ext_ent fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact h0
  · change A.ent 0 1 = -Real.sin θ
    rw [A.ent01_of_det hA, h1]
  · exact h1
  · change A.ent 1 1 = Real.cos θ
    rw [A.ent11_of_det hA, h0]

end Orthogonal

/-! ### The number of half turns -/

section HalfTurns

/-- A map on a preconnected space whose values square to `1` is constant. -/
theorem eq_of_continuous_sq_eq_one {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → ℝ} (hf : Continuous f) (h : ∀ x, f x ^ 2 = 1) (a b : X) : f a = f b := by
  have hv : ∀ x, f x = 1 ∨ f x = -1 := fun x => by
    have h' : (f x - 1) * (f x + 1) = 0 := by linear_combination h x
    rcases mul_eq_zero.1 h' with h'' | h''
    · left
      linarith
    · right
      linarith
  by_contra hne
  have h0 : (0 : ℝ) ∈ range f := by
    rcases hv a with ha | ha <;> rcases hv b with hb | hb
    · exact absurd (ha.trans hb.symm) hne
    · exact intermediate_value_univ b a hf ⟨by linarith, by linarith⟩
    · exact intermediate_value_univ a b hf ⟨by linarith, by linarith⟩
    · exact absurd (ha.trans hb.symm) hne
  obtain ⟨c, hc⟩ := h0
  have := h c
  rw [hc] at this
  norm_num at this

/-- `π₁(O(2), O(1) × O(1), e)` at the level of paths. -/
abbrev HalfTurnPath : Type := relPathSpace O2 axisSubgroup

/-- A path from `e` stays in `SO(2)`. -/
theorem HalfTurnPath.det_apply (γ : HalfTurnPath) (t : I) : (γ.1 t).det = 1 := by
  refine (eq_of_continuous_sq_eq_one (f := fun t => (γ.1 t).det)
    (O2.continuous_det.comp γ.1.continuous) (fun t => (γ.1 t).det_sq) t 0).trans ?_
  rw [γ.2.1]
  exact O2.det_one

/-- The path `t ↦ γ(t)(e₀)` in the circle. -/
def HalfTurnPath.circlePath (γ : HalfTurnPath) : C(I, Circle) :=
  ⟨fun t => (γ.1 t).toCircle, O2.continuous_toCircle.comp γ.1.continuous⟩

theorem HalfTurnPath.circlePath_zero (γ : HalfTurnPath) : γ.circlePath 0 = Circle.exp 0 := by
  change (γ.1 0).toCircle = _
  rw [γ.2.1, ← O2.rot_zero, O2.toCircle_rot]

/-- The lift `L : I → ℝ` of the circle path, `γ(t)(e₀) = e^{iL(t)}`, `L(0) = 0`. -/
def HalfTurnPath.lift (γ : HalfTurnPath) : C(I, ℝ) :=
  Circle.isCoveringMap_exp.liftPath γ.circlePath 0 γ.circlePath_zero

theorem HalfTurnPath.lift_zero (γ : HalfTurnPath) : γ.lift 0 = 0 :=
  Circle.isCoveringMap_exp.liftPath_zero _ _ _

theorem HalfTurnPath.toCircle_apply (γ : HalfTurnPath) (t : I) :
    (γ.1 t).toCircle = Circle.exp (γ.lift t) :=
  (congrFun (Circle.isCoveringMap_exp.liftPath_lifts γ.circlePath 0 γ.circlePath_zero) t).symm

theorem HalfTurnPath.eq_rot (γ : HalfTurnPath) (t : I) : γ.1 t = O2.rot (γ.lift t) :=
  O2.eq_rot (γ.det_apply t) (γ.toCircle_apply t)

theorem HalfTurnPath.exists_lift_one (γ : HalfTurnPath) : ∃ k : ℤ, γ.lift 1 = k * Real.pi := by
  obtain ⟨-, h1⟩ := (O2.toCircle_eq_exp_iff _ _).1 (γ.toCircle_apply 1)
  rw [γ.2.2.2, eq_comm, Real.sin_eq_zero_iff] at h1
  obtain ⟨k, hk⟩ := h1
  exact ⟨k, hk.symm⟩

/-- **The number of half turns** `k` of a path from `e` to `O(1) × O(1)` in `O(2)`: its lift
to `ℝ` ends at `kπ`. -/
def HalfTurnPath.halfTurns (γ : HalfTurnPath) : ℤ := γ.exists_lift_one.choose

theorem HalfTurnPath.lift_one (γ : HalfTurnPath) : γ.lift 1 = γ.halfTurns * Real.pi :=
  γ.exists_lift_one.choose_spec

theorem HalfTurnPath.halfTurns_eq_of_lift_one {γ : HalfTurnPath} {k : ℤ}
    (h : γ.lift 1 = k * Real.pi) : γ.halfTurns = k := by
  have := γ.lift_one.symm.trans h
  exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero this

theorem HalfTurnPath.lift_eq {γ : HalfTurnPath} {L : C(I, ℝ)}
    (h : ∀ t, (γ.1 t).toCircle = Circle.exp (L t)) (h0 : L 0 = 0) : γ.lift = L := by
  refine ((Circle.isCoveringMap_exp.eq_liftPath_iff' γ.circlePath_zero).2
    ⟨funext fun t => (h t).symm, h0⟩).symm

/-- **The number of half turns is a homotopy invariant** (the end point moving in
`O(1) × O(1)`). -/
theorem HalfTurnPath.halfTurns_eq_of_joined {γ γ' : HalfTurnPath} (h : Joined γ γ') :
    γ.halfTurns = γ'.halfTurns := by
  obtain ⟨ρ⟩ := h
  have hρ : Continuous fun u : I => (ρ u).1 := continuous_subtype_val.comp ρ.continuous
  have hend1 : Continuous fun u : I => (ρ u).1 1 := (continuous_eval_const 1).comp hρ
  have h00 : ∀ u, ((ρ u).1 1).ent 0 0 = (γ.1 1).ent 0 0 := fun u => by
    have := eq_of_continuous_sq_eq_one (f := fun u => ((ρ u).1 1).ent 0 0)
      ((O2.continuous_ent 0 0).comp hend1)
      (fun u => O2.ent00_sq_of_mem (ρ u).2.2) u 0
    rw [this, ρ.source]
  have hend : ∀ u, ((ρ u).1 1).toCircle = (γ.1 1).toCircle := fun u => by
    rw [Circle.ext_iff, Complex.ext_iff, O2.toCircle_re, O2.toCircle_im, O2.toCircle_re,
      O2.toCircle_im, h00, (ρ u).2.2.2, γ.2.2.2]
    exact ⟨rfl, rfl⟩
  have hF : Continuous fun p : I × I => ((ρ p.1).1 p.2).toCircle :=
    O2.continuous_toCircle.comp (continuous_eval.comp
      ((hρ.comp continuous_fst).prodMk continuous_snd))
  let F : ContinuousMap.HomotopyRel γ.circlePath γ'.circlePath {0, 1} :=
    { toFun := fun p => ((ρ p.1).1 p.2).toCircle
      continuous_toFun := hF
      map_zero_left := fun t => by simp [ρ.source, HalfTurnPath.circlePath]
      map_one_left := fun t => by simp [ρ.target, HalfTurnPath.circlePath]
      prop' := fun u t ht => by
        rcases ht with rfl | rfl
        · change ((ρ u).1 0).toCircle = (γ.1 0).toCircle
          rw [(ρ u).2.1, γ.2.1]
        · exact hend u }
  have := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel ⟨F⟩ 0
    γ.circlePath_zero γ'.circlePath_zero
  exact HalfTurnPath.halfTurns_eq_of_lift_one (this.trans γ'.lift_one)

/-- The reflection `diag(1, -1) ∈ O(1) × O(1)`. -/
def O2.refl : O2 :=
  ⟨!![1, 0; 0, -1], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem O2.refl_mem : O2.refl ∈ axisSubgroup := ⟨rfl, rfl⟩

theorem relPathConj_ent00 (s : axisSubgroup) (γ : HalfTurnPath) (t : I) :
    ((relPathConj s γ).1 t).ent 0 0 = (γ.1 t).ent 0 0 := by
  rw [relPathConj_apply]
  simp only [O2.mul_ent, O2.inv_ent, s.2.1]
  linear_combination ((γ.1 t).ent 0 0) * O2.ent00_sq_of_mem s.2

theorem relPathConj_ent10 (s : axisSubgroup) (γ : HalfTurnPath) (t : I) :
    ((relPathConj s γ).1 t).ent 1 0 = (s : O2).ent 0 0 * (s : O2).ent 1 1 * (γ.1 t).ent 1 0 := by
  rw [relPathConj_apply]
  simp only [O2.mul_ent, O2.inv_ent, s.2.1, s.2.2]
  ring

theorem axisSubgroup.ent_mul_ent (s : axisSubgroup) :
    (s : O2).ent 0 0 * (s : O2).ent 1 1 = 1 ∨ (s : O2).ent 0 0 * (s : O2).ent 1 1 = -1 := by
  have h : ((s : O2).ent 0 0 * (s : O2).ent 1 1 - 1) *
      ((s : O2).ent 0 0 * (s : O2).ent 1 1 + 1) = 0 := by
    linear_combination (s : O2).ent 1 1 ^ 2 * O2.ent00_sq_of_mem s.2 + O2.ent11_sq_of_mem s.2
  rcases mul_eq_zero.1 h with h' | h'
  · left
    linarith
  · right
    linarith

/-- **Conjugation by `s = diag(a, b)` multiplies the lift by `ab = ±1`.** -/
theorem HalfTurnPath.lift_conj (s : axisSubgroup) (γ : HalfTurnPath) (t : I) :
    HalfTurnPath.lift (relPathConj s γ) t =
      (s : O2).ent 0 0 * (s : O2).ent 1 1 * HalfTurnPath.lift γ t := by
  let L : C(I, ℝ) := ⟨fun t => (s : O2).ent 0 0 * (s : O2).ent 1 1 * γ.lift t, by fun_prop⟩
  have hL : HalfTurnPath.lift (relPathConj s γ) = L := by
    refine HalfTurnPath.lift_eq (fun t => ?_) (by simp [L, HalfTurnPath.lift_zero])
    obtain ⟨h0, h1⟩ := (O2.toCircle_eq_exp_iff _ _).1 (γ.toCircle_apply t)
    rw [O2.toCircle_eq_exp_iff, relPathConj_ent00, relPathConj_ent10, h0, h1]
    change Real.cos (γ.lift t) = Real.cos ((s : O2).ent 0 0 * (s : O2).ent 1 1 * γ.lift t) ∧
      _ = Real.sin ((s : O2).ent 0 0 * (s : O2).ent 1 1 * γ.lift t)
    rcases axisSubgroup.ent_mul_ent s with h | h <;> rw [h] <;> simp
  rw [hL]
  rfl

theorem HalfTurnPath.halfTurns_conj (s : axisSubgroup) (γ : HalfTurnPath) :
    HalfTurnPath.halfTurns (relPathConj s γ) = HalfTurnPath.halfTurns γ ∨
      HalfTurnPath.halfTurns (relPathConj s γ) = -HalfTurnPath.halfTurns γ := by
  have h := HalfTurnPath.lift_conj s γ 1
  rw [γ.lift_one] at h
  rcases axisSubgroup.ent_mul_ent s with h' | h' <;> rw [h'] at h
  · left
    exact HalfTurnPath.halfTurns_eq_of_lift_one (by rw [h, one_mul])
  · right
    exact HalfTurnPath.halfTurns_eq_of_lift_one (by rw [h]; push_cast; ring)

theorem HalfTurnPath.halfTurns_conj_refl (γ : HalfTurnPath) :
    HalfTurnPath.halfTurns (relPathConj ⟨O2.refl, O2.refl_mem⟩ γ) = -HalfTurnPath.halfTurns γ := by
  have h := HalfTurnPath.lift_conj ⟨O2.refl, O2.refl_mem⟩ γ 1
  rw [γ.lift_one] at h
  refine HalfTurnPath.halfTurns_eq_of_lift_one ?_
  rw [h]
  change 1 * (-1) * _ = _
  push_cast
  ring

/-- **The standard path `t ↦ R(kπt)`**, going `k/2` times around `SO(2)`. -/
def halfTurnPath (k : ℤ) : HalfTurnPath :=
  ⟨⟨fun t => O2.rot (k * Real.pi * t), O2.continuous_rot.comp (by fun_prop)⟩, by
    refine ⟨?_, ?_⟩
    · change O2.rot (k * Real.pi * ((0 : I) : ℝ)) = 1
      rw [Icc.coe_zero, mul_zero, O2.rot_zero]
    · change O2.rot (k * Real.pi * ((1 : I) : ℝ)) ∈ axisSubgroup
      rw [Icc.coe_one, mul_one]
      exact O2.rot_int_mul_pi_mem k⟩

theorem halfTurnPath_apply (k : ℤ) (t : I) : (halfTurnPath k).1 t = O2.rot (k * Real.pi * t) :=
  rfl

/-- **`t ↦ R(kπt)` makes `k` half turns.** -/
theorem halfTurns_halfTurnPath (k : ℤ) : (halfTurnPath k).halfTurns = k := by
  let L : C(I, ℝ) := ⟨fun t => k * Real.pi * t, by fun_prop⟩
  have hL : (halfTurnPath k).lift = L :=
    HalfTurnPath.lift_eq (fun t => O2.toCircle_rot _) (by simp [L])
  refine HalfTurnPath.halfTurns_eq_of_lift_one ?_
  rw [hL]
  simp [L]

/-- **A path making `k` half turns is homotopic to `t ↦ R(kπt)`**, through paths from `e` to
`O(1) × O(1)`. -/
theorem HalfTurnPath.joined_halfTurnPath (γ : HalfTurnPath) :
    Joined γ (halfTurnPath γ.halfTurns) := by
  set k := γ.halfTurns
  let F : C(I × I, O2) :=
    ⟨fun p => O2.rot ((1 - p.1) * γ.lift p.2 + p.1 * (k * Real.pi * p.2)),
      O2.continuous_rot.comp (by fun_prop)⟩
  have hmem : ∀ u, ContinuousMap.curry F u ∈ relPathSpace O2 axisSubgroup := fun u => by
    refine ⟨?_, ?_⟩
    · change O2.rot ((1 - u) * γ.lift 0 + u * (k * Real.pi * ((0 : I) : ℝ))) = 1
      rw [HalfTurnPath.lift_zero, Icc.coe_zero]
      simp [O2.rot_zero]
    · change O2.rot ((1 - u) * γ.lift 1 + u * (k * Real.pi * ((1 : I) : ℝ))) ∈ axisSubgroup
      rw [HalfTurnPath.lift_one, Icc.coe_one,
        show (1 - (u : ℝ)) * (k * Real.pi) + u * (k * Real.pi * 1) = k * Real.pi by ring]
      exact O2.rot_int_mul_pi_mem k
  refine ⟨⟨⟨fun u => ⟨ContinuousMap.curry F u, hmem u⟩,
    (ContinuousMap.curry F).continuous.subtype_mk _⟩, ?_, ?_⟩⟩
  · refine Subtype.ext (ContinuousMap.ext fun t => ?_)
    change O2.rot ((1 - ((0 : I) : ℝ)) * γ.lift t + ((0 : I) : ℝ) * (k * Real.pi * t)) = γ.1 t
    rw [Icc.coe_zero, γ.eq_rot t]
    simp
  · refine Subtype.ext (ContinuousMap.ext fun t => ?_)
    change O2.rot ((1 - ((1 : I) : ℝ)) * γ.lift t + ((1 : I) : ℝ) * (k * Real.pi * t)) =
      O2.rot (k * Real.pi * t)
    rw [Icc.coe_one]
    simp

end HalfTurns

/-! ### `π₁(O(2), O(1) × O(1), e)/ℤ₂ ≅ ℤ₊` -/

section Classes

/-- The number of half turns of a class in `π₁(O(2), O(1) × O(1), e)`. -/
def RelPathClass.halfTurns : RelPathClass O2 axisSubgroup → ℤ :=
  Quotient.lift HalfTurnPath.halfTurns fun _ _ h => HalfTurnPath.halfTurns_eq_of_joined h

theorem RelPathClass.halfTurns_mk (γ : HalfTurnPath) :
    (RelPathClass.mk γ).halfTurns = (HalfTurnPath.halfTurns γ) :=
  rfl

/-- **The number of half turns classifies `π₁(O(2), O(1) × O(1), e)`**: it is a bijection onto
`ℤ`. -/
theorem RelPathClass.halfTurns_bijective : Function.Bijective RelPathClass.halfTurns := by
  refine ⟨fun c c' h => ?_, fun k => ⟨RelPathClass.mk (halfTurnPath k), halfTurns_halfTurnPath k⟩⟩
  induction c using Quotient.inductionOn with | h γ => ?_
  induction c' using Quotient.inductionOn with | h γ' => ?_
  change (HalfTurnPath.halfTurns γ) = (HalfTurnPath.halfTurns γ') at h
  refine Quotient.sound (((HalfTurnPath.joined_halfTurnPath γ).trans ?_).trans
    (HalfTurnPath.joined_halfTurnPath γ').symm)
  rw [h]

theorem RelPathClass.natAbs_halfTurns_smul (s : axisSubgroup)
    (c : RelPathClass O2 axisSubgroup) : (s • c).halfTurns.natAbs = c.halfTurns.natAbs := by
  induction c using Quotient.inductionOn with | h γ => ?_
  change (HalfTurnPath.halfTurns (relPathConj s γ)).natAbs =
    (HalfTurnPath.halfTurns γ).natAbs
  rcases HalfTurnPath.halfTurns_conj s γ with h | h <;> rw [h]
  exact Int.natAbs_neg _

/-- `π₁(O(2), O(1) × O(1), e)` modulo the conjugation action of `O(1) × O(1)`, which acts
through `π₀(O(1) × O(1))`. -/
abbrev HalfTurnClass : Type :=
  MulAction.orbitRel.Quotient axisSubgroup (RelPathClass O2 axisSubgroup)

/-- **`π₁(O(2), O(1) × O(1), e)/ℤ₂ ≅ ℤ₊`** (Bredon, *Introduction to Compact Transformation
Groups*, Example V.7.4 (p. 265)): the class of a path corresponds to the absolute value of its
number of half turns. -/
def halfTurnClassEquiv : HalfTurnClass ≃ ℕ where
  toFun := Quotient.lift (fun c => c.halfTurns.natAbs) fun c c' h => by
    obtain ⟨s, rfl⟩ := h
    exact RelPathClass.natAbs_halfTurns_smul s c'
  invFun k := Quotient.mk _ (RelPathClass.mk (halfTurnPath k))
  left_inv q := by
    induction q using Quotient.inductionOn with | h c => ?_
    induction c using Quotient.inductionOn with | h γ => ?_
    change Quotient.mk _ (RelPathClass.mk (halfTurnPath ((HalfTurnPath.halfTurns γ).natAbs : ℤ))) =
      Quotient.mk _ (RelPathClass.mk γ)
    rcases Int.natAbs_eq (HalfTurnPath.halfTurns γ) with h | h
    · rw [← h]
      exact congrArg _ (Quotient.sound (HalfTurnPath.joined_halfTurnPath γ).symm)
    · let s : axisSubgroup := ⟨O2.refl, O2.refl_mem⟩
      have h' : ((HalfTurnPath.halfTurns γ).natAbs : ℤ) =
          HalfTurnPath.halfTurns (relPathConj s γ) := by
        rw [HalfTurnPath.halfTurns_conj_refl]
        omega
      rw [h']
      have hc : RelPathClass.mk (halfTurnPath (HalfTurnPath.halfTurns (relPathConj s γ))) =
          s • RelPathClass.mk γ := by
        rw [RelPathClass.smul_mk]
        exact Quotient.sound (HalfTurnPath.joined_halfTurnPath (relPathConj s γ)).symm
      rw [hc]
      exact Quotient.sound ⟨s, rfl⟩
  right_inv k := by
    change (halfTurnPath (k : ℤ)).halfTurns.natAbs = k
    rw [halfTurns_halfTurnPath, Int.natAbs_natCast]

theorem halfTurnClassEquiv_symm_apply (k : ℕ) :
    halfTurnClassEquiv.symm k = Quotient.mk _ (RelPathClass.mk (halfTurnPath k)) :=
  rfl

end Classes

end TopComb
