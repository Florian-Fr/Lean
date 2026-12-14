module

public import TopComb.KTheory.Projection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Matrix.Block

@[expose] public section

/-!
# Continuous families of idempotent matrices

Clutching constructions (Atiyah, *K-Theory*, §2.2; Atiyah–Bott 1964) produce continuous families
of idempotent matrices rather than of orthogonal projections. This module sets up such families,
indexed by arbitrary finite types, and the relations between them that are invisible to
K-theory.

* `TopComb.KTheory.IdemFamily Z ι`: continuous families `e : Z → M_ι(ℂ)` with `e z * e z = e z`;
  block sums `IdemFamily.blockDiag`, restriction `IdemFamily.comp`;
* `IdemFamily.Homotopic`: homotopy through idempotent families;
* `IdemFamily.Equivalent`: algebraic equivalence (`e' = a b`, `e = b a` with continuous `a`, `b`),
  for instance similarity `e' = U e U⁻¹` (`IdemFamily.equivalent_of_similar`);
* `IdemFamily.blockDiag_zero_homotopic_of_equivalent`: algebraically equivalent families become
  homotopic after adding zero blocks (the path
  `[[cos² e, cos sin b], [cos sin a, sin² e']]`);
* `IdemFamily.SameClass`: equality under every additive invariant of idempotent families
  (homotopy invariant, additive on block sums, zero on zero families); algebraically equivalent
  and homotopic families have the same class (`IdemFamily.Equivalent.sameClass`);
* `IdemFamily.kaplansky`: the orthogonal projection with the same range,
  `e eᴴ (1 + (e - eᴴ)(eᴴ - e))⁻¹` (Kaplansky's formula), continuous in `e`, algebraically
  equivalent to `e` and equal to `e` when `e` is self-adjoint.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix

section Inverse

variable {Z : Type*} [TopologicalSpace Z] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The pointwise inverse of a continuous family of invertible matrices is continuous. -/
theorem continuous_matrix_inv_of_det_ne_zero {V : Z → Matrix ι ι ℂ} (hV : Continuous V)
    (h : ∀ z, (V z).det ≠ 0) : Continuous fun z => (V z)⁻¹ := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  have h1 : ContinuousAt Ring.inverse (V z).det :=
    NormedRing.inverse_continuousAt (Units.mk0 _ (h z))
  exact (continuousAt_matrix_inv _ h1).comp hV.continuousAt

/-- The pointwise inverse of a continuous family of invertible matrices. -/
def invFamily (V : C(Z, Matrix ι ι ℂ)) (h : ∀ z, (V z).det ≠ 0) : C(Z, Matrix ι ι ℂ) :=
  ⟨fun z => (V z)⁻¹, continuous_matrix_inv_of_det_ne_zero V.continuous h⟩

@[simp]
theorem invFamily_apply (V : C(Z, Matrix ι ι ℂ)) (h : ∀ z, (V z).det ≠ 0) (z : Z) :
    invFamily V h z = (V z)⁻¹ := rfl

theorem mul_inv_of_det_ne_zero {A : Matrix ι ι ℂ} (h : A.det ≠ 0) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 h)

theorem inv_mul_of_det_ne_zero {A : Matrix ι ι ℂ} (h : A.det ≠ 0) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 h)

theorem det_ne_zero_of_mul_eq_one {A B : Matrix ι ι ℂ} (h : A * B = 1) : A.det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

end Inverse

/-- A continuous family of idempotent complex matrices indexed by a finite type. -/
structure IdemFamily (Z : Type*) [TopologicalSpace Z] (ι : Type) [Fintype ι] [DecidableEq ι]
    where
  /-- The family of matrices. -/
  toFun : C(Z, Matrix ι ι ℂ)
  mul_self : ∀ z, toFun z * toFun z = toFun z

namespace IdemFamily

variable {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
variable {ι κ μ ν : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]

instance : CoeFun (IdemFamily Z ι) fun _ => Z → Matrix ι ι ℂ := ⟨fun e => e.toFun⟩

@[ext]
theorem ext {e f : IdemFamily Z ι} (h : ∀ z, e z = f z) : e = f := by
  cases e; cases f; congr; ext1 z; exact h z

theorem continuous (e : IdemFamily Z ι) : Continuous fun z => e z := e.toFun.continuous

@[simp]
theorem mul_self' (e : IdemFamily Z ι) (z : Z) : e z * e z = e z := e.mul_self z

/-- The zero family. -/
protected def zero (Z : Type*) [TopologicalSpace Z] (ι : Type) [Fintype ι] [DecidableEq ι] :
    IdemFamily Z ι :=
  ⟨ContinuousMap.const Z 0, fun _ => by simp⟩

@[simp]
theorem zero_apply (z : Z) : IdemFamily.zero Z ι z = 0 := rfl

/-- The identity family, the trivial bundle with fibre `ℂ^ι`. -/
protected def one (Z : Type*) [TopologicalSpace Z] (ι : Type) [Fintype ι] [DecidableEq ι] :
    IdemFamily Z ι :=
  ⟨ContinuousMap.const Z 1, fun _ => by simp⟩

@[simp]
theorem one_apply (z : Z) : IdemFamily.one Z ι z = 1 := rfl

/-- The block sum `diag(e, f)`. -/
def blockDiag (e : IdemFamily Z ι) (f : IdemFamily Z κ) : IdemFamily Z (ι ⊕ κ) :=
  ⟨⟨fun z => fromBlocks (e z) 0 0 (f z),
      Continuous.matrix_fromBlocks e.continuous continuous_const continuous_const f.continuous⟩,
    fun z => by simp [fromBlocks_multiply]⟩

@[simp]
theorem blockDiag_apply (e : IdemFamily Z ι) (f : IdemFamily Z κ) (z : Z) :
    e.blockDiag f z = fromBlocks (e z) 0 0 (f z) := rfl

/-- Restriction (pullback) along a continuous map. -/
def comp (e : IdemFamily Z ι) (g : C(Y, Z)) : IdemFamily Y ι :=
  ⟨e.toFun.comp g, fun y => e.mul_self (g y)⟩

@[simp]
theorem comp_apply (e : IdemFamily Z ι) (g : C(Y, Z)) (y : Y) : e.comp g y = e (g y) := rfl

/-- An idempotent family built from a continuous map with idempotent values. -/
def mk' (f : C(Z, Matrix ι ι ℂ)) (h : ∀ z, f z * f z = f z) : IdemFamily Z ι := ⟨f, h⟩

@[simp]
theorem mk'_apply (f : C(Z, Matrix ι ι ℂ)) (h : ∀ z, f z * f z = f z) (z : Z) :
    mk' f h z = f z := rfl

/-! ### Homotopy -/

/-- Two idempotent families are homotopic if they are joined by an idempotent family on
`[0, 1] × Z`. -/
def Homotopic (e e' : IdemFamily Z ι) : Prop :=
  ∃ H : IdemFamily (unitInterval × Z) ι, (∀ z, H (0, z) = e z) ∧ ∀ z, H (1, z) = e' z

theorem Homotopic.refl (e : IdemFamily Z ι) : e.Homotopic e :=
  ⟨e.comp ⟨Prod.snd, continuous_snd⟩, fun _ => rfl, fun _ => rfl⟩

theorem Homotopic.symm {e e' : IdemFamily Z ι} (h : e.Homotopic e') : e'.Homotopic e := by
  obtain ⟨H, h0, h1⟩ := h
  refine ⟨H.comp ⟨fun p => (unitInterval.symm p.1, p.2), by fun_prop⟩, fun z => ?_, fun z => ?_⟩
  · simpa using h1 z
  · simpa using h0 z

/-! ### Algebraic equivalence -/

/-- Algebraic equivalence of idempotent families: `e' = a b` and `e = b a` for continuous `a`,
`b`. The ranges of `e` and `e'` are then isomorphic vector bundles. -/
def Equivalent (e : IdemFamily Z ι) (e' : IdemFamily Z κ) : Prop :=
  ∃ (a : C(Z, Matrix κ ι ℂ)) (b : C(Z, Matrix ι κ ℂ)), ∀ z, a z * b z = e' z ∧ b z * a z = e z

theorem Equivalent.refl (e : IdemFamily Z ι) : e.Equivalent e :=
  ⟨e.toFun, e.toFun, fun z => ⟨e.mul_self z, e.mul_self z⟩⟩

theorem Equivalent.symm {e : IdemFamily Z ι} {e' : IdemFamily Z κ} (h : e.Equivalent e') :
    e'.Equivalent e := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨b, a, fun z => (h z).symm⟩

theorem Equivalent.trans {e : IdemFamily Z ι} {e' : IdemFamily Z κ} {e'' : IdemFamily Z μ}
    (h : e.Equivalent e') (h' : e'.Equivalent e'') : e.Equivalent e'' := by
  obtain ⟨a, b, h⟩ := h
  obtain ⟨a', b', h'⟩ := h'
  refine ⟨⟨fun z => a' z * a z, by fun_prop⟩, ⟨fun z => b z * b' z, by fun_prop⟩,
    fun z => ⟨?_, ?_⟩⟩
  · simp only [ContinuousMap.coe_mk]
    calc a' z * a z * (b z * b' z) = a' z * (a z * b z) * b' z := by
          simp only [Matrix.mul_assoc]
      _ = a' z * b' z * (a' z * b' z) := by
          rw [(h z).1, ← (h' z).2]; simp only [Matrix.mul_assoc]
      _ = e'' z := by rw [(h' z).1, e''.mul_self]
  · simp only [ContinuousMap.coe_mk]
    calc b z * b' z * (a' z * a z) = b z * (b' z * a' z) * a z := by
          simp only [Matrix.mul_assoc]
      _ = b z * a z * (b z * a z) := by
          rw [(h' z).2, ← (h z).1]; simp only [Matrix.mul_assoc]
      _ = e z := by rw [(h z).2, e.mul_self]

/-- Normalized witnesses of an algebraic equivalence: `a = e' a e` and `b = e b e'`. -/
theorem Equivalent.exists_normalized {e : IdemFamily Z ι} {e' : IdemFamily Z κ}
    (h : e.Equivalent e') :
    ∃ (a : C(Z, Matrix κ ι ℂ)) (b : C(Z, Matrix ι κ ℂ)), ∀ z, a z * b z = e' z ∧
      b z * a z = e z ∧ e' z * a z = a z ∧ a z * e z = a z ∧ e z * b z = b z ∧
      b z * e' z = b z := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨⟨fun z => a z * b z * a z, by fun_prop⟩, ⟨fun z => b z * a z * b z, by fun_prop⟩,
    fun z => ?_⟩
  simp only [ContinuousMap.coe_mk]
  have h1 := (h z).1
  have h2 := (h z).2
  -- `a b a = e' a = a e` and `b a b = e b = b e'`
  have ha1 : a z * b z * a z = e' z * a z := by rw [h1]
  have ha2 : a z * b z * a z = a z * e z := by rw [Matrix.mul_assoc, h2]
  have hb1 : b z * a z * b z = e z * b z := by rw [h2]
  have hb2 : b z * a z * b z = b z * e' z := by rw [Matrix.mul_assoc, h1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha1, hb2, Matrix.mul_assoc, ← Matrix.mul_assoc (a z), h1, e'.mul_self, e'.mul_self]
  · rw [hb1, ha2, Matrix.mul_assoc, ← Matrix.mul_assoc (b z), h2, e.mul_self, e.mul_self]
  · rw [ha1, ← Matrix.mul_assoc, e'.mul_self]
  · rw [ha2, Matrix.mul_assoc, e.mul_self]
  · rw [hb1, ← Matrix.mul_assoc, e.mul_self]
  · rw [hb2, Matrix.mul_assoc, e'.mul_self]

/-- Similar families are algebraically equivalent. -/
theorem equivalent_of_similar (e : IdemFamily Z ι) (e' : IdemFamily Z ι) (U : C(Z, Matrix ι ι ℂ))
    (hU : ∀ z, (U z).det ≠ 0) (h : ∀ z, e' z = U z * e z * (U z)⁻¹) : e.Equivalent e' := by
  refine ⟨⟨fun z => U z * e z, by fun_prop⟩,
    ⟨fun z => e z * (U z)⁻¹, (e.continuous).matrix_mul (invFamily U hU).continuous⟩,
    fun z => ⟨?_, ?_⟩⟩
  · simp only [ContinuousMap.coe_mk, h z]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (e z), e.mul_self, ← Matrix.mul_assoc]
  · simp only [ContinuousMap.coe_mk]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (U z), inv_mul_of_det_ne_zero (hU z),
      Matrix.one_mul, e.mul_self]

theorem real_smul_add_smul_eq {m n : Type*} (x y w : ℝ) (A : Matrix m n ℂ) (h : x + y = w) :
    x • A + y • A = w • A := by rw [← add_smul, h]

/-- The path `[[c² e, c s b], [c s a, s² e']]`, `c = cos (π t / 2)`, `s = sin (π t / 2)`, joining
`diag(e, 0)` to `diag(0, e')` when `a b = e'`, `b a = e` (normalized). -/
def equivPath (e : IdemFamily Z ι) (e' : IdemFamily Z κ) (a : C(Z, Matrix κ ι ℂ))
    (b : C(Z, Matrix ι κ ℂ))
    (h : ∀ z, a z * b z = e' z ∧ b z * a z = e z ∧ e' z * a z = a z ∧ a z * e z = a z ∧
      e z * b z = b z ∧ b z * e' z = b z) :
    IdemFamily (unitInterval × Z) (ι ⊕ κ) := by
  refine ⟨⟨fun p => fromBlocks
      ((Real.cos (Real.pi * p.1 / 2) ^ 2) • e p.2)
      ((Real.cos (Real.pi * p.1 / 2) * Real.sin (Real.pi * p.1 / 2)) • b p.2)
      ((Real.cos (Real.pi * p.1 / 2) * Real.sin (Real.pi * p.1 / 2)) • a p.2)
      ((Real.sin (Real.pi * p.1 / 2) ^ 2) • e' p.2), ?_⟩, ?_⟩
  · have hc : Continuous fun p : unitInterval × Z => Real.cos (Real.pi * p.1 / 2) := by fun_prop
    have hs : Continuous fun p : unitInterval × Z => Real.sin (Real.pi * p.1 / 2) := by fun_prop
    exact Continuous.matrix_fromBlocks ((hc.pow 2).smul (e.continuous.comp continuous_snd))
      ((hc.mul hs).smul (b.continuous.comp continuous_snd))
      ((hc.mul hs).smul (a.continuous.comp continuous_snd))
      ((hs.pow 2).smul (e'.continuous.comp continuous_snd))
  · intro p
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h p.2
    simp only [ContinuousMap.coe_mk]
    set c := Real.cos (Real.pi * p.1 / 2)
    set s := Real.sin (Real.pi * p.1 / 2)
    have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have he := e.mul_self p.2
    have he' := e'.mul_self p.2
    simp only [fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [he, he', h1, h2, h5, h6, h3, h4]
    congr 1
    · exact real_smul_add_smul_eq _ _ _ _ (by linear_combination c ^ 2 * hcs)
    · exact real_smul_add_smul_eq _ _ _ _ (by linear_combination c * s * hcs)
    · exact real_smul_add_smul_eq _ _ _ _ (by linear_combination c * s * hcs)
    · exact real_smul_add_smul_eq _ _ _ _ (by linear_combination s ^ 2 * hcs)

/-- Algebraically equivalent families are homotopic after adding zero blocks:
`diag(e, 0) ≃ diag(0, e')`. -/
theorem blockDiag_zero_homotopic_of_equivalent {e : IdemFamily Z ι} {e' : IdemFamily Z κ}
    (h : e.Equivalent e') :
    (e.blockDiag (IdemFamily.zero Z κ)).Homotopic ((IdemFamily.zero Z ι).blockDiag e') := by
  obtain ⟨a, b, hab⟩ := h.exists_normalized
  refine ⟨equivPath e e' a b hab, fun z => ?_, fun z => ?_⟩
  · simp [equivPath]
  · simp [equivPath]

/-! ### Additive invariants -/

/-- An additive invariant of idempotent families on `Z` with values in a commutative monoid:
homotopy invariant, additive on block sums and zero on zero families. The K-theory class is
the universal example. -/
structure IsAddInvariant {M : Type} [AddCommMonoid M]
    (φ : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], IdemFamily Z ι → M) : Prop where
  homotopic : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {e e' : IdemFamily Z ι},
    e.Homotopic e' → φ e = φ e'
  blockDiag : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : IdemFamily Z ι) (f : IdemFamily Z κ), φ (e.blockDiag f) = φ e + φ f
  zero : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], φ (IdemFamily.zero Z ι) = 0

/-- Two idempotent families have the same class if every additive invariant agrees on them. -/
def SameClass (e : IdemFamily Z ι) (e' : IdemFamily Z κ) : Prop :=
  ∀ (M : Type) [AddCommMonoid M]
    (φ : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], IdemFamily Z ι → M),
    IsAddInvariant φ → φ e = φ e'

theorem SameClass.refl (e : IdemFamily Z ι) : e.SameClass e := fun _ _ _ _ => rfl

theorem SameClass.symm {e : IdemFamily Z ι} {e' : IdemFamily Z κ} (h : e.SameClass e') :
    e'.SameClass e := fun M _ φ hφ => (h M φ hφ).symm

theorem SameClass.trans {e : IdemFamily Z ι} {e' : IdemFamily Z κ} {e'' : IdemFamily Z μ}
    (h : e.SameClass e') (h' : e'.SameClass e'') : e.SameClass e'' :=
  fun M _ φ hφ => (h M φ hφ).trans (h' M φ hφ)

theorem Homotopic.sameClass {e e' : IdemFamily Z ι} (h : e.Homotopic e') : e.SameClass e' :=
  fun _ _ _ hφ => hφ.homotopic h

theorem SameClass.blockDiag {e : IdemFamily Z ι} {e' : IdemFamily Z κ} {f : IdemFamily Z μ}
    {f' : IdemFamily Z ν} (h : e.SameClass e') (h' : f.SameClass f') :
    (e.blockDiag f).SameClass (e'.blockDiag f') := fun M _ φ hφ => by
  rw [hφ.blockDiag, hφ.blockDiag, h M φ hφ, h' M φ hφ]

theorem sameClass_blockDiag_zero (e : IdemFamily Z ι) :
    (e.blockDiag (IdemFamily.zero Z κ)).SameClass e := fun _ _ _ hφ => by
  rw [hφ.blockDiag, hφ.zero, add_zero]

theorem sameClass_zero_blockDiag (e : IdemFamily Z ι) :
    ((IdemFamily.zero Z κ).blockDiag e).SameClass e := fun _ _ _ hφ => by
  rw [hφ.blockDiag, hφ.zero, zero_add]

theorem sameClass_blockDiag_comm (e : IdemFamily Z ι) (f : IdemFamily Z κ) :
    (e.blockDiag f).SameClass (f.blockDiag e) := fun _ _ _ hφ => by
  rw [hφ.blockDiag, hφ.blockDiag, add_comm]

theorem sameClass_blockDiag_assoc (e : IdemFamily Z ι) (f : IdemFamily Z κ)
    (g : IdemFamily Z μ) :
    ((e.blockDiag f).blockDiag g).SameClass (e.blockDiag (f.blockDiag g)) :=
  fun _ _ _ hφ => by rw [hφ.blockDiag, hφ.blockDiag, hφ.blockDiag, hφ.blockDiag, add_assoc]

/-- Algebraically equivalent families have the same class. -/
theorem Equivalent.sameClass {e : IdemFamily Z ι} {e' : IdemFamily Z κ} (h : e.Equivalent e') :
    e.SameClass e' :=
  (sameClass_blockDiag_zero (κ := κ) e).symm.trans <|
    (blockDiag_zero_homotopic_of_equivalent h).sameClass.trans (sameClass_zero_blockDiag e')

/-! ### Kaplansky's projection -/

open scoped ComplexOrder in
theorem det_one_add_mul_conjTranspose_ne_zero (M : Matrix ι ι ℂ) : (1 + M * Mᴴ).det ≠ 0 := by
  have hpos : (1 + M * Mᴴ).PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose M)
  exact isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 hpos.isUnit)

/-- The positive invertible matrix `w = 1 + (e - eᴴ)(eᴴ - e)` of Kaplansky's formula. -/
def kapW (e : Matrix ι ι ℂ) : Matrix ι ι ℂ := 1 + (e - eᴴ) * (e - eᴴ)ᴴ

theorem kapW_det_ne_zero (e : Matrix ι ι ℂ) : (kapW e).det ≠ 0 :=
  det_one_add_mul_conjTranspose_ne_zero _

private theorem commute_inv_of_commute {A w : Matrix ι ι ℂ} (hw : w.det ≠ 0)
    (h : A * w = w * A) : A * w⁻¹ = w⁻¹ * A := by
  calc A * w⁻¹ = w⁻¹ * (w * A) * w⁻¹ := by
        rw [← Matrix.mul_assoc, inv_mul_of_det_ne_zero hw, Matrix.one_mul]
    _ = w⁻¹ * A := by
        rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, mul_inv_of_det_ne_zero hw, Matrix.mul_one]

/-- Kaplansky's formula: the orthogonal projection `e eᴴ w⁻¹` onto the range of an idempotent
matrix `e`. -/
def kapProj (e : Matrix ι ι ℂ) : Matrix ι ι ℂ := e * eᴴ * (kapW e)⁻¹

section Kaplansky

variable {e : Matrix ι ι ℂ}

private theorem kap_aux (he : e * e = e) :
    e * eᴴ * kapW e = (e * eᴴ) * (e * eᴴ) ∧ kapW e * (e * eᴴ) = (e * eᴴ) * (e * eᴴ) ∧
      e * kapW e = e * eᴴ * e ∧ kapW e * e = e * eᴴ * e := by
  have he' : eᴴ * eᴴ = eᴴ := by rw [← conjTranspose_mul, he]
  simp only [kapW, conjTranspose_sub, conjTranspose_conjTranspose]
  have ha : ∀ X : Matrix ι ι ℂ, e * (e * X) = e * X := fun X => by
    rw [← Matrix.mul_assoc, he]
  have hb : ∀ X : Matrix ι ι ℂ, eᴴ * (eᴴ * X) = eᴴ * X := fun X => by
    rw [← Matrix.mul_assoc, he']
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc, ha, hb, he, he']
    abel

theorem kapProj_mul_self (he : e * e = e) : kapProj e * kapProj e = kapProj e := by
  obtain ⟨h1, h2, -, -⟩ := kap_aux he
  have hw := kapW_det_ne_zero e
  have hc : e * eᴴ * (kapW e)⁻¹ = (kapW e)⁻¹ * (e * eᴴ) :=
    commute_inv_of_commute hw (h1.trans h2.symm)
  unfold kapProj
  calc e * eᴴ * (kapW e)⁻¹ * (e * eᴴ * (kapW e)⁻¹)
      = e * eᴴ * ((kapW e)⁻¹ * (e * eᴴ)) * (kapW e)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = e * eᴴ * (e * eᴴ * (kapW e)⁻¹) * (kapW e)⁻¹ := by rw [← hc]
    _ = e * eᴴ * (e * eᴴ) * (kapW e)⁻¹ * (kapW e)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = e * eᴴ * (kapW e)⁻¹ := by
        rw [← h1, Matrix.mul_assoc (e * eᴴ) (kapW e), mul_inv_of_det_ne_zero hw,
          Matrix.mul_one]

theorem kapProj_conjTranspose (he : e * e = e) : (kapProj e)ᴴ = kapProj e := by
  obtain ⟨h1, h2, -, -⟩ := kap_aux he
  have hw := kapW_det_ne_zero e
  have hwH : (kapW e)ᴴ = kapW e := by
    simp [kapW, conjTranspose_add, conjTranspose_mul]
  have hc : e * eᴴ * (kapW e)⁻¹ = (kapW e)⁻¹ * (e * eᴴ) :=
    commute_inv_of_commute hw (h1.trans h2.symm)
  unfold kapProj
  rw [conjTranspose_mul, conjTranspose_nonsing_inv, hwH, conjTranspose_mul,
    conjTranspose_conjTranspose, hc]

theorem mul_kapProj (he : e * e = e) : e * kapProj e = kapProj e := by
  unfold kapProj; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he]

theorem kapProj_mul (he : e * e = e) : kapProj e * e = e := by
  obtain ⟨-, -, h3, h4⟩ := kap_aux he
  have hw := kapW_det_ne_zero e
  have hc : e * (kapW e)⁻¹ = (kapW e)⁻¹ * e := commute_inv_of_commute hw (h3.trans h4.symm)
  unfold kapProj
  calc e * eᴴ * (kapW e)⁻¹ * e = e * eᴴ * ((kapW e)⁻¹ * e) := by simp only [Matrix.mul_assoc]
    _ = e * eᴴ * e * (kapW e)⁻¹ := by rw [← hc]; simp only [Matrix.mul_assoc]
    _ = e := by rw [← h3, Matrix.mul_assoc, mul_inv_of_det_ne_zero hw, Matrix.mul_one]

theorem kapProj_eq_self (he : eᴴ = e) : kapProj e = e * e := by
  unfold kapProj kapW; rw [he, sub_self, Matrix.zero_mul, add_zero, inv_one, Matrix.mul_one]

end Kaplansky

/-- The family of orthogonal projections onto the ranges of an idempotent family. -/
def kaplansky (e : IdemFamily Z ι) : IdemFamily Z ι :=
  ⟨⟨fun z => kapProj (e z), by
      unfold kapProj
      exact (by fun_prop : Continuous fun z => e z * (e z)ᴴ).matrix_mul
        (continuous_matrix_inv_of_det_ne_zero (by unfold kapW; fun_prop)
          fun z => kapW_det_ne_zero (e z))⟩,
    fun z => kapProj_mul_self (e.mul_self z)⟩

@[simp]
theorem kaplansky_apply (e : IdemFamily Z ι) (z : Z) : e.kaplansky z = kapProj (e z) := rfl

theorem kaplansky_conjTranspose (e : IdemFamily Z ι) (z : Z) :
    (e.kaplansky z)ᴴ = e.kaplansky z := kapProj_conjTranspose (e.mul_self z)

theorem kaplansky_eq_self (e : IdemFamily Z ι) (he : ∀ z, (e z)ᴴ = e z) : e.kaplansky = e := by
  ext1 z; rw [kaplansky_apply, kapProj_eq_self (he z), e.mul_self]

theorem equivalent_kaplansky (e : IdemFamily Z ι) : e.Equivalent e.kaplansky :=
  ⟨e.toFun, e.kaplansky.toFun, fun z => ⟨mul_kapProj (e.mul_self z), kapProj_mul (e.mul_self z)⟩⟩

theorem Homotopic.kaplansky {e e' : IdemFamily Z ι} (h : e.Homotopic e') :
    e.kaplansky.Homotopic e'.kaplansky := by
  obtain ⟨H, h0, h1⟩ := h
  exact ⟨H.kaplansky, fun z => by simp [h0], fun z => by simp [h1]⟩

end IdemFamily

end TopComb.KTheory
