/-
Copyright (c) 2026 The TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.KTheory.Pull

/-!
# Classes of families of projections with arbitrary index sets

The class in `K(X)` of a continuous family of orthogonal projections `P : X → M_ι(ℂ)`, where `ι` is
any finite set. Orthogonal sums of families inside one matrix algebra become sums of classes.

* `TopComb.KTheory.IsProjFamily`, `TopComb.KTheory.familyClass`: families of projections and
  their classes;
* `TopComb.KTheory.familyClass_eq_of_isometry`, `TopComb.KTheory.familyClass_sum`,
  `TopComb.KTheory.familyClass_kronecker`, `TopComb.KTheory.pull_familyClass`: equivalent
  families, orthogonal sums, tensor products and pullbacks.
-/

@[expose] public section

noncomputable section

namespace TopComb.KTheory

open Matrix Finset
open scoped Kronecker

variable {X : Type*} [TopologicalSpace X] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A continuous family of orthogonal projections in `M_ι(ℂ)`. -/
structure IsProjFamily (P : X → Matrix ι ι ℂ) : Prop where
  continuous : Continuous P
  mul_self x : P x * P x = P x
  conjTranspose x : (P x)ᴴ = P x

open Classical in
/-- The class in `K(X)` of a continuous family of orthogonal projections in `M_ι(ℂ)`. -/
def familyClass (P : X → Matrix ι ι ℂ) : K X :=
  if h : IsProjFamily P then
    (Proj.ofReindex (Fintype.equivFin ι) P h.continuous h.mul_self h.conjTranspose).toK
  else 0

theorem isProjFamily_proj {N : ℕ} (P : Proj X N) : IsProjFamily (fun x ↦ P x) :=
  ⟨P.continuous, P.mul_self, P.conjTranspose_eq⟩

variable {P : X → Matrix ι ι ℂ} {Q : X → Matrix κ κ ℂ}

theorem IsProjFamily.mvnEquiv_refl (h : IsProjFamily P) : MvNEquiv P P :=
  .refl_of h.continuous h.mul_self h.conjTranspose

theorem familyClass_eq_toK (h : IsProjFamily P) {N : ℕ} {R : Proj X N} (hR : MvNEquiv P R) :
    familyClass P = R.toK := by
  rw [familyClass, dite_eq_left h]
  exact Proj.toK_eq_of_mvnEquiv ((Proj.mvnEquiv_ofReindex _ _ _ _ _).symm.trans hR)

theorem familyClass_proj {N : ℕ} (P : Proj X N) : familyClass (fun x ↦ P x) = P.toK :=
  familyClass_eq_toK (isProjFamily_proj P) P.mvnEquiv_refl

/-- Every family of projections is equivalent to a family with values in some `M_N(ℂ)`. -/
theorem IsProjFamily.exists_proj (h : IsProjFamily P) : ∃ (N : ℕ) (R : Proj X N),
    MvNEquiv P R ∧ familyClass P = R.toK :=
  ⟨_, _, Proj.mvnEquiv_ofReindex (Fintype.equivFin ι) _ h.continuous h.mul_self h.conjTranspose,
    familyClass_eq_toK h (Proj.mvnEquiv_ofReindex _ _ _ _ _)⟩

theorem familyClass_eq_of_mvnEquiv (hP : IsProjFamily P) (hQ : IsProjFamily Q)
    (h : MvNEquiv P Q) : familyClass P = familyClass Q := by
  obtain ⟨N, R, h1, h2⟩ := hQ.exists_proj
  rw [h2, familyClass_eq_toK hP (h.trans h1)]

/-- Two families `P = vᴴ v` and `Q = v vᴴ` have the same class. -/
theorem familyClass_eq_of_isometry (hP : IsProjFamily P) (hQ : IsProjFamily Q)
    {v : X → Matrix κ ι ℂ} (hv : Continuous v) (h1 : ∀ x, (v x)ᴴ * v x = P x)
    (h2 : ∀ x, v x * (v x)ᴴ = Q x) : familyClass P = familyClass Q :=
  familyClass_eq_of_mvnEquiv hP hQ ⟨hP.mul_self, hQ.mul_self, v, hv, h1, h2⟩

theorem familyClass_reindex (hP : IsProjFamily P) (e : ι ≃ κ) :
    IsProjFamily (fun x ↦ reindex e e (P x)) ∧
      familyClass (fun x ↦ reindex e e (P x)) = familyClass P := by
  have h1 : IsProjFamily (fun x ↦ reindex e e (P x)) :=
    ⟨hP.continuous.matrix_reindex e e, fun x ↦ by simp [reindex_apply, hP.mul_self x],
      fun x ↦ by simp [hP.conjTranspose x]⟩
  exact ⟨h1, (familyClass_eq_of_mvnEquiv hP h1
    (mvnEquiv_reindex hP.continuous hP.mul_self hP.conjTranspose e)).symm⟩

theorem isProjFamily_zero : IsProjFamily (fun _ : X ↦ (0 : Matrix ι ι ℂ)) :=
  ⟨continuous_const, fun _ ↦ by simp, fun _ ↦ by simp⟩

theorem familyClass_zero : familyClass (fun _ : X ↦ (0 : Matrix ι ι ℂ)) = 0 := by
  rw [familyClass_eq_toK isProjFamily_zero (R := Proj.zero X 0), Proj.toK_zero]
  exact ⟨fun _ ↦ by simp, (Proj.zero X 0).mul_self, fun _ ↦ 0, continuous_const, fun _ ↦ by simp,
    fun _ ↦ by simp⟩

theorem familyClass_one [Unique ι] [DecidableEq ι] :
    familyClass (fun _ : X ↦ (1 : Matrix ι ι ℂ)) = 1 := by
  have h : IsProjFamily (fun _ : X ↦ (1 : Matrix ι ι ℂ)) :=
    ⟨continuous_const, fun _ ↦ by simp, fun _ ↦ by simp⟩
  rw [← (familyClass_reindex h (Equiv.ofUnique ι (Fin 1))).2]
  have h1 : (fun x : X ↦ reindex (Equiv.ofUnique ι (Fin 1)) (Equiv.ofUnique ι (Fin 1))
      (1 : Matrix ι ι ℂ)) = fun x ↦ Proj.one X 1 x := by
    funext x
    simp [reindex_apply]
  rw [h1, familyClass_proj, Proj.toK_one, Nat.cast_one]

theorem IsProjFamily.mul_eq_zero_symm {Q : X → Matrix ι ι ℂ} (hP : IsProjFamily P)
    (hQ : IsProjFamily Q) {x : X} (h : P x * Q x = 0) : Q x * P x = 0 := by
  have := congrArg Matrix.conjTranspose h
  rwa [conjTranspose_mul, hP.conjTranspose, hQ.conjTranspose, conjTranspose_zero] at this

theorem IsProjFamily.add {Q : X → Matrix ι ι ℂ} (hP : IsProjFamily P) (hQ : IsProjFamily Q)
    (h : ∀ x, P x * Q x = 0) : IsProjFamily (fun x ↦ P x + Q x) :=
  ⟨hP.continuous.add hQ.continuous, fun x ↦ by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hP.mul_self, hQ.mul_self, h,
      hP.mul_eq_zero_symm hQ (h x), add_zero, zero_add],
    fun x ↦ by rw [conjTranspose_add, hP.conjTranspose, hQ.conjTranspose]⟩

theorem familyClass_add {Q : X → Matrix ι ι ℂ} (hP : IsProjFamily P) (hQ : IsProjFamily Q)
    (h : ∀ x, P x * Q x = 0) :
    familyClass (fun x ↦ P x + Q x) = familyClass P + familyClass Q := by
  obtain ⟨N, R, h1, h2⟩ := hP.exists_proj
  obtain ⟨M, S, h1', h2'⟩ := hQ.exists_proj
  rw [h2, h2', ← Proj.toK_blockSum]
  refine familyClass_eq_toK (hP.add hQ h) (MvNEquiv.trans ?_
    ((h1.fromBlocks h1').trans (Proj.mvnEquiv_fromBlocks R S)))
  refine ⟨(hP.add hQ h).mul_self, fun x ↦ ?_, fun x ↦ fromRows (P x) (Q x),
    continuous_fromRows hP.continuous hQ.continuous, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [fromBlocks_multiply]
    simp [hP.mul_self, hQ.mul_self]
  · rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
    simp [hP.conjTranspose, hQ.conjTranspose, hP.mul_self, hQ.mul_self]
  · rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols]
    simp [hP.conjTranspose, hQ.conjTranspose, hP.mul_self, hQ.mul_self, h,
      hP.mul_eq_zero_symm hQ (h x)]

/-- **Finite orthogonal sums.** -/
theorem familyClass_sum {S : Type*} [DecidableEq S] {u : S → X → Matrix ι ι ℂ}
    (hu : ∀ s, IsProjFamily (u s)) (h : ∀ s t, s ≠ t → ∀ x, u s x * u t x = 0) (T : Finset S) :
    IsProjFamily (fun x ↦ ∑ s ∈ T, u s x) ∧
      familyClass (fun x ↦ ∑ s ∈ T, u s x) = ∑ s ∈ T, familyClass (u s) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨isProjFamily_zero, familyClass_zero⟩
  | insert a T ha ih =>
    simp only [sum_insert ha]
    have h1 (x) : u a x * ∑ s ∈ T, u s x = 0 := by
      rw [Matrix.mul_sum]
      exact sum_eq_zero fun s hs ↦ h a s (fun e ↦ ha (e ▸ hs)) x
    exact ⟨(hu a).add ih.1 h1, by rw [familyClass_add (hu a) ih.1 h1, ih.2]⟩

theorem IsProjFamily.kronecker (hP : IsProjFamily P) (hQ : IsProjFamily Q) :
    IsProjFamily (fun x ↦ P x ⊗ₖ Q x) :=
  ⟨MvNEquiv.continuous_kronecker hP.continuous hQ.continuous,
    fun x ↦ by rw [← mul_kronecker_mul, hP.mul_self, hQ.mul_self],
    fun x ↦ by rw [conjTranspose_kronecker, hP.conjTranspose, hQ.conjTranspose]⟩

theorem familyClass_kronecker (hP : IsProjFamily P) (hQ : IsProjFamily Q) :
    familyClass (fun x ↦ P x ⊗ₖ Q x) = familyClass P * familyClass Q := by
  obtain ⟨N, R, h1, h2⟩ := hP.exists_proj
  obtain ⟨M, S, h1', h2'⟩ := hQ.exists_proj
  rw [h2, h2', ← Proj.toK_kron]
  exact familyClass_eq_toK (hP.kronecker hQ)
    ((h1.kronecker h1').trans (Proj.mvnEquiv_kronecker R S))

/-- The product of two commuting families of projections. -/
theorem IsProjFamily.mul {Q : X → Matrix ι ι ℂ} (hP : IsProjFamily P) (hQ : IsProjFamily Q)
    (h : ∀ x, P x * Q x = Q x * P x) : IsProjFamily (fun x ↦ P x * Q x) :=
  ⟨hP.continuous.matrix_mul hQ.continuous, fun x ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Q x), ← h, Matrix.mul_assoc, hQ.mul_self,
      ← Matrix.mul_assoc, hP.mul_self],
    fun x ↦ by rw [conjTranspose_mul, hP.conjTranspose, hQ.conjTranspose, h]⟩

theorem IsProjFamily.comp {Y : Type*} [TopologicalSpace Y] (hP : IsProjFamily P) (f : C(Y, X)) :
    IsProjFamily (fun y ↦ P (f y)) :=
  ⟨hP.continuous.comp f.continuous, fun _ ↦ hP.mul_self _, fun _ ↦ hP.conjTranspose _⟩

theorem pull_familyClass {Y : Type*} [TopologicalSpace Y] (hP : IsProjFamily P) (f : C(Y, X)) :
    pull f (familyClass P) = familyClass (fun y ↦ P (f y)) := by
  rw [familyClass, dite_eq_left hP, pull_toK]
  exact (familyClass_eq_toK (hP.comp f) (Proj.mvnEquiv_ofReindex _ _ (hP.comp f).continuous
    (hP.comp f).mul_self (hP.comp f).conjTranspose)).symm

end TopComb.KTheory
