module

public import TopComb.ChernCharacter.Character
public import TopComb.KTheory.Clutching.Class

/-!
# The bundles of self-adjoint idempotent matrices

A continuous family `e` of self-adjoint idempotent matrices over `X`, indexed by a finite type `ι`,
has a class `[e] ∈ K(X)` and a bundle of subspaces of `ℂ^ι`. We compare both.

* `KTheory.IdemFamily.toBundle`: the bundle of the ranges;
* `KTheory.IdemFamily.hasRank_toBundle`: its rank is the trace of the matrices;
* `KTheory.IdemFamily.chernCharacter_toK`: the Chern character of the class `[e]`;
* `KTheory.IdemFamily.toK_eq_one`: the class of the projections onto the lines spanned by a family
  of unit vectors is one.
-/

@[expose] public section

noncomputable section

open Matrix Module

namespace TopComb.KTheory.IdemFamily

open ComplexProjectionBundle

variable {X ι : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι] (e : IdemFamily X ι)

/-- **The bundle of a family of self-adjoint idempotent matrices.** -/
def toBundle (he : ∀ x, (e x)ᴴ = e x) : ComplexProjectionBundle X (EuclideanSpace ℂ ι) where
  pr := ⟨fun x ↦ matrixOp (e x), continuous_matrixOp.comp e.continuous⟩
  idem x v := by
    change matrixOp (e x) (matrixOp (e x) v) = matrixOp (e x) v
    rw [← matrixOp_mul, e.mul_self]
  symm x v w := by
    change inner ℂ (matrixOp (e x) v) w = inner ℂ v (matrixOp (e x) w)
    rw [inner_matrixOp, he]

theorem toBundle_pr (he : ∀ x, (e x)ᴴ = e x) (x : X) (v : EuclideanSpace ℂ ι) :
    (e.toBundle he).pr x v = matrixOp (e x) v := rfl

/-- The rank of the bundle is the trace of the matrices. -/
theorem hasRank_toBundle (he : ∀ x, (e x)ᴴ = e x) {r : ℕ} (h : ∀ x, (e x).trace = r) :
    (e.toBundle he).HasRank r := fun x ↦ by
  have h₁ := (e.toBundle he).trace_pr x
  have h₂ : ((e.toBundle he).pr x).toLinearMap = Matrix.toLin (PiLp.basisFun 2 ℂ ι)
      (PiLp.basisFun 2 ℂ ι) (e x) := by rw [← toLpLin_eq_toLin]; rfl
  rw [h₂, Matrix.trace_toLin_eq, h] at h₁
  exact_mod_cast h₁.symm

variable (K : Type) [Field K] [CharZero K]

/-- **The Chern character of the class** of a family of self-adjoint idempotent matrices. -/
theorem chernCharacter_toK [ConnectedSpace X] (he : ∀ x, (e x)ᴴ = e x) {r : ℕ}
    (hr : (e.toBundle he).HasRank r) : chernCharacter X K e.toK = hr.character K := by
  let P : Proj X (Fintype.card ι) :=
    .ofReindex (Fintype.equivFin ι) e e.continuous e.mul_self he
  let b := (EuclideanSpace.basisFun ι ℂ).reindex (Fintype.equivFin ι)
  have h₁ : e.toK = P.toK := toK_eq_of_selfAdjoint e he P (Proj.mvnEquiv_ofReindex _ _ _ _ _)
  have h₂ : P = (e.toBundle he).toProj b := Proj.ext fun x ↦ by
    ext i j
    change e x _ _ = LinearMap.toMatrix b.toBasis b.toBasis _ i j
    rw [LinearMap.toMatrix_apply]
    have h₃ : b.toBasis j = EuclideanSpace.single ((Fintype.equivFin ι).symm j) (1 : ℂ) := by
      simp [b]
    rw [h₃]
    change _ = (e x *ᵥ Pi.single ((Fintype.equivFin ι).symm j) (1 : ℂ))
      ((Fintype.equivFin ι).symm i)
    rw [mulVec_single_one]
    rfl
  rw [h₁, h₂, chernCharacter_toProj K _ b hr]

omit K in
/-- The class of the projections onto the lines spanned by a family of unit vectors is one. -/
theorem toK_eq_one [CompactSpace X] (w : C(X, Matrix ι Unit ℂ)) (h : ∀ x, (w x)ᴴ * w x = 1)
    (h' : ∀ x, w x * (w x)ᴴ = e x) : e.toK = 1 := by
  have h₁ : e.toK = (IdemFamily.one X Unit).toK := Equivalent.toK_eq
    ⟨⟨fun x ↦ (w x)ᴴ, w.continuous.matrix_conjTranspose⟩, w, fun x ↦ ⟨h x, h' x⟩⟩
  rw [h₁, toK_one, Fintype.card_unit, Nat.cast_one]

/-- The Chern polynomial of a sum of two line bundles that are given by complementary idempotent
matrices. -/
theorem chernPoly_eq_mul (K : Type) [CommRing K] {e a b : IdemFamily X ι}
    (he : ∀ x, (e x)ᴴ = e x) (ha : ∀ x, (a x)ᴴ = a x) (hb : ∀ x, (b x)ᴴ = b x)
    (h : ∀ x, a x + b x = e x) (h₁ : ∀ x, a x * b x = 0) (h₂ : ∀ x, b x * a x = 0) {r : ℕ}
    (hr : (e.toBundle he).HasRank r) (hra : (a.toBundle ha).HasRank 1)
    (hrb : (b.toBundle hb).HasRank 1) : hr.chernPoly K =
      (Polynomial.X + Polynomial.C (hra.evenChern K 1)) *
        (Polynomial.X + Polynomial.C (hrb.evenChern K 1)) := by
  have h' : IsLineSum (e.toBundle he) ![a.toBundle ha, b.toBundle hb] := by
    refine ⟨⟨fun i j hij x v ↦ ?_, fun x v ↦ ?_⟩, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact (matrixOp_mul _ _ _).symm.trans (by rw [h₁, map_zero]; rfl)
      · exact (matrixOp_mul _ _ _).symm.trans (by rw [h₂, map_zero]; rfl)
      · exact (hij rfl).elim
    · rw [Fin.sum_univ_two]
      change matrixOp (e x) v = matrixOp (a x) v + matrixOp (b x) v
      rw [← h, map_add]
      rfl
    · fin_cases i
      exacts [hra, hrb]
  rw [h'.chernPoly_eq K hr, Fin.prod_univ_two]
  rfl

end TopComb.KTheory.IdemFamily
