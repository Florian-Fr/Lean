import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Group.Int

/-!
# Sparse certificates for free resolutions over a finite group ring

Vectors of a free module `ℤ[G]^r` over the group ring of a group with elements indexed by `Fin m`
are stored as lists of terms `(i, a, c)`, standing for `c` times the basis vector `i` translated by
the group element with index `a`. A group-ring matrix is a list of entries `(j, k, b, c)`: row `j`
has coefficient `c` at the group element `b` in column `k`. A `ℤ`-linear map between free modules
is a list `(j, a, k, b, c)` of the coefficients of the images of the `ℤ`-basis vectors.

The functions below apply these to sparse vectors and compare coefficients. They are evaluated by
the kernel (`decide +kernel`); `RipsGrpHomFree` proves that a successful check gives the identities
`d ∘ s + s ∘ d = 1` of a contracting homotopy and `d ∘ d = 0` for the corresponding maps of
representations.
-/

namespace SphericalRips.GrpHom

/-- A sparse vector of a free module over a group ring. -/
abbrev SVec (r m : ℕ) := List (Fin r × Fin m × ℤ)
/-- A sparse group-ring matrix: `(row, column, group element, coefficient)`. -/
abbrev SMat (r r' m : ℕ) := List (Fin r × Fin r' × Fin m × ℤ)
/-- A sparse `ℤ`-linear map between free modules over a group ring. -/
abbrev SLin (r r' m : ℕ) := List (Fin r × Fin m × Fin r' × Fin m × ℤ)

variable {m r r' r'' : ℕ}

/-- The row `j` of a group-ring matrix, as a vector. -/
def rowVec (D : SMat r r' m) (j : Fin r) : SVec r' m :=
  (D.filter fun d => d.1 = j).map fun d => (d.2.1, d.2.2.1, d.2.2.2)

/-- The image of the basis vector `(j, a)` under a sparse linear map. -/
def rowLin (S : SLin r r' m) (j : Fin r) (a : Fin m) : SVec r' m :=
  (S.filter fun s => s.1 = j ∧ s.2.1 = a).map fun s => (s.2.2.1, s.2.2.2.1, s.2.2.2.2)

/-- Translate a vector by the group element with index `a` and scale it by `c`. -/
def shift (mul : Fin m → Fin m → Fin m) (a : Fin m) (c : ℤ) (v : SVec r m) : SVec r m :=
  v.map fun t => (t.1, mul a t.2.1, c * t.2.2)

/-- Scale a vector by `c`. -/
def scale (c : ℤ) (v : SVec r m) : SVec r m :=
  v.map fun t => (t.1, t.2.1, c * t.2.2)

/-- Apply a group-ring matrix (right multiplication) to a vector. -/
def applyMat (mul : Fin m → Fin m → Fin m) (D : SMat r r' m) (v : SVec r m) : SVec r' m :=
  v.flatMap fun t => shift mul t.2.1 t.2.2 (rowVec D t.1)

/-- Apply a sparse `ℤ`-linear map to a vector. -/
def applyLin (S : SLin r r' m) (v : SVec r m) : SVec r' m :=
  v.flatMap fun t => scale t.2.2 (rowLin S t.1 t.2.1)

/-- The coefficient of a vector at the basis vector `(k, b)`. -/
def coef (v : SVec r m) (k : Fin r) (b : Fin m) : ℤ :=
  ((v.filter fun t => t.1 = k ∧ t.2.1 = b).map fun t => t.2.2).sum

/-- The sum of all coefficients of a vector (its augmentation). -/
def augSum (v : SVec r m) : ℤ := (v.map fun t => t.2.2).sum

/-- The vector is the basis vector `(j, a)`. -/
def checkVec (v : SVec r m) (j : Fin r) (a : Fin m) : Bool :=
  (List.finRange r).all fun k => (List.finRange m).all fun b =>
    coef v k b == if k = j ∧ b = a then 1 else 0

/-- The vector is zero. -/
def checkNull (v : SVec r m) : Bool :=
  (List.finRange r).all fun k => (List.finRange m).all fun b => coef v k b == 0

/-- `D' ∘ S + S' ∘ D` is the identity on the basis vectors `(j, a)` for a fixed `j`. -/
def checkContrRow (mul : Fin m → Fin m → Fin m) (D' : SMat r' r m) (S : SLin r r' m)
    (S' : SLin r'' r m) (D : SMat r r'' m) (j : Fin r) : Bool :=
  (List.finRange m).all fun a =>
    checkVec (applyMat mul D' (applyLin S [(j, a, 1)]) ++ applyLin S' (applyMat mul D [(j, a, 1)]))
      j a

/-- `D' ∘ S + S' ∘ D` is the identity on every basis vector. -/
def checkContr (mul : Fin m → Fin m → Fin m) (D' : SMat r' r m) (S : SLin r r' m)
    (S' : SLin r'' r m) (D : SMat r r'' m) : Bool :=
  (List.finRange r).all (checkContrRow mul D' S S' D)

/-- In degree zero (`r = 1`): `D₁ ∘ S₀ + s₋₁ ∘ ε` is the identity, where `ε` sums the
coefficients and `s₋₁` sends `1` to the basis vector `(0, one)`. -/
def checkContr₀ (mul : Fin m → Fin m → Fin m) (one : Fin m) (D₁ : SMat r' 1 m)
    (S₀ : SLin 1 r' m) : Bool :=
  (List.finRange m).all fun a =>
    checkVec (applyMat mul D₁ (applyLin S₀ [(0, a, 1)]) ++ [(0, one, 1)]) 0 a

/-- `D ∘ D' = 0` on the basis vectors `(j, a)` for a fixed `j`. -/
def checkZeroRow (mul : Fin m → Fin m → Fin m) (D' : SMat r' r m) (D : SMat r r'' m)
    (j : Fin r') : Bool :=
  (List.finRange m).all fun a => checkNull (applyMat mul D (applyMat mul D' [(j, a, 1)]))

/-- `D ∘ D' = 0` on every basis vector. -/
def checkZero (mul : Fin m → Fin m → Fin m) (D' : SMat r' r m) (D : SMat r r'' m) : Bool :=
  (List.finRange r').all (checkZeroRow mul D' D)

/-- Every row of `D` has augmentation zero, i.e. `ε ∘ D = 0`. -/
def checkAug (D : SMat r 1 m) : Bool :=
  (List.finRange r).all fun j => augSum (rowVec D j) == 0

lemma checkVec_spec {v : SVec r m} {j : Fin r} {a : Fin m} (h : checkVec v j a = true)
    (k : Fin r) (b : Fin m) : coef v k b = if k = j ∧ b = a then 1 else 0 := by
  simp only [checkVec, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies] at h
  exact h k b

lemma checkNull_spec {v : SVec r m} (h : checkNull v = true) (k : Fin r) (b : Fin m) :
    coef v k b = 0 := by
  simp only [checkNull, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies] at h
  exact h k b

lemma checkContr_spec {mul : Fin m → Fin m → Fin m} {D' : SMat r' r m} {S : SLin r r' m}
    {S' : SLin r'' r m} {D : SMat r r'' m} (h : checkContr mul D' S S' D = true) (j : Fin r)
    (a : Fin m) : checkVec (applyMat mul D' (applyLin S [(j, a, 1)]) ++
      applyLin S' (applyMat mul D [(j, a, 1)])) j a = true := by
  simp only [checkContr, checkContrRow, List.all_eq_true, List.mem_finRange, true_implies] at h
  exact h j a

lemma checkContr_of_rows {mul : Fin m → Fin m → Fin m} {D' : SMat r' r m} {S : SLin r r' m}
    {S' : SLin r'' r m} {D : SMat r r'' m} (h : ∀ j, checkContrRow mul D' S S' D j = true) :
    checkContr mul D' S S' D = true := by
  simp only [checkContr, List.all_eq_true, List.mem_finRange, true_implies]
  exact h

lemma checkContr₀_spec {mul : Fin m → Fin m → Fin m} {one : Fin m} {D₁ : SMat r' 1 m}
    {S₀ : SLin 1 r' m} (h : checkContr₀ mul one D₁ S₀ = true) (a : Fin m) :
    checkVec (applyMat mul D₁ (applyLin S₀ [(0, a, 1)]) ++ [(0, one, 1)]) 0 a = true := by
  simp only [checkContr₀, List.all_eq_true, List.mem_finRange, true_implies] at h
  exact h a

lemma checkZero_spec {mul : Fin m → Fin m → Fin m} {D' : SMat r' r m} {D : SMat r r'' m}
    (h : checkZero mul D' D = true) (j : Fin r') (a : Fin m) :
    checkNull (applyMat mul D (applyMat mul D' [(j, a, 1)])) = true := by
  simp only [checkZero, checkZeroRow, List.all_eq_true, List.mem_finRange, true_implies] at h
  exact h j a

lemma checkZero_of_rows {mul : Fin m → Fin m → Fin m} {D' : SMat r' r m} {D : SMat r r'' m}
    (h : ∀ j, checkZeroRow mul D' D j = true) : checkZero mul D' D = true := by
  simp only [checkZero, List.all_eq_true, List.mem_finRange, true_implies]
  exact h

lemma checkAug_spec {D : SMat r 1 m} (h : checkAug D = true) (j : Fin r) :
    augSum (rowVec D j) = 0 := by
  simp only [checkAug, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies] at h
  exact h j

end SphericalRips.GrpHom
