module

public import TauCeti.RepresentationTheory.ExteriorPower
public import TauCeti.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Traces of exterior powers

Over a commutative ring, the signed traces of the exterior powers are the
coefficients of the reverse characteristic polynomial. We compare the
diagonal entries in the exterior basis with the principal minors, without a
diagonalizability assumption.
-/

@[expose] public section

noncomputable section

open Module Polynomial

namespace TopComb.ExteriorCharacters

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [LinearOrder I] [Fintype I]

/-- The trace on an exterior power is the sum of the corresponding principal minors. -/
theorem trace_exterior (b : Basis I R M) (f : Module.End R M) (i : ℕ) :
    LinearMap.trace R (⋀[R]^i M) (exteriorPower.map i f) =
      ∑ s ∈ Finset.univ.powersetCard i,
        ((LinearMap.toMatrix b b f).submatrix (Subtype.val : s → I) Subtype.val).det := by
  rw [LinearMap.trace_eq_matrix_trace R (b.exteriorPower i), Matrix.trace,
    Finset.sum_subtype _ (p := fun t : Finset I => t.card = i)
      (fun s => by simp [Finset.mem_powersetCard])]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.diag_apply, Basis.toMatrix_exteriorPower_map,
    ← Matrix.det_submatrix_equiv_self (Set.powersetCard.orderIsoOfFin s).toEquiv,
    ← Matrix.det_transpose]
  rfl

variable [Module.Free R M] [Module.Finite R M]

/-- The signed trace is the coefficient of `det (1 - t f)`. -/
theorem coeff_reverse (f : Module.End R M) (i : ℕ) :
    f.charpoly.reverse.coeff i =
      (-1 : R) ^ i * LinearMap.trace R (⋀[R]^i M) (exteriorPower.map i f) := by
  nontriviality R
  let b := Module.finBasis R M
  rw [← LinearMap.charpoly_toMatrix f b, Matrix.reverse_charpoly, Matrix.coeff_charpolyRev,
    trace_exterior b]

/-- Evaluating the reverse characteristic polynomial gives the determinant. -/
theorem eval_reverse (f : Module.End R M) (t : R) :
    f.charpoly.reverse.eval t = LinearMap.det (1 - t • f) := by
  nontriviality R
  let b := Module.finBasis R M
  rw [← LinearMap.charpoly_toMatrix f b, Matrix.reverse_charpoly,
    Matrix.eval_charpolyRev_eq_det_one_sub_smul, ← LinearMap.det_toMatrix b,
    map_sub, LinearMap.toMatrix_one, map_smul]

/-- The exterior trace expansion of `det(1 − t f)` over a commutative ring. -/
theorem det_one_sub_smul (f : Module.End R M) (t : R) :
    LinearMap.det (1 - t • f) =
      ∑ i ∈ Finset.range (finrank R M + 1),
        (-1 : R) ^ i * LinearMap.trace R (⋀[R]^i M) (exteriorPower.map i f) * t ^ i := by
  nontriviality R
  have h : f.charpoly.reverse.natDegree < finrank R M + 1 :=
    Nat.lt_succ_of_le ((Polynomial.reverse_natDegree_le _).trans
      (LinearMap.charpoly_natDegree f).le)
  rw [← eval_reverse, Polynomial.eval_eq_sum_range' h]
  simp only [coeff_reverse]

end TopComb.ExteriorCharacters
