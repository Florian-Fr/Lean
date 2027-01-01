module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Integral vectors with prescribed residues modulo two

For vectors `λ i ∈ 𝔽₂^d` there are integral vectors with these residues such that any `d` of them
are linearly independent. The proof uses the vectors `L i + 2 t (1, i, i², …)`, where `L i` is any
lift of `λ i`: the determinants of `d` of them are nonzero polynomials in `t`, since the leading
coefficient is `2^d` times a Vandermonde determinant.

## Main results

* `TopComb.QuasitoricManifolds.exists_int_lift_det_ne_zero`: the lifts.
* `TopComb.QuasitoricManifolds.exists_eq_two_pow_smul`: a nonzero integral vector is a power of two
  times a vector that is not zero modulo two.

## References

* S. Choi, H. Jang, *A finite-geometric obstruction and a polytopal separation of Buchstaber
  invariants*, arXiv:2610.07631, proof of Lemma 2.5.
-/

@[expose] public section

open Matrix Polynomial

namespace TopComb.QuasitoricManifolds

/-- For two integral matrices `A` and `B` with `det A ≠ 0`, the determinant of `t A + B` vanishes
for finitely many integers `t`. -/
theorem finite_det_smul_add_eq_zero {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℤ} (hA : A.det ≠ 0) :
    {t : ℤ | (t • A + B).det = 0}.Finite := by
  let P : ℤ[X] := ((X : ℤ[X]) • A.map C + B.map C).det
  have hP : P ≠ 0 := fun h => hA (by
    rw [← coeff_det_X_add_C_card A B]
    exact (congrArg (fun P : ℤ[X] => P.coeff _) h).trans (coeff_zero _))
  refine (P.roots.toFinset.finite_toSet).subset fun t ht => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
  rw [← ht, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  change eval t (X * C (A i j) + C (B i j)) = t * A i j + B i j
  simp

/-- **Integral lifts in general position.** Vectors `λ i ∈ 𝔽₂^d` have integral lifts such that any
`d` of them are linearly independent. -/
theorem exists_int_lift_det_ne_zero {d q : ℕ} (l : Fin q → Fin d → ZMod 2) :
    ∃ V : Fin q → Fin d → ℤ, (∀ i j, (V i j : ZMod 2) = l i j) ∧
      ∀ e : Fin d → Fin q, Function.Injective e → (of fun k => V (e k)).det ≠ 0 := by
  let A : (Fin d → Fin q) → Matrix (Fin d) (Fin d) ℤ := fun e =>
    of fun k j => 2 * ((e k).val : ℤ) ^ j.val
  let B : (Fin d → Fin q) → Matrix (Fin d) (Fin d) ℤ := fun e => of fun k j => ((l (e k) j).val : ℤ)
  have hA : ∀ e, Function.Injective e → (A e).det ≠ 0 := fun e he => by
    have h₁ : A e = (2 : ℤ) • vandermonde fun k => ((e k).val : ℤ) := by
      ext k j
      simp [A, vandermonde_apply]
    rw [h₁, det_smul]
    refine mul_ne_zero (pow_ne_zero _ two_ne_zero)
      (det_vandermonde_ne_zero_iff.mpr fun k k' h => ?_)
    exact he (Fin.ext (by exact_mod_cast h))
  have hfin : (⋃ e ∈ {e : Fin d → Fin q | Function.Injective e},
      {t : ℤ | (t • A e + B e).det = 0}).Finite :=
    (Set.toFinite _).biUnion fun e he => finite_det_smul_add_eq_zero (hA e he)
  obtain ⟨t, ht⟩ := hfin.exists_notMem
  refine ⟨fun i j => t * (2 * (i.val : ℤ) ^ j.val) + (l i j).val, fun i j => ?_, fun e he h => ?_⟩
  · push_cast
    rw [show (2 : ZMod 2) = 0 by decide]
    simp
  · refine ht (Set.mem_biUnion he ?_)
    rw [Set.mem_ofPred_eq, ← h]
    congr 1

/-- A nonzero integral vector is a power of two times a vector with an odd coordinate. -/
theorem exists_eq_two_pow_smul {d : ℕ} {s : Fin d → ℤ} (hs : s ≠ 0) :
    ∃ (r : ℕ) (W : Fin d → ℤ), s = (2 : ℤ) ^ r • W ∧ ∃ j, ¬ (2 : ℤ) ∣ W j := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hs
  induction hn : (s j₀).natAbs using Nat.strong_induction_on generalizing s with | _ n ih
  by_cases h : ∃ j, ¬ (2 : ℤ) ∣ s j
  · exact ⟨0, s, by simp, h⟩
  · push Not at h
    choose s' hs' using h
    have h₀ : s j₀ ≠ 0 := hj₀
    have h₁ : s' j₀ ≠ 0 := fun h => h₀ (by rw [hs', h, mul_zero])
    obtain ⟨r, W, hW, hj⟩ := ih (s' j₀).natAbs (by have := hs' j₀; omega)
      (s := s') (fun h => h₁ (congrFun h _)) h₁ rfl
    refine ⟨r + 1, W, funext fun j => ?_, hj⟩
    rw [hs' j, congrFun hW j, Pi.smul_apply, Pi.smul_apply, pow_succ]
    simp only [smul_eq_mul]
    ring

end TopComb.QuasitoricManifolds
