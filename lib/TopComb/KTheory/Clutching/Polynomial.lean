module

public import TopComb.KTheory.Clutching.Product
public import TopComb.KTheory.Clutching.Laurent

@[expose] public section

/-!
# From polynomial to linear clutching functions

Atiyah–Bott, *On the periodicity theorem for complex vector bundles* (1964), §2; Atiyah,
*K-Theory*, §2.2. A polynomial clutching function `p(z) = A₀ + z q(z)` of degree `m` on `ℂ^β`
is related to the clutching function
```
  [[A₀, q(z)], [-z, 1]] = [[1, q(z)], [0, 1]] · diag(p(z), 1) · [[1, 0], [-z, 1]]
```
of degree `m - 1` on `ℂ^β ⊕ ℂ^β`; the two unipotent factors are joined to `1` through invertible
matrices. Iterating, every polynomial clutching function is stably equivalent to a linear one.

* `TopComb.KTheory.exists_polyFun_reduce`: `[clutch p] + n = [clutch p']` for a polynomial
  clutching function `p'` of one degree less on `ℂ^β ⊕ ℂ^β`.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix

variable {X : Type} [TopologicalSpace X]
variable {β : Type} [Fintype β] [DecidableEq β]

/-- The coefficients of the reduced clutching function `[[A₀, q(z)], [-z, 1]]`. -/
def reduceCoeff (A : ℕ → C(X, Matrix β β ℂ)) (k : ℕ) : C(X, Matrix (β ⊕ β) (β ⊕ β) ℂ) :=
  ⟨fun x => fromBlocks ((if k = 0 then 1 else 0 : ℂ) • A 0 x) (A (k + 1) x)
    ((if k = 1 then -1 else 0 : ℂ) • 1) ((if k = 0 then 1 else 0 : ℂ) • 1),
    Continuous.matrix_fromBlocks (by fun_prop) (A (k + 1)).continuous
      continuous_const continuous_const⟩

omit [Fintype β] [DecidableEq β] in
theorem polyFun_succ (A : ℕ → C(X, Matrix β β ℂ)) (m : ℕ) (p : X × Circle) :
    polyFun A (m + 1) p = A 0 p.1 + (p.2 : ℂ) • polyFun (fun k => A (k + 1)) m p := by
  simp only [polyFun_apply, Finset.sum_range_succ', pow_zero, one_smul, Finset.smul_sum,
    pow_succ', mul_smul]
  abel

omit [Fintype β] in
theorem polyFun_reduceCoeff (A : ℕ → C(X, Matrix β β ℂ)) {m : ℕ} (hm : 2 ≤ m)
    (p : X × Circle) :
    polyFun (reduceCoeff A) m p =
      fromBlocks (A 0 p.1) (polyFun (fun k => A (k + 1)) m p) (-((p.2 : ℂ) • 1)) 1 := by
  have h0 : 0 ∈ Finset.range m := Finset.mem_range.2 (by omega)
  have h1 : 1 ∈ Finset.range m := Finset.mem_range.2 (by omega)
  ext (i | i) (j | j) <;>
    simp only [polyFun_apply, Matrix.sum_apply, Matrix.smul_apply, reduceCoeff,
      ContinuousMap.coe_mk, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, smul_eq_mul, Matrix.neg_apply] <;>
    simp [ite_mul, mul_ite, Finset.sum_ite_eq', h0, h1, Matrix.one_apply]
  split_ifs <;> simp

variable [CompactSpace X] [T2Space X]

/-- **Degree reduction** (Atiyah–Bott's linearization, one step at a time): for a polynomial
clutching function `p` of degree `m` there is a polynomial clutching function `p'` of degree
`m - 1` on `ℂ^β ⊕ ℂ^β` with `[clutch p] + |β| = [clutch p']`. -/
theorem exists_polyFun_reduce (A : ℕ → C(X, Matrix β β ℂ)) {m : ℕ} (hm : 2 ≤ m)
    (hA : ∀ p, (polyFun A (m + 1) p).det ≠ 0) :
    ∃ hB : ∀ p, (polyFun (reduceCoeff A) m p).det ≠ 0,
      (clutch (polyFun A (m + 1)) hA).idem.toK + Fintype.card β =
        (clutch (polyFun (reduceCoeff A) m) hB).idem.toK := by
  set P := polyFun A (m + 1) with hP
  set q := polyFun (fun k => A (k + 1)) m with hq
  have h1 : ∀ p, ((1 : C(X × Circle, Matrix β β ℂ)) p).det ≠ 0 := fun p => by simp
  -- the homotopy `[[1, s q], [0, 1]] diag(P, 1) [[1, 0], [-s z, 1]]`
  let Hf : ℂ → X × Circle → Matrix (β ⊕ β) (β ⊕ β) ℂ := fun s p =>
    fromBlocks 1 (s • q p) 0 1 * fromBlocks (P p) 0 0 1 *
      fromBlocks 1 0 (-((s * (p.2 : ℂ)) • (1 : Matrix β β ℂ))) 1
  let H : C(unitInterval × X × Circle, Matrix (β ⊕ β) (β ⊕ β) ℂ) :=
    ⟨fun r => Hf ((r.1 : ℝ) : ℂ) r.2, by
      refine ((Continuous.matrix_fromBlocks continuous_const ?_ continuous_const
        continuous_const).matrix_mul (Continuous.matrix_fromBlocks
          (P.continuous.comp continuous_snd) continuous_const continuous_const
          continuous_const)).matrix_mul (Continuous.matrix_fromBlocks continuous_const
          continuous_const ?_ continuous_const)
      · exact (by fun_prop : Continuous fun r : unitInterval × X × Circle =>
          (((r.1 : ℝ) : ℂ))).smul (q.continuous.comp continuous_snd)
      · exact ((by fun_prop : Continuous fun r : unitInterval × X × Circle =>
          (((r.1 : ℝ) : ℂ) * (r.2.2 : ℂ))).smul continuous_const).neg⟩
  have hH : ∀ r, (H r).det ≠ 0 := fun r => by
    change (Hf _ r.2).det ≠ 0
    simp only [Hf]
    rw [det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂]
    simpa using hA r.2
  have e0 : H.comp ⟨fun p => (0, p), by fun_prop⟩ = diagFun P 1 := by
    ext1 p
    change Hf (((0 : unitInterval) : ℝ) : ℂ) p = _
    simp [Hf, fromBlocks_multiply, diagFun]
  have e1 : H.comp ⟨fun p => (1, p), by fun_prop⟩ = polyFun (reduceCoeff A) m := by
    ext1 p
    change Hf (((1 : unitInterval) : ℝ) : ℂ) p = _
    rw [polyFun_reduceCoeff A hm]
    simp only [Hf]
    rw [hP, polyFun_succ, ← hq]
    simp only [Set.Icc.coe_one, Complex.ofReal_one, one_smul, one_mul, fromBlocks_multiply]
    simp
  have hB : ∀ p, (polyFun (reduceCoeff A) m p).det ≠ 0 := fun p => by
    rw [← e1]; exact hH _
  refine ⟨hB, ?_⟩
  have hhom := clutch_homotopic H hH (fun p => hH _) (fun p => hH _)
  rw [clutch_congr e0 _ (diagFun_det_ne_zero hA h1), clutch_congr e1 _ hB] at hhom
  rw [← hhom.toK_eq, toK_clutch_diag P 1 hA h1, toK_clutch_one h1]

end TopComb.KTheory
