module

public import TopComb.RainbowRado.Classification

/-! # Counterexamples to the two proposed characterizations -/

@[expose] public section

namespace TopComb.RainbowRado
open Matrix

/-- The counterexamples to Conjectures 1.2 and 1.3 in arXiv:1404.1537.
The matrix with the row `(1,-2,0)` has independent rows, and its kernel contains the
independent vectors `(2,1,3)`, `(2,1,4)` with pairwise distinct positive entries. -/
theorem counterexamples :
    ∃ B : Matrix Unit (Fin 3) ℤ, let A := B.map (Int.cast : ℤ → ℚ)
      ¬ Regular A ∧ LinearIndependent ℚ A.row ∧
      ∃ x y : Fin 3 → ℕ, Positive A x ∧ Positive A y ∧
        Function.Injective x ∧ Function.Injective y ∧
        LinearIndependent ℚ ![(fun i => (x i : ℚ)), (fun i => (y i : ℚ))] := by
  let B : Matrix Unit (Fin 3) ℤ := of fun _ => ![1, -2, 0]
  let A := B.map (Int.cast : ℤ → ℚ)
  have he (x : Fin 3 → ℚ) (h : A *ᵥ x = 0) : x 0 = 2 * x 1 := by
    have h' := congrFun h ()
    norm_num [A, B, mulVec, dotProduct, Fin.sum_univ_three] at h'
    linarith
  refine ⟨B, ?_, ?_, ![2,1,3], ![2,1,4], ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨x, y, hx, hy, hn⟩ := (necessary h).2 0 1 (by decide)
    exact hn (by rw [he x hx, he y hy]; ring)
  · apply linearIndependent_unique_iff.mpr
    intro h
    have he' := congrFun h 0
    norm_num [B] at he'
  · refine ⟨by decide, ?_⟩
    ext
    norm_num [B, mulVec, dotProduct, Fin.sum_univ_three, Fin.reduceFinMk]
  · refine ⟨by decide, ?_⟩
    ext
    norm_num [B, mulVec, dotProduct, Fin.sum_univ_three, Fin.reduceFinMk]
  · unfold Function.Injective
    decide
  · unfold Function.Injective
    decide
  · apply linearIndependent_fin2.mpr
    constructor
    · intro h
      have h' := congrFun h 0
      norm_num at h'
    · intro a h
      have h₁ := congrFun h 0
      have h₂ := congrFun h 2
      norm_num [Fin.reduceFinMk] at h₁ h₂
      linarith

end TopComb.RainbowRado
