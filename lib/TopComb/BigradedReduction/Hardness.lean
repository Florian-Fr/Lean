module

public import TopComb.BigradedReduction.Procedure
public import TopComb.BigradedReduction.Recovery

/-!
# Transfer of a presentation algorithm to matrix multiplication

The reduction accepts any minimal presentation with its two lists of grades,
including replies with permutations and independent rescalings of the rows
and columns. Its bound counts the operations specified in `Reply.time`.
-/

@[expose] public section

namespace TopComb.BigradedReduction

universe u

variable {K : Type u} [Field K]


open Tables Asymptotics Filter

variable {n : ℕ} (E D : Matrix (Fin n) (Fin n) K)

/-- The grade searches succeed and the four queried coefficients in each cell
have nonzero denominator. The product table has the required value. -/
theorem Reply.correct (A : Reply K) (hn : 0 < n)
    (q : A.data.Presentation (input E D).homology) (hQ : A.data.Minimal) :
    (∀ i j, (A.formulas n i j).valid (lookup A.data.mat)) ∧ A.product n = E * D := by
  obtain ⟨r,c,hr,hc⟩ := grade_matching E D hn q hQ
  obtain ⟨u,hu,hρ⟩ := Scan.positions_spec A.data.row rowGrade r hr
  obtain ⟨v,hv,hγ⟩ := Scan.positions_spec A.data.rel colGrade c hc
  constructor
  · intro i j
    rw [formulas, decode, Formula.ratio_valid]
    simp only [hu,hv,lookup]
    exact mul_ne_zero_iff.mp (denominator_ne_zero E D hn q hQ u v hρ hγ i j)
  · rw [← recover_eq_mul E D hn q hQ u v hρ hγ]
    ext i j
    simp only [product, Formula.table, Matrix.of_apply, formulas, decode, Formula.ratio,
      Formula.eval, hu, hv, lookup, recover]

variable {solve : Solver K} {T : ℕ → ℕ}

/-- **Theorem 17 of arXiv:2612.05934.** The formula and scan procedure
multiplies two matrices using one query of size `2n+1` for positive `n`,
with overhead at most `35 n²` in the indicated unit-cost model. The cost of the query is the number
that the solver reports; there is no machine model for the solver. -/
theorem hardness (h : Solves solve T) :
    (multiply solve E D).1 = E * D ∧ (multiply solve E D).2 ≤ productTime T n := by
  by_cases hn : n = 0
  · subst n
    rw [multiply, ite_eq_left rfl]
    exact ⟨Subsingleton.elim _ _,Nat.zero_le _⟩
  rw [multiply, ite_eq_right hn, query_eq]
  have hp := Nat.pos_of_ne_zero hn
  obtain ⟨⟨q⟩,hQ,ht⟩ := h (input E D)
  rw [card_index] at ht
  have hs := (minimal_iff_card E D hp q).mp hQ
  simp only [Fintype.card_fin] at hs
  exact ⟨(Reply.correct E D _ hp q hQ).2,
    ((solve (input E D)).time_le n hs.1 hs.2).trans (Nat.add_le_add_right ht _)⟩

/-- The same procedure with a real power-law guarantee, including exponent two. -/
theorem hardness_power (h : Solves solve T) {c : ℝ} (hc : 2 ≤ c)
    (ht : (fun n => (T n : ℝ)) =O[atTop] fun n => (n : ℝ)^c) :
    ∃ B : ℕ → ℕ, ((fun n => (B n : ℝ)) =O[atTop] fun n => (n : ℝ)^c) ∧
      ∀ (m : ℕ) (X Y : Matrix (Fin m) (Fin m) K),
        (multiply solve X Y).1 = X * Y ∧ (multiply solve X Y).2 ≤ B m :=
  ⟨productTime T, productTime_isBigO hc ht, fun _ X Y => hardness X Y h⟩

end TopComb.BigradedReduction
