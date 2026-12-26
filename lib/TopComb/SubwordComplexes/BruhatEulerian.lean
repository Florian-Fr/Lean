module

public import TopComb.SubwordComplexes.BruhatShelling
public import TopComb.Polytopes.Eulerian

/-!
# The Bruhat order is Eulerian

* `TopComb.BruhatPoset.isEulerianPoset`: **the Möbius function of the Bruhat order is
  `μ(u, v) = (-1) ^ (ℓ v - ℓ u)`** for `u ≤ v` (D.-N. Verma).
* `TopComb.BruhatPoset.sum_neg_one_pow_length`: an interval `[u, v]` with `u < v` has as many
  elements of even length as of odd length.

## References

* D.-N. Verma, *Möbius inversion for the Bruhat ordering on a Weyl group*, Ann. Sci. École Norm.
  Sup. 4 (1971), 393–398.
* A. Björner, M. Wachs, *Bruhat order of Coxeter groups and shellability*, Adv. Math. 43 (1982),
  87–100.
-/

@[expose] public section

open Finset CoxeterSystem PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb.BruhatPoset

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {u v : BruhatPoset cs}

private theorem orderComplex_eq_bot (X : Type*) [Preorder X] [IsEmpty X] :
    (orderComplex X).toPreAbstractSimplicialComplex = ⊥ := by
  refine SetLike.ext fun σ => ⟨fun h => ?_, fun h => False.elim h⟩
  obtain ⟨x, -⟩ := (mem_orderComplex_iff.1 h).1
  exact isEmptyElim x

/-- **The Bruhat order of a Coxeter group is Eulerian**: its Möbius function is
`μ(u, v) = (-1) ^ (ℓ v - ℓ u)` for `u ≤ v`. This is due to D.-N. Verma (1971); here it follows from
the theorem of Björner and Wachs that open intervals are spheres. -/
theorem isEulerianPoset [DecidableEq (BruhatPoset cs)] : IsEulerianPoset (BruhatPoset cs) := by
  intro u v huv
  rcases huv.eq_or_lt with rfl | hlt
  · simp
  · have hr := length_strictMono hlt
    rw [grade_eq, grade_eq, AcyclicCat.mu_eq_reducedEulerChar ℤ hlt, Int.cast_id,
      AbstractSimplicialComplex.reducedEulerChar_def,
      PreAbstractSimplicialComplex.reducedEulerChar_def]
    obtain ⟨k, hk⟩ : ∃ k, cs.length (val v) = cs.length (val u) + k + 1 :=
      ⟨cs.length (val v) - cs.length (val u) - 1, by omega⟩
    rw [show cs.length (val v) - cs.length (val u) = k + 1 by omega]
    rcases k with _ | d
    · have : IsEmpty (Set.Ioo u v) := ⟨fun x => by
        have h₁ := length_strictMono x.2.1
        have h₂ := length_strictMono x.2.2
        omega⟩
      rw [orderComplex_eq_bot, PreAbstractSimplicialComplex.eulerChar_bot]
      norm_num
    · rw [PaperLib.PreAbstractSimplicialComplex.IsCombinatorialSphere.eulerChar_eq
        (isCombinatorialSphere_orderComplex_Ioo huv (d := d) (by omega))]
      ring

/-- **Even and odd elements of a Bruhat interval**: for `u < v` the elements `x` of `[u, v]` satisfy
`∑ (-1) ^ ℓ x = 0`. -/
theorem sum_neg_one_pow_length (h : u < v) :
    ∑ x ∈ Finset.Icc u v, (-1 : ℤ) ^ cs.length (val x) = 0 := by
  classical
  have h₁ := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) u v
  rw [ite_eq_right h.ne] at h₁
  have h₂ : ∑ x ∈ Finset.Icc u v, (-1 : ℤ) ^ cs.length (val x) =
      (-1) ^ cs.length (val u) * ∑ x ∈ Finset.Icc u v, IncidenceAlgebra.mu ℤ u x := by
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hx, -⟩ := Finset.mem_Icc.1 hx
    rw [isEulerianPoset u x hx, ← pow_add, grade_eq, grade_eq,
      Nat.add_sub_of_le (BruhatLE.length_le (cs := cs) hx)]
  rw [h₂, h₁, mul_zero]

end TopComb.BruhatPoset
