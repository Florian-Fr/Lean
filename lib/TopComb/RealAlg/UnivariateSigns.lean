module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Instances.Sign

/-!
# Sign patterns of real polynomials in one variable

Let `R` be the set of the zeros of `n` real polynomials in one variable that are not zero. The signs
of the polynomials at a point `x` depend only on the position of `x` with respect to `R`, and there
are `2 #R + 1` positions: the points of `R` and the open intervals between them. For polynomials of
degree at most `D` this gives at most `2 n D + 1` sign patterns.

## Main results

* `RealAlg.sign_eval_eq_of_card_eq`: the signs are determined by the numbers of zeros on the left.
* `RealAlg.ncard_range_sign_eval_le`: **the number of sign patterns** is at most `2 n D + 1`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.2 and Exercise 6.2.1.
-/

@[expose] public section

open Polynomial Finset

namespace TopComb.RealAlg

/-- Let `R` contain the zeros of the polynomial `p`. If there are as many points of `R` on the left
of `x` as on the left of `y`, both with and without the points themselves, then `p` has the same
sign at `x` and `y`. -/
theorem sign_eval_eq_of_card_eq {p : ℝ[X]} {R : Finset ℝ} (hR : ∀ r, p.IsRoot r → r ∈ R) {x y : ℝ}
    (h1 : #{r ∈ R | r < x} = #{r ∈ R | r < y}) (h2 : #{r ∈ R | r ≤ x} = #{r ∈ R | r ≤ y}) :
    SignType.sign (p.eval x) = SignType.sign (p.eval y) := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this h1.symm h2.symm (le_of_not_ge hxy)).symm
  have h3 : {r ∈ R | r < x} = {r ∈ R | r < y} := eq_of_subset_of_card_le
    (fun r hr => by
      rw [mem_filter] at hr ⊢
      exact ⟨hr.1, hr.2.trans_le hxy⟩) h1.ge
  have h4 : {r ∈ R | r ≤ x} = {r ∈ R | r ≤ y} := eq_of_subset_of_card_le
    (fun r hr => by
      rw [mem_filter] at hr ⊢
      exact ⟨hr.1, hr.2.trans hxy⟩) h2.ge
  rcases hxy.eq_or_lt with rfl | hlt
  · rfl
  refine isPreconnected_Icc.sign_eq_of_continuousOn p.continuous.continuousOn (fun z hz h0 => ?_)
    (Set.left_mem_Icc.2 hxy) (Set.right_mem_Icc.2 hxy)
  have hz' := hR z h0
  have h5 : z ≤ x := (mem_filter.1 (h4 ▸ mem_filter.2 ⟨hz', hz.2⟩ : z ∈ {r ∈ R | r ≤ x})).2
  have h6 : z ∈ {r ∈ R | r < x} := h3 ▸ mem_filter.2 ⟨hz', h5.trans_lt hlt⟩
  exact absurd (mem_filter.1 h6).2 (not_lt.2 hz.1)

/-- **Sign patterns in one variable**: `n` real polynomials of degree at most `D` in one variable
have at most `2 n D + 1` sign patterns. -/
theorem ncard_range_sign_eval_le {ι : Type*} [Fintype ι] {D : ℕ} (p : ι → ℝ[X])
    (hp : ∀ i, (p i).natDegree ≤ D) :
    (Set.range fun x : ℝ => fun i => SignType.sign ((p i).eval x)).ncard ≤
      2 * Fintype.card ι * D + 1 := by
  classical
  let R : Finset ℝ := univ.biUnion fun i => (p i).roots.toFinset
  have hR : #R ≤ Fintype.card ι * D := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ D fun i _ => ?_).trans ?_)
    · exact (Multiset.toFinset_card_le _).trans (((p i).card_roots').trans (hp i))
    · rw [card_univ, smul_eq_mul]
  let c : ℝ → ℕ := fun x => #{r ∈ R | r < x} + #{r ∈ R | r ≤ x}
  -- the number `c x` determines the signs at `x`
  have key : ∀ x y, c x = c y →
      (fun i => SignType.sign ((p i).eval x)) = fun i => SignType.sign ((p i).eval y) := by
    intro x y h
    have h3 : #{r ∈ R | r < x} = #{r ∈ R | r < y} ∧ #{r ∈ R | r ≤ x} = #{r ∈ R | r ≤ y} := by
      wlog hxy : x ≤ y generalizing x y
      · have := this y x h.symm (le_of_not_ge hxy)
        exact ⟨this.1.symm, this.2.symm⟩
      have h1 : #{r ∈ R | r < x} ≤ #{r ∈ R | r < y} :=
        card_le_card (monotone_filter_right R fun _ _ hr => lt_of_lt_of_le hr hxy)
      have h2 : #{r ∈ R | r ≤ x} ≤ #{r ∈ R | r ≤ y} :=
        card_le_card (monotone_filter_right R fun _ _ hr => le_trans hr hxy)
      simp only [c] at h
      omega
    funext i
    by_cases h0 : p i = 0
    · simp [h0]
    · exact sign_eval_eq_of_card_eq (fun r hr => mem_biUnion.2 ⟨i, mem_univ i,
        Multiset.mem_toFinset.2 ((mem_roots h0).2 hr)⟩) h3.1 h3.2
  have hc : ∀ x, c x < 2 * Fintype.card ι * D + 1 := fun x => by
    have h1 : #{r ∈ R | r < x} ≤ #R := card_filter_le _ _
    have h2 : #{r ∈ R | r ≤ x} ≤ #R := card_filter_le _ _
    simp only [c]
    rw [mul_assoc]
    omega
  choose! g hg using fun (π : ι → SignType)
    (h : π ∈ Set.range fun x : ℝ => fun i => SignType.sign ((p i).eval x)) => h
  have h1 := Set.ncard_le_ncard_of_injOn (s := Set.range fun x : ℝ => fun i =>
    SignType.sign ((p i).eval x)) (t := (range (2 * Fintype.card ι * D + 1) : Set ℕ))
    (fun π => c (g π)) (fun π _ => mem_coe.2 (mem_range.2 (hc _))) (fun π hπ π' hπ' h => by
      rw [← hg π hπ, ← hg π' hπ']
      exact key _ _ h) (finite_toSet _)
  rwa [Set.ncard_coe_finset, card_range] at h1

end TopComb.RealAlg
