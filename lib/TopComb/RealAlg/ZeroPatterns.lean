module

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Zero patterns of polynomials

Let `p i` be `n` polynomials of degree at most `D` in `d` variables over a field. The zero patterns
are the sets `{i | p i x = 0}` for the points `x`. There are at most `C(D n + d, d)` of them: for a
zero pattern `Z` let `q Z` be the product of the `p i` with `i ∉ Z`. These polynomials have degree
at most `D n`, and they are linearly independent, since at a point with the zero pattern `Z` only
the polynomials `q Z'` with `Z ⊆ Z'` do not vanish.

## Main results

* `RealAlg.ncard_zeroPatterns_le`: the bound for the number of zero patterns.

## References

* L. Rónyai, L. Babai, M. K. Ganapathy, *On the number of zero-patterns of a sequence of
  polynomials*, J. Amer. Math. Soc. 14 (2001), 717–735.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.2, remarks.
-/

@[expose] public section

open MvPolynomial Module

namespace TopComb.RealAlg

variable {ι σ F : Type*} [Field F]

/-- **The zero patterns** of a family of polynomials: the sets of the indices of the polynomials
that vanish at a point. -/
def zeroPatterns (p : ι → MvPolynomial σ F) : Set (Set ι) :=
  Set.range fun x : σ → F => {i | eval x (p i) = 0}

open scoped Classical in
/-- The product of the polynomials whose indices do not lie in `Z`. -/
noncomputable def patternProduct [Fintype ι] (p : ι → MvPolynomial σ F) (Z : Set ι) :
    MvPolynomial σ F := ∏ i with i ∉ Z, p i

variable [Fintype ι] {p : ι → MvPolynomial σ F}

theorem eval_patternProduct_ne_zero_iff {x : σ → F} {Z : Set ι} :
    eval x (patternProduct p Z) ≠ 0 ↔ {i | eval x (p i) = 0} ⊆ Z := by
  classical
  rw [patternProduct, map_prod, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.subset_def, Set.mem_ofPred_eq]
  exact forall_congr' fun i => not_imp_not

/-- The products `patternProduct p Z` for the zero patterns `Z` are linearly independent. -/
theorem linearIndepOn_patternProduct (p : ι → MvPolynomial σ F) :
    LinearIndepOn F (patternProduct p) (zeroPatterns p) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Set ι), (S : Set (Set ι)) = zeroPatterns p :=
    ⟨(zeroPatterns p).toFinset, by simp⟩
  rw [← hS, linearIndepOn_finset_iff]
  intro c hc
  by_contra! h
  obtain ⟨Z₀, hZ₀, h0⟩ := h
  -- a maximal zero pattern with a coefficient different from zero
  obtain ⟨Z, hZ, hmax⟩ := (S.filter fun Z => c Z ≠ 0).exists_maximal
    ⟨Z₀, Finset.mem_filter.2 ⟨hZ₀, h0⟩⟩
  obtain ⟨hZS, hcZ⟩ := Finset.mem_filter.1 hZ
  obtain ⟨x, hx⟩ : Z ∈ zeroPatterns p := hS ▸ Finset.mem_coe.2 hZS
  have h1 := congrArg (eval x) hc
  rw [map_zero, map_sum, Finset.sum_eq_single Z] at h1
  · rw [smul_eval] at h1
    exact mul_ne_zero hcZ (eval_patternProduct_ne_zero_iff.2 hx.subset) h1
  · intro Z' hZ' hne
    rw [smul_eval]
    by_contra h2
    obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 h2
    have h5 : Z ⊆ Z' := hx ▸ eval_patternProduct_ne_zero_iff.1 h4
    exact hne (Set.Subset.antisymm (hmax (Finset.mem_filter.2 ⟨hZ', h3⟩) h5) h5)
  · exact fun h => absurd hZS h

/-- **The number of zero patterns** (L. Rónyai, L. Babai, M. K. Ganapathy, 2001) of `n` polynomials
of degree at most `D` in `d` variables over a field is at most `C(D n + d, d)`. -/
theorem ncard_zeroPatterns_le [Fintype σ] {D : ℕ} (hp : ∀ i, (p i).totalDegree ≤ D) :
    (zeroPatterns p).ncard ≤
      (D * Fintype.card ι + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  let q : zeroPatterns p → restrictTotalDegree σ F (D * Fintype.card ι) := fun Z =>
    ⟨patternProduct p Z.1, by
      rw [mem_restrictTotalDegree]
      refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ D
        fun i _ => hp i).trans ?_)
      rw [smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (Finset.card_le_univ _)⟩
  have hq : LinearIndependent F q := LinearIndependent.of_comp
    (restrictTotalDegree σ F (D * Fintype.card ι)).subtype (linearIndepOn_patternProduct p)
  have h1 := hq.fintype_card_le_finrank
  rwa [TauCeti.finrank_restrictTotalDegree, ← Set.toFinset_card,
    ← Set.ncard_eq_toFinset_card'] at h1

end TopComb.RealAlg
