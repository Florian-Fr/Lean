module

public import TopComb.LinAlg.NormalVectors
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Combinatorics.Nullstellensatz

/-!
# The Alon–Füredi theorem on covering all points of a grid but one

A polynomial that vanishes at all points of a finite grid `∏ i, S i` except one has total degree at
least `∑ i, (|S i| - 1)`. In particular at least `∑ i, (|S i| - 1)` hyperplanes are needed to cover
all points of the grid except one that is not covered, and at least `n` hyperplanes are needed to
cover all vertices of the cube `{0, 1}^n` except the origin.

Let `P` be such a polynomial and `p` the exceptional point. The polynomial
`Q = ∏ i, ∏ s ∈ S i \ {p i}, (X i - s)` vanishes on the grid except at `p` as well, so
`Q(p) P - P(p) Q` vanishes on the grid. If the degree of `P` is less than the degree of `Q`, the
monomial `∏ i, X i ^ (|S i| - 1)` is of maximal degree in this combination, and the combinatorial
Nullstellensatz gives a point of the grid at which it does not vanish.

## Main results

* `TopComb.sum_card_sub_one_le_totalDegree`: the statement for polynomials over a domain.
* `TopComb.sum_card_sub_one_le_card_equations`: the statement for affine linear equations.
* `TopComb.alon_furedi_grid`: the theorem for hyperplanes and grids over a field.
* `TopComb.alon_furedi_cube`: the theorem for the vertices of the cube.

## References

* N. Alon, Z. Füredi, *Covering the cube by affine hyperplanes*, European J. Combin. 14 (1993),
  79–83
* N. Alon, *Combinatorial Nullstellensatz*, Combin. Probab. Comput. 8 (1999), 7–29, Theorem 6.3
-/

@[expose] public section

open Finset MvPolynomial

namespace TopComb

variable {ι : Type*} [Fintype ι]

/-- **The Alon–Füredi theorem for polynomials.** A polynomial over a domain that vanishes at all
points of a finite grid except `p` has total degree at least `∑ i, (|S i| - 1)`. -/
theorem sum_card_sub_one_le_totalDegree {R : Type*} [CommRing R] [IsDomain R] (S : ι → Finset R)
    (P : MvPolynomial ι R) {p : ι → R} (hp : ∀ i, p i ∈ S i) (hP : eval p P ≠ 0)
    (h : ∀ x : ι → R, (∀ i, x i ∈ S i) → x ≠ p → eval x P = 0) :
    ∑ i, (#(S i) - 1) ≤ P.totalDegree := by
  classical
  by_contra! hlt
  let _ : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  let m : MonomialOrder ι := MonomialOrder.lex
  let Q : MvPolynomial ι R := ∏ i, ∏ s ∈ (S i).erase (p i), (X i - C s)
  let t : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => #(S i) - 1
  have htdeg : t.degree = ∑ i, (#(S i) - 1) := by
    simp [t, Finsupp.degree_eq_sum]
  have hmonic : m.Monic Q :=
    MonomialOrder.Monic.prod fun i _ => MonomialOrder.Monic.prod fun s _ => m.monic_X_sub_C i s
  have hdeg : m.degree Q = t := by
    rw [m.degree_prod fun i _ => prod_ne_zero_iff.2 fun s _ => (m.monic_X_sub_C i s).ne_zero]
    simp_rw [m.degree_prod fun s _ => (m.monic_X_sub_C _ s).ne_zero, m.degree_X_sub_C]
    ext j
    simp only [Finsupp.finsetSum_apply, sum_const, card_erase_of_mem (hp _), Finsupp.smul_apply,
      Finsupp.single_apply, t, Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [sum_eq_single j (fun i _ h => by simp [h]) (by simp)]
    simp
  have hcoeff : Q.coeff t = 1 := hdeg ▸ hmonic
  have hQdeg : Q.totalDegree ≤ ∑ i, (#(S i) - 1) := by
    refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ => ?_)
    refine (totalDegree_finsetProd _ _).trans ?_
    rw [← card_erase_of_mem (hp i), card_eq_sum_ones]
    exact sum_le_sum fun s _ => (totalDegree_sub_C_le _ _).trans (totalDegree_X i).le
  have hQp : eval p Q ≠ 0 := by
    simp only [Q, map_prod, eval_sub, eval_X, eval_C]
    exact prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun s hs =>
      sub_ne_zero.2 (ne_of_mem_erase hs).symm
  have hQx (x : ι → R) (hx : ∀ i, x i ∈ S i) (hne : x ≠ p) : eval x Q = 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    simp only [Q, map_prod, eval_sub, eval_X, eval_C]
    exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_erase.2 ⟨hi, hx i⟩) (sub_self _))
  let f : MvPolynomial ι R := C (eval p Q) * P - C (eval p P) * Q
  have hPt : P.coeff t = 0 := coeff_eq_zero_of_totalDegree_lt (by
    rwa [← Finsupp.degree_apply, htdeg])
  have hft : f.coeff t ≠ 0 := by
    simpa [f, coeff_C_mul, hPt, hcoeff] using hP
  have hfdeg : f.totalDegree = t.degree := by
    refine le_antisymm ?_ (le_totalDegree (mem_support_iff.2 hft))
    rw [htdeg]
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact hlt.le
    · refine (totalDegree_mul _ _).trans ?_
      rwa [totalDegree_C, zero_add]
  obtain ⟨x, hx, hne⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero f t hft hfdeg S
    fun i => by
      have := card_pos.2 ⟨p i, hp i⟩
      simp only [t, Finsupp.equivFunOnFinite_symm_apply_apply]
      omega
  apply hne
  by_cases hxp : x = p
  · simp [f, hxp, mul_comm]
  · simp [f, h x hx hxp, hQx x hx hxp]

/-- **The Alon–Füredi theorem for equations.** If every point of a finite grid except `p` satisfies
one of the affine linear equations `⟨a j, x⟩ = b j`, `j ∈ J`, and `p` satisfies none of them, then
there are at least `∑ i, (|S i| - 1)` equations. -/
theorem sum_card_sub_one_le_card_equations {R κ : Type*} [CommRing R] [IsDomain R]
    (S : ι → Finset R) (J : Finset κ) (a : κ → ι → R) (b : κ → R) {p : ι → R}
    (hp : ∀ i, p i ∈ S i) (hne : ∀ j ∈ J, a j ⬝ᵥ p ≠ b j)
    (hcov : ∀ x : ι → R, (∀ i, x i ∈ S i) → x ≠ p → ∃ j ∈ J, a j ⬝ᵥ x = b j) :
    ∑ i, (#(S i) - 1) ≤ #J := by
  classical
  let L (j : κ) : MvPolynomial ι R := ∑ i, C (a j i) * X i - C (b j)
  have hL (j : κ) (x : ι → R) : eval x (L j) = a j ⬝ᵥ x - b j := by
    simp [L, dotProduct]
  have hLdeg (j : κ) : (L j).totalDegree ≤ 1 := by
    refine (totalDegree_sub_C_le _ _).trans (totalDegree_finsetSum_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, totalDegree_X]
  refine (sum_card_sub_one_le_totalDegree S (∏ j ∈ J, L j) hp ?_ fun x hx hxp => ?_).trans ?_
  · rw [map_prod]
    exact prod_ne_zero_iff.2 fun j hj => by rw [hL]; exact sub_ne_zero.2 (hne j hj)
  · obtain ⟨j, hj, hjx⟩ := hcov x hx hxp
    rw [map_prod]
    exact prod_eq_zero hj (by rw [hL, hjx, sub_self])
  · refine (totalDegree_finsetProd _ _).trans ?_
    rw [card_eq_sum_ones]
    exact sum_le_sum fun j _ => hLdeg j

variable {K : Type*} [Field K]

/-- **The Alon–Füredi theorem for grids.** A finite set of hyperplanes in `K^ι` that covers all
points of a finite grid `∏ i, S i` except `p`, and does not cover `p`, has at least
`∑ i, (|S i| - 1)` elements. -/
theorem alon_furedi_grid (S : ι → Finset K) {p : ι → K} (hp : ∀ i, p i ∈ S i)
    (𝓗 : Finset (Set (ι → K))) (h𝓗 : ∀ H ∈ 𝓗, IsHyperplane H) (hpH : ∀ H ∈ 𝓗, p ∉ H)
    (hcov : ∀ x : ι → K, (∀ i, x i ∈ S i) → x ≠ p → ∃ H ∈ 𝓗, x ∈ H) :
    ∑ i, (#(S i) - 1) ≤ #𝓗 := by
  choose! a ha using h𝓗
  have hb (H : Set (ι → K)) (hH : H ∈ 𝓗) : ∃ b, H = {x | a H ⬝ᵥ x = b} := (ha H hH).2
  choose! b hb using hb
  have hmem {H : Set (ι → K)} (hH : H ∈ 𝓗) (x : ι → K) : x ∈ H ↔ a H ⬝ᵥ x = b H :=
    Set.ext_iff.1 (hb H hH) x
  exact sum_card_sub_one_le_card_equations S 𝓗 a b hp
    (fun H hH => (hmem hH p).not.1 (hpH H hH)) fun x hx hxp =>
      let ⟨H, hH, hxH⟩ := hcov x hx hxp
      ⟨H, hH, (hmem hH x).1 hxH⟩

variable (ι K) in
/-- The set `{0, 1}^ι` of the vertices of the cube, as a subset of `K^ι`. -/
def cubeVertices : Set (ι → K) :=
  {v | ∀ i, v i = 0 ∨ v i = 1}

/-- **The Alon–Füredi theorem.** A finite set of hyperplanes in `K^ι` that covers all vertices of
the cube `{0, 1}^ι` except the origin, and does not cover the origin, has at least `|ι|` elements.
Theorem 2.1 of arXiv:2507.00773, for all fields. -/
theorem alon_furedi_cube (𝓗 : Finset (Set (ι → K))) (h𝓗 : ∀ H ∈ 𝓗, IsHyperplane H)
    (h0 : ∀ H ∈ 𝓗, (0 : ι → K) ∉ H)
    (hcov : ∀ v ∈ cubeVertices ι K, v ≠ 0 → ∃ H ∈ 𝓗, v ∈ H) :
    Fintype.card ι ≤ #𝓗 := by
  classical
  simpa using alon_furedi_grid (fun _ => ({0, 1} : Finset K)) (p := 0) (fun i => by simp) 𝓗 h𝓗 h0
    fun x hx => hcov x fun i => by simpa using hx i

end TopComb
