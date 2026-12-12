module

public import TopComb.MassPartition.MomentCurve.Classify

/-!
# Zeros of the interval reference map on the slice `p(0) = 0`

For `ℓ = 1` (arXiv:1509.02959, Section 4, Lemma 3.13) the relevant cell lies in the slice where
the first polynomial vanishes at `0`: `x₀ = p(0) = 0`. For intervals in `[0, ∞)` and
`2c = 3m + 1`, a zero `x` of the reference map with `x₀ = 0` has `p = X · p₁`, and the pair
`(p₁, q)` of degrees at most `c − 1` and `c` is classified as in `Classify.lean`: `p₁` and `q` are
multiples of `rootPoly (cutSet S)` and `rootPoly (cutSet Sᶜ)` with `2|S| = m + 1`
(`zero_normalForm₁`). Since all these roots are positive, `p₁(0) = x₁` and `q(0) = y₀` do not
vanish: no zero lies on the walls `x₁ = 0`, `y₀ = 0` of the slice (`ref_not_mem_zeroSet_wall₁`).
-/

@[expose] public section

noncomputable section

open Finset Polynomial MeasureTheory TopComb.Dihedral TopComb.Products

namespace TopComb.MassPartition

variable {c e m : ℕ}

/-- On intervals in `[0, ∞)` the factor `X` does not change the regions. -/
theorem refRegion_X_mul {a b : Fin m → ℝ} (ha : ∀ l, 0 ≤ a l) (P Q : ℝ[X]) (l : Fin m)
    (β : Fin 2 → ZMod 2) : refRegion a b (X * P) Q l β = refRegion a b P Q l β := by
  ext t
  simp only [refRegion, Set.mem_ofPred_eq, eval_mul, eval_X, and_congr_right_iff]
  intro ht
  have hpos : 0 < t := (ha l).trans_lt ht.1
  rw [mul_left_comm, mul_pos_iff_of_pos_left hpos]

/-- A polynomial with vanishing constant coefficient is `X · divX`. -/
theorem eq_X_mul_divX {P : ℝ[X]} (h : P.coeff 0 = 0) : P = X * P.divX := by
  conv_lhs => rw [← X_mul_divX_add P, h, C_0, add_zero]

theorem natDegree_divX_le {P : ℝ[X]} {d : ℕ} (h : P.natDegree ≤ d + 1) :
    P.divX.natDegree ≤ d := by
  rw [natDegree_divX_eq_natDegree_tsub_one]
  omega

theorem coeff_zero_refPoly (x : EuclideanSpace ℝ (Fin (c + e + 1))) :
    (refPoly c e x).coeff 0 = x 0 := by
  have h := coeff_refPoly (c := c) (e := e) x 0
  simp only [Fin.val_zero] at h
  rw [h, uIdx_zero]

theorem eval_zero_divX_refPoly (x : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) :
    (refPoly (c + 1) e x).divX.eval 0 = x 1 := by
  have h := coeff_refPoly (c := c + 1) (e := e) x 1
  simp only [Fin.val_one] at h
  rw [← coeff_zero_eq_eval_zero, coeff_divX, zero_add, h]
  refine congrArg (fun j => x j) (Fin.ext ?_)
  simp only [uIdx_val, Fin.val_one]
  rw [Fin.val_one']
  exact (Nat.one_mod_eq_one.mpr (by omega)).symm

/-- **Zeros on the slice `x₀ = 0`**: for `2c = 3m + 1` and intervals in `[0, ∞)`, the
polynomials of a zero `x` with `x₀ = 0` are `p = X p₁` and `q` with `p₁`, `q` multiples of
`rootPoly (cutSet S)`, `rootPoly (cutSet Sᶜ)`, `S = midSet p₁`, `2|S| = m + 1`. -/
theorem zero_normalForm₁ {a b : Fin m → ℝ} (hI : Intervals a b) (ha : ∀ l, 0 ≤ a l)
    (hc : 2 * (c + 1) = 3 * m + 1) {x : Pt (c + 1 + e)}
    (hx : x ∈ zeroSet (refF (c + 1) e a b) (refG (c + 1) e))
    (h0 : (x 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) 0 = 0) :
    let P₁ := (refPoly (c + 1) e (x 0)).divX
    let Q := refPoly (c + 1) e (x 1)
    2 * (midSet a b P₁).card = m + 1 ∧
      refPoly (c + 1) e (x 0) = X * P₁ ∧
      P₁.roots.toFinset = cutSet a b (midSet a b P₁) ∧
      Q.roots.toFinset = cutSet a b (midSet a b P₁)ᶜ ∧
      P₁ = C P₁.leadingCoeff * rootPoly (cutSet a b (midSet a b P₁)) ∧
      Q = C Q.leadingCoeff * rootPoly (cutSet a b (midSet a b P₁)ᶜ) := by
  intro P₁ Q
  have hP := refPoly_ne_zero (c := c + 1) (e := e)
    (x := (x 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1)))) (by rw [zeroSet_uNorm hx]; norm_num)
  have hQ := refPoly_ne_zero (c := c + 1) (e := e)
    (x := (x 1 : EuclideanSpace ℝ (Fin (c + 1 + e + 1)))) (by rw [zeroSet_uNorm hx]; norm_num)
  have hPX : refPoly (c + 1) e (x 0) = X * P₁ :=
    eq_X_mul_divX (by rw [coeff_zero_refPoly, h0])
  have hP₁ : P₁ ≠ 0 := fun h => hP (by rw [hPX, h, mul_zero])
  have hreg : ∀ l β, volume.real (refRegion a b P₁ Q l β) = (b l - a l) / 4 := fun l β => by
    rw [← refRegion_X_mul ha, ← hPX]
    exact zeroSet_measure hI.lt hx l β
  obtain ⟨hPr, hQr, hPe, hQe, hcard, -⟩ := roots_eq_cutSet hI hP₁ hQ (dP := c) (dQ := c + 1)
    (natDegree_divX_le (natDegree_refPoly_le _)) (natDegree_refPoly_le _) (by omega) hreg
  refine ⟨?_, hPX, hPr, hQr, hPe, hQe⟩
  rw [hI.card_cutSet] at hcard
  have := Finset.card_compl_add_card (midSet a b P₁)
  simp only [Fintype.card_fin] at this
  omega

/-- **No zeros on the walls of the slice**: a zero with `x₀ = 0` has `x₁ ≠ 0` and `y₀ ≠ 0`. -/
theorem ref_not_mem_zeroSet_wall₁ {a b : Fin m → ℝ} (hI : Intervals a b) (ha : ∀ l, 0 ≤ a l)
    (hc : 2 * (c + 1) = 3 * m + 1) (p : Pt (c + 1 + e))
    (h0 : (p 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) 0 = 0)
    (h : (p 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) 1 = 0 ∨
      (p 1 : EuclideanSpace ℝ (Fin (c + 1 + e + 1))) 0 = 0) :
    p ∉ zeroSet (refF (c + 1) e a b) (refG (c + 1) e) := by
  intro hp
  obtain ⟨-, -, hPr, hQr, -, -⟩ := zero_normalForm₁ hI ha hc hp h0
  have hP := refPoly_ne_zero (c := c + 1) (e := e)
    (x := (p 0 : EuclideanSpace ℝ (Fin (c + 1 + e + 1)))) (by rw [zeroSet_uNorm hp]; norm_num)
  have hQ := refPoly_ne_zero (c := c + 1) (e := e)
    (x := (p 1 : EuclideanSpace ℝ (Fin (c + 1 + e + 1)))) (by rw [zeroSet_uNorm hp]; norm_num)
  have hP₁ : (refPoly (c + 1) e (p 0)).divX ≠ 0 := fun h' => hP (by
    rw [eq_X_mul_divX (P := refPoly (c + 1) e (p 0)) (by rw [coeff_zero_refPoly, h0]), h',
      mul_zero])
  rcases h with h | h
  · have hmem : (0 : ℝ) ∈ (refPoly (c + 1) e (p 0)).divX.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hP₁, IsRoot, eval_zero_divX_refPoly, h]
    rw [hPr] at hmem
    exact lt_irrefl 0 (hI.cutSet_pos ha hmem)
  · have hmem : (0 : ℝ) ∈ (refPoly (c + 1) e (p 1)).roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hQ, IsRoot, ← coeff_zero_eq_eval_zero,
        coeff_zero_refPoly, h]
    rw [hQr] at hmem
    exact lt_irrefl 0 (hI.cutSet_pos ha hmem)

end TopComb.MassPartition
