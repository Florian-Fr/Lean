module

public import TopComb.Index.Products.Ideal
public import Mathlib.Algebra.MvPolynomial.Rename

@[expose] public section

/-!
# The coefficient form of Ramos's parity invariant

For a product of spheres with dimensions `n i` and a family of real one-dimensional characters
`χ j`, `ramosParity n χ` is the coefficient of `∏ i, X i ^ n i` in `∏ j, ∑ i ∈ χ j, X i`
over `ZMod 2`. Its recursion is the coefficient form of Theorem 2.5 of arXiv:1902.00935,
Y. H. Chan, S. Chen, F. Frick, J. T. Hull, *Borsuk-Ulam theorems for products of spheres and
Stiefel manifolds revisited*. The obstruction theorem follows from the Fadell–Husseini
criterion for products of spheres. The coefficient invariant is defined without using degrees
of maps on the boundary of a product of hemispheres.

The character index type may be any finite type. Zero-dimensional sphere factors are removed
by restricting characters to the remaining generators, as in Remark 2.6 of the paper.
-/

noncomputable section

open MvPolynomial Finset

namespace TopComb.Products

/-- The coefficient form of Ramos's parity invariant from Section 2 of arXiv:1902.00935. -/
def ramosParity {k : ℕ} {ι : Type*} [Fintype ι] (n : Fin k → ℕ)
    (χ : ι → Finset (Fin k)) : ZMod 2 :=
  (∏ j, ∑ i ∈ χ j, (X i : MvPolynomial (Fin k) (ZMod 2))).coeff
    (Finsupp.equivFunOnFinite.symm n)

/-- Enumerating the character summands does not change their parity. -/
theorem ramosParity_reindex {k : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (n : Fin k → ℕ) (χ : ι → Finset (Fin k)) (e : κ ≃ ι) :
    ramosParity n (χ ∘ e) = ramosParity n χ := by
  unfold ramosParity
  exact congrArg
    (fun p : MvPolynomial (Fin k) (ZMod 2) => p.coeff (Finsupp.equivFunOnFinite.symm n))
    (Fintype.prod_equiv e _ _ (fun _ => rfl))

/-- The coefficient invariant equals the parity of the number of choice functions. -/
theorem ramosParity_eq_choiceCount {k N : ℕ} (n : Fin k → ℕ)
    (χ : Fin N → Finset (Fin k)) :
    ramosParity n χ = (choiceCount n χ : ZMod 2) := by
  have hp : (∏ j, ∑ i ∈ χ j, (X i : MvPolynomial (Fin k) (ZMod 2))) =
      map (Int.castRingHom (ZMod 2))
        (∏ j, ∑ i ∈ χ j, (X i : MvPolynomial (Fin k) ℤ)) := by
    simp [map_prod, map_sum]
  rw [ramosParity, hp, coeff_map, ← choiceCount_eq_coeff]
  simp

/-- A nonzero coefficient is precisely an odd number of choice functions. -/
theorem ramosParity_ne_zero_iff_odd {k N : ℕ} (n : Fin k → ℕ)
    (χ : Fin N → Finset (Fin k)) :
    ramosParity n χ ≠ 0 ↔ Odd (choiceCount n χ) := by
  rw [ramosParity_eq_choiceCount, Ne, ZMod.natCast_eq_zero_iff_even,
    Nat.not_even_iff_odd]

/-- The value one is precisely an odd number of choice functions. -/
theorem ramosParity_eq_one_iff_odd {k N : ℕ} (n : Fin k → ℕ)
    (χ : Fin N → Finset (Fin k)) :
    ramosParity n χ = 1 ↔ Odd (choiceCount n χ) := by
  rw [ramosParity_eq_choiceCount, ZMod.natCast_eq_one_iff_odd]

/-- Reindexing the sphere factors and their characters preserves the coefficient invariant. -/
theorem ramosParity_reindex_factors {k l : ℕ} {ι : Type*} [Fintype ι]
    (n : Fin k → ℕ) (χ : ι → Finset (Fin k)) (e : Fin k ≃ Fin l) :
    ramosParity (n ∘ e.symm) (fun j => (χ j).image e) = ramosParity n χ := by
  classical
  have hp : (∏ j, ∑ i ∈ (χ j).image e, (X i : MvPolynomial (Fin l) (ZMod 2))) =
      rename e (∏ j, ∑ i ∈ χ j, (X i : MvPolynomial (Fin k) (ZMod 2))) := by
    rw [map_prod]
    refine prod_congr rfl fun j _ => ?_
    rw [map_sum, sum_image]
    · simp only [rename_X]
    · exact fun _ _ _ _ h => e.injective h
  have hn : (Finsupp.equivFunOnFinite.symm n).mapDomain e =
      Finsupp.equivFunOnFinite.symm (n ∘ e.symm) := by
    ext i
    simp [Finsupp.mapDomain_equiv_apply]
  rw [ramosParity, hp, ← hn, coeff_rename_mapDomain e e.injective]
  rfl

private theorem exponent_sub_single {k : ℕ} (n : Fin k → ℕ) (i : Fin k) :
    Finsupp.equivFunOnFinite.symm n - Finsupp.single i 1 =
      Finsupp.equivFunOnFinite.symm (Function.update n i (n i - 1)) := by
  ext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- Theorem 2.5 of arXiv:1902.00935 in coefficient form: appending one character decreases
one of its participating positive exponents by one. Terms with exponent zero are omitted. -/
theorem ramosParity_snoc {k N : ℕ} (n : Fin k → ℕ)
    (χ : Fin N → Finset (Fin k)) (c : Finset (Fin k)) :
    ramosParity n (Fin.snoc χ c) =
      ∑ i ∈ c.filter (fun i => n i ≠ 0),
        ramosParity (Function.update n i (n i - 1)) χ := by
  classical
  unfold ramosParity
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [mul_sum, coeff_sum, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_mul_X', exponent_sub_single]
  simp only [Finsupp.mem_support_iff, Finsupp.coe_equivFunOnFinite_symm]

/-- Equation (2) in Remark 2.7 of arXiv:1902.00935: a singleton character reduces its
positive exponent by one. -/
theorem ramosParity_snoc_singleton {k N : ℕ} (n : Fin k → ℕ)
    (χ : Fin N → Finset (Fin k)) (i : Fin k) (hi : n i ≠ 0) :
    ramosParity n (Fin.snoc χ {i}) =
      ramosParity (Function.update n i (n i - 1)) χ := by
  rw [ramosParity_snoc]
  rw [sum_filter]
  simp [hi]

/-- A character on a zero-dimensional factor contributes no top-degree coefficient. -/
theorem ramosParity_snoc_singleton_zero {k N : ℕ} (n : Fin k → ℕ)
    (χ : Fin N → Finset (Fin k)) (i : Fin k) (hi : n i = 0) :
    ramosParity n (Fin.snoc χ {i}) = 0 := by
  rw [ramosParity_snoc]
  rw [sum_filter]
  simp [hi]

/-- The parity for the sum of `n i` copies of each generator character is one, as in
Remark 2.7 of arXiv:1902.00935. -/
theorem ramosParity_singletons {k : ℕ} (n : Fin k → ℕ) :
    ramosParity n (fun j : Σ i : Fin k, Fin (n i) => {j.1}) = 1 := by
  classical
  unfold ramosParity
  rw [Fintype.prod_sigma]
  simp only [sum_singleton, prod_const, card_univ, Fintype.card_fin]
  rw [prod_X_pow_eq_monomial]
  simp

/-- Restrict a character to all but the last generator. -/
def restrictCharacter {k : ℕ} (c : Finset (Fin (k + 1))) : Finset (Fin k) :=
  univ.filter fun i => i.castSucc ∈ c

@[simp]
theorem mem_restrictCharacter {k : ℕ} (c : Finset (Fin (k + 1))) (i : Fin k) :
    i ∈ restrictCharacter c ↔ i.castSucc ∈ c := by
  simp [restrictCharacter]

private theorem killCompl_castSucc_X {k : ℕ} (i : Fin k) :
    killCompl (R := ZMod 2) (Fin.castSucc_injective k) (X i.castSucc) = X i := by
  rw [← rename_X Fin.castSucc i, killCompl_rename_app]

private theorem killCompl_last_X (k : ℕ) :
    killCompl (R := ZMod 2) (Fin.castSucc_injective k) (X (Fin.last k)) = 0 := by
  simp [killCompl]

private theorem killCompl_character {k : ℕ} (c : Finset (Fin (k + 1))) :
    killCompl (R := ZMod 2) (Fin.castSucc_injective k) (∑ i ∈ c, X i) =
      ∑ i ∈ restrictCharacter c, X i := by
  rw [map_sum]
  calc
    _ = ∑ i : Fin (k + 1),
        if i ∈ c then killCompl (R := ZMod 2) (Fin.castSucc_injective k) (X i) else 0 := by
      simp
    _ = _ := by
      rw [Fin.sum_univ_castSucc]
      simp [killCompl_castSucc_X, killCompl_last_X, restrictCharacter, sum_filter]

/-- Remark 2.6 of arXiv:1902.00935 in coefficient form: a zero-dimensional final sphere
factor is removed by forgetting the last generator of every character. -/
theorem ramosParity_zero_factor {k : ℕ} {ι : Type*} [Fintype ι]
    (n : Fin k → ℕ) (χ : ι → Finset (Fin (k + 1))) :
    ramosParity (Fin.snoc n 0) χ = ramosParity n (fun j => restrictCharacter (χ j)) := by
  have hn : (Finsupp.equivFunOnFinite.symm n).mapDomain Fin.castSucc =
      Finsupp.equivFunOnFinite.symm (Fin.snoc n 0) := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Finsupp.mapDomain_of_notMem_range]
      · simp
      · rintro ⟨j, hj⟩
        exact j.castSucc_ne_last hj
    · simp [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective k)]
  unfold ramosParity
  rw [← hn, ← coeff_killCompl (Fin.castSucc_injective k), map_prod]
  simp_rw [killCompl_character]

/-- A nonzero coefficient gives the Fadell–Husseini obstruction for the product of spheres. -/
theorem not_mem_span_of_ramosParity_ne_zero {k : ℕ} {ι : Type*} [Fintype ι]
    (n : Fin k → ℕ) (χ : ι → Finset (Fin k)) (h : ramosParity n χ ≠ 0) :
    (∏ j, ∑ i ∈ χ j, (X i : MvPolynomial (Fin k) (ZMod 2))) ∉
      Ideal.span (Set.range fun i => X i ^ (n i + 1)) := by
  rw [not_mem_span_X_pow_iff]
  exact ⟨Finsupp.equivFunOnFinite.symm n, fun _ => le_rfl, h⟩

/-- The zero conclusion of Lemma 2.4 of arXiv:1902.00935 for the coefficient invariant.
Every equivariant map to the character representation has a zero when its parity is one. -/
theorem exists_zero_of_ramosParity {k : ℕ} {ι : Type*} [Fintype ι]
    (n : Fin k → ℕ) (χ : ι → Finset (Fin k)) (h : ramosParity n χ = 1)
    (F : (∀ i, Examples.Sphere (n i)) → ι → ℝ) (hF : Continuous F)
    (heq : ∀ x i j,
      F (Function.update x i (-x i)) j = (if i ∈ χ j then -1 else 1) * F x j) :
    ∃ x, F x = 0 :=
  exists_zero_of_not_mem_span n χ
    (not_mem_span_of_ramosParity_ne_zero n χ (by rw [h]; exact one_ne_zero)) F hF heq

end TopComb.Products
