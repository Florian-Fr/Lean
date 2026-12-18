module

public import TopComb.Cohomology.Grassmann.ModTwoAlternant

public section

/-!
# Stabilization in the mod-two alternant quotient

Specializing the last root to zero sends the staircase alternant to the shorter staircase
times the product of all remaining roots. Multiplication by this product shifts every
exponent by one, so increasing both the rank and the ambient dimension by one preserves
nonvanishing of powers of the sum of the roots.
-/

noncomputable section

namespace TopComb.Geometry.ModTwoAlternant

open MvPolynomial Finset TauCeti

/-- Specialize the last variable to zero. -/
def dropLast (k : ℕ) : Roots (k + 1) →+* Roots k :=
  (killCompl (R := ZMod 2) (Fin.castSucc_injective k)).toRingHom

private lemma dropLast_castSucc {k : ℕ} (i : Fin k) :
    dropLast k (X i.castSucc) = X i := by
  change killCompl (Fin.castSucc_injective k) (X i.castSucc) = X i
  rw [← rename_X Fin.castSucc i, killCompl_rename_app]

private lemma dropLast_last (k : ℕ) : dropLast k (X (Fin.last k)) = 0 := by
  change killCompl (Fin.castSucc_injective k) (X (Fin.last k)) = (0 : Roots k)
  simp [killCompl]

theorem dropLast_sum_X (k : ℕ) : dropLast k (∑ i, X i) = ∑ i, X i := by
  rw [map_sum, Fin.sum_univ_castSucc]
  simp only [dropLast_castSucc, dropLast_last, add_zero]

theorem dropLast_truncation {k n : ℕ} {f : Roots (k + 1)}
    (h : f ∈ truncation (k + 1) (n + 1)) : dropLast k f ∈ truncation k (n + 1) := by
  have hle : truncation (k + 1) (n + 1) ≤ Ideal.comap (dropLast k) (truncation k (n + 1)) := by
    rw [truncation, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, map_pow]
    induction i using Fin.lastCases with
    | last => rw [dropLast_last, zero_pow (by omega)]; exact Ideal.zero_mem _
    | cast j => rw [dropLast_castSucc]; exact Ideal.subset_span ⟨j, rfl⟩
  exact hle h

/-- Expansion along the last row after specializing its root to zero. -/
theorem dropLast_staircase (k : ℕ) :
    dropLast k (alternant (Fin (k + 1)) (ZMod 2) (fun i => k + 1 - 1 - i)) =
      (∏ i, X i) * alternant (Fin k) (ZMod 2) (fun i => k - 1 - i) := by
  rw [alternant_def, RingHom.map_det, Matrix.det_succ_row _ (Fin.last k),
    Finset.sum_eq_single (Fin.last k)]
  · simp only [CharTwo.neg_eq, one_pow, one_mul, Fin.succAbove_last,
      RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Fin.val_last,
      Nat.add_sub_cancel, Nat.sub_self, pow_zero, map_one]
    rw [← pow_one (∏ i, (X i : Roots k)), ← alternant_add_const, alternant_def]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Fin.val_castSucc, map_pow, dropLast_castSucc]
    rw [show k - j.val = k - 1 - j.val + 1 by omega]
  · intro j _ hj
    have ht : (j : ℕ) < k := by by_contra! h; exact hj (Fin.ext (by simp; omega))
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_pow,
      dropLast_last, zero_pow (show k + 1 - 1 - j.val ≠ 0 by omega), mul_zero, zero_mul]
  · simp

private theorem truncation_of_mul_prod {k n : ℕ} {f : Roots k}
    (h : f * (∏ i, X i) ∈ truncation k (n + 1)) : f ∈ truncation k n := by
  let e : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 1)
  have he (j : Fin k) : e j = 1 := by simp [e]
  have hprod : (∏ i, (X i : Roots k)) = monomial e 1 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    simp only [he, map_one, one_mul, pow_one]
  rw [hprod] at h
  apply mem_truncation.mpr
  intro d hd
  have hmem : d + e ∈ (f * monomial e 1).support := by
    rw [mem_support_iff, coeff_mul_monomial, mul_one]
    exact mem_support_iff.mp hd
  obtain ⟨i, hi⟩ := mem_truncation.mp h (d + e) hmem
  rw [Finsupp.add_apply, he] at hi
  exact ⟨i, Nat.le_of_succ_le_succ hi⟩

/-- Specialization to one fewer root respects the annihilator ideals when the ambient
dimension is decreased by one as well. -/
theorem dropLast_mem_annihilator {k n : ℕ} {f : Roots (k + 1)}
    (h : f ∈ annihilator (k + 1) (n + 1)) : dropLast k f ∈ annihilator k n := by
  have hm := mem_annihilator.mp h
  have he := dropLast_truncation hm
  rw [map_mul, dropLast_staircase, mul_comm (∏ i, (X i : Roots k)), ← mul_assoc] at he
  exact mem_annihilator.mpr (truncation_of_mul_prod he)

/-- A surviving power of the sum of the roots survives when both dimensions increase by one. -/
theorem sum_X_pow_notMem_annihilator_succ {k n m : ℕ}
    (h : (∑ i, (X i : Roots k)) ^ m ∉ annihilator k n) :
    (∑ i, (X i : Roots (k + 1))) ^ m ∉ annihilator (k + 1) (n + 1) := by
  intro hm
  apply h
  simpa only [map_pow, dropLast_sum_X] using dropLast_mem_annihilator hm

/-- The rank can be increased by any number of variables at fixed codimension. -/
theorem sum_X_pow_notMem_annihilator_raise {k n m : ℕ}
    (h : (∑ i, (X i : Roots k)) ^ m ∉ annihilator k n) (a : ℕ) :
    (∑ i, (X i : Roots (k + a))) ^ m ∉ annihilator (k + a) (n + a) := by
  induction a with
  | zero => exact h
  | succ a ih => exact sum_X_pow_notMem_annihilator_succ ih

/-- A monomial with last exponent `q` and all other exponents below `q` in the product
can only come from the last summand of the power sum. -/
private lemma dropLast_of_mul_psum {k q : ℕ} {f : Roots (k + 1)}
    (h : f * (∑ i, X i ^ q) ∈ truncation (k + 1) (q + 1)) :
    dropLast k f ∈ truncation k q := by
  apply mem_truncation.mpr
  intro d hd
  by_contra! hlt
  let e := d.embDomain Fin.castSuccEmb
  let t := e + Finsupp.single (Fin.last k) q
  have he (i : Fin k) : t i.castSucc = d i := by
    dsimp only [t, e]
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne i.castSucc_ne_last, add_zero]
    exact Finsupp.embDomain_apply_self Fin.castSuccEmb d i
  have hl : t (Fin.last k) = q := by
    have hzero : e (Fin.last k) = 0 := by
      apply Finsupp.embDomain_of_notMem_range
      rintro ⟨i, hi⟩
      exact i.castSucc_ne_last hi
    simp [t, hzero]
  have hh : (f * (∑ i, X i ^ q)).coeff t = (dropLast k f).coeff d := by
    rw [Finset.mul_sum, coeff_sum, Finset.sum_eq_single (Fin.last k)]
    · rw [X_pow_eq_monomial, coeff_mul_monomial, mul_one]
      change f.coeff e = (killCompl (Fin.castSucc_injective k) f).coeff d
      rw [coeff_killCompl]
      unfold e
      rw [Finsupp.embDomain_eq_mapDomain]
      rfl
    · intro j _ hj
      induction j using Fin.lastCases with
      | last => exact (hj rfl).elim
      | cast i =>
        rw [X_pow_eq_monomial, coeff_mul_monomial', ite_eq_right]
        rw [Finsupp.single_le_iff, he, not_le]
        exact hlt i
    · simp
  have hmem := mem_support_iff.mpr (hh ▸ mem_support_iff.mp hd)
  obtain ⟨i, hi⟩ := mem_truncation.mp h t hmem
  induction i using Fin.lastCases with
  | last => rw [hl] at hi; omega
  | cast j => rw [he] at hi; exact (hlt j).not_ge (le_trans (Nat.le_succ _) hi)

/-- A surviving power in rank `k` and ambient dimension `2^s - 1` gives the top possible
power in rank `k + 1` and ambient dimension `2^s + 1` by adding the highest binary digit. -/
theorem sum_X_pow_notMem_annihilator_top_bit {k s : ℕ}
    (h : (∑ i, (X i : Roots k)) ^ (2 ^ s - 1) ∉ annihilator k (2 ^ s - 1)) :
    (∑ i, (X i : Roots (k + 1))) ^ (2 ^ (s + 1) - 1) ∉ annihilator (k + 1) (2 ^ s + 1) := by
  intro hm
  have hq : 0 < 2 ^ s := pow_pos (by decide) _
  rw [mem_annihilator, show 2 ^ (s + 1) - 1 = (2 ^ s - 1) + 2 ^ s by rw [pow_succ]; omega,
    pow_add, sum_pow_char_pow (p := 2), mul_right_comm] at hm
  have he := dropLast_of_mul_psum hm
  rw [map_mul, map_pow, dropLast_sum_X, dropLast_staircase,
    mul_comm (∏ i, (X i : Roots k)), ← mul_assoc] at he
  apply h
  apply mem_annihilator.mpr
  apply truncation_of_mul_prod
  rwa [Nat.sub_add_cancel hq]

end TopComb.Geometry.ModTwoAlternant
