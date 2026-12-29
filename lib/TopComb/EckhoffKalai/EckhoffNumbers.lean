module

public import Mathlib.Algebra.Polynomial.Taylor
public import TopComb.AlgebraicShifting.KruskalKatona

/-!
# The numbers of Eckhoff

Let `F k` be the number of faces with `k` elements of a finite complex, where the empty face is
counted, so `F k = f_{k - 1}` for the f-vector `f`. For `d ≥ 0` the numbers of Eckhoff are `F k` for
`k ≤ d` and `∑ j, (-1)^j C(k - d - 1 + j, j) F (k + j)` for `k > d`
(`TopComb.EckhoffKalai.eckhoffNumber`). In the notation with dimensions these are the numbers `h_i =
f_i` for `i < d` and `h_i = ∑ j, (-1)^j C(i + j - d, j) f_{i + j}` for `i ≥ d`, with `i = k - 1`.

* `TopComb.EckhoffKalai.IsEckhoffVector`: the conditions of Eckhoff for the numbers of faces of
  `d`-representable complexes.
* `TopComb.EckhoffKalai.IsLevelSequence`: the numbers `a j`, `j ≥ 0`, with `a 0 = F d` and
  `F (d + 1 + r) = ∑ s, C(s, r) a (s + 1)`, together with the inequalities `a (j + 1) + ∂_d (a (j +
  1)) ≤ a j`.
* `TopComb.EckhoffKalai.isEckhoffVector_iff_exists_isLevelSequence`: the relation between the
  numbers of faces and the numbers of Eckhoff can be inverted.

## References

* G. Kalai, *Characterization of f-vectors of families of convex sets in `ℝ^d`, Part I: Necessity
  of Eckhoff's conditions*, Israel J. Math. 48 (1984), 175–195.
-/

@[expose] public section

open Finset Polynomial TopComb.AlgebraicShifting

namespace TopComb.EckhoffKalai

/-- **The numbers of Eckhoff** of the numbers `F k` of faces with `k` elements, where `F k = 0` for
`k ≥ N`: the number `F k` for `k ≤ d`, and `∑ j < N, (-1)^j C(k - d - 1 + j, j) F (k + j)` for
`k > d`. -/
def eckhoffNumber (N d : ℕ) (F : ℕ → ℕ) (k : ℕ) : ℤ :=
  if k ≤ d then F k else ∑ j ∈ range N, (-1) ^ j * (k - d - 1 + j).choose j * F (k + j)

/-- **The conditions of Eckhoff** for the numbers `F k` of faces with `k` elements, where `F k = 0`
for `k ≥ N`: there is one empty face, the numbers `F k` with `k ≤ d` satisfy the inequalities of
Kruskal and Katona, and the numbers `h k` of Eckhoff satisfy `h (k + 1) ≥ 0` and
`h (k + 1) + ∂_d (h (k + 1)) ≤ h k` for `k ≥ d`. -/
structure IsEckhoffVector (N d : ℕ) (F : ℕ → ℕ) : Prop where
  zero : F 0 = 1
  lowerShadowBound_le : ∀ k < d, lowerShadowBound (k + 1) (F (k + 1)) ≤ F k
  nonneg : ∀ k, d ≤ k → 0 ≤ eckhoffNumber N d F (k + 1)
  add_le : ∀ k, d ≤ k → eckhoffNumber N d F (k + 1) +
    lowerShadowBound d (eckhoffNumber N d F (k + 1)).toNat ≤ eckhoffNumber N d F k

/-- Numbers `a j` with `a 0 = F d` and `F (d + 1 + r) = ∑ s, C(s, r) a (s + 1)` that satisfy the
inequalities `a (j + 1) + ∂_d (a (j + 1)) ≤ a j`. In a shifted complex whose large faces are
determined by their `d` largest elements, `a j` is the number of the faces `T` with `d` elements
such that `T ∪ {0, …, j - 1}` is a face with `d + j` elements. -/
structure IsLevelSequence (d : ℕ) (F a : ℕ → ℕ) : Prop where
  zero : a 0 = F d
  eventually_zero : ∃ M, ∀ j, M ≤ j → a j = 0
  add_le : ∀ j, a (j + 1) + lowerShadowBound d (a (j + 1)) ≤ a j
  eq_sum : ∀ M, (∀ j, M ≤ j → a j = 0) → ∀ r, F (d + 1 + r) =
    ∑ s ∈ range M, s.choose r * a (s + 1)

/-! ### Inversion -/

/-- The polynomial with the coefficients `c q`, `q < N`. -/
private noncomputable def poly (N : ℕ) (c : ℕ → ℤ) : ℤ[X] := ∑ q ∈ range N, C (c q) * X ^ q

private theorem coeff_poly {N : ℕ} {c : ℕ → ℤ} (h : ∀ q, N ≤ q → c q = 0) (n : ℕ) :
    (poly N c).coeff n = c n := by
  rw [poly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (range N) n c]
  split_ifs with h1
  · rfl
  · exact (h n (not_lt.1 fun h2 => h1 (mem_range.2 h2))).symm

private theorem coeff_taylor_poly (N : ℕ) (c : ℕ → ℤ) (r : ℤ) (n : ℕ) :
    (taylor r (poly N c)).coeff n = ∑ q ∈ range N, r ^ (q - n) * q.choose n * c q := by
  rw [poly, map_sum, finsetSum_coeff]
  refine sum_congr rfl fun q _ => ?_
  rw [taylor_apply, mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul, coeff_X_add_C_pow]
  ring

/-- **Binomial inversion** of finite sequences. -/
theorem sum_choose_mul_eq_iff {M N : ℕ} {b c : ℕ → ℤ} (hb : ∀ q, M ≤ q → b q = 0)
    (hc : ∀ q, N ≤ q → c q = 0) :
    (∀ r, c r = ∑ s ∈ range M, (s.choose r : ℤ) * b s) ↔
      ∀ s, b s = ∑ q ∈ range N, (-1) ^ (q - s) * (q.choose s : ℤ) * c q := by
  have h1 : (∀ r, c r = ∑ s ∈ range M, (s.choose r : ℤ) * b s) ↔
      poly N c = taylor 1 (poly M b) := by
    rw [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
    refine forall_congr' fun r => ?_
    rw [coeff_poly hc, coeff_taylor_poly]
    simp only [one_pow, one_mul]
  have h2 : (∀ s, b s = ∑ q ∈ range N, (-1) ^ (q - s) * (q.choose s : ℤ) * c q) ↔
      poly M b = taylor (-1) (poly N c) := by
    rw [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
    refine forall_congr' fun r => ?_
    rw [coeff_poly hb, coeff_taylor_poly]
  rw [h1, h2]
  constructor
  · intro h
    rw [h, taylor_taylor, neg_add_cancel, taylor_zero]
  · intro h
    rw [h, taylor_taylor, add_neg_cancel, taylor_zero]

variable {N d : ℕ} {F a : ℕ → ℕ}

theorem eckhoffNumber_of_le {k : ℕ} (hk : k ≤ d) : eckhoffNumber N d F k = F k := ite_eq_left hk

/-- The numbers of Eckhoff above `d` as sums over the numbers of faces. -/
theorem eckhoffNumber_add (hF : ∀ k, N ≤ k → F k = 0) (s : ℕ) : eckhoffNumber N d F (d + 1 + s) =
    ∑ q ∈ range N, (-1) ^ (q - s) * (q.choose s : ℤ) * F (d + 1 + q) := by
  have h1 : ∀ q ∈ range N, q ∉ Ico s N → (-1) ^ (q - s) * (q.choose s : ℤ) * F (d + 1 + q) = 0 := by
    intro q hq hqs
    rw [mem_range] at hq
    rw [mem_Ico, not_and, not_lt] at hqs
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [eckhoffNumber, ite_eq_right (by omega),
    ← sum_subset (fun q hq => mem_range.2 (mem_Ico.1 hq).2) h1, sum_Ico_eq_sum_range]
  rw [← sum_subset (range_mono (Nat.sub_le N s)) fun j _ hj => ?_]
  · refine sum_congr rfl fun j _ => ?_
    rw [show d + 1 + s - d - 1 + j = s + j by omega, Nat.add_sub_cancel_left, Nat.choose_symm_add,
      add_assoc (d + 1)]
  · rw [mem_range] at hj
    rw [hF _ (by omega)]
    simp

/-- The numbers `a (s + 1)` of a level sequence are the numbers of Eckhoff. -/
theorem IsLevelSequence.eckhoffNumber_eq (h : IsLevelSequence d F a) (hF : ∀ k, N ≤ k → F k = 0)
    (j : ℕ) : eckhoffNumber N d F (d + j) = a j := by
  rcases j with _ | s
  · rw [Nat.add_zero, eckhoffNumber_of_le le_rfl, h.zero]
  · obtain ⟨M, hM⟩ := h.eventually_zero
    rw [show d + (s + 1) = d + 1 + s by omega, eckhoffNumber_add hF]
    refine ((sum_choose_mul_eq_iff (M := M) (b := fun s => (a (s + 1) : ℤ))
      (c := fun q => (F (d + 1 + q) : ℤ)) (fun q hq => ?_) fun q hq => ?_).1 (fun r => ?_) s).symm
    · simp only [hM (q + 1) (by omega), Nat.cast_zero]
    · simp only [hF (d + 1 + q) (by omega), Nat.cast_zero]
    · simp only [h.eq_sum M hM r, Nat.cast_sum, Nat.cast_mul]

/-- **Eckhoff's conditions and level sequences.** -/
theorem isEckhoffVector_iff_exists_isLevelSequence (hF : ∀ k, N ≤ k → F k = 0) :
    IsEckhoffVector N d F ↔ F 0 = 1 ∧ (∀ k < d, lowerShadowBound (k + 1) (F (k + 1)) ≤ F k) ∧
      ∃ a, IsLevelSequence d F a := by
  constructor
  · intro h
    refine ⟨h.zero, h.lowerShadowBound_le, fun j => (eckhoffNumber N d F (d + j)).toNat, ?_⟩
    have hcast : ∀ j, ((eckhoffNumber N d F (d + j)).toNat : ℤ) = eckhoffNumber N d F (d + j) := by
      rintro (_ | j)
      · rw [Nat.add_zero, eckhoffNumber_of_le le_rfl, Int.toNat_natCast]
      · exact Int.toNat_of_nonneg (h.nonneg (d + j) (by omega))
    have hzero : ∀ s, N ≤ s → eckhoffNumber N d F (d + 1 + s) = 0 := fun s hs => by
      rw [eckhoffNumber_add hF]
      refine sum_eq_zero fun q hq => ?_
      rw [Nat.choose_eq_zero_of_lt (by have := mem_range.1 hq; omega)]
      simp
    refine ⟨?_, ⟨N + 1, fun j hj => ?_⟩, fun j => ?_, fun M hM r => ?_⟩
    · rw [Nat.add_zero, eckhoffNumber_of_le le_rfl, Int.toNat_natCast]
    · rw [show d + j = d + 1 + (j - 1) by omega, hzero _ (by omega), Int.toNat_zero]
    · have h1 := h.add_le (d + j) (by omega)
      rw [show d + j + 1 = d + (j + 1) from rfl, ← hcast (j + 1), ← hcast j,
        Int.toNat_natCast] at h1
      exact_mod_cast h1
    · have h1 := (sum_choose_mul_eq_iff (M := M)
        (b := fun s => eckhoffNumber N d F (d + 1 + s)) (c := fun q => (F (d + 1 + q) : ℤ))
        (fun q hq => ?_) fun q hq => ?_).2 (fun s => eckhoffNumber_add hF s) r
      · have h2 : ∀ s, eckhoffNumber N d F (d + 1 + s) =
            ((eckhoffNumber N d F (d + (s + 1))).toNat : ℤ) := fun s => by
          rw [hcast, show d + (s + 1) = d + 1 + s by omega]
        simp only [h2] at h1
        exact_mod_cast h1
      · have h2 := hcast (q + 1)
        rw [hM (q + 1) (by omega), show d + (q + 1) = d + 1 + q by omega] at h2
        exact h2.symm
      · simp only [hF (d + 1 + q) (by omega), Nat.cast_zero]
  · rintro ⟨h0, h1, a, ha⟩
    have h2 : ∀ k, d ≤ k → eckhoffNumber N d F k = a (k - d) := fun k hk => by
      rw [← ha.eckhoffNumber_eq hF, Nat.add_sub_cancel' hk]
    refine ⟨h0, h1, fun k hk => ?_, fun k hk => ?_⟩
    · rw [h2 _ (by omega)]
      exact Int.natCast_nonneg _
    · rw [h2 _ (by omega), h2 k hk, Int.toNat_natCast, show k + 1 - d = k - d + 1 by omega]
      exact_mod_cast ha.add_le (k - d)

end TopComb.EckhoffKalai
