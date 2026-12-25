module

public import TopComb.RegularMaps.BinaryDigits
public import TopComb.WreathSquare.TowerDualDegrees
public import TopComb.WreathSquare.TowerDualProducts

/-!
# Dual Stiefel–Whitney classes for products of iterated spaces

Let `n = 2^{b_1} + ⋯ + 2^{b_r}`, `b_1 < ⋯ < b_r`. The product `∏ Q_{b_i}` of the iterated spaces
`Q_b = WreathTower k b` (`DigitTower k n`) carries the external sum `ξ_{b_1} ⊞ ⋯ ⊞ ξ_{b_r}`
(`digitBundle k n`), a bundle of rank `n`. For `d = k + 1` it is the pullback of the bundle
`ξ_{ℝ^d,n}` over the space of `n`-element subsets of `ℝ^d` under the product maps of the operad of
little cubes, by which the bundle over the configuration space is studied in Section 5 of P. V. M.
Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of
configuration spaces mod 2* (2021), arXiv:2004.12350.

Write `α(n)` for the sum of the binary digits of `n` and `ε(n) = n mod 2`, so that
`(n - ε(n))/2 = n / 2` in natural numbers. Let `2^γ` be the least power of two greater than `d`.

**Theorem 5.13** for `ξ = digitBundle k n`:

* `dualSW_digitBundle_of_two_pow_ne_zero`: `w̄_{(d-1)(n-α(n))}(ξ) ≠ 0` if `d` is a power of two;
* `dualSW_digitBundle_ne_zero`: `w̄_{(d-1)(n-ε(n))/2}(ξ) ≠ 0`;
* `dualSW_digitBundle_of_even_ne_zero`: `w̄_{d(n-ε(n))/2-α(n)+ε(n)}(ξ) ≠ 0` if `d` is even.

**Theorem 5.17** for `(d + 1) ξ`:

* `dualSW_copies_digitBundle_of_two_pow_ne_zero`: `w̄_{(d-1)(n-α(n))} ≠ 0` if `d` is a power of two;
* `totalSW_copies_digitBundle_eq_one`: `w((d + 1) ξ) = 1` if `d + 1` is a power of two;
* `dualSW_copies_digitBundle_ne_zero`: `w̄_{(2^γ-d-1)(n-ε(n))/2} ≠ 0`;
* `dualSW_copies_digitBundle_of_two_pow_mul_ne_zero`, `dualSW_copies_digitBundle_printed_ne_zero`:
  if `2^γ - d - 1 = 2^a z` with odd `z`, then `w̄_N ≠ 0` for
  `N = (2^γ-d-1+2^a)(n-ε(n))/2 - 2^a (α(n)-ε(n))` and, for `n ≥ 2`, for
  `N = (2^γ-d-1+2^a)(n-ε(n))/2 - 2^a α(n)`.

The file `WreathSquare/TowerSumPairs` contains the corresponding statements for
`digitBundle k n ⊞ (d + 1) digitBundle k l` (Theorem 5.21).
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Height TopComb.ProjectionBundle TopComb.WreathSquare

namespace TopComb.WreathTower

/-! ### External sums over a list -/

/-- The product of the spaces `WreathTower k b` for the elements `b` of a list, with its topology.
-/
def sumTowerTop (k : ℕ) : List ℕ → TopCat.{0}
  | [] => TopCat.of Unit
  | b :: L => TopCat.of (sumTowerTop k L × WreathTower k b)

/-- The product of the spaces `WreathTower k b` for the elements `b` of a list. -/
def SumTower (k : ℕ) (L : List ℕ) : Type := sumTowerTop k L

instance (k : ℕ) (L : List ℕ) : TopologicalSpace (SumTower k L) :=
  inferInstanceAs (TopologicalSpace (sumTowerTop k L))

theorem sumTower_nil (k : ℕ) : SumTower k [] = Unit := rfl

theorem sumTower_cons (k b : ℕ) (L : List ℕ) :
    SumTower k (b :: L) = (SumTower k L × WreathTower k b) := rfl

instance (k : ℕ) (L : List ℕ) : Nonempty (SumTower k L) := by
  induction L with
  | nil => exact ⟨()⟩
  | cons b L ih => exact ih.elim fun x ↦ ⟨(x, (inferInstance : Nonempty (WreathTower k b)).some)⟩

theorem finite_cohomology_sumTower (k : ℕ) (L : List ℕ) (i : ℕ) :
    Module.Finite F (H (SumTower k L) i) := by
  induction L generalizing i with
  | nil => exact finite_cohomology k 0 i
  | cons b L ih => exact finite_prod ih (finite_cohomology k b) i

/-- The bundled inner product spaces that contain the bundles `sumBundle k L`. -/
def sumAmbientSpace (k : ℕ) : List ℕ → FiniteInnerSpace
  | [] => ⟨ℝ⟩
  | b :: L =>
    letI := (sumAmbientSpace k L).normed
    letI := (sumAmbientSpace k L).inner
    letI := (sumAmbientSpace k L).finite
    ⟨WithLp 2 ((sumAmbientSpace k L).carrier × Ambient k b)⟩

/-- The inner product space that contains the fibres of `sumBundle k L`. -/
def SumAmbient (k : ℕ) (L : List ℕ) : Type := (sumAmbientSpace k L).carrier

instance (k : ℕ) (L : List ℕ) : NormedAddCommGroup (SumAmbient k L) := (sumAmbientSpace k L).normed

instance (k : ℕ) (L : List ℕ) : InnerProductSpace ℝ (SumAmbient k L) :=
  (sumAmbientSpace k L).inner

instance (k : ℕ) (L : List ℕ) : FiniteDimensional ℝ (SumAmbient k L) :=
  (sumAmbientSpace k L).finite

/-- The external sum of the bundles `bundle k b` for the elements `b` of a list. -/
def sumBundle (k : ℕ) : ∀ L, ProjectionBundle (SumTower k L) (SumAmbient k L)
  | [] => zero Unit ℝ
  | b :: L => (sumBundle k L).prodSum (bundle k b)

/-- The rank of the external sum is the sum of the numbers `2^b`. -/
theorem hasRank_sumBundle (k : ℕ) (L : List ℕ) :
    (sumBundle k L).HasRank (L.map fun b ↦ 2 ^ b).sum := by
  induction L with
  | nil => exact hasRank_zero
  | cons b L ih =>
    rw [List.map_cons, List.sum_cons, add_comm]
    exact ih.prodSum (hasRank_bundle k b)

/-- **Nonzero dual classes of the external sum.** If `w̄_{a_i}(c ξ_{b_i}) ≠ 0` for all `i`, then
`w̄_{a_1 + ⋯ + a_r}(c (ξ_{b_1} ⊞ ⋯ ⊞ ξ_{b_r})) ≠ 0`. -/
theorem dualSW_copies_sumBundle_ne_zero {k c : ℕ} {L A : List ℕ}
    (h : List.Forall₂ (fun b a ↦ ((hasRank_bundle k b).copies c).dualSW a ≠ 0) L A) {n : ℕ}
    (hr : (sumBundle k L).HasRank n) : (hr.copies c).dualSW A.sum ≠ 0 := by
  induction h generalizing n with
  | nil =>
    rw [List.sum_nil, HasRank.dualSW_zero]
    exact one_ne_zero
  | @cons b a L A ha _ ih =>
    obtain ⟨x⟩ : Nonempty (SumTower k (b :: L)) := inferInstance
    obtain rfl := (hr x).symm.trans (((hasRank_sumBundle k L).prodSum (hasRank_bundle k b)) x)
    rw [List.sum_cons, add_comm]
    exact (hasRank_sumBundle k L).dualSW_copies_prodSum_ne_zero (finite_cohomology k b)
      (hasRank_bundle k b) (ih (hasRank_sumBundle k L)) ha

/-- If the total class of `c ξ_b` is `1` for all `b`, then the same holds for the external sums. -/
theorem totalSW_copies_sumBundle_eq_one {k c : ℕ}
    (h : ∀ b, (hasRank_bundle k b).totalSW ^ c = 1) (L : List ℕ) {n : ℕ}
    (hr : (sumBundle k L).HasRank n) : hr.totalSW ^ c = 1 := by
  induction L generalizing n with
  | nil =>
    obtain rfl : n = 0 := (hr ()).symm.trans (hasRank_zero (X := Unit) (V := ℝ) ())
    have h1 : hr.totalSW = 1 := DFinsupp.ext fun i ↦ by
      rw [HasRank.totalSW_apply, ← cls_one]
      cases i with
      | zero => exact (cls_apply_same _ _).symm
      | succ i => rw [HasRank.sw_eq_zero _ (by omega), cls_apply_ne (by omega)]
    rw [h1, one_pow]
  | cons b L ih =>
    obtain ⟨x⟩ : Nonempty (SumTower k (b :: L)) := inferInstance
    obtain rfl := (hr x).symm.trans (((hasRank_sumBundle k L).prodSum (hasRank_bundle k b)) x)
    have h1 := (hasRank_sumBundle k L).totalSW_prodSum (hasRank_bundle k b)
    have h2 : ((hasRank_sumBundle k L).prodSum (hasRank_bundle k b)).totalSW ^ c = 1 := by
      rw [h1, mul_pow, ← map_pow, ← map_pow, ih, h, map_one, map_one, one_mul]
    exact h2

/-! ### Sums over the binary digits -/

/-- The sum of the binary digits of `n / 2`. -/
theorem sum_digits_div_two (n : ℕ) :
    (Nat.digits 2 (n / 2)).sum = (Nat.digits 2 n).sum - n % 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · rw [Nat.digits_def' one_lt_two hn, List.sum_cons, Nat.add_sub_cancel_left]

/-- `∑ (C 2^b - u) = C n - u α(n)` for `n = ∑ 2^b`. -/
theorem sum_map_mul_two_pow_sub {C u : ℕ} (hu : u ≤ C) (n : ℕ) :
    (n.bitIndices.map fun b ↦ C * 2 ^ b - u).sum = C * n - u * (Nat.digits 2 n).sum := by
  have h (L : List ℕ) : (L.map fun b ↦ C * 2 ^ b - u).sum + u * L.length =
      C * (L.map fun b ↦ 2 ^ b).sum := by
    induction L with
    | nil => rfl
    | cons b L ih =>
      have h1 : u ≤ C * 2 ^ b := hu.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos b))
      simp only [List.map_cons, List.sum_cons, List.length_cons, mul_add, mul_one] at ih ⊢
      omega
  have h1 := h n.bitIndices
  rw [Nat.sum_map_two_pow_bitIndices] at h1
  rw [RegularMaps.sum_digits_two]
  omega

/-- The positions of the binary digits of `n` and of `n / 2`: a sum over the digits of `n` whose
term for the last digit is zero is a sum over the digits of `n / 2`. -/
theorem sum_map_bitIndices {b : ℕ → ℕ} (h0 : b 0 = 0) (n : ℕ) :
    (n.bitIndices.map b).sum = ((n / 2).bitIndices.map fun m ↦ b (m + 1)).sum := by
  rcases Nat.even_or_odd' n with ⟨l, rfl | rfl⟩
  · rw [Nat.bitIndices_two_mul, List.map_map, Nat.mul_div_cancel_left _ two_pos]
    rfl
  · rw [Nat.bitIndices_two_mul_add_one, List.map_cons, List.sum_cons, h0, zero_add, List.map_map,
      show (2 * l + 1) / 2 = l by omega]
    rfl

/-! ### The bundle of rank `n` -/

/-- The product of the spaces `WreathTower k b`, where `n = ∑ 2^b` is the binary expansion. -/
abbrev DigitTower (k n : ℕ) : Type := SumTower k n.bitIndices

/-- **The bundle of rank `n`** over `DigitTower k n`: the external sum of the bundles `bundle k b`,
where `n = ∑ 2^b` is the binary expansion. -/
abbrev digitBundle (k n : ℕ) : ProjectionBundle (DigitTower k n) (SumAmbient k n.bitIndices) :=
  sumBundle k n.bitIndices

theorem hasRank_digitBundle (k n : ℕ) : (digitBundle k n).HasRank n := by
  have h := hasRank_sumBundle k n.bitIndices
  rwa [Nat.sum_map_two_pow_bitIndices] at h

/-- Nonzero classes in the degrees `b m` for the bundles of rank `2^m` give a nonzero class in the
degree `∑ b m` for the bundle of rank `n = ∑ 2^m`. -/
theorem dualSW_copies_digitBundle_sum_ne_zero {k c : ℕ} {b : ℕ → ℕ}
    (h : ∀ m, ((hasRank_bundle k m).copies c).dualSW (b m) ≠ 0) (n : ℕ) :
    ((hasRank_digitBundle k n).copies c).dualSW (n.bitIndices.map b).sum ≠ 0 :=
  dualSW_copies_sumBundle_ne_zero
    (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun m _ ↦ h m))
    (hasRank_digitBundle k n)

/-- Nonzero classes in the degrees `C 2^m - u` for the bundles of rank `2^{m+1}` give a nonzero
class in the degree `C (n - ε(n))/2 - u (α(n) - ε(n))` for the bundle of rank `n`. -/
theorem dualSW_copies_digitBundle_mul_sub_ne_zero {k c C u : ℕ} (hu : u ≤ C)
    (h : ∀ m, ((hasRank_bundle k (m + 1)).copies c).dualSW (C * 2 ^ m - u) ≠ 0) (n : ℕ) :
    ((hasRank_digitBundle k n).copies c).dualSW
      (C * (n / 2) - u * ((Nat.digits 2 n).sum - n % 2)) ≠ 0 := by
  have h1 := dualSW_copies_digitBundle_sum_ne_zero (k := k) (c := c)
    (b := fun m ↦ Nat.casesOn m 0 fun m ↦ C * 2 ^ m - u) (fun m ↦ by
      cases m with
      | zero =>
        change HasRank.dualSW _ 0 ≠ 0
        rw [HasRank.dualSW_zero]
        exact one_ne_zero
      | succ m => exact h m) n
  rw [sum_map_bitIndices rfl] at h1
  rwa [← sum_digits_div_two, ← sum_map_mul_two_pow_sub hu]

section Statements

variable {k : ℕ}

/-- `w̄_{(d-1)(n-α(n))}(c ξ) ≠ 0` for the bundle `ξ` of rank `n`, if this holds for the bundles of
rank `2^m`. -/
theorem dualSW_copies_digitBundle_topDegree_ne_zero {c : ℕ}
    (h : ∀ m, ((hasRank_bundle k m).copies c).dualSW (k * (2 ^ m - 1)) ≠ 0) (n : ℕ) :
    ((hasRank_digitBundle k n).copies c).dualSW (k * (n - (Nat.digits 2 n).sum)) ≠ 0 := by
  have h1 := dualSW_copies_digitBundle_sum_ne_zero h n
  have h2 := RegularMaps.sum_map_two_pow_sub_one n.bitIndices
  rw [Nat.sum_map_two_pow_bitIndices, ← RegularMaps.sum_digits_two] at h2
  rwa [List.sum_map_mul_left, Nat.eq_sub_of_add_eq h2] at h1

/-- **Theorem 5.13 (1)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350 (Lemma 5.6
there), for the restriction of the bundle to `DigitTower k n`: if `d = k + 1` is a power of two,
then `w̄_{(d-1)(n-α(n))}(ξ) ≠ 0`. -/
theorem dualSW_digitBundle_of_two_pow_ne_zero {t : ℕ} (hd : k + 1 = 2 ^ t) (n : ℕ) :
    (hasRank_digitBundle k n).dualSW (k * (n - (Nat.digits 2 n).sum)) ≠ 0 := by
  rw [← HasRank.dualSW_copies_one]
  refine dualSW_copies_digitBundle_topDegree_ne_zero (fun m ↦ ?_) n
  rw [HasRank.dualSW_copies_one]
  exact dualSW_bundle_topDegree_ne_zero hd m

/-- **Theorem 5.13 (2)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350 (Lemma 5.12
(1) there), for the restriction of the bundle to `DigitTower k n`: `w̄_{(d-1)(n-ε(n))/2}(ξ) ≠ 0`,
`d = k + 1`. Here `d` may be a power of two. -/
theorem dualSW_digitBundle_ne_zero (k n : ℕ) :
    (hasRank_digitBundle k n).dualSW (k * (n / 2)) ≠ 0 := by
  have h := dualSW_copies_digitBundle_mul_sub_ne_zero (k := k) (c := 1) (Nat.zero_le k)
    (fun m ↦ by
      rw [HasRank.dualSW_copies_one]
      exact dualSW_bundle_mul_two_pow_ne_zero m le_rfl) n
  rwa [HasRank.dualSW_copies_one, zero_mul, Nat.sub_zero] at h

/-- **Theorem 5.13 (3)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350 (Lemma 5.12
(2) there), for the restriction of the bundle to `DigitTower k n`: if `d = k + 1` is even, then
`w̄_{d(n-ε(n))/2-α(n)+ε(n)}(ξ) ≠ 0`. Here `d` may be a power of two. -/
theorem dualSW_digitBundle_of_even_ne_zero (hd : Even (k + 1)) (n : ℕ) :
    (hasRank_digitBundle k n).dualSW
      ((k + 1) * (n / 2) - ((Nat.digits 2 n).sum - n % 2)) ≠ 0 := by
  have h := dualSW_copies_digitBundle_mul_sub_ne_zero (k := k) (c := 1) (Nat.le_add_left 1 k)
    (fun m ↦ by
      rw [HasRank.dualSW_copies_one]
      exact dualSW_bundle_of_even_ne_zero hd m) n
  rwa [HasRank.dualSW_copies_one, one_mul] at h

/-- **Theorem 5.17 (3)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, for the
restriction of the bundle to `DigitTower k n`: if `d = k + 1` is a power of two, then
`w̄_{(d-1)(n-α(n))}((d + 1) ξ) ≠ 0`. For `d = 2` this is part (1) there. -/
theorem dualSW_copies_digitBundle_of_two_pow_ne_zero {t : ℕ} (hd : k + 1 = 2 ^ t) (n : ℕ) :
    ((hasRank_digitBundle k n).copies (k + 2)).dualSW (k * (n - (Nat.digits 2 n).sum)) ≠ 0 :=
  dualSW_copies_digitBundle_topDegree_ne_zero
    (fun m ↦ dualSW_copies_bundle_topDegree_ne_zero hd m) n

/-- If `d + 1 = k + 2` is a power of two, then `w(ξ)^{d+1} = 1` for `ξ = bundle k m`. -/
theorem totalSW_bundle_pow_eq_one {γ : ℕ} (hd : k + 2 = 2 ^ γ) (m : ℕ) :
    (hasRank_bundle k m).totalSW ^ (k + 2) = 1 := by
  induction m with
  | zero => rw [totalSW_bundle_zero, one_pow]
  | succ m ih =>
    set hr := (hasRank_bundle k m).copies (k + 2) with hhr
    have h1 : hr.totalSW = 1 := (HasRank.totalSW_copies _ _).trans ih
    have h2 (r : ℕ) (h0 : r ≠ 0) : hr.sw r = 0 := by
      rw [← HasRank.totalSW_apply, h1, ← cls_one, cls_apply_ne h0]
    have h3 : (1 + cls 1 (firstClass (WreathTower k m) k)) ^ ((k + 2) * 2 ^ m) = 1 := by
      rw [pow_mul, hd, one_add_pow_two_pow, ← hd, firstClass_pow_eq_zero (by omega), add_zero,
        one_pow]
    have h4 := hr.totalSW_wreath k
    rw [(hasRank_bundle k m).totalSW_wreath_copies, Finset.sum_eq_zero, zero_add,
      Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (Nat.succ_pos _)), HasRank.sw_zero,
      Nat.sub_zero, h3, mul_one] at h4
    · rw [totalSW_bundle_succ]
      exact h4.trans ((congrArg (cls (2 * 0)) (powerOp_one (WreathTower k m) k)).trans cls_one)
    · intro r _ h0
      rw [h2 r h0, powerOp_zero, map_zero, zero_mul]
    · intro s _
      refine Finset.sum_eq_zero fun r hr' ↦ ?_
      rw [h2 s (by have := Finset.mem_range.1 hr'; omega), map_zero, crossRing, map_zero, mul_zero,
        map_zero]

/-- **Theorem 5.17 (4)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, for the
restriction of the bundle to `DigitTower k n`: if `d + 1 = k + 2` is a power of two, then
`w((d + 1) ξ) = 1`. -/
theorem totalSW_copies_digitBundle_eq_one {γ : ℕ} (hd : k + 2 = 2 ^ γ) (n : ℕ) :
    ((hasRank_digitBundle k n).copies (k + 2)).totalSW = 1 :=
  ((hasRank_digitBundle k n).totalSW_copies (k + 2)).trans
    (totalSW_copies_sumBundle_eq_one (totalSW_bundle_pow_eq_one hd) _ (hasRank_digitBundle k n))

/-- **Theorem 5.17 (5)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, for the
restriction of the bundle to `DigitTower k n`: let `d = k + 1` and `2^{γ-1} ≤ d < 2^γ`. Then
`w̄_{(2^γ-d-1)(n-ε(n))/2}((d + 1) ξ) ≠ 0`. For `n = 2` this is part (2) there. -/
theorem dualSW_copies_digitBundle_ne_zero {γ : ℕ} (hd : k + 1 < 2 ^ γ)
    (hd' : 2 ^ γ ≤ 2 * (k + 1)) (n : ℕ) :
    ((hasRank_digitBundle k n).copies (k + 2)).dualSW ((2 ^ γ - (k + 2)) * (n / 2)) ≠ 0 := by
  have h := dualSW_copies_digitBundle_mul_sub_ne_zero (k := k) (c := k + 2) (Nat.zero_le _)
    (fun m ↦ dualSW_copies_bundle_ne_zero hd hd' m) n
  rwa [zero_mul, Nat.sub_zero] at h

/-- **Theorem 5.17 (6)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, for the
restriction of the bundle to `DigitTower k n`: let `d = k + 1`, `2^{γ-1} ≤ d < 2^γ` and `2^γ - d - 1
= 2^a z` with an odd number `z`. Then `w̄_N((d + 1) ξ) ≠ 0` for
`N = (2^γ - d - 1 + 2^a)(n - ε(n))/2 - 2^a (α(n) - ε(n))`.

For even `n` this is the printed degree. For odd `n` the printed degree is `N - 2^a`; see
`dualSW_copies_digitBundle_printed_ne_zero`. -/
theorem dualSW_copies_digitBundle_of_two_pow_mul_ne_zero {γ a z : ℕ} (hd : k + 1 < 2 ^ γ)
    (hd' : 2 ^ γ ≤ 2 * (k + 1)) (hz : Odd z) (haz : 2 ^ γ - (k + 2) = 2 ^ a * z) (n : ℕ) :
    ((hasRank_digitBundle k n).copies (k + 2)).dualSW
      ((2 ^ γ - (k + 2) + 2 ^ a) * (n / 2) - 2 ^ a * ((Nat.digits 2 n).sum - n % 2)) ≠ 0 :=
  dualSW_copies_digitBundle_mul_sub_ne_zero (Nat.le_add_left _ _)
    (fun m ↦ dualSW_copies_bundle_of_two_pow_mul_ne_zero hd hd' hz haz m) n

/-- **Theorem 5.17 (6)** of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, in the
printed degree, for the restriction of the bundle to `DigitTower k n`: let `d = k + 1`, `n ≥ 2`,
`2^{γ-1} ≤ d < 2^γ` and `2^γ - d - 1 = 2^a z` with an odd number `z`. Then `w̄_N((d + 1) ξ) ≠ 0` for
`N = (2^γ - d - 1 + 2^a)(n - ε(n))/2 - 2^a α(n)`. -/
theorem dualSW_copies_digitBundle_printed_ne_zero {γ a z : ℕ} (hd : k + 1 < 2 ^ γ)
    (hd' : 2 ^ γ ≤ 2 * (k + 1)) (hz : Odd z) (haz : 2 ^ γ - (k + 2) = 2 ^ a * z) {n : ℕ}
    (hn : 2 ≤ n) :
    ((hasRank_digitBundle k n).copies (k + 2)).dualSW
      ((2 ^ γ - (k + 2) + 2 ^ a) * (n / 2) - 2 ^ a * (Nat.digits 2 n).sum) ≠ 0 := by
  set C := 2 ^ γ - (k + 2) + 2 ^ a with hC
  set u := 2 ^ a with hu
  have huC : u + u ≤ C := by
    have := Nat.le_mul_of_pos_right u hz.pos
    omega
  rcases Nat.even_or_odd' n with ⟨l, rfl | rfl⟩
  · have h := dualSW_copies_digitBundle_of_two_pow_mul_ne_zero hd hd' hz haz (2 * l)
    rwa [Nat.mul_mod_right, Nat.sub_zero] at h
  · -- the last digit contributes the degree `0`, the next one a degree smaller by `2^a`
    have hdig : (Nat.digits 2 (2 * l + 1)).sum = (Nat.digits 2 l).sum + 1 := by
      have h1 := sum_digits_div_two (2 * l + 1)
      rw [Nat.digits_def' one_lt_two (Nat.succ_pos _), List.sum_cons] at h1 ⊢
      rw [show (2 * l + 1) / 2 = l by omega, show (2 * l + 1) % 2 = 1 by omega, add_comm]
    obtain ⟨c, L, hL⟩ : ∃ c L, l.bitIndices = c :: L :=
      List.exists_cons_of_ne_nil fun h0 ↦ by
        have h1 := Nat.sum_map_two_pow_bitIndices l
        rw [h0] at h1
        have h2 : 0 = l := h1
        omega
    have hsum := sum_map_mul_two_pow_sub (show u ≤ C by omega) l
    have hc : u + u ≤ C * 2 ^ c := huC.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos c))
    have hb : (2 * l + 1).bitIndices = 0 :: (c + 1) :: L.map (· + 1) := by
      rw [Nat.bitIndices_two_mul_add_one, hL, List.map_cons]
    have h := dualSW_copies_sumBundle_ne_zero (k := k) (c := k + 2) (L := (2 * l + 1).bitIndices)
      (A := 0 :: (C * 2 ^ c - u - u) :: L.map fun b ↦ C * 2 ^ b - u)
      (hb ▸ .cons (by rw [HasRank.dualSW_zero]; exact one_ne_zero)
        (.cons (dualSW_copies_bundle_of_two_pow_mul_sub_ne_zero hd hd' hz haz c)
          (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2
            fun m _ ↦ dualSW_copies_bundle_of_two_pow_mul_ne_zero hd hd' hz haz m)))))
      (hasRank_digitBundle k (2 * l + 1))
    rw [hL, List.map_cons, List.sum_cons] at hsum
    rw [List.sum_cons, List.sum_cons] at h
    rw [show (2 * l + 1) / 2 = l by omega, hdig, mul_add, mul_one, ← Nat.sub_sub, ← hsum]
    have h3 : C * 2 ^ c - u + (L.map fun b ↦ C * 2 ^ b - u).sum - u =
        0 + (C * 2 ^ c - u - u + (L.map fun b ↦ C * 2 ^ b - u).sum) := by omega
    rw [h3]
    exact h

end Statements

end TopComb.WreathTower
