module

public import TopComb.StiefelWhitney.Dual
public import TopComb.StiefelWhitney.Multiples

/-!
# Integral powers of the total Stiefel–Whitney class

Let `X` be a space with `Hⁱ(X; 𝔽₂) = 0` for `i > n`. The elements of the cohomology ring without
component of degree zero are nilpotent (`Height.pow_succ_eq_zero`), and the total Stiefel–Whitney
class `w(E)` of a vector bundle `E` over `X` satisfies `w(E)^{2^s} = 1` for `2^s > n`
(`ProjectionBundle.HasRank.totalSW_pow_two_pow`). Hence it is a unit
(`ProjectionBundle.HasRank.totalSWUnit`), and its negative powers give the dual classes of the
multiples of `E`: `w̄_i(l E)` is the component of degree `i` of `w(E)^{-l}`
(`ProjectionBundle.HasRank.dualSW_copies_eq`). So `w(E)^z` is the total class of the virtual bundle
`z E`, for every integer `z`.
-/

@[expose] public section

noncomputable section

open TopComb.Height

namespace TopComb

namespace Height

variable {X : Type} [TopologicalSpace X] {z : HRing X}

/-- If `z` has no component of degree zero, then `z^n` has no components of degree less than
`n`. -/
theorem pow_apply_eq_zero (hz : z 0 = 0) (n : ℕ) {i : ℕ} (hi : i < n) : (z ^ n) i = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [pow_succ, mul_apply_antidiagonal]
    refine Finset.sum_eq_zero fun p _ => ?_
    have h := Finset.mem_antidiagonal.1 p.2
    rcases lt_or_ge p.1.1 n with h1 | h1
    · rw [ih h1, map_zero, LinearMap.zero_apply]
    · have h2 : ∀ j, j = 0 → z j = 0 := by
        rintro _ rfl
        exact hz
      rw [h2 _ (by omega), map_zero]

/-- If `Hⁱ(X; 𝔽₂) = 0` for `i > n`, then `z^{n+1} = 0` for all `z` without component of degree
zero. -/
theorem pow_succ_eq_zero {n : ℕ} (hX : ∀ i, n < i → Subsingleton (H X i)) (hz : z 0 = 0) :
    z ^ (n + 1) = 0 := by
  refine DFinsupp.ext fun i => ?_
  rcases Nat.lt_or_ge i (n + 1) with h | h
  · exact pow_apply_eq_zero hz _ h
  · have := hX i h
    exact Subsingleton.elim _ _

/-- `(1 + z)^{2^s} = 1 + z^{2^s}` in the cohomology ring. -/
theorem one_add_pow_two_pow (z : HRing X) (s : ℕ) : (1 + z) ^ 2 ^ s = 1 + z ^ 2 ^ s := by
  induction s with
  | zero => rw [pow_zero, pow_one, pow_one]
  | succ s ih =>
    rw [pow_succ, pow_mul, ih, pow_mul, add_sq, one_pow, mul_one, two_mul, hRing_add_self, add_zero]

/-- If the component of degree `D` of `z z'` is not zero and the components of `z'` of degree
greater than `B` vanish, then `z` has a nonzero component of some degree `a` with
`D - B ≤ a ≤ D`. -/
theorem exists_apply_ne_zero_of_mul {z z' : HRing X} {D B : ℕ} (h : (z * z') D ≠ 0)
    (hB : ∀ i, B < i → z' i = 0) :
    ∃ a, D - B ≤ a ∧ a ≤ D ∧ z a ≠ 0 := by
  by_contra! h0
  refine h ?_
  rw [mul_apply_antidiagonal]
  refine Finset.sum_eq_zero fun p _ => ?_
  have h1 := Finset.mem_antidiagonal.1 p.2
  rcases lt_or_ge B p.1.2 with h2 | h2
  · rw [hB _ h2, map_zero]
  · rw [h0 p.1.1 (by omega) (by omega), map_zero, LinearMap.zero_apply]

end Height

namespace ProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {E : ProjectionBundle X V} {r n : ℕ}

/-- The components of a power `w(E)^n` of degree greater than `n r` vanish. -/
theorem HasRank.totalSW_pow_apply_eq_zero (hr : E.HasRank r) (n : ℕ) {i : ℕ} (hi : n * r < i) :
    (hr.totalSW ^ n) i = 0 := by
  rw [← hr.totalSW_copies]
  rw [totalSW_apply, sw_eq_zero _ hi]

/-- **The powers `w(E)^{2^s}`.** If `Hⁱ(X; 𝔽₂) = 0` for `i > n` and `n < 2^s`, then
`w(E)^{2^s} = 1`. -/
theorem HasRank.totalSW_pow_two_pow (hr : E.HasRank r) (hX : ∀ i, n < i → Subsingleton (H X i))
    {s : ℕ} (hs : n < 2 ^ s) : hr.totalSW ^ 2 ^ s = 1 := by
  set z : HRing X := hr.totalSW + 1 with hz
  have h0 : z 0 = 0 := by
    have h1 : (1 : HRing X) 0 = one X := by rw [← cls_one, cls_apply_same]
    have h2 := congrArg (fun y : HRing X => y 0) (hRing_add_self (X := X) 1)
    rw [hz, DirectSum.add_apply, totalSW_apply, sw_zero, ← h1]
    exact h2
  have h1 : hr.totalSW = 1 + z := by rw [hz, add_left_comm, hRing_add_self, add_zero]
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hs)
  rw [h1, one_add_pow_two_pow, hc, pow_add, pow_succ_eq_zero hX h0, zero_mul, add_zero]

/-- The total Stiefel–Whitney class as a unit of the cohomology ring, if `Hⁱ(X; 𝔽₂) = 0` for
`i > n`. -/
def HasRank.totalSWUnit (hr : E.HasRank r) (hX : ∀ i, n < i → Subsingleton (H X i)) :
    (HRing X)ˣ :=
  Units.ofPowEqOne hr.totalSW (2 ^ n) (hr.totalSW_pow_two_pow hX n.lt_two_pow_self)
    (Nat.two_pow_pos n).ne'

@[simp] theorem HasRank.coe_totalSWUnit (hr : E.HasRank r)
    (hX : ∀ i, n < i → Subsingleton (H X i)) : (hr.totalSWUnit hX : HRing X) = hr.totalSW := rfl

theorem HasRank.totalSWUnit_pow_two_pow (hr : E.HasRank r)
    (hX : ∀ i, n < i → Subsingleton (H X i)) {s : ℕ} (hs : n < 2 ^ s) :
    hr.totalSWUnit hX ^ 2 ^ s = 1 := Units.ext (by
  rw [Units.val_pow_eq_pow_val, coe_totalSWUnit, hr.totalSW_pow_two_pow hX hs, Units.val_one])

/-- **The dual classes of multiples**: `w̄_i(l E)` is the component of degree `i` of `w(E)^{-l}`. -/
theorem HasRank.dualSW_copies_eq (hr : E.HasRank r) (hX : ∀ i, n < i → Subsingleton (H X i))
    (l i : ℕ) : (hr.copies l).dualSW i =
      ((hr.totalSWUnit hX ^ (-(l : ℤ)) : (HRing X)ˣ) : HRing X) i := by
  refine (hr.copies l).dualSW_eq_of_mul_eq_one ?_ i
  rw [hr.totalSW_copies, ← hr.coe_totalSWUnit hX, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]

/-- The dual class `w̄_i(E)` is the component of degree `i` of `w(E)^{-1}`. -/
theorem HasRank.dualSW_eq_inv (hr : E.HasRank r) (hX : ∀ i, n < i → Subsingleton (H X i))
    (i : ℕ) : hr.dualSW i = ((hr.totalSWUnit hX ^ (-1 : ℤ) : (HRing X)ˣ) : HRing X) i := by
  refine hr.dualSW_eq_of_mul_eq_one ?_ i
  rw [← hr.coe_totalSWUnit hX, zpow_neg_one, Units.mul_inv]

end ProjectionBundle

end TopComb
