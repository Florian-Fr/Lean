module

public import TopComb.AlgebraicShifting.KruskalKatona
public import TopComb.SimplicialPolytopes.Cascade

/-!
# Pseudopowers and shadows of complementary numbers

Macaulay's theorem bounds the entry `g (m + 1)` of an M-sequence by the pseudopower of `g m`, and
the theorem of Kruskal and Katona bounds the shadow of a family of `d`-sets from below by the number
`∂_d` (`TopComb.AlgebraicShifting.lowerShadowBound`). The monomials of degree `m` in `d + 1`
variables correspond to the `d`-subsets of a set with `d + m` elements, and the complement of an
initial segment of the monomials corresponds to an initial segment of the `d`-sets.

* `TopComb.EckhoffKalai.pseudopower_choose_sub_add_le`: for `a ≤ C(d + m, d)` the pseudopower of
  `C(d + m, d) - a` and the numbers `a` and `∂_d a` have sum at most `C(d + m + 1, d)`.

## References

* G. Kalai, *Characterization of f-vectors of families of convex sets in `ℝ^d`, Part I: Necessity
  of Eckhoff's conditions*, Israel J. Math. 48 (1984), 175–195.
-/

public section

open TopComb.AlgebraicShifting TopComb.SimplicialPolytopes

namespace TopComb.EckhoffKalai

/-- The first step of the cascade of a number in the shadow bound. -/
theorem lowerShadowBound_choose_add {r t x : ℕ} (ht : r < t) (hx : x < t.choose r) :
    lowerShadowBound (r + 1) (t.choose (r + 1) + x) = t.choose r + lowerShadowBound r x := by
  have h0 : 0 < t.choose (r + 1) := Nat.choose_pos ht
  rw [lowerShadowBound_succ (by omega), cascadeTop_eq hx, Nat.add_sub_cancel_left]

theorem lowerShadowBound_choose (r t : ℕ) :
    lowerShadowBound (r + 1) (t.choose (r + 1)) ≤ t.choose r := by
  rcases Nat.lt_or_ge r t with h | h
  · simpa using (lowerShadowBound_choose_add h (Nat.choose_pos h.le)).le
  · rw [Nat.choose_eq_zero_of_lt (by omega), lowerShadowBound_zero_right]
    exact Nat.zero_le _

/-- **Pseudopowers and shadows of complementary numbers.** For `a ≤ C(d + m, d)` the pseudopower
`(C(d + m, d) - a)^{<m>}` and the numbers `a` and `∂_d a` have sum at most `C(d + m + 1, d)`. -/
theorem pseudopower_choose_sub_add_le (d m : ℕ) {a : ℕ} (ha : a ≤ (d + m).choose d) :
    pseudopower m ((d + m).choose d - a) + a + lowerShadowBound d a ≤ (d + m + 1).choose d := by
  induction d generalizing m a with
  | zero =>
    rw [Nat.choose_zero_right] at ha
    rw [Nat.choose_zero_right, Nat.choose_zero_right, lowerShadowBound]
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · cases m with
      | zero => simp [pseudopower]
      | succ m =>
        have := pseudopower_choose m (m + 1)
        rw [Nat.choose_self, Nat.choose_self] at this
        rw [Nat.sub_zero, this]
    · simp
  | succ d ihd =>
    induction m generalizing a with
    | zero =>
      rw [Nat.add_zero, Nat.choose_self] at ha
      have h1 : (d + 1 + 0 + 1).choose (d + 1) = d + 2 := Nat.choose_succ_self_right _
      have h2 := lowerShadowBound_choose d (d + 1)
      rw [Nat.choose_self, Nat.choose_succ_self_right] at h2
      obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
      · simp [pseudopower]
      · rw [h1, pseudopower]
        omega
    | succ m ihm =>
      have e1 : (d + 1 + (m + 1)).choose (d + 1) =
          (d + (m + 1)).choose d + (d + 1 + m).choose (d + 1) := by
        rw [show d + 1 + (m + 1) = d + (m + 1) + 1 by omega, Nat.choose_succ_succ',
          show d + (m + 1) = d + 1 + m by omega]
      have e2 : (d + 1 + (m + 1) + 1).choose (d + 1) =
          (d + (m + 1) + 1).choose d + (d + 1 + (m + 1)).choose (d + 1) := by
        rw [Nat.choose_succ_succ', show d + 1 + (m + 1) = d + (m + 1) + 1 by omega]
      have e3 : (d + (m + 1)).choose d = (d + (m + 1)).choose (m + 1) := Nat.choose_symm_add
      have e4 : (d + (m + 1) + 1).choose d = (d + (m + 1) + 1).choose (m + 2) := by
        rw [show d + (m + 1) + 1 = d + (m + 2) by omega]
        exact Nat.choose_symm_add
      have e5 : (d + 1 + m).choose (d + 1) = (d + (m + 1)).choose m := by
        rw [show d + (m + 1) = d + 1 + m by omega]
        exact Nat.choose_symm_add
      rcases eq_or_ne a 0 with rfl | h0
      · have h1 : (d + 1 + (m + 1)).choose (d + 1) = (d + 1 + (m + 1)).choose (m + 1) :=
          Nat.choose_symm_add
        have h2 : (d + 1 + (m + 1) + 1).choose (d + 1) = (d + 1 + (m + 1) + 1).choose (m + 2) := by
          rw [show d + 1 + (m + 1) + 1 = d + 1 + (m + 2) by omega]
          exact Nat.choose_symm_add
        rw [lowerShadowBound_zero_right, Nat.sub_zero, h1, pseudopower_choose, h2]
        simp
      rcases Nat.lt_or_ge ((d + 1 + m).choose (d + 1)) a with h | h
      · -- the first binomial coefficient of the cascade of `a` is `C(d + 1 + m, d + 1)`
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt h
        have h1 : (d + 1 + (m + 1)).choose (d + 1) - ((d + 1 + m).choose (d + 1) + b + 1) =
            (d + (m + 1)).choose d - (b + 1) := by omega
        have h2 := ihd (m + 1) (a := b + 1) (by omega)
        rw [h1, e2, e1]
        rcases (show b + 1 ≤ (d + (m + 1)).choose d by omega).eq_or_lt with h3 | h3
        · have h4 := lowerShadowBound_choose d (d + 1 + (m + 1))
          rw [show (d + 1 + (m + 1)).choose (d + 1) = (d + 1 + m).choose (d + 1) + b + 1 by omega,
            show d + 1 + (m + 1) = d + (m + 1) + 1 by omega] at h4
          rw [h3, Nat.sub_self, pseudopower_zero_right]
          omega
        · have h4 := lowerShadowBound_choose_add (r := d) (t := d + 1 + m) (x := b + 1) (by omega)
            (by rwa [show d + 1 + m = d + (m + 1) by omega])
          rw [add_assoc _ b 1, h4]
          rw [show (d + 1 + m).choose d = (d + (m + 1)).choose d by
            rw [show d + 1 + m = d + (m + 1) by omega]]
          omega
      · -- the first binomial coefficient of the other cascade is `C(d + m + 1, m + 1)`
        have h1 : (d + 1 + (m + 1)).choose (d + 1) - a =
            (d + (m + 1)).choose (m + 1) + ((d + 1 + m).choose (d + 1) - a) := by omega
        have h2 := ihm (a := a) h
        rw [h1, pseudopower_add (by omega), e2, e4]
        rw [show d + 1 + m + 1 = d + 1 + (m + 1) by omega] at h2
        omega

end TopComb.EckhoffKalai
