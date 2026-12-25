module

public import TopComb.WreathSquare.TotalClass
public import TopComb.StiefelWhitney.Powers

/-!
# Powers of transfers, and of the total class of a wreath square

For a double cover `p : E → B` with transfer `tr : H*(E; 𝔽₂) → H*(B; 𝔽₂)`:

* `Height.DoubleCover.transferRing_mul_deck`: `tr (y · τ^* y) = 0`, for the deck transformation `τ`;
* `Height.DoubleCover.transferRing_pow_two_pow`: `(tr y)^{2^a} = tr (y^{2^a})`.

Let `E` be a vector bundle of rank `n` over a space `X` with `w(E)^{2^a} = 1`. Then the wreath
square `S²E` over `(X × X × S^k)/±` satisfies `w(S²E)^{2^a} = (1 + f)^{n 2^a}`, where `f` is the
class of the double cover (`ProjectionBundle.HasRank.totalSW_wreath_pow_two_pow`). This follows from
the formula for `w(S²E)` in Theorem 7.16 and Corollary 7.17 of P. V. M. Blagojević, F. R. Cohen,
M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2*
(2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Postnikov (pull pull_comp pull_id)

namespace TopComb

namespace Height

variable {X : Type} [TopologicalSpace X]

/-- The Frobenius homomorphism of `H*(X; 𝔽₂)` is additive. -/
theorem hRing_add_pow_two_pow (y z : HRing X) (a : ℕ) :
    (y + z) ^ 2 ^ a = y ^ 2 ^ a + z ^ 2 ^ a := by
  induction a with
  | zero => simp only [pow_zero, pow_one]
  | succ a ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_sq, two_mul, add_mul, hRing_add_self, add_zero]

theorem hRing_sum_pow_two_pow {ι : Type*} (s : Finset ι) (g : ι → HRing X) (a : ℕ) :
    (∑ i ∈ s, g i) ^ 2 ^ a = ∑ i ∈ s, g i ^ 2 ^ a := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_pow (Nat.two_pow_pos a).ne']
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hRing_add_pow_two_pow, ih]

/-- The powers of a homogeneous class are homogeneous. -/
theorem exists_cls_pow_eq {j : ℕ} (b : H X j) (m : ℕ) :
    ∃ c : H X (m * j), cls j b ^ m = cls _ c := by
  induction m with
  | zero =>
    have h (i : ℕ) (hi : i = 0) : ∃ c : H X i, (1 : HRing X) = cls i c := by
      subst hi
      exact ⟨one X, cls_one.symm⟩
    simpa only [pow_zero] using h _ (zero_mul j)
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨cup (Nat.succ_mul m j).symm c b, by rw [pow_succ, hc, cls_mul]⟩

namespace DoubleCover

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [MulAction ℤˣ E] {p : C(E, B)}
  (hp : IsQuotientCoveringMap p ℤˣ)

theorem pullRing_deck_deck (y : HRing E) :
    pullRing (deck hp (-1)) (pullRing (deck hp (-1)) y) = y := by
  rw [← pullRing_comp, deck_comp_deck, pullRing_id]

/-- The transfer of `y · τ^* y` is zero, for the deck transformation `τ`. -/
theorem transferRing_mul_deck (y : HRing E) :
    transferRing hp (y * pullRing (deck hp (-1)) y) = 0 := by
  induction y using hRing_induction with
  | zero => rw [zero_mul, map_zero]
  | cls n a =>
    rw [pullRing_cls, cls_mul (two_mul n).symm, ← pull_norm hp n a, ← pullRing_cls,
      transferRing_pullRing]
  | add y z hy hz =>
    have h : transferRing hp (z * pullRing (deck hp (-1)) y) =
        transferRing hp (y * pullRing (deck hp (-1)) z) := by
      rw [← transferRing_deck, map_mul, pullRing_deck_deck, mul_comm]
    rw [map_add, add_mul, mul_add, mul_add, map_add, map_add, map_add, hy, hz, h, zero_add,
      add_zero, hRing_add_self]

/-- **The square of a transfer** is the transfer of the square. -/
theorem transferRing_sq (y : HRing E) : transferRing hp y ^ 2 = transferRing hp (y ^ 2) := by
  rw [pow_two, ← transferRing_mul_pullRing, pullRing_transferRing, mul_add, map_add,
    transferRing_mul_deck, add_zero, pow_two]

/-- **The transfer commutes with the Frobenius homomorphism**: `(tr y)^{2^a} = tr (y^{2^a})`. -/
theorem transferRing_pow_two_pow (y : HRing E) (a : ℕ) :
    transferRing hp y ^ 2 ^ a = transferRing hp (y ^ 2 ^ a) := by
  induction a with
  | zero => rw [pow_zero, pow_one, pow_one]
  | succ a ih => rw [pow_succ, pow_mul, pow_mul, ih, transferRing_sq]

end DoubleCover

end Height

open Height

namespace WreathSquare

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}

theorem transferProd_pow_two_pow (b : HRing (X × X)) (a : ℕ) :
    transferProd X k b ^ 2 ^ a = transferProd X k (b ^ 2 ^ a) := by
  change DoubleCover.transferRing _ (coverClass X k 0 b) ^ 2 ^ a =
    DoubleCover.transferRing _ (coverClass X k 0 _)
  rw [coverClass_zero, coverClass_zero, map_pow, DoubleCover.transferRing_pow_two_pow]

theorem crossRing_pow (x : HRing X) (y : HRing Y) (m : ℕ) :
    crossRing x y ^ m = crossRing (x ^ m) (y ^ m) := by
  rw [crossRing, crossRing, mul_pow, map_pow, map_pow]

/-- The powers of `P(a)`, for a space with finite dimensional cohomology groups. -/
theorem exists_powerOp_pow_eq (hX : ∀ p, Module.Finite F (H X p)) (k : ℕ) {j : ℕ} (b : H X j)
    (m : ℕ) : ∃ c : H X (m * j), cls j b ^ m = cls _ c ∧
      cls (2 * j) (powerOp k b) ^ m = cls (2 * (m * j)) (powerOp k c) := by
  induction m with
  | zero =>
    have h (i : ℕ) (hi : i = 0) : ∃ c : H X i, (1 : HRing X) = cls i c ∧
        (1 : HRing (WreathSquare X k)) = cls (2 * i) (powerOp k c) := by
      subst hi
      exact ⟨one X, cls_one.symm, by rw [powerOp_one]; exact cls_one.symm⟩
    simpa only [pow_zero] using h _ (zero_mul j)
  | succ m ih =>
    obtain ⟨c, hc, hc'⟩ := ih
    refine ⟨cup (Nat.succ_mul m j).symm c b, by rw [pow_succ, hc, cls_mul], ?_⟩
    rw [pow_succ, hc', cls_powerOp_mul hX]

end WreathSquare

namespace ProjectionBundle

open WreathSquare

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {E : ProjectionBundle X V} {n : ℕ}

/-- If `w(E)^{2^a} = 1`, then `w_r(E)^{2^a} = 0` for `r ≥ 1`. -/
theorem HasRank.cls_sw_pow_two_pow_eq_zero (hr : E.HasRank n) {a : ℕ}
    (h : hr.totalSW ^ 2 ^ a = 1) {r : ℕ} (h0 : r ≠ 0) : cls r (hr.sw r) ^ 2 ^ a = 0 := by
  by_cases hn : n < r
  · rw [hr.sw_eq_zero hn, map_zero, zero_pow (Nat.two_pow_pos a).ne']
  choose c hc using fun i ↦ exists_cls_pow_eq (hr.sw i) (2 ^ a)
  rw [totalSW, hRing_sum_pow_two_pow] at h
  have h1 := congrArg (fun z : HRing X ↦ z (2 ^ a * r)) h
  simp only [hc] at h1
  rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single r] at h1
  · rw [cls_apply_same, ← cls_one, cls_apply_ne (mul_ne_zero (Nat.two_pow_pos a).ne' h0)] at h1
    rw [hc, h1, map_zero]
  · intro i _ hi
    exact cls_apply_ne (fun h2 ↦ hi (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) h2).symm) _
  · exact fun h2 ↦ absurd (Finset.mem_range.2 (by omega)) h2

/-- If `w(E)^{2^a} = 1`, then `P(w_r(E))^{2^a} = 0` for `r ≥ 1`. -/
theorem HasRank.powerOp_sw_pow_two_pow_eq_zero (hr : E.HasRank n) {a : ℕ}
    (h : hr.totalSW ^ 2 ^ a = 1) (k : ℕ) {r : ℕ} (h0 : r ≠ 0) :
    cls (2 * r) (powerOp k (hr.sw r)) ^ 2 ^ a = 0 := by
  have hU : (universal V n).HasRank n := hasRank_universal
  obtain ⟨c, hc, hc'⟩ :=
    exists_powerOp_pow_eq (Grassmannian.finite_cohomology n) k (hU.sw r) (2 ^ a)
  have h1 : pull hr.classify R r (hU.sw r) = hr.sw r := hr.pull_sw hU hr.toUniversal r
  have h2 : pull hr.classify R _ c = 0 := by
    refine cls_injective _ ?_
    rw [← pullRing_cls, ← hc, map_pow, pullRing_cls, h1, hr.cls_sw_pow_two_pow_eq_zero h h0,
      map_zero]
  rw [← h1, ← pull_map_powerOp, ← pullRing_cls, ← map_pow, hc', pullRing_cls, pull_map_powerOp, h2,
    powerOp_zero, map_zero]

/-- **Powers of the total class of the wreath square.** If a bundle `E` of rank `n` over a space `X`
satisfies `w(E)^{2^a} = 1`, then `w(S²E)^{2^a} = (1 + f)^{n 2^a}` over `(X × X × S^k)/±`, where `f`
is the class of the double cover. -/
theorem HasRank.totalSW_wreath_pow_two_pow (hr : E.HasRank n) {a : ℕ}
    (h : hr.totalSW ^ 2 ^ a = 1) (k : ℕ) :
    (hr.wreath k).totalSW ^ 2 ^ a = (1 + cls 1 (firstClass X k)) ^ (n * 2 ^ a) := by
  rw [hr.totalSW_wreath, hRing_add_pow_two_pow, hRing_sum_pow_two_pow, hRing_sum_pow_two_pow,
    Finset.sum_eq_zero, zero_add, Finset.sum_eq_single 0]
  · have h1 : cls (2 * 0) (powerOp k (hr.sw 0)) = (1 : HRing (WreathSquare X k)) :=
      (congrArg (cls (2 * 0)) (powerOp_one X k)).trans cls_one
    rw [h1, one_mul, Nat.sub_zero, pow_mul]
  · intro r _ h0
    rw [mul_pow, hr.powerOp_sw_pow_two_pow_eq_zero h k h0, zero_mul]
  · exact fun h1 ↦ absurd (Finset.mem_range.2 (Nat.succ_pos n)) h1
  · intro s _
    rw [hRing_sum_pow_two_pow]
    refine Finset.sum_eq_zero fun r hrs ↦ ?_
    have h0 : s ≠ 0 := by have := Finset.mem_range.1 hrs; omega
    rw [transferProd_pow_two_pow, crossRing_pow, hr.cls_sw_pow_two_pow_eq_zero h h0, crossRing,
      map_zero, mul_zero, map_zero]

end ProjectionBundle

end TopComb
