module

public import TopComb.StiefelWhitney.TautologicalSplitting
public import TopComb.WreathSquare.AdditiveInclusion
public import TopComb.WreathSquare.DiagonalClasses
public import TopComb.WreathSquare.PowerProducts
public import TopComb.WreathSquare.TopClass

/-!
# The formula for the classes of a wreath square, on a fibre and on the diagonal

Let `W = WreathSquare X k = (X × X × S^k)/±`, let `f ∈ H¹(W; 𝔽₂)` be the class of the double cover,
`T` its transfer and `P` the power operation. For classes `a_i ∈ Hⁱ(X; 𝔽₂)`, `i ≤ n`, let

`Q_n(a) = ∑_{r < s ≤ n} T(a_r × a_s) + ∑_{r ≤ n} P(a_r) (1 + f)^{n-r}`

(`WreathSquare.classSum`). For the Stiefel–Whitney classes `a_i = w_i(E)` of a vector bundle `E` of
rank `n` this is the total class of the wreath square `S²E`; see
`TopComb.WreathSquare.TotalClass`. This file compares the restrictions of `Q_n(w(E))` and of
`w(S²E)`.

* `WreathSquare.pullRing_fibre_classSum`: `Q_n(a)` restricts to `a × a`, `a = ∑ a_i`, on a fibre
  `X × X`.
* `WreathSquare.pullRing_diagonal_transferProd`, `WreathSquare.pullRing_diagonal_classSum`: the
  classes `T(b)` restrict to zero on the diagonal `X × ℝP^k`, and `Q_n(a)` to
  `∑ (1 + t)^{n-r} δ^* P(a_r)`.
* `ProjectionBundle.HasRank.pullRing_diagonal_totalSW_wreath_eq`:
  **`δ^* w(S²E) = ∑ (1 + t)^{n-r} δ^* P(w_r(E))`** for every bundle `E` over a space `X`. Since
  `δ^* P(a) = ∑ t^{j-i} Sqⁱ a` for `a ∈ Hʲ(X)`, this is a relation between the squares of the
  classes `w_r(E)` and their products, a form of the formula of Wu
  (`ProjectionBundle.HasRank.sum_sq_sw_eq`). The proof is by the splitting principle: both sides are
  multiplicative if a line bundle is added to `E`, and every bundle splits off a line bundle over
  its projective bundle.

Source: P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant
cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, Section 7.3.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Height TopComb.Height.DoubleCover TopComb.Examples
open TopComb.Postnikov (pull pull_comp pull_id)
open TopComb.ProjectionBundle (diagonalClass)

namespace TopComb

/-! ### The formula -/

namespace WreathSquare

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}

/-- The class `∑_{r < s ≤ n} T(a_r × a_s) + ∑_{r ≤ n} P(a_r) (1 + f)^{n-r}` of
`(X × X × S^k)/±`, for a family of classes `a_i ∈ Hⁱ(X; 𝔽₂)`. -/
def classSum (k n : ℕ) (a : ∀ i, H X i) : HRing (WreathSquare X k) :=
  ∑ s ∈ Finset.range (n + 1), ∑ r ∈ Finset.range s,
      transferProd X k (crossRing (cls r (a r)) (cls s (a s))) +
    ∑ r ∈ Finset.range (n + 1),
      cls (2 * r) (powerOp k (a r)) * (1 + cls 1 (firstClass X k)) ^ (n - r)

/-- Naturality of `classSum` in `X`. -/
theorem pullRing_map_classSum (g : C(X, Y)) (n : ℕ) (a : ∀ i, H Y i) :
    pullRing (map g) (classSum k n a) = classSum k n fun i ↦ pull g R i (a i) := by
  rw [classSum, classSum, map_add, map_sum, map_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ ↦ ?_) (Finset.sum_congr rfl fun r _ ↦ ?_)
  · rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pullRing_map_transferClass, pullRing_prodMap_crossRing, pullRing_cls, pullRing_cls]
  · rw [map_mul, map_pow, map_add, map_one, pullRing_map_powerOp, pullRing_cls,
      pull_map_firstClass]

/-- The classes `classSum k n a` are compatible with the inclusions given by the equators. -/
theorem pullRing_inclusion_classSum (n : ℕ) (a : ∀ i, H X i) :
    pullRing (inclusion X k) (classSum (k + 1) n a) = classSum k n a := by
  rw [classSum, classSum, map_add, map_sum, map_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ ↦ ?_) (Finset.sum_congr rfl fun r _ ↦ ?_)
  · rw [map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ pullRing_mapSphere_transferProd _ equator_neg _
  · rw [map_mul, map_pow, map_add, map_one, pullRing_cls, pull_inclusion_powerOp, pullRing_cls,
      pull_inclusion_firstClass]

/-! ### Restriction to a fibre -/

/-- On a fibre `X × X` the class `T(b)` is `b + τ^* b`, where `τ` interchanges the factors. -/
theorem pullRing_fibre_transferProd (s : Sphere k) (b : HRing (X × X)) :
    pullRing (fibre X s) (transferProd X k b) = b + pullRing .prodSwap b := by
  induction b using hRing_induction with
  | zero => rw [map_zero, map_zero, map_zero, add_zero]
  | cls n b =>
    rw [transferProd_cls, pullRing_cls, pull_fibre_transfer_toProd, map_add, pullRing_cls]
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz, add_add_add_comm]

/-- The product of two sums, arranged by the pairs `r < s` and the diagonal. -/
theorem sum_mul_sum_eq_sum_lt {S : Type*} [CommRing S] (x y : ℕ → S) (n : ℕ) :
    ∑ s ∈ Finset.range n, ∑ r ∈ Finset.range s, (x r * y s + x s * y r) +
      ∑ r ∈ Finset.range n, x r * y r =
        (∑ r ∈ Finset.range n, x r) * ∑ s ∈ Finset.range n, y s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun r ↦ x r * y r), Finset.sum_range_succ x,
      Finset.sum_range_succ y, add_mul, mul_add, mul_add, ← ih, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]
    ring

/-- **On a fibre `X × X`** the class `classSum k n a` is the external square of `∑_{i ≤ n} a_i`. -/
theorem pullRing_fibre_classSum (s : Sphere k) (n : ℕ) (a : ∀ i, H X i) :
    pullRing (fibre X s) (classSum k n a) =
      crossRing (∑ i ∈ Finset.range (n + 1), cls i (a i))
        (∑ i ∈ Finset.range (n + 1), cls i (a i)) := by
  rw [crossRing, map_sum, map_sum, ← sum_mul_sum_eq_sum_lt, classSum, map_add, map_sum, map_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ ↦ ?_) (Finset.sum_congr rfl fun r _ ↦ ?_)
  · rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pullRing_fibre_transferProd, pullRing_swap_crossRing]
    rfl
  · rw [map_mul, map_pow, map_add, map_one, pullRing_cls, pullRing_cls, pull_fibre_powerOp,
      pull_fibre_firstClass, map_zero, add_zero, one_pow, mul_one,
      ← crossRing_cls (two_mul r).symm]
    rfl

/-! ### Restriction to the diagonal -/

/-- **The classes `T(b)` restrict to zero on the diagonal** `X × ℝP^k`: there the double cover is
`X × S^k → X × ℝP^k`, and `(x, s) ↦ (x, x)` factors through the base. -/
theorem pullRing_diagonal_transferProd (b : HRing (X × X)) :
    pullRing (diagonal X k) (transferProd X k b) = 0 := by
  change pullRing _ (transferRing _ (coverClass X k 0 b)) = 0
  rw [← transferRing_natural (isQuotientCoveringMap_diagonalDouble X k) isQuotientCoveringMap_mk
    (DiagonalDouble.toCover X k) (diagonal X k), coverClass_zero, ← pullRing_comp]
  · have h1 : (Cover.toProd (X := X) (k := k)).comp (DiagonalDouble.toCover X k) =
        (((ContinuousMap.id X).prodMk (.id X)).comp (.fst : C(X × RP k, X))).comp
          (ConnectedCover.Pull.fst _ _) := rfl
    rw [h1, pullRing_comp, transferRing_pullRing]
  · rintro ⟨⟨⟨x, q⟩, s⟩, h⟩
    have h : q = projection k s := h
    subst h
    exact (diagonal_projection x s).symm
  · rintro ⟨⟨⟨x, q⟩, s⟩, h⟩
    refine (congrArg (fun t ↦ Cover.diagonal X k (x, t)) ?_).trans (Cover.diagonal_neg x s)
    exact TauCeti.Sphere.neg_one_smul s

/-- **On the diagonal** the class `classSum k n a` is `∑_{r ≤ n} δ^* P(a_r) (1 + t)^{n-r}`. -/
theorem pullRing_diagonal_classSum (n : ℕ) (a : ∀ i, H X i) :
    pullRing (diagonal X k) (classSum k n a) =
      ∑ r ∈ Finset.range (n + 1), pullRing (diagonal X k) (cls (2 * r) (powerOp k (a r))) *
        (1 + cls 1 (diagonalClass X k)) ^ (n - r) := by
  rw [classSum, map_add, map_sum, map_sum, Finset.sum_eq_zero, zero_add]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, map_pow, map_add, map_one, pullRing_cls _ 1, pull_diagonal_firstClass]
    rfl
  · intro s _
    rw [map_sum]
    exact Finset.sum_eq_zero fun r _ ↦ pullRing_diagonal_transferProd _

/-- The restriction of the power operation to the diagonal is additive. -/
theorem pullRing_diagonal_powerOp_add {j : ℕ} (a b : H X j) :
    pullRing (diagonal X k) (cls (2 * j) (powerOp k (a + b))) =
      pullRing (diagonal X k) (cls (2 * j) (powerOp k a)) +
        pullRing (diagonal X k) (cls (2 * j) (powerOp k b)) := by
  rw [cls_powerOp_add, map_add, map_add, pullRing_diagonal_transferProd, add_zero]

/-- For a class `b` of degree one, `δ^* P(b) = t b + b²`. -/
theorem pullRing_diagonal_powerOp_one (b : H X 1) :
    pullRing (diagonal X k) (cls (2 * 1) (powerOp k b)) =
      cls 1 (diagonalClass X k) * pullRing (.fst : C(X × RP k, X)) (cls 1 b) +
        pullRing (.fst : C(X × RP k, X)) (cls 1 b) ^ 2 := by
  have h0 : (cls (1 + 0) (sq 0 b) : HRing X) = cls 1 b := congrArg (cls 1) (sq_zero_eq b)
  have h1 : (cls (1 + 1) (sq 1 b) : HRing X) = cls 1 b ^ 2 := by
    rw [sq_self, ← cls_mul rfl, ← pow_two]
  rw [pullRing_diagonal_powerOp, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, Nat.sub_zero,
    pow_one, Nat.sub_self, pow_zero, one_mul, map_pow, pullRing_cls _ 1]
  rfl

end WreathSquare

/-! ### The wreath square of a bundle on the diagonal -/

namespace ProjectionBundle

open WreathSquare

variable {X V W : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {E : ProjectionBundle X V} {L : ProjectionBundle X W} {r : ℕ}

/-- The classes of the sum with a line bundle: `w_{i+1}(E ⊕ L) = w_{i+1}(E) + w_i(E) w₁(L)`. -/
theorem HasRank.sw_sum_line_succ (hr : E.HasRank r) (hL : L.HasRank 1) (i : ℕ) :
    (hr.sum hL).sw (i + 1) = hr.sw (i + 1) + cup rfl (hr.sw i) (hL.sw 1) := by
  rw [← totalSW_apply, totalSW_sum hr hL, hL.totalSW_line, mul_add, mul_one, DirectSum.add_apply,
    mul_cls_apply, dite_eq_left (Nat.le_add_left 1 i), totalSW_apply, totalSW_apply]
  rfl

/-- The sum `∑ δ^* P(w_r(E)) (1 + t)^{n-r}` is multiplicative if a line bundle is added to `E`. -/
theorem HasRank.pullRing_diagonal_classSum_sum_line (hr : E.HasRank r) (hL : L.HasRank 1) (k : ℕ) :
    pullRing (diagonal X k) (classSum k (r + 1) (hr.sum hL).sw) =
      pullRing (diagonal X k) (classSum k r hr.sw) * (1 + cls 1 (diagonalClass X k) +
        pullRing (diagonal X k) (cls (2 * 1) (powerOp k (hL.sw 1)))) := by
  have h1 (i : ℕ) : pullRing (diagonal X k) (cls (2 * (i + 1)) (powerOp k
      ((hr.sum hL).sw (i + 1)))) =
        pullRing (diagonal X k) (cls (2 * (i + 1)) (powerOp k (hr.sw (i + 1)))) +
          pullRing (diagonal X k) (cls (2 * i) (powerOp k (hr.sw i))) *
            pullRing (diagonal X k) (cls (2 * 1) (powerOp k (hL.sw 1))) := by
    rw [sw_sum_line_succ, pullRing_diagonal_powerOp_add, pullRing_diagonal_powerOp_cup, map_mul]
  have h2 : pullRing (diagonal X k) (cls (2 * (r + 1)) (powerOp k (hr.sw (r + 1)))) = 0 := by
    rw [hr.sw_eq_zero (Nat.lt_succ_self r), powerOp_zero, map_zero, map_zero]
  rw [pullRing_diagonal_classSum, pullRing_diagonal_classSum, Finset.sum_range_succ']
  simp only [h1, add_mul, Finset.sum_add_distrib, Nat.add_sub_add_right]
  rw [sw_zero, ← hr.sw_zero, add_right_comm, mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · have h3 := Finset.sum_range_succ' (fun i ↦ pullRing (diagonal X k) (cls (2 * i)
      (powerOp k (hr.sw i))) * (1 + cls 1 (diagonalClass X k)) ^ (r + 1 - i)) (r + 1)
    simp only [Nat.add_sub_add_right] at h3
    rw [← h3, Finset.sum_range_succ, h2, zero_mul, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    rw [show r + 1 - i = r - i + 1 by omega, pow_succ, mul_assoc]
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_right_comm _ _ _

/-- **The class of the wreath square on the diagonal, by the power operation**:
`δ^* w(S²E) = ∑_{i ≤ r} δ^* P(w_i(E)) (1 + t)^{r-i}`, for every space `X` and `k ≥ 0`. -/
theorem HasRank.pullRing_diagonal_totalSW_wreath_eq (hr : E.HasRank r) (k : ℕ) :
    pullRing (diagonal X k) (hr.wreath k).totalSW =
      pullRing (diagonal X k) (classSum k r hr.sw) := by
  induction r generalizing X V with
  | zero =>
    have h : hr.totalSW = 1 := by
      rw [totalSW, Finset.sum_range_one, sw_zero, cls_one]
    rw [hr.pullRing_diagonal_totalSW_wreath, pullRing_diagonal_classSum, Finset.sum_range_one,
      Finset.sum_range_one, h, sw_zero, powerOp_one, map_one, one_mul]
    exact congrArg (· * _) ((map_one _).trans (map_one _).symm)
  | succ r ih =>
    -- pull back to the projective bundle, where a line bundle splits off
    have hE := hr.tautCompl
    have hL := E.hasRank_tautLine
    have hinj : Function.Injective (pullRing (E.toBase.prodMap (.id (RP k)))) :=
      pullRing_prodMap_injective (WreathSquare.finite_cohomology_projective k)
        (WreathSquare.finite_cohomology_projective k) _ _ hr.pull_toBase_injective
        fun p a b h ↦ by rwa [pull_id, pull_id] at h
    refine hinj ?_
    rw [← pullRing_comp, ← pullRing_comp, ← map_comp_diagonal, pullRing_comp, pullRing_comp,
      pullRing_map_classSum]
    have h1 : pullRing (map E.toBase) (hr.wreath k).totalSW = ((hE.sum hL).wreath k).totalSW :=
      (hE.sum hL).pullRing_totalSW_wreath hr E.tautSplitMap (.id _) fun _ ↦ rfl
    have h2 : (fun i ↦ pull E.toBase R i (hr.sw i)) = (hE.sum hL).sw :=
      funext fun i ↦ (hE.sum hL).pull_sw hr E.tautSplitMap i
    rw [h1, h2, hE.totalSW_wreath_sum hL, map_mul, ih hE, hE.pullRing_diagonal_classSum_sum_line hL,
      hL.pullRing_diagonal_totalSW_wreath, pullRing_diagonal_powerOp_one, hL.totalSW_line,
      Finset.sum_range_succ, Finset.sum_range_one, map_add, map_one, sw_zero, cls_one, map_one]
    refine congrArg _ ?_
    set b := pullRing (.fst : C(E.Projective × RP k, E.Projective)) (cls 1 (hL.sw 1))
    set t := cls 1 (diagonalClass E.Projective k)
    linear_combination hRing_add_self b

/-- **The squares of the Stiefel–Whitney classes**, in the ring `H*(X × ℝP^k; 𝔽₂)`: with the
generator `t` of `H¹(ℝP^k; 𝔽₂)` and `n` the rank of `E`,
`∑_{j ≤ n} ∑_{i ≤ j} (1 + t)^{n-j} t^{j-i} Sqⁱ w_j = w(E) · ∑_{i ≤ n} w_i (1 + t)^{n-i}`. For `k`
large this determines the classes `Sqⁱ w_j`; it is a form of the formula of Wu. -/
theorem HasRank.sum_sq_sw_eq (hr : E.HasRank r) (k : ℕ) :
    ∑ j ∈ Finset.range (r + 1), (∑ i ∈ Finset.range (j + 1),
        cls 1 (diagonalClass X k) ^ (j - i) *
          pullRing (.fst : C(X × RP k, X)) (cls (j + i) (sq i (hr.sw j)))) *
            (1 + cls 1 (diagonalClass X k)) ^ (r - j) =
      pullRing (.fst : C(X × RP k, X)) hr.totalSW * ∑ i ∈ Finset.range (r + 1),
        pullRing (.fst : C(X × RP k, X)) (cls i (hr.sw i)) *
          (1 + cls 1 (diagonalClass X k)) ^ (r - i) := by
  rw [← hr.pullRing_diagonal_totalSW_wreath, hr.pullRing_diagonal_totalSW_wreath_eq,
    pullRing_diagonal_classSum]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * _) ?_
  rw [pullRing_diagonal_powerOp, pullRing_cls _ 1]
  rfl

end ProjectionBundle

end TopComb
