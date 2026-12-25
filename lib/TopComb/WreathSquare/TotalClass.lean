module

public import TopComb.StiefelWhitney.UniversalBundle
public import TopComb.WreathSquare.TotalClassDiagonal

/-!
# The Stiefel–Whitney classes of the wreath square of a vector bundle

Let `E` be a real vector bundle of rank `n` over a space `X`, given as a family of projections, and
let `S²E` be its wreath square over `(X × X × S^k)/±`, with the fibre `E_x ⊕ E_y` over `[x, y, s]`.
With the class `f` of the double cover `X × X × S^k → (X × X × S^k)/±`, its transfer `T` and the
power operation `P`, the total Stiefel–Whitney class is

`w(S²E) = ∑_{0 ≤ r < s ≤ n} T(w_r(E) × w_s(E)) + ∑_{0 ≤ r ≤ n} P(w_r(E)) (1 + f)^{n-r}`

(`ProjectionBundle.HasRank.totalSW_wreath`). It holds for every space `X` and every `k ≥ 0`.

* `ProjectionBundle.HasRank.totalSW_wreath_eq_sum_choose`: the formula with the powers `(1 + f)^m`
  expanded, where `f^j = 0` for `j > k`.
* `ProjectionBundle.HasRank.totalSW_wreath_line`: the case `n = 1`,
  `w(S²E) = 1 + f + T(1 × w₁(E)) + P(w₁(E))`; `T(1 × a)` and `P(a)` are the classes that restrict to
  `1 × a + a × 1` and to `a × a` on `X × X`.
* `ProjectionBundle.HasRank.sw_wreath_top`: `w_{2n}(S²E) = P(w_n(E))`, and
  `ProjectionBundle.HasRank.sw_wreath_top_ne_zero`: this class is nonzero if `w_n(E) ≠ 0`.

For the proof let first the groups `Hⁱ(X; 𝔽₂)` be finite dimensional. In degrees less than `k` a
class is determined by its restrictions to a fibre `X × X` and to the diagonal `X × ℝP^k`. On a
fibre both sides are `w(E) × w(E)`, and on the diagonal they agree by
`ProjectionBundle.HasRank.pullRing_diagonal_totalSW_wreath_eq`. The other degrees follow by
restriction from larger `k`. Every bundle is the pullback of the universal bundle over a
Grassmannian, whose cohomology groups are finite dimensional, and both sides are natural.

Source: P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant
cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, Theorem 7.16 and Corollaries
7.17 and 7.18. The space `(X × X × S^k)/±` is the space `S^{2,d}X` there with `d = k + 1`.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Height TopComb.Height.DoubleCover TopComb.Examples
open TopComb.Postnikov (pull pull_comp pull_id)

namespace TopComb

namespace WreathSquare

variable {X : Type} [TopologicalSpace X] {k : ℕ}

/-- **Detection in total cohomology.** Let the groups `Hⁱ(X; 𝔽₂)` be finite dimensional. Two
families of elements of the rings `H*(WreathSquare X k; 𝔽₂)`, `k ≥ 0`, that are compatible with the
inclusions given by the equators are equal if their restrictions to all fibres and to the diagonals
agree. -/
theorem eq_of_compatible (hX : ∀ p, Module.Finite F (H X p)) (x y : ∀ k, HRing (WreathSquare X k))
    (hx : ∀ k, pullRing (inclusion X k) (x (k + 1)) = x k)
    (hy : ∀ k, pullRing (inclusion X k) (y (k + 1)) = y k)
    (hfibre : ∀ k (s : Sphere k), pullRing (fibre X s) (x k) = pullRing (fibre X s) (y k))
    (hdiagonal : ∀ k, pullRing (diagonal X k) (x k) = pullRing (diagonal X k) (y k)) (k : ℕ) :
    x k = y k := by
  refine DFinsupp.ext fun n ↦ sub_eq_zero.1 ?_
  refine eq_zero_of_compatible hX (fun k ↦ x k n - y k n) (fun k ↦ ?_) (fun k _ ↦ ?_)
    (fun k _ ↦ ?_) k
  · rw [map_sub, ← pullRing_apply, ← pullRing_apply, hx, hy]
  · obtain ⟨s⟩ := sphere_nonempty k
    refine ⟨s, ?_⟩
    rw [map_sub, ← pullRing_apply, ← pullRing_apply, hfibre, sub_self]
  · rw [map_sub, ← pullRing_apply, ← pullRing_apply, hdiagonal, sub_self]

/-- `(1 + f)^m = ∑_{j ≤ min(m, k)} C(m, j) f^j` in `H*(WreathSquare X k; 𝔽₂)`. -/
theorem one_add_firstClass_pow (m : ℕ) :
    (1 + cls 1 (firstClass X k) : HRing (WreathSquare X k)) ^ m =
      ∑ j ∈ Finset.range (min m k + 1), (m.choose j : HRing (WreathSquare X k)) *
        cls 1 (firstClass X k) ^ j := by
  rw [add_comm, add_pow]
  symm
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j h1 h2 ↦ ?_).trans
    (Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_comm])
  simp only [Finset.mem_range] at h1 h2
  rw [firstClass_pow_eq_zero (by omega), mul_zero]

/-- `P(a) ≠ 0` for `a ≠ 0`. -/
theorem powerOp_ne_zero (k : ℕ) {j : ℕ} {a : H X j} (ha : a ≠ 0) : powerOp k a ≠ 0 := fun h ↦ by
  obtain ⟨s⟩ := sphere_nonempty k
  have h1 := pull_fibre_powerOp s a
  rw [h, map_zero] at h1
  exact cross_ne_zero _ ha ha h1.symm

/-- The component of degree `2n` of `classSum k n a` is `P(a_n)`. -/
theorem classSum_apply_top (n : ℕ) (a : ∀ i, H X i) :
    classSum k n a (2 * n) = powerOp k (a n) := by
  rw [classSum, DirectSum.add_apply, DFinsupp.finsetSum_apply, DFinsupp.finsetSum_apply,
    Finset.sum_eq_zero, zero_add, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, Nat.sub_self,
    pow_zero, mul_one, cls_apply_same]
  · intro r hr
    have hr' := Finset.mem_range.1 hr
    refine mul_apply_eq_zero (a := 2 * r) (b := n - r) (fun i hi ↦ cls_apply_ne hi.ne' _)
      (one_add_cls_pow_apply_eq_zero _ _) (by omega)
  · intro s hs
    have hs' := Finset.mem_range.1 hs
    rw [DFinsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr' := Finset.mem_range.1 hr
    rw [crossRing_cls rfl, transferProd_cls, cls_apply_ne (by omega)]

end WreathSquare

namespace ProjectionBundle

open WreathSquare

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {E : ProjectionBundle X V} {n : ℕ}

/-- The total class of the wreath square, for a base with finite dimensional cohomology groups. -/
theorem HasRank.totalSW_wreath_of_finite (hr : E.HasRank n) (hX : ∀ p, Module.Finite F (H X p))
    (k : ℕ) : (hr.wreath k).totalSW = classSum k n hr.sw := by
  refine eq_of_compatible hX (fun k ↦ (hr.wreath k).totalSW) (fun k ↦ classSum k n hr.sw)
    (fun k ↦ hr.pullRing_mapSphere_totalSW_wreath _ equator_neg)
    (fun k ↦ pullRing_inclusion_classSum n hr.sw) (fun k s ↦ ?_)
    (hr.pullRing_diagonal_totalSW_wreath_eq) k
  rw [hr.pullRing_fibre_totalSW_wreath, pullRing_fibre_classSum]
  rfl

/-- **The total Stiefel–Whitney class of the wreath square** (Theorem 7.16 of arXiv:2004.12350 and
its form for spheres of finite dimension, Corollary 7.17). For a real vector bundle `E` of rank `n`
over a space `X`,
`w(S²E) = ∑_{0 ≤ r < s ≤ n} T(w_r(E) × w_s(E)) + ∑_{0 ≤ r ≤ n} P(w_r(E)) (1 + f)^{n-r}`
in `H*((X × X × S^k)/±; 𝔽₂)`, where `f` is the class of the double cover, `T` its transfer and `P`
the power operation. -/
theorem HasRank.totalSW_wreath (hr : E.HasRank n) (k : ℕ) :
    (hr.wreath k).totalSW =
      ∑ s ∈ Finset.range (n + 1), ∑ r ∈ Finset.range s,
          transferProd X k (crossRing (cls r (hr.sw r)) (cls s (hr.sw s))) +
        ∑ r ∈ Finset.range (n + 1),
          cls (2 * r) (powerOp k (hr.sw r)) * (1 + cls 1 (firstClass X k)) ^ (n - r) := by
  have hU : (universal V n).HasRank n := hasRank_universal
  have h1 := congrArg (pullRing (map hr.classify))
    (hU.totalSW_wreath_of_finite (Grassmannian.finite_cohomology n) k)
  have h2 : pullRing (map hr.classify) (hU.wreath k).totalSW = (hr.wreath k).totalSW :=
    hr.pullRing_totalSW_wreath hU hr.toUniversal (.id _) fun _ ↦ rfl
  have h3 : (fun i ↦ pull hr.classify R i (hU.sw i)) = hr.sw :=
    funext fun i ↦ hr.pull_sw hU hr.toUniversal i
  rw [h2, pullRing_map_classSum, h3] at h1
  exact h1

/-- **Corollary 7.17 of arXiv:2004.12350**, with `d = k + 1`: the total class of the wreath square
over `(X × X × S^{d-1})/±` is
`∑_{r < s} T(w_r(E) × w_s(E)) + ∑_{r ≤ n} ∑_{j ≤ min(n-r, d-1)} C(n-r, j) P(w_r(E)) f^j`. -/
theorem HasRank.totalSW_wreath_eq_sum_choose (hr : E.HasRank n) (k : ℕ) :
    (hr.wreath k).totalSW =
      ∑ s ∈ Finset.range (n + 1), ∑ r ∈ Finset.range s,
          transferProd X k (crossRing (cls r (hr.sw r)) (cls s (hr.sw s))) +
        ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (min (n - r) k + 1),
          ((n - r).choose j : HRing (WreathSquare X k)) *
            (cls (2 * r) (powerOp k (hr.sw r)) * cls 1 (firstClass X k) ^ j) := by
  rw [hr.totalSW_wreath]
  refine congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [one_add_firstClass_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

/-- **The wreath square of a line bundle** (the case `n = 1` of Theorem 7.16 of arXiv:2004.12350):
`w(S²E) = 1 + f + T(1 × w₁(E)) + P(w₁(E))`. -/
theorem HasRank.totalSW_wreath_line (hr : E.HasRank 1) (k : ℕ) :
    (hr.wreath k).totalSW = 1 + cls 1 (firstClass X k) +
      transferProd X k (crossRing 1 (cls 1 (hr.sw 1))) +
        cls (2 * 1) (powerOp k (hr.sw 1)) := by
  have h1 (g : ℕ → ℕ → HRing (WreathSquare X k)) :
      ∑ s ∈ Finset.range (1 + 1), ∑ r ∈ Finset.range s, g r s = g 0 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_zero, Finset.sum_range_one,
      zero_add]
  have h2 (g : ℕ → HRing (WreathSquare X k)) : ∑ r ∈ Finset.range (1 + 1), g r = g 0 + g 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
  have h3 : (cls 0 (hr.sw 0) : HRing X) = 1 := cls_one
  have h4 : (cls (2 * 0) (powerOp k (hr.sw 0)) : HRing (WreathSquare X k)) = 1 :=
    (congrArg (cls (2 * 0)) (powerOp_one X k)).trans cls_one
  rw [hr.totalSW_wreath, h1, h2, h3, h4, one_mul, Nat.sub_zero, pow_one, Nat.sub_self, pow_zero,
    mul_one, ← add_assoc, add_comm (transferProd X k _)]

/-- The first Stiefel–Whitney class of the wreath square of a line bundle:
`w₁(S²E) = f + T(1 × w₁(E))`. -/
theorem HasRank.sw_one_wreath_line (hr : E.HasRank 1) (k : ℕ) :
    (hr.wreath k).sw 1 = firstClass X k + transfer isQuotientCoveringMap_mk 1
      (pull Cover.toProd R 1 (pull (.snd : C(X × X, X)) R 1 (hr.sw 1))) := by
  rw [← totalSW_apply, hr.totalSW_wreath_line, crossRing, map_one, one_mul, pullRing_cls,
    transferProd_cls, DirectSum.add_apply, DirectSum.add_apply, DirectSum.add_apply, ← cls_one,
    cls_apply_ne (by omega), cls_apply_same, cls_apply_same, cls_apply_ne (by omega), zero_add,
    add_zero]

/-- **The top class of the wreath square** (Corollary 7.18 of arXiv:2004.12350):
`w_{2n}(S²E) = P(w_n(E))` for a bundle `E` of rank `n`. -/
theorem HasRank.sw_wreath_top (hr : E.HasRank n) (k : ℕ) :
    (hr.wreath k).sw (2 * n) = powerOp k (hr.sw n) := by
  rw [← totalSW_apply, hr.totalSW_wreath]
  exact classSum_apply_top n hr.sw

/-- **Corollary 7.18 of arXiv:2004.12350**: if `w_n(E) ≠ 0` for a bundle `E` of rank `n`, then
`w_{2n}(S²E) ≠ 0`. -/
theorem HasRank.sw_wreath_top_ne_zero (hr : E.HasRank n) (h : hr.sw n ≠ 0) (k : ℕ) :
    (hr.wreath k).sw (2 * n) ≠ 0 := by
  rw [hr.sw_wreath_top]
  exact powerOp_ne_zero k h

/-- For a bundle `E` of rank `n` the class `w_{2n}(S²E)` vanishes if and only if `w_n(E)` does. -/
theorem HasRank.sw_wreath_top_eq_zero_iff (hr : E.HasRank n) (k : ℕ) :
    (hr.wreath k).sw (2 * n) = 0 ↔ hr.sw n = 0 := by
  refine ⟨fun h ↦ by_contra fun h1 ↦ hr.sw_wreath_top_ne_zero h1 k h, fun h ↦ ?_⟩
  rw [hr.sw_wreath_top, h, powerOp_zero]

end ProjectionBundle

end TopComb
