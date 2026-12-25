module

public import TopComb.WreathSquare.TotalClass

/-!
# The Stiefel–Whitney classes of the wreath square of a vector bundle (Section 7.3)

For finite `d = k + 1` the wreath square `S^{2,d} ξ` of a bundle `ξ` over `X` is the bundle
`ξ.wreath k` over `(X × X) ×_{ℤ/2} S^{d-1} = WreathSquare X k`; the fibre over `[x, y, s]` is
`ξ_x ⊕ ξ_y`. The classes `T(u ⊗ v)`, `P(v)` and `f` are `transferProd X k`, `powerOp k v` and
`firstClass X k`.

The results hold for every space `X` and every `k ≥ 0`. In the text `S² ξ` over
`(X × X) ×_{ℤ/2} Eℤ/2` is the case `d = ∞`, and Corollary 7.17 is the case of finite `d`; here `d`
is finite in all results.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Height TopComb.ProjectionBundle TopComb.WreathSquare

namespace ConfigurationSpacesModTwo

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {ξ : ProjectionBundle X V} {n : ℕ}

/-- **Theorem 7.16**, over `(X × X) ×_{ℤ/2} S^{d-1}` for finite `d = k + 1`. For a real vector
bundle `ξ` of rank `n`, `w(S^{2,d} ξ) = ∑_{0 ≤ r < s ≤ n} T(w_r(ξ) ⊗ w_s(ξ)) + ∑_{0 ≤ r ≤ n}
P(w_r(ξ)) (1 + f)^{n-r}`. -/
theorem theorem_7_16 (h : ξ.HasRank n) (k : ℕ) :
    (h.wreath k).totalSW =
      ∑ s ∈ Finset.range (n + 1), ∑ r ∈ Finset.range s,
          transferProd X k (crossRing (cls r (h.sw r)) (cls s (h.sw s))) +
        ∑ r ∈ Finset.range (n + 1),
          cls (2 * r) (powerOp k (h.sw r)) * (1 + cls 1 (firstClass X k)) ^ (n - r) :=
  h.totalSW_wreath k

/-- **Theorem 7.16** for a line bundle, over `(X × X) ×_{ℤ/2} S^{d-1}` for finite `d = k + 1`:
`w(S^{2,d} ξ) = 1 + f + T(1 ⊗ w₁(ξ)) + P(w₁(ξ))`. -/
theorem theorem_7_16_line (h : ξ.HasRank 1) (k : ℕ) :
    (h.wreath k).totalSW = 1 + cls 1 (firstClass X k) +
      transferProd X k (crossRing 1 (cls 1 (h.sw 1))) + cls (2 * 1) (powerOp k (h.sw 1)) :=
  h.totalSW_wreath_line k

/-- **Corollary 7.17**, for `d = k + 1`: `w(S^{2,d} ξ)` is the sum of `T(w_r(ξ) ⊗ w_s(ξ))` over
`0 ≤ r < s ≤ n` and of `C(n - r, j) P(w_r(ξ)) f^j` over `0 ≤ r ≤ n` and `0 ≤ j ≤ min(n - r, d - 1)`.
-/
theorem corollary_7_17 (h : ξ.HasRank n) (k : ℕ) :
    (h.wreath k).totalSW =
      ∑ s ∈ Finset.range (n + 1), ∑ r ∈ Finset.range s,
          transferProd X k (crossRing (cls r (h.sw r)) (cls s (h.sw s))) +
        ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (min (n - r) k + 1),
          ((n - r).choose j : HRing (WreathSquare X k)) *
            (cls (2 * r) (powerOp k (h.sw r)) * cls 1 (firstClass X k) ^ j) :=
  h.totalSW_wreath_eq_sum_choose k

/-- **Corollary 7.18**, for finite `d = k + 1`: `w_{2n}(S^{2,d} ξ) = P(w_n(ξ))` for a bundle `ξ` of
rank `n`, and this mod-2 Euler class is not zero if `w_n(ξ) ≠ 0`. -/
theorem corollary_7_18 (h : ξ.HasRank n) (k : ℕ) :
    (h.wreath k).sw (2 * n) = powerOp k (h.sw n) ∧
      (h.sw n ≠ 0 → (h.wreath k).sw (2 * n) ≠ 0) :=
  ⟨h.sw_wreath_top k, fun hn ↦ h.sw_wreath_top_ne_zero hn k⟩

end ConfigurationSpacesModTwo
