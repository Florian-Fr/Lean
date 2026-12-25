module

public import TopComb.WreathSquare.InfiniteTotalClass

/-!
# The Stiefel–Whitney classes of the bundle `S²ξ` over `(X × X) ×_{ℤ/2} Eℤ/2` (Section 7.3)

Theorem 7.16 and Corollary 7.18 of arXiv:2004.12350. The space `Eℤ/2` is the sphere `S^∞` with the
antipodal action, and `(X × X) ×_{ℤ/2} Eℤ/2` is `InfiniteWreathSquare X`; here `X` is any
topological space. For a bundle `ξ` over `X` the bundle `S²ξ` is `ξ.infiniteWreath`, with fibre
`ξ_x ⊕ ξ_y` over `[x, y, s]`; it lies in the trivial bundle with fibre a Hilbert space, and its
classes are defined by the relation in the cohomology of the projective bundle. The classes
`T(u ⊗ v)`, `P(v)` and `f` are `transferClass X`, `normPower v` and `firstClass X`. The class `P(v)`
is the norm of the pullback of `v` along `(x, y, s) ↦ x`.
-/

public section

noncomputable section

open TopComb TopComb.Height TopComb.ProjectionBundle TopComb.InfiniteWreathSquare
open TopComb.Postnikov (pull)

namespace ConfigurationSpacesModTwo

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {ξ : ProjectionBundle X V} {n : ℕ}

/-- **Theorem 7.16.** For a real vector bundle `ξ` of rank `n` over `X`, in the cohomology of
`(X × X) ×_{ℤ/2} Eℤ/2`, `w(S²ξ) = ∑_{0 ≤ r < s ≤ n} T(w_r(ξ) ⊗ w_s(ξ)) + ∑_{0 ≤ r ≤ n}
P(w_r(ξ)) (1 + f)^{n-r}`. -/
theorem theorem_7_16_infinite (h : ξ.HasRank n) :
    h.infiniteWreath.totalSW =
      ∑ s ∈ Finset.range (n + 1), ∑ r ∈ Finset.range s,
          transferClass X (crossRing (cls r (h.sw r)) (cls s (h.sw s))) +
        ∑ r ∈ Finset.range (n + 1),
          cls (2 * r) (normPower (h.sw r)) * (1 + cls 1 (firstClass X)) ^ (n - r) :=
  h.totalSW_infiniteWreath

/-- **Theorem 7.16** for a line bundle: `w(S²ξ) = 1 + f + T(1 ⊗ w₁(ξ)) + P(w₁(ξ))`. -/
theorem theorem_7_16_infinite_line (h : ξ.HasRank 1) :
    h.infiniteWreath.totalSW = 1 + cls 1 (firstClass X) +
      transferClass X (crossRing 1 (cls 1 (h.sw 1))) + cls (2 * 1) (normPower (h.sw 1)) :=
  h.totalSW_infiniteWreath_line

/-- **Corollary 7.18.** For a bundle `ξ` of rank `n` the mod-2 Euler class of `S²ξ` is
`w_{2n}(S²ξ) = P(w_n(ξ))`, and it is not zero if `w_n(ξ) ≠ 0`. -/
theorem corollary_7_18_infinite (h : ξ.HasRank n) :
    h.infiniteWreath.sw (2 * n) = normPower (h.sw n) ∧
      (h.sw n ≠ 0 → h.infiniteWreath.sw (2 * n) ≠ 0) :=
  ⟨h.sw_infiniteWreath_top, h.sw_infiniteWreath_top_ne_zero⟩

/-- The restriction to `(X × X) ×_{ℤ/2} S^{d-1}`, `d = k + 1`: the classes of `S²ξ` restrict to the
classes of `S^{2,d} ξ`, and the classes `P(v)` to the classes `P(v)`. -/
theorem restriction_wreathSquare (h : ξ.HasRank n) (k : ℕ) :
    pullRing (ofFinite X k) h.infiniteWreath.totalSW = (h.wreath k).totalSW ∧
      ∀ (j : ℕ) (v : H X j),
        pull (ofFinite X k) R (2 * j) (normPower v) = WreathSquare.powerOp k v :=
  ⟨h.pullRing_ofFinite_totalSW k, fun _ v ↦ pull_ofFinite_normPower k v⟩

end ConfigurationSpacesModTwo
