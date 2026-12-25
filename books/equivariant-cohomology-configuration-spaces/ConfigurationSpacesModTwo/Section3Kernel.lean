module

public import TopComb.WreathSquare.InfiniteComplement

/-!
# Section 3.5.1: the ideal `I^*(ℝ^∞,2^m)` is the kernel of the restriction to `E_m`

The space `Pe(ℝ^∞,2^m)/𝒮_{2^m}` is `InfiniteWreathTower m`, and the restriction of a class of
degree `n` to `Pe(ℝ^d,2^m)/𝒮_{2^m}`, `d = k + 1 > n + 1`, is an isomorphism. The subspace
`I^*(ℝ^∞,2^m)` is `infiniteComplement m`: the span of the classes that correspond to elements of
the subspace `I^*(ℝ^d,2^m)` of Theorem 3.11 for finite `d`. The restriction to the elementary
abelian group `E_m` is `elementaryRestriction m`.
-/

@[expose] public section

open TopComb TopComb.Height TopComb.WreathTower
open TopComb.Postnikov (pull)

namespace ConfigurationSpacesModTwo

/-- **The definition of `I^*(ℝ^∞,2^m)` does not depend on `d`**: a class of degree `n` lies in
`I^*(ℝ^∞,2^m)` if and only if its restriction to `Pe(ℝ^d,2^m)/𝒮_{2^m}` lies in `I^*(ℝ^d,2^m)`, for
each `d = k + 1 > n + 1`. -/
theorem definition_ideal_infinite {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {n : ℕ} (hn : n < k)
    (x : H (InfiniteWreathTower m) n) :
    cls n x ∈ infiniteComplement m ↔ cls n (pull (toInfinite k m) R n x) ∈ complement hk m :=
  cls_mem_infiniteComplement_iff hk m hn x

/-- **The inclusion (44) is an equality**: `I^*(ℝ^∞,2^m) = ker(H*(𝒮_{2^m}; 𝔽₂) → H*(E_m; 𝔽₂))`, for
all `m`. In particular `I^*(ℝ^∞,2^m)` is an ideal. -/
theorem equation_44_eq (m : ℕ) :
    infiniteComplement m = (RingHom.ker (elementaryRestriction m)).restrictScalars F :=
  infiniteComplement_eq_ker m

/-- **The decomposition (42), (43)** with the ideal `I^*(ℝ^∞,2^m)`:
`H*(𝒮_{2^m}; 𝔽₂) = 𝔽₂[V_{m,1}, …, V_{m,m}] ⊕ I^*(ℝ^∞,2^m)`, where the classes `V_{m,r}` are
algebraically independent. -/
theorem equation_43 (m : ℕ) :
    AlgebraicIndependent F (infiniteGen m) ∧
      IsCompl (Algebra.adjoin F (Set.range (infiniteGen m))).toSubmodule (infiniteComplement m) :=
  ⟨algebraicIndependent_infiniteGen m, isCompl_infiniteComplement m⟩

end ConfigurationSpacesModTwo
