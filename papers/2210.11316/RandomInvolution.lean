module

public import RandomInvolution.Defs
public import RandomInvolution.Quotient
public import RandomInvolution.Cover
public import RandomInvolution.Homotopy
public import RandomInvolution.BorsukUlam
public import RandomInvolution.Collapse
public import RandomInvolution.Connectivity
public import RandomInvolution.Consequences
public import RandomInvolution.TwoParameter
public import RandomInvolution.Corollary19
public import RandomInvolution.AuxModel
public import RandomInvolution.LinkLaw
public import RandomInvolution.Lemma16
public import RandomInvolution.Lemma16Asymptotic
public import RandomInvolution.CommonLink
public import RandomInvolution.Theorem9
public import RandomInvolution.FaceCount
public import RandomInvolution.Theorem28
public import RandomInvolution.Theorem28Upper
public import RandomInvolution.Theorem28Overwhelming
public import RandomInvolution.ZtildeHomology
public import RandomInvolution.ZHomology
public import RandomInvolution.ZSingularHomology
public import RandomInvolution.ZSingularConsequences
public import RandomInvolution.Examples
public import RandomInvolution.Bipartite
public import RandomInvolution.OpenProblems
public import RandomInvolution.RationalHomotopy
public import RandomInvolution.Expansion
public import RandomInvolution.PiComplex
public import RandomInvolution.LinkGap
public import RandomInvolution.Theorem17
public import RandomInvolution.Theorem17Singular
public import RandomInvolution.Theorem9Rational
public import RandomInvolution.LinkedCones
public import RandomInvolution.LinkedConesRandom
public import RandomInvolution.Theorem26Weak
public import RandomInvolution.Triangulations
public import RandomInvolution.MobiusStrip

/-!
# Random complexes with free involution

The formalization of F. Frick, A. Newman, *Random complexes with free involution*
(arXiv:2210.11316), for a fixed finite graph `G`: Lemma 10 and Theorem 11 with the double cover
`|Z̃(G)| → |Z(G)|`, the deduction of Theorem 1 (1)–(3) from Theorem 9 (1)–(2), the
deterministic halves of Theorem 3 and Corollary 5, and Lemma 27; Lemma 12 and Claim 14, and the
deterministic part of Theorem 9 (1) with its consequences, and Theorem 9 (1), Theorem 1 (1)–(2),
Theorem 3 and Corollary 5 with high probability; Theorem 6, Lemma 18, Corollary 19 and
Theorem 28, with Theorems 9 (4) and 1 (4); the examples of §1, with `|Z(C₅)|` homeomorphic to the
Möbius strip and `|Z(K₆ ∖ C₅)|` to `ℝP²`, Claim 30 and Question 29; the deterministic steps of
Theorem 9 (2) and Theorem 1 (3), and Theorems 22 and 23; Definition 20, Lemmas 21, 24 and 25 and
Theorem 17, and with them Theorem 9 (2)–(3) and Theorem 1 (3) with high probability; the graph
`P_d` of two cones over cross-polytope boundaries with adjacent apexes, the nonvanishing of the
homology of `Z̃(G)` and `Z(G)` in degree `2d + 2` for a graph containing it, and with high
probability for `1/(d + 1) < α < (4d + 6)/(4d² + 8d + 5)`; Theorem 2 (5) for `α > 1/(d + 1)` and
the vanishing of the homology of `Z̃(G)` and `Z(G)` in degrees `k ≥ 3d + 3`, and in degrees
`k ≥ 2d + 2` for `α > max(1/d, 2/(d + 2))`. Theorem 1 (4) and these nonvanishing and
high-degree vanishing results are stated for both simplicial and singular homology.
-/
