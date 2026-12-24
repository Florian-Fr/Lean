module

public import TopComb.Index.HomTestGraphs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Chapter 19, Section 1: Stiefel–Whitney classes and test graphs

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 19.1, pp. 327–329.

Graphs `G`, `H` in the second argument of `Hom` are finite simple graphs. The space `Hom(T, G)`
with the action of an involution `γ` of `T` is `HomInv γ G.Adj`, given by families of probability
vectors. The class `ϖ₁^k(X) ∈ H^k(X/ℤ₂; ℤ₂)` is `Z2.w₁Power X k`, and the height `h(X)` is
`Z2.ht X`, with the value `⊥` for the empty space. Chromatic numbers have values in `ℕ∞`.
-/

@[expose] public section

open TopComb TopComb.HomComplex

namespace CombinatorialAlgebraicTopology

variable {V V' V'' W : Type} [Fintype W]

/-- **Theorem 19.1** (p. 327). If an involution of `T` flips an edge, `ϖ₁^k(Hom(T, G)) ≠ 0` and
`ϖ₁^k(Hom(T, K_m)) = 0`, then `χ(G) ≥ m + 1`. Here `T` is any relation, so it may have loops. -/
theorem theorem_19_1 {T : V → V → Prop} (γ : RelInvolution T) [γ.FlipsEdge] {G : SimpleGraph W}
    {k m : ℕ} (h : Z2.w₁Power (HomInv γ G.Adj) k ≠ 0)
    (h' : Z2.w₁Power (HomInv γ (SimpleGraph.completeGraph (Fin m)).Adj) k = 0) :
    ((m + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber :=
  lt_chromaticNumber_of_heightGE γ (Z2.w₁Power_ne_zero_iff.mp h)
    (fun hc => Z2.w₁Power_ne_zero_iff.mpr hc h')

/-- **Remark 19.2** (p. 328). The same with any graph `H` in place of `K_m`: if
`ϖ₁^k(Hom(T, G)) ≠ 0` and `ϖ₁^k(Hom(T, H)) = 0`, then there is no homomorphism `G → H`. -/
theorem remark_19_2 {W' : Type} [Fintype W'] {T : V → V → Prop} (γ : RelInvolution T)
    [γ.FlipsEdge] {G : SimpleGraph W} {H : SimpleGraph W'} {k : ℕ}
    (h : Z2.w₁Power (HomInv γ G.Adj) k ≠ 0) (h' : Z2.w₁Power (HomInv γ H.Adj) k = 0) :
    IsEmpty (G →g H) :=
  isEmpty_relHom_of_heightGE γ (Z2.w₁Power_ne_zero_iff.mp h)
    (fun hc => Z2.w₁Power_ne_zero_iff.mpr hc h')

/-- **Definition 19.3** (p. 328), first part. For `χ(T) = c`, the pair `(T, γ)` is a Stiefel–Whitney
`n`-test graph if and only if `c ≤ n` and `h(Hom(T, K_n)) = n - c`. -/
theorem definition_19_3_n {T : SimpleGraph V} (γ : RelInvolution T.Adj) {c n : ℕ}
    (hc : T.chromaticNumber = c) : IsStiefelWhitneyTestGraphAt γ n ↔ c ≤ n ∧
      Z2.ht (HomInv γ (SimpleGraph.completeGraph (Fin n)).Adj) = ((n - c : ℕ) : WithBot ℕ∞) :=
  isStiefelWhitneyTestGraphAt_iff hc

/-- **Definition 19.3** (p. 328), second part. The pair `(T, γ)` is a Stiefel–Whitney test graph if
it is a Stiefel–Whitney `n`-test graph for every `n ≥ χ(T)`; the chromatic number of `T` is required
to be finite. -/
theorem definition_19_3 {T : SimpleGraph V} (γ : RelInvolution T.Adj) :
    IsStiefelWhitneyTestGraph γ ↔ T.chromaticNumber ≠ ⊤ ∧
      ∀ n : ℕ, T.chromaticNumber ≤ n → IsStiefelWhitneyTestGraphAt γ n := Iff.rfl

/-- **Corollary 19.4**, display (19.1) (p. 328). If `T` is a Stiefel–Whitney test graph, then
`h(Hom(T, G)) + χ(T) ≤ χ(G)` for every finite graph `G`. For empty `Hom(T, G)` the left side
is `⊥`. -/
theorem corollary_19_4 {T : SimpleGraph V} {γ : RelInvolution T.Adj} [γ.FlipsEdge]
    (hT : IsStiefelWhitneyTestGraph γ) (G : SimpleGraph W) :
    Z2.ht (HomInv γ G.Adj) + (T.chromaticNumber : WithBot ℕ∞) ≤ G.chromaticNumber :=
  hT.ht_add_le_chromaticNumber G

/-- **Definition 19.5**, display (19.2) (p. 328). The graph `T` is a homotopy test graph if
`χ(T) + conn Hom(T, G) < χ(G)` for every finite graph `G` for which `Hom(T, G)` is nonempty. -/
theorem definition_19_5 (T : SimpleGraph V) : IsHomotopyTestGraph T ↔
    ∀ (W : Type) [Fintype W] (G : SimpleGraph W), Nonempty (HomSp T.Adj G.Adj) →
      ENat.map ((↑) : ℕ → ℤ) T.chromaticNumber + conn (HomSp T.Adj G.Adj) <
        ENat.map ((↑) : ℕ → ℤ) G.chromaticNumber := Iff.rfl

/-- The text after **Definition 19.5** (p. 328): a Stiefel–Whitney test graph is a homotopy test
graph. -/
theorem definition_19_5_of_stiefelWhitney {T : SimpleGraph V} {γ : RelInvolution T.Adj}
    [γ.FlipsEdge] (hT : IsStiefelWhitneyTestGraph γ) : IsHomotopyTestGraph T :=
  hT.isHomotopyTestGraph

/-- **Proposition 19.6** (p. 329). If `A` and `B` are Stiefel–Whitney test graphs with
`χ(T) = χ(A) = χ(B)` and there are equivariant homomorphisms `A → T → B`, then `T` is a
Stiefel–Whitney test graph. -/
theorem proposition_19_6 {T : SimpleGraph V} {A : SimpleGraph V'} {B : SimpleGraph V''}
    {γT : RelInvolution T.Adj} {γA : RelInvolution A.Adj} {γB : RelInvolution B.Adj}
    [γA.FlipsEdge] (hA : IsStiefelWhitneyTestGraph γA) (hB : IsStiefelWhitneyTestGraph γB)
    (hTA : T.chromaticNumber = A.chromaticNumber) (hTB : T.chromaticNumber = B.chromaticNumber)
    (φ : A →g T) (hφ : ∀ v, φ (γA v) = γT (φ v)) (ψ : T →g B)
    (hψ : ∀ v, ψ (γT v) = γB (ψ v)) : IsStiefelWhitneyTestGraph γT :=
  hA.sandwich hB hTA hTB φ hφ ψ hψ

/-- **Corollary 19.7** (p. 329). A connected bipartite graph with an involution that flips an edge
is a Stiefel–Whitney test graph. -/
theorem corollary_19_7 {T : SimpleGraph V} (γ : RelInvolution T.Adj) [γ.FlipsEdge]
    (hT : T.Connected) (h2 : T.IsBipartite) : IsStiefelWhitneyTestGraph γ :=
  isStiefelWhitneyTestGraph_of_bipartite γ hT h2

end CombinatorialAlgebraicTopology
