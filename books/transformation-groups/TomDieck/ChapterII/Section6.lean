module

public import TopComb.LinAlg.EquivariantIsomorphismHomotopy
public import TopComb.EquivariantHomotopy.PointedCoinduction

/-!
# Chapter II, Section 6: stable homotopy, homology, cohomology

T. tom Dieck, *Transformation Groups*, II §6, p. 140. Lemma (6.1) makes the stabilization over
complex `G`-modules independent of the chosen isomorphisms. A complex `G`-module is a
finite-dimensional complex representation `ρ : G → GL(U)` (`Representation ℂ G U`), and a
`G`-isomorphism is a complex linear isomorphism commuting with the actions. The proof
(`TopComb.exists_equivariant_linearEquiv_homotopy`) uses the straight lines
`(1 - z) f₀ + z f₁` and avoids Schur's lemma, so it holds for every group (indeed monoid) `G`,
without topology.

Display (6.10), p. 147, is the coinduction bijection `[res_H A, B]^H_0 ≅ [A, Top_H(G, B)]^G_0` of
pointed homotopy sets (`TopComb.PointedGHomotopySet`), for a pointed `G`-space `A` and a pointed
`H`-space `B` (base points fixed by the groups); `Top_H(G, B)` is `TopComb.Coinduced H B`, the
`H`-maps `G → B` with the topology of pointwise convergence (the product topology, for the book's
finite `G`), pointed by the constant map.
-/

@[expose] public section

namespace TomDieck

/-- **Lemma (6.1)** (p. 140). Any two `G`-isomorphisms `f₀, f₁ : U → V` between complex
`G`-modules are `G`-homotopic as isomorphisms: there is a homotopy `H : I × U → V` from `f₀` to
`f₁` through `G`-equivariant linear isomorphisms. Stated for every monoid `G`. -/
theorem lemma_II_6_1 {G : Type*} [Monoid G] {U V : Type*} [NormedAddCommGroup U]
    [NormedSpace ℂ U] [FiniteDimensional ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ρ : Representation ℂ G U) (σ : Representation ℂ G V) (f₀ f₁ : U ≃ₗ[ℂ] V)
    (h₀ : ∀ (g : G) (x : U), f₀ (ρ g x) = σ g (f₀ x))
    (h₁ : ∀ (g : G) (x : U), f₁ (ρ g x) = σ g (f₁ x)) :
    ∃ H : C(unitInterval × U, V), (∀ x, H (0, x) = f₀ x) ∧ (∀ x, H (1, x) = f₁ x) ∧
      ∀ t : unitInterval, ∃ e : U ≃ₗ[ℂ] V, (∀ x, H (t, x) = e x) ∧
        ∀ (g : G) (x : U), e (ρ g x) = σ g (e x) :=
  TopComb.exists_equivariant_linearEquiv_homotopy ρ σ f₀ f₁ h₀ h₁

/-- **Display II(6.10)** (p. 147). For a subgroup `H` of `G`, a pointed `G`-space `(A, a₀)` and a
pointed `H`-space `(B, b₀)`, the bijection `F ↦ (a ↦ F(a)(e))` of I(4.11) induces a bijection
`[res_H A, B]^H_0 ≅ [A, Top_H(G, B)]^G_0`; its inverse sends the class of `f` to the class of
`a ↦ (g ↦ f(g a))`. Stated for every group `G` acting on `A` by homeomorphisms (the book: `G`
finite). -/
theorem display_II_6_10 {G : Type*} [Group G] (H : Subgroup G) {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [MulAction G A] [ContinuousConstSMul G A] [MulAction H B] {a₀ : A}
    {b₀ : B} (ha₀ : ∀ g : G, g • a₀ = a₀) (hb₀ : ∀ h : H, h • b₀ = b₀) :
    ∃ e : TopComb.PointedGHomotopySet H a₀ b₀ ≃
        TopComb.PointedGHomotopySet G a₀ (TopComb.Coinduced.constPt H b₀ hb₀),
      ∀ f : TopComb.PointedGMap H a₀ b₀, ∃ F : TopComb.PointedGMap G a₀
          (TopComb.Coinduced.constPt H b₀ hb₀),
        e (TopComb.PointedGHomotopySet.mk H f) = TopComb.PointedGHomotopySet.mk G F ∧
          ∀ x g, F.1 x g = f.1 (g • x) :=
  TopComb.exists_coinducedPointedHomotopyEquiv H hb₀ ha₀

end TomDieck
