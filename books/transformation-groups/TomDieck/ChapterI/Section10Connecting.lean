module

public import TopComb.TransformationGroups.BorelConnecting.FundamentalSequence

/-!
# Chapter I, Section 10: the diagram in the proof of (10.12)

T. tom Dieck, *Transformation Groups*, pp. 75–76. For an object `x` of the fundamental category,
with `W = Aut₀(x)` and `X(x)` the space of equivariant maps with base point `x`, the proof of
(10.12) compares the sequence (10.10) with the exact homotopy sequence of `X(x) → EW ×_W X(x) → BW`:

`π₁(W) → π₁(X(x)) → Aut₁ᵈ(x) → π₀(W) → 1`,

`π₂(BW) → π₁(X(x)) → π₁(EW ×_W X(x)) → π₁(BW) → 1`.

The spaces `EW` and `BW` are those of Milnor's join model, `u ∈ EW` is the base point, and the
groups in (10.11) are based at the images of `u` and `(u, x)`.

* `x.borelConnecting : π₂(BW) → π₁(X(x))` is the connecting homomorphism of (10.11);
* `x.groupConnecting : π₂(BW) ≅ π₁(W)` is the connecting homomorphism `∂` of `W → EW → BW`, with
  `W → EW`, `w ↦ u w`, as inclusion of the fibre;
* `x.evaluateHom : π₁(W) → π₁(X(x))` is the first map of (10.10), `w ↦ (t ↦ x ∘ w(t))`.

Both connecting homomorphisms are formed by the same rule: a square in the total space which is
constant on three sides goes to its fourth side (`connecting_I_10_11_square`,
`connecting_I_10_12_square`).
-/

@[expose] public section

open TopComb CategoryTheory TauCeti
open TopComb.FundamentalOrbit TopComb.OrbitLoops
open scoped unitInterval Topology Topology.Homotopy

universe u

namespace TomDieck

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (x : FundamentalOrbit G X)

omit [ContinuousSMul G X] in
/-- **The connecting homomorphism of (10.11)** (p. 75) in terms of squares: let `Λ` be a square in
`EW ×_W X(x)` which is constant for `s = 0`, `t = 0` and `t = 1` and whose side `s = 1` is a loop
`γ` in the fibre `X(x)`. The class of the image of `Λ` in `BW` goes to the class of `γ`. -/
theorem connecting_I_10_11_square (γ : Path x.point.map x.point.map) (Λ : C(I × I, x.Borel))
    (h₀ : ∀ t, Λ (0, t) = x.borelPoint) (hl : ∀ s, Λ (s, 0) = x.borelPoint)
    (hr : ∀ s, Λ (s, 1) = x.borelPoint) (h₁ : ∀ t, Λ (1, t) = includeFibre x.W x.Space (γ t))
    (c : Ω^ (Fin 2) (MilnorJoin.Base x.W) (proj x.W (vertex x.W)))
    (hc : ∀ t, c t = bundle x.W x.Space (Λ (t 0, t 1))) :
    x.borelConnecting ⟦c⟧ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) :=
  connecting_mk x.point.map γ Λ h₀ hl hr h₁ c hc

omit [ContinuousSMul G X] in
/-- **The connecting homomorphism of `W → EW → BW`** (p. 76) in terms of squares: let `Λ` be a
square in `EW` which is constant for `s = 0`, `t = 0` and `t = 1`, with `Λ(1, t) = u γ(t)` for a
loop `γ` in `W`. The class of the image of `Λ` in `BW` goes to the class of `γ`. The right action of
`W` is written as a left action of the opposite group. -/
theorem connecting_I_10_12_square (γ : Path (1 : x.ComponentAut) 1)
    (Λ : C(I × I, MilnorJoin x.W)) (h₀ : ∀ t, Λ (0, t) = vertex x.W)
    (hl : ∀ s, Λ (s, 0) = vertex x.W) (hr : ∀ s, Λ (s, 1) = vertex x.W)
    (h₁ : ∀ t, Λ (1, t) = MulOpposite.op (γ t) • vertex x.W)
    (c : Ω^ (Fin 2) (MilnorJoin.Base x.W) (proj x.W (vertex x.W)))
    (hc : ∀ t, c t = proj x.W (Λ (t 0, t 1))) :
    x.groupConnecting ⟦c⟧ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) :=
  x.groupConnecting_mk γ Λ h₀ hl hr h₁ c hc

omit [ContinuousSMul G X] in
/-- **The first square in the proof of (10.12)** (p. 76), with its sign: the connecting homomorphism
`π₂(BW) → π₁(X(x))` of (10.11) sends `a` to the image of the inverse of `∂ a` under the first map
`π₁(W) → π₁(X(x))` of (10.10). The inverse appears because `(u w, x)` and `(u, x w⁻¹)` are the same
point of `EW ×_W X(x)`. -/
theorem connecting_I_10_10 (a : x.BasePi2) :
    x.borelConnecting a = x.evaluateHom (x.groupConnecting a)⁻¹ :=
  x.borelConnecting_eq a

/-- **The diagram in the proof of (10.12)** (p. 76): there are isomorphisms `β₁`, `β`, `β₀` such
that the three squares between the sequence (10.10) and the homotopy sequence of (10.11) commute.
Both rows are exact, and the last maps are surjective. Here `β₁(w) = ∂⁻¹(w⁻¹)`; `β` sends the class
of `(σ, ψ)` to the loop `x.autLoop` given by `(ω, ψ)` for a path `ω` from `u` to `u σ`; and `β₀`
sends the component of `σ` to the loop `x.classLoop` given by `ω`. -/
theorem proposition_I_10_12_diagram :
    ∃ (β₁ : FundamentalGroup x.ComponentAut 1 ≃* x.BasePi2)
      (β : Aut x.point ≃* FundamentalGroup x.Borel x.borelPoint)
      (β₀ : x.Components ≃* x.BaseLoops),
      (∀ w, x.groupConnecting (β₁ w) = w⁻¹) ∧
      (∀ a : Aut x, β (x.discreteHom a) = x.autLoop a) ∧
      (∀ s : x.ComponentAut, β₀ (x.project s) = x.classLoop s) ∧
      (∀ w, x.borelConnecting (β₁ w) = x.evaluateHom w) ∧
      (∀ p, FundamentalGroup.map (includeFibre x.W x.Space) x.point.map p =
        β (x.discreteLoopHom p)) ∧
      (∀ a, FundamentalGroup.map (bundle x.W x.Space) x.borelPoint (β a) =
        β₀ (x.discreteProject a)) ∧
      (Function.MulExact x.evaluateHom x.discreteLoopHom ∧
        Function.MulExact x.discreteLoopHom x.discreteProject ∧
        Function.Surjective x.discreteProject) ∧
      Function.MulExact x.borelConnecting
        (FundamentalGroup.map (includeFibre x.W x.Space) x.point.map) ∧
      Function.MulExact (FundamentalGroup.map (includeFibre x.W x.Space) x.point.map)
        (FundamentalGroup.map (bundle x.W x.Space) x.borelPoint) ∧
      Function.Surjective (FundamentalGroup.map (bundle x.W x.Space) x.borelPoint) :=
  ⟨x.pi2Equiv, x.borelEquiv, x.baseEquiv, x.groupConnecting_pi2Equiv,
    x.borelHom_apply, x.baseHom_apply, x.compare_connecting, x.compare_inclusion,
    x.compare_projection, x.discrete_exact, x.exact_borelConnecting,
    x.exact_includeFibre, x.surjective_map_bundle⟩

end TomDieck
