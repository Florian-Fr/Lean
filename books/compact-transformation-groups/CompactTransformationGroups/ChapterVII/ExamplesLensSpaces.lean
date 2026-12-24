module

public import TopComb.CechBorel.LensSpaceActions.FreeSphereOrbits

/-!
# Chapter VII: lens spaces as examples for Exercise VII.8

Bredon, *Introduction to Compact Transformation Groups*, Exercise VII.8 (p. 429) is a statement on
spaces `X ∼_p L²ⁿ⁺¹`, expressed by `IsCohomologyLensSpace p X (2 * n + 1)` as in
`CompactTransformationGroups.ChapterVII.ExercisesLensSpaces`. Here `p` is an odd prime.

* `example_VII_8_lens`: the lens spaces `L(p; ℓ₀, …, ℓₙ)`, `TauCeti.LensSpace p ℓ`, are such spaces.
  For `ℓᵢ = 1` this is the orbit space of the multiplication with the `p`-th roots of unity on the
  unit sphere of `ℂⁿ⁺¹`.
* `example_VII_8_orbits`: so are the orbit spaces of all free actions of groups of order `p` on the
  unit sphere of a real normed space of dimension `2n + 2`.
-/

@[expose] public section

namespace CompactTransformationGroups

open Metric TopComb.CechBorel

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- **Lens spaces for Exercise VII.8** (p. 429): `L(p; ℓ₀, …, ℓₙ) ∼_p L²ⁿ⁺¹` for an odd prime `p`
and units `ℓᵢ` modulo `p`. -/
theorem example_VII_8_lens (hp : p ≠ 2) (ℓ : Fin (n + 1) → (ZMod p)ˣ) :
    IsCohomologyLensSpace p (TauCeti.LensSpace p ℓ) (2 * n + 1) :=
  isCohomologyLensSpace_lensSpace hp ℓ

/-- **Orbit spaces for Exercise VII.8** (p. 429): if a group `G` of odd prime order `p` acts freely
on the unit sphere `S²ⁿ⁺¹`, then `S²ⁿ⁺¹/G ∼_p L²ⁿ⁺¹`. -/
theorem example_VII_8_orbits {G : Type} [Group G] (hG : Nat.card G = p) (hp : p ≠ 2) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2 * n + 1 + 1) [MulAction G (sphere (0 : E) 1)]
    [ContinuousConstSMul G (sphere (0 : E) 1)]
    (hfree : ∀ (x : sphere (0 : E) 1) (g : G), g • x = x → g = 1) :
    IsCohomologyLensSpace p (MulAction.orbitRel.Quotient G (sphere (0 : E) 1)) (2 * n + 1) :=
  isCohomologyLensSpace_sphere_orbits hG hE hp hfree

end CompactTransformationGroups
