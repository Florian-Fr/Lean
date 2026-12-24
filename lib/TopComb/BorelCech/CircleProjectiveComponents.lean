module

public import TopComb.BorelCech.CircleProjectivePower

/-!
# Circle actions on cohomology projective spaces: the components of `F(ℤ_p, X)`

Let the circle act on `X ∼_ℤ Pʰ(2k)`, let `a` be a generator of `Ȟ²ᵏ(X; ℤ)` and let
`α ∈ Ȟ²ᵏ_{S¹}(X; ℤ)` restrict to `a`. At a fixed point `x` the class `α` has the value `c(x) tᵏ`,
`c(x) ∈ ℤ`.

* `BorelCech.mem_connectedComponentIn_iff_dvd`: **Proposition VII.5.3** of Bredon, *Introduction to
  Compact Transformation Groups*, p. 395: two fixed points `x`, `y` of the circle lie in the same
  component of `F(ℤ_p, X)` if and only if `c(x) ≡ c(y)` mod `p`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.CechBorel TopComb.JoinStages
  DirectSum

namespace TopComb.BorelCech

/- The cohomology groups with integral coefficients carry the `ℤ`-module structure of
`ModuleCat ℤ`. -/
attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra

variable {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X]

/-- **The component of a fixed point of the circle in** `F(ℤ_p, X)`, for classes that generate the
cohomology modulo `p`: let the circle act on the finitistic paracompact Hausdorff space `X`, let
`α ∈ Ȟ²ᵏ_{S¹}(X; ℤ)` restrict to `a ∈ Ȟ²ᵏ(X; ℤ)`, `k ≥ 1`, and let the powers `1, a, …, aʰ` of the
reduction of `a` be a basis of `Ȟ^*(X; ℤ_p)`. The fixed points `x` and `y` of the circle, at which
`α` has the values `c(x) tᵏ` and `c(y) tᵏ`, lie in the same component of the fixed set of
`ℤ_p ⊂ S¹` if and only if `c(x) ≡ c(y)` mod `p`. -/
theorem mem_connectedComponentIn_iff_dvd_of_reduce (p : ℕ) [Fact p.Prime] (hX : Cech.Finitistic X)
    {h k : ℕ} (hk : 1 ≤ k) {a : Cech.CohomologyGroup ℤ X (2 * k)}
    (hap : Function.Bijective fun c : Fin (h + 1) → ZMod p =>
      ∑ j, c j • of (Cech.CohomologyGroup (ZMod p) X) (2 * k) (reduceHom p ∅ (2 * k) a) ^ (j : ℕ))
    {α : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X) (2 * k)}
    (hα : fibreRestriction ℤ Circle X (of (Cech.CohomologyGroup ℤ _) (2 * k) α) =
      of (Cech.CohomologyGroup ℤ X) (2 * k) a) {x y : X} (hx : ∀ g : Circle, g • x = x)
    (hy : ∀ g : Circle, g • y = y) :
    y ∈ connectedComponentIn (fixedPoints (Cech.circleRoots p) X) x ↔
      (p : ℤ) ∣ coeffAt x hx α - coeffAt y hy α := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{0} p (card_circleRoots p)
  obtain ⟨u, hu0, hu⟩ := circleToBorel_circleElement p W
  have hx' : ∀ g : Cech.circleRoots p, g • x = x := fun g => hx g
  have hy' : ∀ g : Cech.circleRoots p, g • y = y := fun g => hy g
  have key : fixedAt p x hx' (circleToBorel p X (of (Cech.CohomologyGroup ℤ _) (2 * k) α)) =
      fixedAt p y hy' (circleToBorel p X (of (Cech.CohomologyGroup ℤ _) (2 * k) α)) ↔
        (p : ℤ) ∣ coeffAt x hx α - coeffAt y hy α := by
    rw [fixedAt_circleToBorel_of p hu hx, fixedAt_circleToBorel_of p hu hy,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    exact mul_right_cancel₀ (pow_ne_zero k hu0)
      (smul_left_injective _ (pull_point_ne_zero W (card_circleRoots p) (2 * k)) h)
  have hxF : x ∈ fixedPoints (Cech.circleRoots p) X := hx'
  constructor
  · intro h
    exact key.1 (fixedAt_eq_of_isPreconnected (card_circleRoots p)
      isPreconnected_connectedComponentIn
      (fun z hz => connectedComponentIn_subset _ _ hz) _ (mem_connectedComponentIn hxF) h)
  · intro h
    obtain ⟨β, hβ⟩ := exists_circleToBorel_of p α
    have hβa : (toCech (G := Cech.circleRoots p) (∅ : Set X) (Fp.{0} p) (2 * k)).hom β =
        reduceHom p ∅ (2 * k) a := by
      refine DirectSum.of_injective (β := Cech.CohomologyGroup (ZMod p) X) (2 * k) ?_
      rw [← fibreRingMap_of, ← hβ, fibreRingMap_circleToBorel, hα, reduceRingHom_of]
    have hU : IsClopen (connectedComponent (⟨x, hxF⟩ : fixedPoints (Cech.circleRoots p) X)) := by
      rcases exists_fixed_projective_components (G := Cech.circleRoots p) (card_circleRoots p) hX
        (by omega) ((isTruncatedPolynomial_iff (by omega)).2 ⟨_, hap⟩) with h₀ | ⟨-, -, h₁, -⟩
      · exact absurd (h₀ ▸ hxF) (notMem_empty x)
      · rw [← componentSet_mk]
        exact h₁ _
    have hxy := key.2 h
    rw [hβ] at hxy
    have h₂ := mem_of_fixedAt_eq (card_circleRoots p) hX hap hβa hx' hy' hxy hU
      mem_connectedComponent
    rw [connectedComponentIn_eq_image hxF]
    exact ⟨_, h₂, rfl⟩

/-- **The component of a fixed point of the circle in** `F(ℤ_p, X)` (Bredon, *Introduction to
Compact Transformation Groups*, Proposition VII.5.3, p. 395). Let the circle act on the finitistic
paracompact Hausdorff space `X`, let `1, a, …, aʰ` be a basis of `Ȟ^*(X; ℤ)`, `deg a = 2k ≥ 2`, and
let `α ∈ Ȟ²ᵏ_{S¹}(X; ℤ)` restrict to `a`. The fixed points `x` and `y` of the circle, at which `α`
has the values `c(x) tᵏ` and `c(y) tᵏ`, lie in the same component of the fixed set of `ℤ_p ⊂ S¹` if
and only if `c(x) ≡ c(y)` mod `p`. -/
theorem mem_connectedComponentIn_iff_dvd (p : ℕ) [Fact p.Prime] (hX : Cech.Finitistic X) {h k : ℕ}
    (hk : 1 ≤ k) {a : Cech.CohomologyGroup ℤ X (2 * k)}
    (ha : Function.Bijective fun c : Fin (h + 1) → ℤ =>
      ∑ j, c j • of (Cech.CohomologyGroup ℤ X) (2 * k) a ^ (j : ℕ))
    {α : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X) (2 * k)}
    (hα : fibreRestriction ℤ Circle X (of (Cech.CohomologyGroup ℤ _) (2 * k) α) =
      of (Cech.CohomologyGroup ℤ X) (2 * k) a) {x y : X} (hx : ∀ g : Circle, g • x = x)
    (hy : ∀ g : Circle, g • y = y) :
    y ∈ connectedComponentIn (fixedPoints (Cech.circleRoots p) X) x ↔
      (p : ℤ) ∣ coeffAt x hx α - coeffAt y hy α :=
  mem_connectedComponentIn_iff_dvd_of_reduce p hX hk (bijective_powers_reduce p ha) hα hx hy

end TopComb.BorelCech
