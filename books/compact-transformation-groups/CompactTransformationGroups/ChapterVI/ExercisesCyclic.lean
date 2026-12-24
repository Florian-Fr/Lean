module

public import CompactTransformationGroups.Basic
public import TopComb.KTheory.FixedPointRepresentations.CyclicActions

/-!
# Exercises for Chapter VI: actions of `ℤ_p` on `S^{2n} × S^N`

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Exercises for Chapter VI (p. 367).

Encodings.

* `G` is a group whose order `p = Nat.card G` is an odd prime number, with an injective character
  `χ`. The complex representation ring of `G` is `CyclicRepRing p = ℤ[t]/(1 - tᵖ)`, where
  `t = CyclicRepRing.gen p` is the class of `χ`. The equivalence is `cyclicRepEquiv χ hχ`, and the
  conjugation `ρ ↦ ρ̄` is `CyclicRepRing.conj`.
* The difference `Θ_x - Θ_y` of the representations on the tangent spaces at two fixed points is the
  class `tangentDifference` of its complexification. The complexification is injective on `RO(G)`.
  The representation `η` corresponds to `t + t^{p-1}`.
* The spheres `S^{2n}` and `S^N` are the unit spheres of any two real inner product spaces of the
  dimensions `2 n + 1` and `N + 1`.
* The homeomorphism `Φ : S^a + S^b ≅ (S^{2n} × S^N)^G` describes the fixed point set. Its values on
  the two summands are the points `x ∈ S^a` and `y ∈ S^b`.
* The numbers `h = [n/(p - 1)]` and `r = n - h (p - 1)` are `n / (p - 1)` and `n % (p - 1)`.

Results.

* Exercise VI.8, for all `n`, with `Θ_x - Θ_y = ρ + ρ̄`, `ρ = p^h (1 - t)^{r + 1}`: `exercise_VI_8`.
* Exercise VI.8 with the formula `Θ_x - Θ_y = p^h (2 - η)` for `n = h (p - 1)` and
  `n = h (p - 1) + 1`: `exercise_VI_8_two_sub`.
* The conclusion that Corollary VI.11.5 is best possible, for all `n ≥ 1`:
  `exercise_VI_8_best_possible`.
* The example `p = 5`, `n = 3`, in which the difference `2 - η` does not occur:
  `exercise_VI_8_example`.
-/

@[expose] public section

open Function Metric Module MulAction TopComb TopComb.EquivariantVectorBundle TopComb.KTheory
open scoped Manifold ContDiff

namespace CompactTransformationGroups

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  {G : Type} [Group G] [TopologicalSpace G] [Finite G] [ChartedSpace HG G] [LieGroup J ∞ G]
  {χ : G →ₜ* Circle}

/-- **Exercise VI.8** (p. 367), for all `n`. Let `p` be an odd prime number, `n ≥ 0`,
`h = [n/(p - 1)]` and `r = n - h (p - 1)`. For all sufficiently large `N` there is a smooth action
of `G = ℤ_p` on `S^{2n} × S^N` whose fixed point set is a disjoint union `S^a + S^b` of spheres such
that `Θ_x - Θ_y = p^h ((1 - t)^{r + 1} + (1 - t⁻¹)^{r + 1})` for `x ∈ S^a` and `y ∈ S^b`. Then
`a - b = 2 p^h`, and `Θ_x - Θ_y` is not divisible by `p^{h + 1}`. -/
theorem exercise_VI_8 (hp : (Nat.card G).Prime) (hp2 : Nat.card G ≠ 2) (hχ : Injective χ) (n : ℕ) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ (V F : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fact (finrank ℝ V = 2 * n + 1)]
      [Fact (finrank ℝ F = N + 1)], ∃ (a b : ℕ)
      (_ : MulAction G (sphere (0 : V) 1 × sphere (0 : F) 1))
      (_ : ContMDiffSMul J ((𝓡 (2 * n)).prod (𝓡 N)) ∞ G (sphere (0 : V) 1 × sphere (0 : F) 1))
      (Φ : sphere (0 : EuclideanSpace ℝ (Fin (a + 1))) 1 ⊕
        sphere (0 : EuclideanSpace ℝ (Fin (b + 1))) 1 ≃ₜ
          fixedPoints G (sphere (0 : V) 1 × sphere (0 : F) 1)),
      a = b + 2 * Nat.card G ^ (n / (Nat.card G - 1)) ∧
      ∀ x y, (cyclicRepEquiv χ hχ).symm (tangentDifference J ((𝓡 (2 * n)).prod (𝓡 N))
          (Φ (.inl x)).2 (Φ (.inr y)).2) =
            (Nat.card G : CyclicRepRing (Nat.card G)) ^ (n / (Nat.card G - 1)) *
              ((1 - CyclicRepRing.gen (Nat.card G)) ^ (n % (Nat.card G - 1) + 1) +
                CyclicRepRing.conj
                  ((1 - CyclicRepRing.gen (Nat.card G)) ^ (n % (Nat.card G - 1) + 1))) ∧
        ¬ (Nat.card G : CyclicRepRing (Nat.card G)) ^ (n / (Nat.card G - 1) + 1) ∣
          (cyclicRepEquiv χ hχ).symm (tangentDifference J ((𝓡 (2 * n)).prod (𝓡 N))
            (Φ (.inl x)).2 (Φ (.inr y)).2) := by
  have : Fact (Nat.card G).Prime := ⟨hp⟩
  have hr : n % (Nat.card G - 1) < Nat.card G - 1 := Nat.mod_lt _ (by have := hp.two_le; omega)
  have hd := one_sub_pow_dvd_prime_pow_mul_pow (p := Nat.card G) (n / (Nat.card G - 1))
    (n % (Nat.card G - 1))
  rw [Nat.div_add_mod'] at hd
  exact exists_action_prime_pow_mul J hp hp2 hχ n _
    (characterSum_one_sub_gen_pow hp hχ (by omega)) hd

/-- **Exercise VI.8** (p. 367) with the formula of the book, for `n = h (p - 1)` and
`n = h (p - 1) + 1`, where `h = [n/(p - 1)]`. Let `p` be an odd prime number. For all sufficiently
large `N` there is a smooth action of `G = ℤ_p` on `S^{2n} × S^N` whose fixed point set is a
disjoint union `S^a + S^b` of spheres such that `Θ_x - Θ_y = p^h (2 - t - t⁻¹)` for `x ∈ S^a` and
`y ∈ S^b`. Then `a - b = 2 p^h`, and `Θ_x - Θ_y` is not divisible by `p^{h + 1}`. If `p = 3`,
this covers all `n`. -/
theorem exercise_VI_8_two_sub (hp : (Nat.card G).Prime) (hp2 : Nat.card G ≠ 2) (hχ : Injective χ)
    (n : ℕ) (hn : n % (Nat.card G - 1) ≤ 1) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ (V F : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fact (finrank ℝ V = 2 * n + 1)]
      [Fact (finrank ℝ F = N + 1)], ∃ (a b : ℕ)
      (_ : MulAction G (sphere (0 : V) 1 × sphere (0 : F) 1))
      (_ : ContMDiffSMul J ((𝓡 (2 * n)).prod (𝓡 N)) ∞ G (sphere (0 : V) 1 × sphere (0 : F) 1))
      (Φ : sphere (0 : EuclideanSpace ℝ (Fin (a + 1))) 1 ⊕
        sphere (0 : EuclideanSpace ℝ (Fin (b + 1))) 1 ≃ₜ
          fixedPoints G (sphere (0 : V) 1 × sphere (0 : F) 1)),
      a = b + 2 * Nat.card G ^ (n / (Nat.card G - 1)) ∧
      ∀ x y, (cyclicRepEquiv χ hχ).symm (tangentDifference J ((𝓡 (2 * n)).prod (𝓡 N))
          (Φ (.inl x)).2 (Φ (.inr y)).2) =
            (Nat.card G : CyclicRepRing (Nat.card G)) ^ (n / (Nat.card G - 1)) *
              (2 - CyclicRepRing.gen (Nat.card G) -
                CyclicRepRing.gen (Nat.card G) ^ (Nat.card G - 1)) ∧
        ¬ (Nat.card G : CyclicRepRing (Nat.card G)) ^ (n / (Nat.card G - 1) + 1) ∣
          (cyclicRepEquiv χ hχ).symm (tangentDifference J ((𝓡 (2 * n)).prod (𝓡 N))
            (Φ (.inl x)).2 (Φ (.inr y)).2) := by
  have : Fact (Nat.card G).Prime := ⟨hp⟩
  have hd := one_sub_pow_dvd_halfTwoSub (hp.odd_of_ne_two hp2) (n / (Nat.card G - 1))
  have hle : n + 1 ≤ n / (Nat.card G - 1) * (Nat.card G - 1) + 2 := by
    have := Nat.div_add_mod' n (Nat.card G - 1)
    omega
  rw [← halfTwoSub_add_conj hp.ne_zero]
  exact exists_action_prime_pow_mul J hp hp2 hχ n _ (characterSum_halfTwoSub hp hχ)
    ((pow_dvd_pow _ hle).trans hd)

/-- **Exercise VI.8** (p. 367), the conclusion that Corollary VI.11.5 is best possible. Let `p` be
an odd prime number, `n ≥ 1` and `k = 2n`. For all sufficiently large `N` the manifold
`M = S^{2n} × S^N` satisfies the hypotheses of Corollary VI.11.5: `π_i(M) = 0` for
`i ≤ k - 1`, and the tangent bundle of `M` is stably trivial. Hence `Θ_x - Θ_y` is divisible by
`p^{[k/(2p - 2)]}` for every smooth action of `G = ℤ_p` on `M` with fixed points `x` and `y`. There
is such an action for which `Θ_x - Θ_y` is not divisible by `p^{[k/(2p - 2)] + 1}`. -/
theorem exercise_VI_8_best_possible (hp : (Nat.card G).Prime) (hp2 : Nat.card G ≠ 2)
    (hχ : Injective χ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ (V F : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fact (finrank ℝ V = 2 * n + 1)]
      [Fact (finrank ℝ F = N + 1)],
      SimplyConnectedSpace (sphere (0 : V) 1 × sphere (0 : F) 1) ∧
      (∀ i ≤ 2 * n - 1, ∀ x,
        Subsingleton (HomotopyGroup (Fin i) (sphere (0 : V) 1 × sphere (0 : F) 1) x)) ∧
      (tangentBundleOf ((𝓡 (2 * n)).prod (𝓡 N))
        (sphere (0 : V) 1 × sphere (0 : F) 1)).IsStablyTrivial ∧
      ∃ (_ : MulAction G (sphere (0 : V) 1 × sphere (0 : F) 1))
        (_ : ContMDiffSMul J ((𝓡 (2 * n)).prod (𝓡 N)) ∞ G (sphere (0 : V) 1 × sphere (0 : F) 1))
        (x y : sphere (0 : V) 1 × sphere (0 : F) 1) (hx : ∀ g : G, g • x = x)
        (hy : ∀ g : G, g • y = y),
        ¬ (Nat.card G : CyclicRepRing (Nat.card G)) ^ (2 * n / (2 * Nat.card G - 2) + 1) ∣
          (cyclicRepEquiv χ hχ).symm (tangentDifference J ((𝓡 (2 * n)).prod (𝓡 N)) hx hy) := by
  obtain ⟨N₀, H⟩ := exercise_VI_8 J hp hp2 hχ n
  refine ⟨N₀ + 2 * n, fun N hN V F _ _ _ _ _ _ => ?_⟩
  have hs {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
      [hE : Fact (finrank ℝ E = m + 1)] (hm : 2 ≤ m) : SimplyConnectedSpace (sphere (0 : E) 1) := by
    have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ m
    exact TauCeti.simplyConnectedSpace_sphere (by
      rw [← finrank_eq_rank, hE.out]; exact_mod_cast (by omega : 2 < m + 1)) 0 zero_le_one
  have := hs (E := V) (m := 2 * n) (by omega)
  have := hs (E := F) (m := N) (by omega)
  obtain ⟨a, b, A, hA, Φ, -, h⟩ := H N (by omega) V F
  obtain ⟨x⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (a + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨y⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (b + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  refine ⟨inferInstance, fun i hi x => subsingleton_homotopyGroup_sphere_prod (m := 2 * n) (n := N)
    (by omega) (by omega) x, isStablyTrivial_tangentBundleOf_sphere_prod, A, hA, _, _,
    (Φ (.inl x)).2, (Φ (.inr y)).2, ?_⟩
  rw [show 2 * Nat.card G - 2 = 2 * (Nat.card G - 1) by omega, Nat.mul_div_mul_left _ _ two_pos]
  exact (h x y).2

/-- **An example for Exercise VI.8** (p. 367): `p = 5` and `n = 3`, so that `h = 0`. For a smooth
action of `ℤ₅` on `S⁶ × S^N`, `N ≥ 6`, with fixed points `x` and `y` the difference `Θ_x - Θ_y` is
not `2 - t - t⁻¹`: by Theorem VI.10.3 it is divisible by `(1 - t)³`, and
`2 - t - t⁻¹ = -t⁻¹(1 - t)²` is not. -/
theorem exercise_VI_8_example [FiniteDimensional ℝ EG] [J.Boundaryless] (hp : Nat.card G = 5)
    (hχ : Injective χ) {V F : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {N : ℕ} (hN : 6 ≤ N)
    [Fact (finrank ℝ V = 6 + 1)] [Fact (finrank ℝ F = N + 1)]
    [MulAction G (sphere (0 : V) 1 × sphere (0 : F) 1)]
    [ContMDiffSMul J ((𝓡 6).prod (𝓡 N)) ∞ G (sphere (0 : V) 1 × sphere (0 : F) 1)]
    {x y : sphere (0 : V) 1 × sphere (0 : F) 1} (hx : ∀ g : G, g • x = x)
    (hy : ∀ g : G, g • y = y) :
    (cyclicRepEquiv χ hχ).symm (tangentDifference J ((𝓡 6).prod (𝓡 N)) hx hy) ≠
      2 - CyclicRepRing.gen (Nat.card G) - CyclicRepRing.gen (Nat.card G) ^ 4 :=
  tangentDifference_ne_two_sub J hp hχ hN hx hy

end CompactTransformationGroups
