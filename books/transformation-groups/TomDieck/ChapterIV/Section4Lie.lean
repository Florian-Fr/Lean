module

public import TopComb.BurnsideRingLie.Components
public import TopComb.BurnsideRingLie.FiniteGroups
public import TopComb.BurnsideRingLie.Operations

/-!
# Chapter IV, Sections 2 and 4: the Burnside ring of a compact Lie group

T. tom Dieck, *Transformation Groups*, IV §2, pp. 240–241, and IV §4, pp. 251–256, for a compact Lie
group `G`: the definition of `A(G)`, (2.1), (2.2), (4.1), (4.2), (4.5), (4.6), (4.14) and (4.15)
Exercise 2, as far as they are used in Sections 5 and 7.

* `A(G)` is `TopComb.LieBurnsideRing G`. It is defined as the ring of the functions
  `(H) ↦ χ(X^H)` on `ψ(G)`, where `X` is a finite `G`-complex; the class `[X]` is
  `LieBurnsideRing.of X`. `burnsideRing_IV_2` gives the description of the book.
* `φ_H` is `LieBurnsideRing.mark H`, and `[G/H]` is `LieBurnsideRing.orbit H`.
* `ψ(G)` is `SubgroupClassSpace G`, `φ(G)` is `finiteWeylClasses G`; `C(G)` and `C'(G)` are the
  rings of the locally constant functions on `φ(G)` and `ψ(G)` with values in `ℤ`.
* For `c ∈ ψ(G)` the subgroup `c.rep` is a chosen element of the conjugacy class `c`.
* `G` is a group in the lowest universe.
-/

@[expose] public section

open TopComb TopologicalSpace

namespace TomDieck

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-! ### Section 2 -/

/-- **The Burnside ring** (p. 240): the elements of `A(G)` are the classes `[X]` of finite
`G`-complexes, and `[X] = [Y]` if and only if `χ(X^H) = χ(Y^H)` for all closed subgroups `H`. The
sum is given by the disjoint union, the product by the cartesian product, and a finite complex `K`
with trivial action has the class `χ(K) · 1`. -/
theorem burnsideRing_IV_2 :
    (∀ X Y : FiniteGComplex G, LieBurnsideRing.of X = LieBurnsideRing.of Y ↔
      ∀ H : Subgroup G, IsClosed (H : Set G) →
        fixedEulerChar H X.space = fixedEulerChar H Y.space) ∧
    (∀ x : LieBurnsideRing G, ∃ X : FiniteGComplex G, LieBurnsideRing.of X = x) ∧
    (∀ X Y : FiniteGComplex G,
      LieBurnsideRing.of (X.sum Y) = LieBurnsideRing.of X + LieBurnsideRing.of Y) ∧
    (∀ (X Y Z : FiniteGComplex G) (e : Z.space ≃ₜ X.space × Y.space),
      (∀ (g : G) z, e (g • z) = g • e z) →
        LieBurnsideRing.of Z = LieBurnsideRing.of X * LieBurnsideRing.of Y) ∧
    ∀ K : FiniteGComplex G, (∀ (g : G) (x : K.space), g • x = x) →
      LieBurnsideRing.of K = (Cech.eulerChar K.space ∅ : LieBurnsideRing G) :=
  ⟨fun _ _ => LieBurnsideRing.of_eq_of_iff, LieBurnsideRing.of_surjective, LieBurnsideRing.of_sum,
    LieBurnsideRing.of_eq_mul, LieBurnsideRing.of_trivial⟩

/-- **IV(2.1)**: the ring homomorphism `φ_H : A(G) → ℤ` with `φ_H[X] = χ(X^H)`. -/
theorem display_IV_2_1_lie (H : SubgroupSpace G) :
    ∃ φ : LieBurnsideRing G →+* ℤ, ∀ X : FiniteGComplex G,
      φ (LieBurnsideRing.of X) = fixedEulerChar H.toSubgroup X.space :=
  ⟨LieBurnsideRing.mark H, LieBurnsideRing.mark_of H⟩

/-- **Proposition IV(2.2)**: `A(G)` is a free abelian group on the classes `[G/H]`, `(H) ∈ φ(G)`,
and `[X] = Σ_(H) χ_c(X_(H)/G) [G/H]`, the sum over `(H) ∈ φ(G)`, for each finite `G`-complex `X`.
Only finitely many terms of the sum are different from zero. -/
theorem proposition_IV_2_2_lie :
    (∃ b : Module.Basis (finiteWeylClasses G) ℤ (LieBurnsideRing G),
      ∀ c, b c = LieBurnsideRing.orbit c.1.rep) ∧
    ∀ X : FiniteGComplex G,
      (Function.support fun c : finiteWeylClasses G =>
        orbitTypeEulerChar X.space c.1.toOrbitType).Finite ∧
      LieBurnsideRing.of X = ∑ᶠ c : finiteWeylClasses G,
        orbitTypeEulerChar X.space c.1.toOrbitType • LieBurnsideRing.orbit c.1.rep :=
  ⟨⟨LieBurnsideRing.basis G, LieBurnsideRing.basis_apply⟩, LieBurnsideRing.of_eq_finsum⟩

/-- `[G/H] = 0` in `A(G)` if `NH/H` is infinite (p. 241). -/
theorem orbit_eq_zero_IV_2 {H : SubgroupSpace G}
    (hH : Infinite (NormalizerQuotient H.toSubgroup)) : LieBurnsideRing.orbit H = 0 :=
  LieBurnsideRing.orbit_eq_zero hH

/-- **Finite groups** (p. 241): for a finite group `G` the ring `A(G)` is isomorphic to the ring of
I(2.18) defined by finite `G`-sets; the isomorphism maps `[G/H]` to `[G/H]` and is compatible with
the homomorphisms `φ_H`. -/
theorem burnsideRing_IV_2_finite {G : Type} [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] :
    ∃ e : BurnsideRing G ≃+* LieBurnsideRing G, ∀ H : SubgroupSpace G,
      e (BurnsideRing.classOf (G ⧸ H.toSubgroup)) = LieBurnsideRing.orbit H ∧
      ∀ x, LieBurnsideRing.mark H (e x) = BurnsideRing.mark H.toSubgroup x :=
  ⟨LieBurnsideRing.finiteEquiv G, fun H => ⟨LieBurnsideRing.finiteEquiv_classOf_quotient H,
    LieBurnsideRing.mark_finiteEquiv H⟩⟩

/-! ### Section 4 -/

/-- **IV(4.1)**: for a closed subgroup `H` and a prime ideal `(p)` of `ℤ`, the elements `x` of
`A(G)` with `φ_H(x) ∈ (p)` form a prime ideal `q(H, p)`. -/
theorem display_IV_4_1_lie (H : SubgroupSpace G) (p : PrimeSpectrum ℤ) :
    ((LieBurnsideRing.primeAt (.mk H) p).asIdeal : Set (LieBurnsideRing G)) =
        LieBurnsideRing.mark H ⁻¹' (p.asIdeal : Set ℤ) ∧
      (LieBurnsideRing.primeAt (.mk H) p).asIdeal.IsPrime :=
  ⟨rfl, (LieBurnsideRing.primeAt (.mk H) p).2⟩

/-- **From Theorem IV(4.2)**: every prime ideal of `A(G)` has the form `q(K, p)` with
`(K) ∈ φ(G)`. -/
theorem theorem_IV_4_2_exists_lie (q : PrimeSpectrum (LieBurnsideRing G)) :
    ∃ K : SubgroupSpace G, Finite (NormalizerQuotient K.toSubgroup) ∧
      ∃ p : PrimeSpectrum ℤ, q = LieBurnsideRing.primeAt (.mk K) p := by
  obtain ⟨c, hc, p, rfl⟩ := LieBurnsideRing.exists_mem_finiteWeylClasses_primeAt_eq q
  exact ⟨c.rep, mk_mem_finiteWeylClasses_iff.1 (c.mk_rep.symm ▸ hc), p, by rw [c.mk_rep]⟩

/-- **From Proposition IV(4.5)(i)**: `q(H, p) = q(K, p)` for every `p` if `H ⊴ K` and `K/H` is a
torus, and `q(H, p) = q(K, p)` if `H ⊴ K` and `K/H` is a group of prime order `p`. In the first case
`φ_H = φ_K`. -/
theorem proposition_IV_4_5_i_lie (H K : SubgroupSpace G) :
    (IsTorusExtension H.toSubgroup K.toSubgroup →
      LieBurnsideRing.mark H = LieBurnsideRing.mark K ∧
      ∀ p, LieBurnsideRing.primeAt (.mk H) p = LieBurnsideRing.primeAt (.mk K) p) ∧
    ∀ (n : ℕ) (p : PrimeSpectrum ℤ), IsPrimeExtension n H.toSubgroup K.toSubgroup →
      p.asIdeal = Ideal.span {(n : ℤ)} →
        LieBurnsideRing.primeAt (.mk H) p = LieBurnsideRing.primeAt (.mk K) p :=
  ⟨fun h => ⟨RingHom.ext fun x => LieBurnsideRing.apply_eq_of_torus x h,
    LieBurnsideRing.primeAt_eq_of_torus h⟩, fun _ _ h hp =>
      LieBurnsideRing.primeAt_eq_of_prime h (hp ▸ Ideal.mem_span_singleton_self _)⟩

/-- **Proposition IV(4.6)**: the map `φ : A(G) → C(G)`, `x ↦ ((H) ↦ φ_H(x))`, is an injective ring
homomorphism. -/
theorem proposition_IV_4_6_lie :
    ∃ φ : LieBurnsideRing G →+* LocallyConstant (finiteWeylClasses G) ℤ,
      (∀ (x : LieBurnsideRing G) (H : SubgroupSpace G)
        (hH : SubgroupClassSpace.mk H ∈ finiteWeylClasses G),
          φ x ⟨.mk H, hH⟩ = LieBurnsideRing.mark H x) ∧ Function.Injective φ :=
  ⟨LieBurnsideRing.ghost G, fun _ _ _ => rfl, LieBurnsideRing.ghost_injective G⟩

/-- **Proposition IV(4.14)**: `C(G)` is a free abelian group with the basis
`x_H = |WH|⁻¹ φ(G/H)`, `(H) ∈ φ(G)`, that is `|WH| x_H = φ(G/H)`. -/
theorem proposition_IV_4_14_lie :
    ∃ b : Module.Basis (finiteWeylClasses G) ℤ (LocallyConstant (finiteWeylClasses G) ℤ),
      ∀ c, (Nat.card (NormalizerQuotient c.1.rep.toSubgroup) : ℤ) • b c =
        LieBurnsideRing.ghost G (LieBurnsideRing.orbit c.1.rep) :=
  ⟨LieBurnsideRing.ghostBasis G, fun c => by
    rw [LieBurnsideRing.ghostBasis_apply, LieBurnsideRing.card_smul_ghostVector]⟩

/-- **Exercise IV(4.15) 2 (i)**: for a compact, totally disconnected Hausdorff space `X` the map
`(x, (p)) ↦ {f | f(x) ∈ (p)}` is a homeomorphism from `X × Spec ℤ` to `Spec C(X, ℤ)`. -/
theorem exercise_IV_4_15_2_i (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] :
    ∃ F : X × PrimeSpectrum ℤ ≃ₜ PrimeSpectrum (LocallyConstant X ℤ), ∀ x p f,
      f ∈ (F (x, p)).asIdeal ↔ f x ∈ p.asIdeal :=
  ⟨LocallyConstantSpectrum.pointPrimeAtHomeomorph X ℤ, fun _ _ _ =>
    LocallyConstantSpectrum.mem_pointPrimeAt⟩

/-- **Exercise IV(4.15) 2 (ii)**: `C(G)` is integral over `A(G)`, and the map
`Spec C(G) → Spec A(G)` is closed and surjective. -/
theorem exercise_IV_4_15_2_ii :
    (LieBurnsideRing.ghost G).IsIntegral ∧
      IsClosedMap (PrimeSpectrum.comap (LieBurnsideRing.ghost G)) ∧
      Function.Surjective (PrimeSpectrum.comap (LieBurnsideRing.ghost G)) :=
  ⟨LieBurnsideRing.isIntegral_ghost G,
    PrimeSpectrum.isClosedMap_comap_of_isIntegral _ (LieBurnsideRing.isIntegral_ghost G),
    (LieBurnsideRing.isIntegral_ghost G).comap_surjective (LieBurnsideRing.ghost_injective G)⟩

/-- **Exercise IV(4.15) 2 (iii)**: the map `φ(G) × Spec ℤ → Spec A(G)`, `((H), (p)) ↦ q(H, p)`, is
continuous, closed and surjective. -/
theorem exercise_IV_4_15_2_iii :
    let q := fun y : finiteWeylClasses G × PrimeSpectrum ℤ => LieBurnsideRing.primeAt y.1.1 y.2
    Continuous q ∧ IsClosedMap q ∧ Function.Surjective q :=
  LieBurnsideRing.primeMap_finiteWeylClasses G

end TomDieck
