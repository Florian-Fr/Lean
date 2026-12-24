module

public import TopComb.ClassifyingSpaces.CyclicPeriodicity.PeriodicComplex
public import TopComb.ClassifyingSpaces.CyclicPeriodicity.PowerRings
public import TopComb.ClassifyingSpaces.CyclicPeriodicity.QuaternionicRing
public import TopComb.ClassifyingSpaces.CyclicPeriodicity.SphereRestriction

/-!
# Chapter III, Section 2: exercises on the cohomology of classifying spaces

T. tom Dieck, *Transformation Groups*, III.(2.7), p. 189.

* Exercise 1: the multiplication by `t` on `Hᵏ(Bℤ/m; M)`, `k > 0`.
* Exercise 2: the orbit spaces `S(ℂⁿ)/G` for `G = ℤ/m ⊂ S¹`, and the infinite sphere as `EG`.
* Exercise 3: the ring `H*(BS³; ℤ) ≅ ℤ[d]`.
* Exercise 4: the rings `H*((Bℤ/p)ⁿ; ℤ/p)`.
* Exercise 5: the periodic complex and `Hⁱ(Bℤ/m; L)` for a `ℤ[ℤ/m]`-module `L`.

In the Exercises 1 and 2 the group `ℤ/m` is the group `circleRoots m` of the `m`-th roots of unity
in `S¹`, `m ≥ 1`. The spheres are indexed by `S(ℂⁿ⁺¹)`, `n ≥ 0`, with the type `ScalarSphere n`. In
Exercise 3 the group `S³` is the group `UnitQuaternion` of quaternions of norm one, in Exercise 4
the space `Bℤ/p` is Milnor's classifying space of `Multiplicative (ZMod p)`, and in Exercise 5 the
group is an arbitrary finite cyclic group with a generator `g`, and cohomology with coefficients in
`L` is the cohomology of `BG` with coefficients in the local system of `L`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MulAction TauCeti TopComb

namespace TomDieck

/-! ### Exercise 1 -/

/-- **Exercise (2.7).1** (p. 189): let `t ∈ H²(Bℤ/m; ℤ)` be the restriction of the generator
`c ∈ H²(BS¹; ℤ)`. For `k > 0` and every abelian group `M` the multiplication by `t` is an
isomorphism `Hᵏ(Bℤ/m; M) ≅ Hᵏ⁺²(Bℤ/m; M)`. -/
theorem exercise_III_2_7_1 {m : ℕ} (hm : m ≠ 0) (M : Type) [AddCommGroup M] {k : ℕ} (hk : 0 < k) :
    Function.Bijective (cupRight (ModuleCat.of ℤ M)
      (cohomologyMap (TopCat.ofHom (classifyingMap (rootsIncl m))) 2 (circleChern ℤ))
      k (k + 2) rfl) :=
  bijective_cup_rootsClass (ModuleCat.of ℤ M) hm hk

/-! ### Exercise 2 -/

/-- **Exercise (2.7).2**, first part (p. 189): **the cohomology of `S(ℂⁿ⁺¹)/G`** for `G = ℤ/m` and
an abelian group `M`. It is `M/mM` in the even degrees `2, …, 2n`, the group of the elements `x` of
`M` with `m x = 0` in the odd degrees `1, …, 2n - 1`, isomorphic to `M` in degree `2n + 1`, and zero
in the higher degrees. In degree zero the integral cohomology is `ℤ`. -/
theorem exercise_III_2_7_2_groups {m : ℕ} (hm : m ≠ 0) (n : ℕ) (M : Type) [AddCommGroup M] :
    Nonempty ((TopCat.of (orbitRel.Quotient (circleRoots m) (ScalarSphere n))).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 0 ≃+ ℤ) ∧
      (∀ i, 0 < i → i ≤ n → Nonempty ((TopCat.of (orbitRel.Quotient (circleRoots m)
        (ScalarSphere n))).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ M) (2 * i)
          ≃ₗ[ℤ] QuotSMulTop (m : ℤ) M)) ∧
      (∀ i, i < n → Nonempty ((TopCat.of (orbitRel.Quotient (circleRoots m)
        (ScalarSphere n))).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ M) (2 * i + 1)
          ≃ₗ[ℤ] Submodule.torsionBy ℤ M (m : ℤ))) ∧
      Nonempty ((TopCat.of (orbitRel.Quotient (circleRoots m)
        (ScalarSphere n))).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ M) (2 * n + 1)
          ≃ₗ[ℤ] M) ∧
      ∀ i, 2 * n + 1 < i → Subsingleton ((TopCat.of (orbitRel.Quotient (circleRoots m)
        (ScalarSphere n))).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ M) i) :=
  ⟨ScalarSphere.nonempty_cohomology_rootsOrbit_zero n ℤ m,
    fun _ h₀ hi ↦ ScalarSphere.nonempty_cohomology_rootsOrbit_even n (ModuleCat.of ℤ M) hm h₀ hi,
    fun _ hi ↦ ScalarSphere.nonempty_cohomology_rootsOrbit_odd n (ModuleCat.of ℤ M) hm hi,
    ScalarSphere.nonempty_cohomology_rootsOrbit_top n (ModuleCat.of ℤ M) hm,
    fun _ hi ↦ ScalarSphere.subsingleton_cohomology_rootsOrbit n (ModuleCat.of ℤ M) hm hi⟩

/-- **Exercise (2.7).2**, second part (p. 189): **the direct limit `S^∞` of
`S(ℂ¹) ⊂ S(ℂ²) ⊂ ⋯` is `EG`** for `G = ℤ/m`. The space `S^∞` carries the topology of the direct
limit of the injective equivariant maps `S(ℂⁿ⁺¹) → S^∞`, whose images are increasing and cover
`S^∞`. It is contractible, a numerable principal `G`-space, and `G`-homotopy equivalent to Milnor's
space `EG`. -/
theorem exercise_III_2_7_2_limit {m : ℕ} (hm : m ≠ 0) :
    (∀ n, Function.Injective (InfiniteScalarSphere.incl n) ∧
      ∀ (g : circleRoots m) x,
        InfiniteScalarSphere.incl n (g • x) = g • InfiniteScalarSphere.incl n x) ∧
      (∀ n k, n ≤ k → Set.range (InfiniteScalarSphere.incl n) ⊆
        Set.range (InfiniteScalarSphere.incl k)) ∧
      (∀ x : InfiniteScalarSphere, ∃ n y, InfiniteScalarSphere.incl n y = x) ∧
      (∀ (Z : Type) [TopologicalSpace Z] (f : InfiniteScalarSphere → Z),
        Continuous f ↔ ∀ n, Continuous (f ∘ InfiniteScalarSphere.incl n)) ∧
      ContractibleSpace InfiniteScalarSphere ∧
      MilnorJoin.IsNumerablePrincipal (circleRoots m) InfiniteScalarSphere ∧
      ∃ f : C(InfiniteScalarSphere, MilnorJoin (circleRoots m)),
        MilnorJoin.IsEquivariantHomotopyEquiv (circleRoots m) f :=
  ⟨fun n ↦ ⟨InfiniteScalarSphere.incl_injective n,
      fun g x ↦ InfiniteScalarSphere.incl_smul n g.1 x⟩,
    fun _ _ ↦ InfiniteScalarSphere.range_incl_mono, InfiniteScalarSphere.exists_incl,
    fun _ _ _ ↦ InfiniteScalarSphere.continuous_iff, inferInstance,
    InfiniteScalarSphere.isNumerablePrincipal_circleRoots hm,
    InfiniteScalarSphere.exists_equiv_join hm⟩

/-- **Exercise (2.7).2**, third part (p. 189): for a prime `p` and `G = ℤ/p` the inclusion
`S(ℂⁿ⁺¹) → EG = S^∞` induces a surjection `Hʲ(EG/G; ℤ/p) → Hʲ(S(ℂⁿ⁺¹)/G; ℤ/p)` in every degree. -/
theorem exercise_III_2_7_2_surjective (p : ℕ) [Fact p.Prime] (n j : ℕ) :
    Function.Surjective (cohomologyMap (K := ZMod p) (TopCat.ofHom (sphereRootsIncl p n)) j) :=
  surjective_pull_sphereRootsIncl n (Fact.out : p.Prime).ne_zero (ZMod.natCast_self p) j

/-! ### Exercise 3 -/

/-- **Exercise (2.7).3** (p. 189): `H*(BS³; ℤ) ≅ ℤ[d]`, where `d ∈ H⁴(BS³; ℤ)` is an Euler class of
the bundle `ES³ ×_{S³} ℍ → BS³`, whose total space is identified by `balancedHomeomorph`. Every such
Euler class gives an isomorphism, and one exists. -/
theorem exercise_III_2_7_3 :
    (∃ d : CohomologyGroup ℤ (TopCat.of (MilnorJoin.Base UnitQuaternion)) 4,
      quaternionNumeration.IsEulerClass d) ∧
      ∀ d : CohomologyGroup ℤ (TopCat.of (MilnorJoin.Base UnitQuaternion)) 4,
        quaternionNumeration.IsEulerClass d →
          ∃ e : Polynomial ℤ ≃ₐ[ℤ] CohomologyRing ℤ (TopCat.of (MilnorJoin.Base UnitQuaternion)),
            e Polynomial.X = cohomologyOf 4 d :=
  ⟨⟨_, isEulerClass_quaternionEuler ℤ⟩, fun _ hd ↦
    ⟨AlgEquiv.ofBijective _ (bijective_aeval_quaternionEuler hd), Polynomial.aeval_X _⟩⟩

/-- **Exercise (2.7).3**, the bundle (p. 189): the total space of the bundle used in
`exercise_III_2_7_3` is `ES³ ×_{S³} ℍ`, and its unit sphere bundle is `ES³`, both over `BS³`. -/
theorem exercise_III_2_7_3_bundle :
    (∃ h : BalancedProduct UnitQuaternion (MilnorJoin UnitQuaternion) RightQuaternion ≃ₜ
        Bundle.TotalSpace RightQuaternion quaternionNumeration.line.Fiber,
      ∀ x q, (h (BalancedProduct.mk UnitQuaternion x q)).proj = Quotient.mk _ x) ∧
      ∃ h : MilnorJoin UnitQuaternion ≃ₜ
        sphereBundle RightQuaternion quaternionNumeration.line.Fiber,
        ∀ x, (h x).1.proj = Quotient.mk _ x :=
  ⟨⟨quaternionNumeration.balancedHomeomorph, fun _ _ ↦ rfl⟩,
    ⟨quaternionNumeration.sphereHomeomorph, fun _ ↦ rfl⟩⟩

/-! ### Exercise 4 -/

section Power

open CyclicCohomologyRing

/-- **Exercise (2.7).4**, `p ≠ 2` (p. 189): `H*((Bℤ/p)ⁿ; ℤ/p) ≅ ℤ/p[t₁, …, tₙ] ⊗ Λ[s₁, …, sₙ]` with
`tᵢ = pr_i^* t` and `sᵢ = pr_i^* s`, where `t ∈ H²(Bℤ/p; ℤ/p)` and `s ∈ H¹(Bℤ/p; ℤ/p)` are
generators, that is, nonzero classes. -/
theorem exercise_III_2_7_4 (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {t : CohomologyGroup (ZMod p) (BZ p) 2} (ht : t ≠ 0)
    {s : CohomologyGroup (ZMod p) (BZ p) 1} (hs : s ≠ 0) (n : ℕ) :
    ∃ e : PolynomialTensorExterior (ZMod p) n ≃ₐ[ZMod p] CohomologyRing (ZMod p)
        (TopCat.of (Fin n → classifyingSpace (Multiplicative (ZMod p)))),
      (∀ i, e (polynomialGenerator (ZMod p) i) =
        cohomologyOf 2 (cohomologyMap (TopCat.ofHom (powerProj _ i)) 2 t)) ∧
      ∀ i, e (exteriorGenerator (ZMod p) i) =
        cohomologyOf 1 (cohomologyMap (TopCat.ofHom (powerProj _ i)) 1 s) :=
  exists_powerRingEquiv_odd p hp ht hs n

/-- **Exercise (2.7).4**, `p = 2` (p. 189): `H*((Bℤ/2)ⁿ; ℤ/2) ≅ ℤ/2[s₁, …, sₙ]` with `sᵢ = pr_i^* s`
for the nonzero class `s ∈ H¹(Bℤ/2; ℤ/2)`. -/
theorem exercise_III_2_7_4_two {s : CohomologyGroup (ZMod 2) (BZ 2) 1} (hs : s ≠ 0) (n : ℕ) :
    ∃ e : MvPolynomial (Fin n) (ZMod 2) ≃ₐ[ZMod 2] CohomologyRing (ZMod 2)
        (TopCat.of (Fin n → classifyingSpace (Multiplicative (ZMod 2)))),
      ∀ i, e (MvPolynomial.X i) =
        cohomologyOf 1 (cohomologyMap (TopCat.ofHom (powerProj _ i)) 1 s) :=
  exists_powerRingEquiv_two hs n

end Power

/-! ### Exercise 5 -/

section PeriodicComplex

variable {G : Type} [CommGroup G] [Fintype G] {g : G}

/-- **Exercise (2.7).5**, algebraic part (p. 189): for a cyclic group `G` of order `m` with
generator `g`, `T = 1 - g` and `N = 1 + g + ⋯ + g^{m-1}`, the complex
`⋯ → ℤG --N→ ℤG --T→ ℤG → ℤ → 0` is exact. -/
theorem exercise_III_2_7_5_resolution (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    Function.Exact (cyclicNorm (Representation.leftRegular ℤ G) g (Nat.card G))
        (cyclicDifference (Representation.leftRegular ℤ G) g) ∧
      Function.Exact (cyclicDifference (Representation.leftRegular ℤ G) g)
        (cyclicNorm (Representation.leftRegular ℤ G) g (Nat.card G)) ∧
      Function.Exact (cyclicDifference (Representation.leftRegular ℤ G) g)
        ((Finsupp.linearCombination ℤ fun _ : G ↦ (1 : ℤ)) ∘ₗ
          (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap) ∧
      Function.Surjective ((Finsupp.linearCombination ℤ fun _ : G ↦ (1 : ℤ)) ∘ₗ
          (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap) :=
  exact_periodicComplex ℤ hg

/-- **Exercise (2.7).5** (p. 189): for a cyclic group `G` of order `m` with generator `g` and a
`ℤG`-module `L`, `Hⁱ(BG; L) ≅ ker T / im N` for even `i > 0` and `Hⁱ(BG; L) ≅ ker N / im T` for odd
`i`, where `T = 1 - g` and `N = 1 + g + ⋯ + g^{m-1}` on `L`. Here `Hⁱ(BG; L)` is the cohomology of
the classifying space with coefficients in the local system of `L`. -/
theorem exercise_III_2_7_5 (hg : ∀ x, x ∈ Subgroup.zpowers g) (L : Rep ℤ G) :
    (∀ i, 0 < i → Even i → Nonempty ((classifyingSpaceLocalSystem ℤ L).cohomology i ≃+
      (LinearMap.ker (cyclicDifference L.ρ g)) ⧸
        (LinearMap.range (cyclicNorm L.ρ g (Nat.card G))).submoduleOf
          (LinearMap.ker (cyclicDifference L.ρ g)))) ∧
      ∀ i, Odd i → Nonempty ((classifyingSpaceLocalSystem ℤ L).cohomology i ≃+
        (LinearMap.ker (cyclicNorm L.ρ g (Nat.card G))) ⧸
          (LinearMap.range (cyclicDifference L.ρ g)).submoduleOf
            (LinearMap.ker (cyclicNorm L.ρ g (Nat.card G)))) :=
  nonempty_classifyingSpace_cohomology_cyclic_addEquiv L hg

end PeriodicComplex

end TomDieck
