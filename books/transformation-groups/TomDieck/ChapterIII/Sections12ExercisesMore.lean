module

public import TopComb.ClassifyingSpaces.CyclicPeriodicity.SphereQuotients
public import TopComb.Cohomology.PathConnectedDegreeZero
public import TopComb.RelativeLerayHirsch.Borel

/-!
# Chapter III, Sections 1 and 2: further exercises

T. tom Dieck, *Transformation Groups*, III.(1.19), p. 183, and III.(2.7), p. 189.

**Exercise (1.19), 1** asks for the Thom isomorphism (1.10) as a special case of the Leray–Hirsch
theorem (1.14). This needs (1.14) for a fibre pair `(F, A)`. We take a discrete group `G` and
coefficients in a field `k`.

* `exercise_III_1_19_1_pair`: (1.14) for the pair `(F_G, A_G) → BG`.
* `exercise_III_1_19_1_base`: the same for the pair `((F × X)_G, (A × X)_G) → X_G` over the Borel
  construction of a `G`-space `X`, the form that (1.10) needs.
* `exercise_III_1_19_1`: the case of one class for `(V, V ∖ 0)`, which is (1.10).

**Exercise (2.7), 2**: `exercise_III_2_7_2_zero` is the cohomology of `S(ℂⁿ⁺¹)/G` in degree zero
with coefficients in an arbitrary abelian group; the other degrees are in
`TomDieck.exercise_III_2_7_2_groups`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti TopComb MulAction Set Module TopCat

namespace TomDieck

section LerayHirsch

variable {G F X : Type} [Group G] [TopologicalSpace F] [MulAction G F] [ContinuousConstSMul G F]
  [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] {k : Type} [Field k]
  {ι : ℕ → Type} [∀ p, Fintype (ι p)]

/-- **Exercise (1.19), 1** (p. 183), Proposition (1.14) (p. 181) for a pair: let `A` be an invariant
subset of the `G`-space `F` and let `c p i ∈ Hᵖ_G(F, A; k)` be finitely many classes in every degree
that restrict to a basis of `Hᵖ(F, A; k)` on a fibre `f ↦ [e, f]`. Then
`∏_{p + q = m} ∏_i H^q(BG; k) → Hᵐ_G(F, A; k)`, `(a_{p,q,i}) ↦ ∑ p_F^*a_{p,q,i} ⌣ c p i`, is
bijective in every degree `m`. -/
theorem exercise_III_1_19_1_pair (A : SubMulAction G F)
    (c : ∀ p, ι p → (borelPair A).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (e : universalGSpace G)
    (hc : ∀ p, LinearIndependent k
        (fun i ↦ TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (c p i)) ∧
      ⊤ ≤ Submodule.span k (range fun i ↦
        TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (c p i))) (m : ℕ) :
    Function.Bijective (pairLerayHirsch (ModuleCat.of k k) (borelPair A)
      (Y := TopCat.of (classifyingSpace G)) (ofHom (borelBaseProj G F)) c m) :=
  bijective_pairLerayHirsch_borelBaseProj A c e hc m

/-- **Exercise (1.19), 1** (p. 183), Proposition (1.14) (p. 181) for a pair over `X_G`: let `A` be
an invariant subset of `F` and `B = A × X`, and let `c p i ∈ Hᵖ_G(F × X, A × X; k)` be finitely many
classes in every degree that restrict to a basis of `Hᵖ(F, A; k)` on every fibre
`f ↦ [e, (f, x)]`. Then `∏_{p + q = m} ∏_i H^q_G(X; k) → Hᵐ_G(F × X, A × X; k)`,
`(a_{p,q,i}) ↦ ∑ pr^*a_{p,q,i} ⌣ c p i`, is bijective in every degree `m`. -/
theorem exercise_III_1_19_1_base {A : Set F} (B : SubMulAction G (F × X))
    (hB : ∀ f x, (f, x) ∈ B ↔ f ∈ A)
    (c : ∀ p, ι p → (borelPair B).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (hc : ∀ (e : universalGSpace G) (x : X) (p : ℕ), LinearIndependent k
        (fun i ↦ TopPair.singularCohomologyMap (borelPairFiber B hB e x) p (c p i)) ∧
      ⊤ ≤ Submodule.span k (range fun i ↦
        TopPair.singularCohomologyMap (borelPairFiber B hB e x) p (c p i))) (m : ℕ) :
    Function.Bijective (pairLerayHirsch (ModuleCat.of k k) (borelPair B)
      (Y := TopCat.of (borelSpace G X)) (ofHom (borelMap (borelSndProj G F X))) c m) :=
  bijective_pairLerayHirsch_borel B hB c hc m

end LerayHirsch

section Thom

variable {G X V : Type} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]

attribute [local instance] borelContinuousConstSMul

/-- **Exercise (1.19), 1** (p. 183): display (1.10) (p. 180) as a special case of (1.14) for pairs.
Let `V` be a complex representation of `G`, `V₀ = V ∖ {0}`, `r = dim_ℝ V = 2 dim_ℂ V`. There is a
class `t ∈ Hʳ_G(V × X, V₀ × X; k)` that restricts to a generator of `Hʳ(V, V₀; k)` on every fibre
`v ↦ [e, (v, x)]`, and for every such class the map
`Hᵖ_G(X; k) → Hᵖ⁺ʳ_G(V × X, V₀ × X; k)`, `a ↦ pr^*a ⌣ t`, is bijective in every degree. -/
theorem exercise_III_1_19_1 (k : Type) [Field k] :
    finrank ℝ V = 2 * finrank ℂ V ∧
      (∃ t : (borelPair (borelNonzero G X V)).singularCohomology (ModuleCat.of k k) k
          (ModuleCat.of k k) (finrank ℝ V),
        ∀ (e : universalGSpace G) (x : X),
          Submodule.span k {borelThomRestrict k e x (finrank ℝ V) t} = ⊤) ∧
      ∀ t : (borelPair (borelNonzero G X V)).singularCohomology (ModuleCat.of k k) k
          (ModuleCat.of k k) (finrank ℝ V),
        (∀ (e : universalGSpace G) (x : X),
          Submodule.span k {borelThomRestrict k e x (finrank ℝ V) t} = ⊤) →
          ∀ (p m : ℕ) (h : p + finrank ℝ V = m),
            Function.Bijective ((borelPair (borelNonzero G X V)).pullbackCup (ModuleCat.of k k)
              (TopCat.ofHom (borelMap (borelVecProj G X V))) _ p m h t) := by
  obtain ⟨u, hu⟩ := exists_isThomClass_borelCore (G := G) (X := X) (V := V) k
  exact ⟨finrank_real_eq_two_mul_finrank_complex, ⟨_, span_borelPairFiber_thomClass k hu⟩,
    fun t ht p m h ↦ bijective_borelThom_of_lerayHirsch k t ht p m h⟩

end Thom

/-- **Exercise (2.7), 2** (p. 189), degree zero: `H⁰(S(ℂⁿ⁺¹)/G; M) ≅ M` for `G = ℤ/m` and every
abelian group `M`. -/
theorem exercise_III_2_7_2_zero (m n : ℕ) (M : Type) [AddCommGroup M] :
    Nonempty ((TopCat.of (orbitRel.Quotient (circleRoots m) (ScalarSphere n))).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ M) 0 ≃ₗ[ℤ] M) :=
  have : PathConnectedSpace (orbitRel.Quotient (circleRoots m) (ScalarSphere n)) :=
    Quotient.instPathConnectedSpace
  ⟨cohomologyZeroEquiv (TopCat.of (orbitRel.Quotient (circleRoots m) (ScalarSphere n))) _⟩

end TomDieck
