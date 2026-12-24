module

public import TopComb.Cohomology.AnnihilatorLocalization.Family
public import TopComb.Cohomology.AnnihilatorLocalization.Borel
public import TopComb.Cohomology.IntegralLerayHirsch.Borel

/-!
# Chapter III, Sections 1 and 3: exercises for general coefficients

T. tom Dieck, *Transformation Groups*, III.(1.19), Exercise 1, p. 183, and III.(3.15), Exercise 4,
p. 197. The group `G` is discrete.

**Exercise (1.19), 1**: the Leray–Hirsch theorem (1.14) for a pair `(F, A)` with coefficients in a
principal ideal domain `k`, over `BG` and over `X_G`, and the Thom isomorphism (1.10) as the case of
one class. The homology `H_*(F, A; k)` is assumed to be finitely generated in every degree.

* `exercise_III_1_19_1_pair_principal`, `exercise_III_1_19_1_base_principal`,
  `exercise_III_1_19_1_principal`.

**Exercise (3.15), 4**: `k*_G = H*_G(-; k)` and `h*_G = H*_G(-; M)` for a commutative ring `k` and
an arbitrary `k`-module `M`. With the family of the subgroups `H` for which some `s ∈ S` annihilates
`h*_G(G/H)` the localization theorems (3.6) and (3.8) hold.

* `exercise_III_3_15_4_localization`: Theorem (3.6);
* `exercise_III_3_15_4_complexes`: Theorem (3.8);
* `exercise_III_3_15_4_quotient`: the family for modules over a quotient ring `k/I`;
* `exercise_III_3_15_4_example`: for `k = ℤ`, `M = ℤ/2` and `S = {2ⁿ}` the family of the exercise
  consists of all subgroups, and the family of (3.2) is empty.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti TopComb MulAction Set Module TopCat

namespace TomDieck

/-! ### Exercise (1.19), 1 -/

section LerayHirsch

variable {G F X : Type} [Group G] [TopologicalSpace F] [MulAction G F] [ContinuousConstSMul G F]
  [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {k : Type} [CommRing k] [IsDomain k] [IsPrincipalIdealRing k]
  {ι : ℕ → Type} [∀ p, Fintype (ι p)]

/-- **Exercise (1.19), 1** (p. 183), Proposition (1.14) (p. 181) for a pair and a principal ideal
domain `k`: let `A` be an invariant subset of the `G`-space `F` such that `H_p(F, A; k)` is finitely
generated for all `p`, and let `c p i ∈ Hᵖ_G(F, A; k)` be finitely many classes in every degree that
restrict to a basis of `Hᵖ(F, A; k)` on a fibre `f ↦ [e, f]`. Then
`∏_{p + q = m} ∏_i H^q(BG; k) → Hᵐ_G(F, A; k)`, `(a_{p,q,i}) ↦ ∑ p_F^*a_{p,q,i} ⌣ c p i`, is
bijective in every degree `m`. -/
theorem exercise_III_1_19_1_pair_principal (A : SubMulAction G F)
    (hA : ∀ p, Module.Finite k ((TopPair.ofSubset (X := TopCat.of F) (A : Set F)).singularHomology
      (C := ModuleCat.{0} k) (ModuleCat.of k k) p))
    (c : ∀ p, ι p → (borelPair A).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (e : universalGSpace G)
    (hc : ∀ p, LinearIndependent k
        (fun i ↦ TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (c p i)) ∧
      ⊤ ≤ Submodule.span k (range fun i ↦
        TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (c p i))) (m : ℕ) :
    Function.Bijective (pairLerayHirsch (ModuleCat.of k k) (borelPair A)
      (Y := TopCat.of (classifyingSpace G)) (ofHom (borelBaseProj G F)) c m) :=
  IntegralLerayHirsch.bijective_borelBaseProj A hA c e hc m

/-- **Exercise (1.19), 1** (p. 183), Proposition (1.14) (p. 181) for a pair over `X_G` and a
principal ideal domain `k`: let `A` be an invariant subset of `F` such that `H_p(F, A; k)` is
finitely generated for all `p`, let `B = A × X`, and let `c p i ∈ Hᵖ_G(F × X, A × X; k)` be finitely
many classes in every degree that restrict to a basis of `Hᵖ(F, A; k)` on every fibre
`f ↦ [e, (f, x)]`. Then `∏_{p + q = m} ∏_i H^q_G(X; k) → Hᵐ_G(F × X, A × X; k)`,
`(a_{p,q,i}) ↦ ∑ pr^*a_{p,q,i} ⌣ c p i`, is bijective in every degree `m`. -/
theorem exercise_III_1_19_1_base_principal {A : Set F}
    (hA : ∀ p, Module.Finite k ((TopPair.ofSubset (X := TopCat.of F) A).singularHomology
      (C := ModuleCat.{0} k) (ModuleCat.of k k) p))
    (B : SubMulAction G (F × X)) (hB : ∀ f x, (f, x) ∈ B ↔ f ∈ A)
    (c : ∀ p, ι p → (borelPair B).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (hc : ∀ (e : universalGSpace G) (x : X) (p : ℕ), LinearIndependent k
        (fun i ↦ TopPair.singularCohomologyMap (borelPairFiber B hB e x) p (c p i)) ∧
      ⊤ ≤ Submodule.span k (range fun i ↦
        TopPair.singularCohomologyMap (borelPairFiber B hB e x) p (c p i))) (m : ℕ) :
    Function.Bijective (pairLerayHirsch (ModuleCat.of k k) (borelPair B)
      (Y := TopCat.of (borelSpace G X)) (ofHom (borelMap (borelSndProj G F X))) c m) :=
  IntegralLerayHirsch.bijective_borel hA B hB c hc m

end LerayHirsch

section Thom

variable {G X V : Type} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]

attribute [local instance] borelContinuousConstSMul

/-- **Exercise (1.19), 1** (p. 183): display (1.10) (p. 180) as a special case of (1.14) for pairs,
with coefficients in a principal ideal domain `k`, for instance `k = ℤ`. Let `V` be a complex
representation of `G`, `V₀ = V ∖ {0}`, `r = dim_ℝ V = 2 dim_ℂ V`. There is a class
`t ∈ Hʳ_G(V × X, V₀ × X; k)` that restricts to a generator of `Hʳ(V, V₀; k)` on every fibre
`v ↦ [e, (v, x)]`, and for every such class the map
`Hᵖ_G(X; k) → Hᵖ⁺ʳ_G(V × X, V₀ × X; k)`, `a ↦ pr^*a ⌣ t`, is bijective in every degree. -/
theorem exercise_III_1_19_1_principal (k : Type) [CommRing k] [IsDomain k]
    [IsPrincipalIdealRing k] :
    finrank ℝ V = 2 * finrank ℂ V ∧
      (∃ t : (borelPair (borelNonzero G X V)).singularCohomology (ModuleCat.of k k) k
          (ModuleCat.of k k) (finrank ℝ V),
        ∀ (e : universalGSpace G) (x : X), Submodule.span k
          {IntegralLerayHirsch.thomRestrict k e x (finrank ℝ V) t} = ⊤) ∧
      ∀ t : (borelPair (borelNonzero G X V)).singularCohomology (ModuleCat.of k k) k
          (ModuleCat.of k k) (finrank ℝ V),
        (∀ (e : universalGSpace G) (x : X), Submodule.span k
          {IntegralLerayHirsch.thomRestrict k e x (finrank ℝ V) t} = ⊤) →
          ∀ (p m : ℕ) (h : p + finrank ℝ V = m),
            Function.Bijective ((borelPair (borelNonzero G X V)).pullbackCup (ModuleCat.of k k)
              (TopCat.ofHom (borelMap (borelVecProj G X V))) _ p m h t) := by
  obtain ⟨u, hu⟩ := exists_isThomClass_borelCore (G := G) (X := X) (V := V) k
  exact ⟨finrank_real_eq_two_mul_finrank_complex,
    ⟨_, IntegralLerayHirsch.span_thomRestrict_thomClass k hu⟩,
    fun t ht p m h ↦ IntegralLerayHirsch.bijective_borelThom k t ht p m h⟩

end Thom

/-! ### Exercise (3.15), 4 -/

section Localization

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X] {k : Type} [CommRing k]
  {M : ModuleCat.{0} k} {S : Set (BorelClass G k)}

/-- **Exercise (3.15), 4** (p. 197), Theorem (3.6) (p. 192) for `h*_G = H*_G(-; M)`: let `A` be a
closed invariant subset of `X`, taut for `H*_G(-; M)`, and let `X ∖ A` be the union of finitely many
open invariant sets `U j` with `G`-maps `U j → G/H j`, such that some element of `S` annihilates
`H*_G(G/H j; M)`. Then `S⁻¹H*_G(X; M) → S⁻¹H*_G(A; M)` is an isomorphism. -/
theorem exercise_III_3_15_4_localization [ContinuousConstSMul G X] (hS : IsMultiplicative S)
    {A : SubMulAction G X} (hA : IsClosed (A : Set X)) (htaut : IsBorelTaut M A) {r : ℕ}
    (U : Fin r → SubMulAction G (subMulActionCompl A)) (H : Fin r → Subgroup G)
    (hU : ∀ j, IsOpen (U j : Set (subMulActionCompl A))) (hcov : ∀ x, ∃ j, x ∈ U j)
    (hH : ∀ j, H j ∈ annihilatorFamily M S)
    (hf : ∀ j, Nonempty (EquivariantMap G (U j) (DiscreteOrbit (H j)))) :
    IsBorelLocalIso M S (Volovikov.subMulActionIncl A) :=
  annihilatorLocalization hS hA htaut U H hU hcov hH hf

/-- **Exercise (3.15), 4** (p. 197), Theorem (3.8) (p. 193) for `h*_G = H*_G(-; M)`: let `(X, A)` be
a finite-dimensional relative `G`-complex with finitely many isotropy groups of cells, and for each
of them let some element of `S` annihilate `H*_G(G/H; M)`. Then `S⁻¹H*_G(X; M) → S⁻¹H*_G(A; M)` is
an isomorphism. -/
theorem exercise_III_3_15_4_complexes [TopologicalSpace G] [IsTopologicalGroup G]
    [DiscreteTopology G] [ContinuousSMul G X] {A : SubMulAction G X}
    (K : RelGCWComplex G univ (A : Set X)) (hS : IsMultiplicative S) {d : ℕ}
    (hd : K.skeletonLT d = univ) (hfin : {H | ∃ n, ∃ j : K.cell n, K.isotropy n j = H}.Finite)
    (h : ∀ n (j : K.cell n), K.isotropy n j ∈ annihilatorFamily M S) :
    IsBorelLocalIso M S (Volovikov.subMulActionIncl A) :=
  OrbitCover.annihilatorLocalization K hS hd hfin h

/-- **Exercise (3.15), 4** (p. 197), the family: let the ideal `I` annihilate `M`, and let the
values of the linear maps `M → k/I` generate `k/I`, for instance `M = k/I`. Then some `s ∈ S`
annihilates `H*_G(G/H; M)` if and only if the image of some `s ∈ S` in `H*_G(G/H; k/I)` vanishes.
For `I = 0` this is the condition of (3.2). -/
theorem exercise_III_3_15_4_quotient {I : Ideal k} (hI : I ≤ Module.annihilator k M)
    (hM : Ideal.span {a : k ⧸ I | ∃ (f : M →ₗ[k] k ⧸ I) (x : M), f x = a} = ⊤) (H : Subgroup G) :
    H ∈ annihilatorFamily M S ↔ ∃ s ∈ S,
      coefficientMap (TopCat.of (borelSpace G (DiscreteOrbit H))) (N := ModuleCat.of k (k ⧸ I))
        (ModuleCat.ofHom (Submodule.mkQ I)) s.1 (TopCat.singularCohomologyMap
          (TopCat.ofHom (borelBaseProj G (DiscreteOrbit H))) s.1 s.2) = 0 :=
  mem_annihilatorFamily_iff_quotient hI hM S H

variable (G) in
/-- **Exercise (3.15), 4** (p. 197), an example for the change of the family: let `S` be the
multiplicative set of the classes `2ⁿ ∈ H⁰(BG; ℤ)` and `M = ℤ/2`. Every subgroup `H` satisfies the
condition of the exercise, since `2` annihilates `H*_G(G/H; ℤ/2)`; no subgroup satisfies the
condition of (3.2). -/
theorem exercise_III_3_15_4_example :
    IsMultiplicative (scalarPowers G (2 : ℤ)) ∧
      annihilatorFamily (ModuleCat.of ℤ (ZMod 2)) (scalarPowers G (2 : ℤ)) = univ ∧
      borelFamily ℤ (scalarPowers G (2 : ℤ)) = ∅ := by
  refine ⟨isMultiplicative_scalarPowers 2, annihilatorFamily_scalarPowers ?_,
    borelFamily_scalarPowers fun h ↦ two_ne_zero h.eq_zero⟩
  refine Module.mem_annihilator.2 fun x : ZMod 2 ↦ ?_
  revert x
  decide

end Localization

end TomDieck
