module

public import TomDieck.ChapterII.Section6Theories
public import TopComb.EquivariantHomotopy.CohomotopyProducts.RealGradings
public import TopComb.EquivariantHomotopy.StableCohomotopy.CohomotopyTheory

/-!
# tom Dieck, Chapter II, Section 6: theories graded over `RO(G)`

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, p. 145.

A natural candidate for the group of degrees in (6.8) is `RO(G)`. A theory which is graded over
`R(G) × ℤ` determines a theory which is graded over `RO(G)` and whose groups are single groups of
the given theory. The group `G` is finite.

* `display_II_6_gradings_units`: for `k` in the kernel of the homomorphism `R(G) × ℤ → RO(G)` there
  are units `u(k)` of the graded ring of stable cohomotopy which have the degree `k` and depend
  multiplicatively on `k`. They come from the isomorphisms of real representations and are central,
  since the graded ring is commutative up to the sign `(-1)^{mn}` for elements of the degrees
  `(a, m)` and `(b, n)`.
* `theory_II_6_8_singleGradingRO`, `theory_II_6_8_cohomology_singleGradingRO`: the products with
  these units identify the groups of a theory in the degrees with the same image in `RO(G)`.

The homomorphism `R(G) × ℤ → RO(G)` need not be surjective. For the degrees which are not in its
image the group is chosen as the group of a representative of the coset, so that the suspension
isomorphisms between these degrees are the ones of the given theory as well.

The grading over `ℤ` with the augmentation `V ↦ dim_ℝ V` is different: the kernel of
`R(G) × ℤ → ℤ` contains the difference of two representations of the same dimension which are not
isomorphic over `ℝ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb TopComb.PointedGSpace

universe u w

namespace TomDieck

variable {G : Type u} [Group G] [Finite G]

/-- **The graded commutativity of the stable cohomotopy of a point**: `x y = (-1)^{mn} y x` for a
stable class `x` of maps `S^{U ⊕ m} → S^{V ⊕ m'}` and a stable class `y` of maps
`S^{U' ⊕ n} → S^{V' ⊕ n'}`, with the exponent `(m + m')(n + n')`. -/
theorem display_II_6_cohomotopy_graded_commutative (P Q : DegreePair G) (x : CohomotopyRing.Maps P)
    (y : CohomotopyRing.Maps Q) :
    CohomotopyRing.ofPair P x * CohomotopyRing.ofPair Q y =
      ((-1 : ℤ) ^ ((P.1.n + P.2.n) * (Q.1.n + Q.2.n))) •
        (CohomotopyRing.ofPair Q y * CohomotopyRing.ofPair P x) :=
  CohomotopyRing.ofPair_mul_comm P Q x y

variable (G) in
/-- **The units over the kernel of `R(G) × ℤ → RO(G)`**: there is a homomorphism `u` from the kernel
to the units of the graded ring of stable cohomotopy such that `u(k)` has the degree `k` and is
central. -/
theorem display_II_6_gradings_units :
    ∃ u : Multiplicative (gradingToReal G).ker →* (CohomotopyRing G)ˣ, ∀ k,
      (∃ z, (u k : CohomotopyRing G) =
        CohomotopyRing.ofDegree (k.toAdd : repRing ℂ G × ℤ) z) ∧
      ∀ r, Commute (u k : CohomotopyRing G) r :=
  have ⟨u, hu⟩ := CohomotopyRing.exists_unitHom (G := G)
  ⟨u, fun k ↦ ⟨(hu k).exists_eq, CohomotopyRing.commute_of_sign_eq (hu k).sign_eq⟩⟩

variable [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]

/-- **Theories graded over `RO(G)` with single groups**, p. 145, homology: a homology theory `h`
which is graded over `R(G) × ℤ` determines a theory `h'` which is graded over `RO(G)`. The
homomorphisms of `h'` are the map `R(G) → RO(G)` which forgets the complex structure and the map `ℤ
→ RO(G)` which sends `1` to the trivial one-dimensional representation. Each group `h'_c(X)` is a
group `h_{s(c)}(X)` of the given theory, and for the map `π : R(G) × ℤ → RO(G)` there are natural
isomorphisms `h_a(X) ≅ h'_{π(a)}(X)` which are compatible with all suspension isomorphisms. -/
theorem theory_II_6_8_singleGradingRO (hC : IsTransferStable C)
    (T : definition_II_6_8.{u, u, w} C (repRing ℂ G × ℤ)) (hρ : T.ρ = .inl _ _)
    (hι : T.ι = .inr _ _) :
    ∃ (T' : definition_II_6_8.{u, u, w} C (repRing ℝ G)) (s : repRing ℝ G → repRing ℂ G × ℤ)
      (θ : ∀ a, T.h a ≅ T'.h (gradingToReal G a)),
      T'.ρ = realification G ∧ (∀ n, T'.ι n = n • realClass (TrivialRep G 1)) ∧
      (∀ c, T'.h c = T.h (s c)) ∧
      (∀ a X hX (h : gradingToReal G (a + T.ι 1) = gradingToReal G a + T'.ι 1),
        T.σ a X hX ≫ (θ (a + T.ι 1)).hom.app _ ≫ (eqToHom (congrArg T'.h h)).app _ =
          (θ a).hom.app _ ≫ T'.σ (gradingToReal G a) X hX) ∧
      ∀ (V : ComplexRep G) a X hX
        (h : gradingToReal G (a + T.ρ V.repClass) = gradingToReal G a + T'.ρ V.repClass),
        T.σRep V a X hX ≫ (θ (a + T.ρ V.repClass)).hom.app _ ≫
            (eqToHom (congrArg T'.h h)).app _ =
          (θ a).hom.app _ ≫ T'.σRep V (gradingToReal G a) X hX :=
  have hT : T.degreeHom = .id _ := by
    rw [TopComb.StableHomologyTheory.degreeHom, hρ, hι]
    exact AddMonoidHom.coprod_inl_inr
  ⟨T.realGrading hC hT, realDegree, T.realGradingIso hC hT, rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    T.realGradingIso_σ hC hT, T.realGradingIso_σRep hC hT⟩

/-- **Theories graded over `RO(G)` with single groups**, p. 145, cohomology: a cohomology theory `h`
which is graded over `R(G) × ℤ` determines a theory `h'` which is graded over `RO(G)`. The
homomorphisms of `h'` are the map `R(G) → RO(G)` which forgets the complex structure and the map `ℤ
→ RO(G)` which sends `1` to the trivial one-dimensional representation. Each group `h'^c(X)` is a
group `h^{s(c)}(X)` of the given theory, and for the map `π : R(G) × ℤ → RO(G)` there are natural
isomorphisms `h^a(X) ≅ h'^{π(a)}(X)` which are compatible with all suspension isomorphisms. -/
theorem theory_II_6_8_cohomology_singleGradingRO (hC : IsTransferStable C)
    (T : StableCohomologyTheory.{u, u, w} C (repRing ℂ G × ℤ)) (hρ : T.ρ = .inl _ _)
    (hι : T.ι = .inr _ _) :
    ∃ (T' : StableCohomologyTheory.{u, u, w} C (repRing ℝ G)) (s : repRing ℝ G → repRing ℂ G × ℤ)
      (θ : ∀ a, T.h a ≅ T'.h (gradingToReal G a)),
      T'.ρ = realification G ∧ (∀ n, T'.ι n = n • realClass (TrivialRep G 1)) ∧
      (∀ c, T'.h c = T.h (s c)) ∧
      (∀ a X hX (h : gradingToReal G (a + T.ι 1) = gradingToReal G a + T'.ι 1),
        T.σ a X hX ≫ (θ (a + T.ι 1)).hom.app _ ≫ (eqToHom (congrArg T'.h h)).app _ =
          (θ a).hom.app _ ≫ T'.σ (gradingToReal G a) X hX) ∧
      ∀ (V : ComplexRep G) a X hX
        (h : gradingToReal G (a + T.ρ V.repClass) = gradingToReal G a + T'.ρ V.repClass),
        T.σRep V a X hX ≫ (θ (a + T.ρ V.repClass)).hom.app _ ≫
            (eqToHom (congrArg T'.h h)).app _ =
          (θ a).hom.app _ ≫ T'.σRep V (gradingToReal G a) X hX :=
  have hT : T.degreeHom = .id _ := by
    rw [TopComb.StableCohomologyTheory.degreeHom, hρ, hι]
    exact AddMonoidHom.coprod_inl_inr
  ⟨T.realGrading hC hT, realDegree, T.realGradingIso hC hT, rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    T.realGradingIso_σ hC hT, T.realGradingIso_σRep hC hT⟩

/-- **Stable cohomotopy graded over `RO(G)`**: the theory `ω_G^*(-; Y)` satisfies the hypotheses of
`theory_II_6_8_cohomology_singleGradingRO`. In particular the groups `ω_Gᵃ(X; Y)` and `ω_Gᵇ(X; Y)`
are naturally isomorphic if `a` and `b` have the same image in `RO(G)`. -/
theorem display_II_6_cohomotopy_singleGradingRO (hC : IsTransferStable C)
    (Y : PointedGSpace.{u} G) {a b : repRing ℂ G × ℤ} (h : gradingToReal G a = gradingToReal G b) :
    Nonempty ((stableCohomotopyTheory C Y).h a ≅ (stableCohomotopyTheory C Y).h b) := by
  obtain ⟨T', -, θ, -⟩ :=
    theory_II_6_8_cohomology_singleGradingRO hC (stableCohomotopyTheory C Y) rfl rfl
  exact ⟨θ a ≪≫ eqToIso (congrArg T'.h h) ≪≫ (θ b).symm⟩

end TomDieck
