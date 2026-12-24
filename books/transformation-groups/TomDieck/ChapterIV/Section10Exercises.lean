module

public import TopComb.BurnsideRing.Exercises.LocalRings
public import TopComb.BurnsideRing.Exercises.CyclicSubgroups
public import TopComb.BurnsideRing.Exercises.MackeySplitting
public import TopComb.BurnsideRing.Exercises.CyclicFixedPoints
public import TopComb.BurnsideRing.Exercises.BundleTransfers

/-!
# Chapter IV, Section 10, Exercises

T. tom Dieck, *Transformation Groups*, IV (10.22), pp. 292–293, for finite groups: Exercises 1, 2,
5, 6, 7, 8, 9 and 10.

Exercise 5 is stated for Mackey functors, where the relative term for the families of all and of all
proper subgroups is the quotient by the images of the transfers from the proper subgroups.
Exercises 6 and 10 are stated for `K⁰` of discrete `G`-spaces, in Exercise 10 finite ones. In
Exercise 8 the second isomorphism holds if and only if `p` does not divide the order of the cyclic
group, and in Exercise 10 the order of the group is inverted on both sides.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti MulAction TopComb TopComb.BurnsideRing
  TopComb.ExteriorCharacters TopComb.MackeyFunctor TopComb.FinGSet

namespace TomDieck

universe u v w

section Burnside

variable {G : Type*} [Group G] [Finite G]

/-- **IV(10.22), Exercise 1.** The mark `φ_L : A(G) → ℤ(L)` induces an isomorphism of the
localizations at the prime ideal `q(L, 0)`. -/
theorem exercise_IV_10_22_1 (L : Subgroup G) :
    Function.Bijective (IsLocalizedModule.map (primeIdeal L 0).primeCompl
      (LocalizedModule.mkLinearMap (primeIdeal L 0).primeCompl (BurnsideRing G))
      (LocalizedModule.mkLinearMap (primeIdeal L 0).primeCompl (MarkModule L))
      (markLinear L)) ∧ ∀ x, markLinear L x = mark L x :=
  ⟨bijective_map_markLinear L, fun _ => rfl⟩

/-- **IV(10.22), Exercise 1**, the common value: `φ_L` exhibits the field of rational numbers as the
localization of `A(G)` at `q(L, 0)`. -/
theorem exercise_IV_10_22_1_rational (L : Subgroup G) :
    letI := ((Int.castRingHom ℚ).comp (mark L)).toAlgebra
    IsLocalization (primeIdeal L 0).primeCompl ℚ :=
  isLocalization_mark L

/-- **IV(10.22), Exercise 2.** The idempotent `e(H)` of (10.14) is contained in
`A(G; F_H)_(p)`. -/
theorem exercise_IV_10_22_2 {p : ℕ} [Fact p.Prime] {H : Subgroup G}
    (hH : ¬ p ∣ Nat.card H.WeylGroup) :
    blockIdempotent hH ∈ Ideal.map (algebraMap (BurnsideRing G) (PLocal G p))
      (familyIdeal (subconjFamily H)) :=
  blockIdempotent_mem_map_familyIdeal hH

/-- **IV(10.22), Exercise 9.** The localization `A(P)_(p)` of the Burnside ring of a finite
`p`-group `P` is a local ring. -/
theorem exercise_IV_10_22_9 {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    IsLocalRing (PLocal G p) :=
  isLocalRing_pLocal hG

/-- The converse of **IV(10.22), Exercise 9**: if `A(G)_(p)` is a local ring, then `G` is a
`p`-group. -/
theorem exercise_IV_10_22_9_iff {p : ℕ} [Fact p.Prime] :
    IsLocalRing (PLocal G p) ↔ IsPGroup p G :=
  isLocalRing_pLocal_iff

end Burnside

section Mackey

variable {G : Type u} [Group G] [Finite G] {M N : MackeyFunctor.{u, u, u} G}

/-- **IV(10.22), Exercise 5.** Let `M` be a Mackey functor for `G` whose values are
`ℤ[1/|G|]`-modules. The restrictions induce an isomorphism of `M(G/G)` with the product over the
conjugacy classes `(H)` of the `WH`-invariant elements of `M(G/H)` modulo the images of the
transfers from the proper subgroups of `H`. -/
theorem exercise_IV_10_22_5 (hM : M.IsCardInvertible) :
    ∃ e : M.obj (point G) ≃+ ∀ o : OrbitType G, M.stablePart o.out,
      ∀ x o, (e x o : M.obj (quotObj G o.out) ⧸ M.properPart o.out) =
        QuotientAddGroup.mk (M.pull (terminal.from (quotObj G o.out)) x) :=
  ⟨splittingEquiv hM, fun _ _ => rfl⟩

/-- **IV(10.22), Exercise 5**, naturality: the splitting is compatible with morphisms of Mackey
functors. -/
theorem exercise_IV_10_22_5_natural (hM : M.IsCardInvertible) (hN : N.IsCardInvertible)
    (φ : Hom M N) (x : M.obj (point G)) (o : OrbitType G) :
    splittingEquiv hN (φ.app _ x) o = stableMap φ o.out (splittingEquiv hM x o) :=
  splittingEquiv_naturality hM hN φ x o

end Mackey

section Transfer

variable {G : Type v} [Group G] [Finite G] (X : Type w) [MulAction G X]

/-- **IV(10.22), Exercise 6**, for discrete `X`. Restriction along `S × X → X` followed by the
transfer is the multiplication by the image of the class of the finite `G`-set `S` under
`χ_G : A(G) → R(G)`. -/
theorem exercise_IV_10_22_6 (S : Type) [MulAction G S] [Finite S] (x : DiscreteK ℂ G X) :
    transferK S X (pullK ℂ (sndMap S X) x) = linearization ℂ G (classOf S) • x := by
  rw [transferK_pullK, ← algebraMap_smul (repRing ℂ G) (classOf (G := G) S) x]
  rfl

/-- **IV(10.22), Exercise 6**, for discrete `X`. An additive action of `A(G)` on `K_G(X)` which is
given on finite `G`-sets by restriction and transfer agrees with the action which comes from
`χ_G : A(G) → R(G)`. -/
theorem exercise_IV_10_22_6_unique
    (α : BurnsideRing G →+ (DiscreteK ℂ G X →+ DiscreteK ℂ G X))
    (hα : ∀ (S : Type) [MulAction G S] [Finite S] (x : DiscreteK ℂ G X),
      α (classOf S) x = transferK S X (pullK ℂ (sndMap S X) x))
    (a : BurnsideRing G) (x : DiscreteK ℂ G X) : α a x = linearization ℂ G a • x := by
  rw [eq_smul_of_transfer X α hα, ← algebraMap_smul (repRing ℂ G) a x]
  rfl

end Transfer

section Euler

/-- **IV(10.22), Exercise 7.** Let `S ⊂ R(G)` be the set of Euler classes `λ_{-1}(V)` of the
representations without trivial direct summand. The ring `S⁻¹R(G)` is nonzero if and only if `G` is
cyclic. -/
theorem exercise_IV_10_22_7 {G : Type v} [Group G] [Finite G] :
    Nontrivial (Localization (eulerSubmonoid ℂ G)) ↔ IsCyclic G :=
  nontrivial_localization_eulerSubmonoid_iff

/-- The primitive root of unity `u_m = exp(2πi/m)` for the order `m` of a finite group. -/
def rootOfUnity (G : Type*) : ℂ := Complex.exp (2 * Real.pi * Complex.I / Nat.card G)

lemma isPrimitiveRoot_rootOfUnity (G : Type*) [Group G] [Finite G] :
    IsPrimitiveRoot (rootOfUnity G) (Nat.card G) :=
  Complex.isPrimitiveRoot_exp _ Nat.card_pos.ne'

variable {G : Type v} [Group G] [Finite G] {g : G} (hg : ∀ h : G, h ∈ Subgroup.zpowers g)

include hg

/-- **IV(10.22), Exercise 8**, the representation ring. For a cyclic group of order `m` the ring
`R(G)` is `ℤ[x]/(x^m - 1)`, where `x` is the standard irreducible representation. -/
theorem exercise_IV_10_22_8_ring :
    ∃ e : Polynomial ℤ ⧸ Ideal.span {(Polynomial.X ^ Nat.card G - 1 : Polynomial ℤ)} ≃+*
        repRing ℂ G,
      repRingCharacter ℂ G (e (Ideal.Quotient.mk _ Polynomial.X)) g = rootOfUnity G ∧
      e (Ideal.Quotient.mk _ Polynomial.X) =
        SplitK0.of (lineRep (standardCharacter hg (isPrimitiveRoot_rootOfUnity G))) :=
  ⟨cyclicRepRingEquiv hg (isPrimitiveRoot_rootOfUnity G), by
    rw [cyclicRepRingEquiv_X, standardClass, character_lineClass, standardCharacter_generator],
    cyclicRepRingEquiv_X hg _⟩

/-- **IV(10.22), Exercise 8**, first isomorphism. For a cyclic group `G` of order `m` with
generator `g` the evaluation `e_g` of characters induces `S⁻¹R(G) ≅ ℤ[m⁻¹, u_m]`, where `S` is the
set of Euler classes of Exercise 7. -/
theorem exercise_IV_10_22_8 :
    ∃ e : Localization (eulerSubmonoid ℂ G) ≃+*
        Algebra.adjoin ℤ ({rootOfUnity G, (Nat.card G : ℂ)⁻¹} : Set ℂ),
      ∀ x : repRing ℂ G, (e (algebraMap _ _ x) : ℂ) = repRingCharacter ℂ G x g := by
  let hu := isPrimitiveRoot_rootOfUnity G
  let _ := (evalGenerator {Nat.card G} g hu).toAlgebra
  have := isLocalization_eulerSubmonoid hg hu
  have hr : rootRing (rootOfUnity G) {Nat.card G} =
      Algebra.adjoin ℤ ({rootOfUnity G, (Nat.card G : ℂ)⁻¹} : Set ℂ) := by
    rw [rootRing, Set.image_singleton]
  refine ⟨(IsLocalization.algEquiv (eulerSubmonoid ℂ G) (Localization (eulerSubmonoid ℂ G))
    (rootRing (rootOfUnity G) {Nat.card G})).toRingEquiv.trans
      (Subalgebra.equivOfEq _ _ hr).toRingEquiv, fun x => ?_⟩
  change ((IsLocalization.algEquiv (eulerSubmonoid ℂ G) _ (rootRing (rootOfUnity G)
    {Nat.card G}) (algebraMap _ _ x) : rootRing (rootOfUnity G) {Nat.card G}) : ℂ) = _
  rw [AlgEquiv.commutes]
  rfl

end Euler

section Subgroup

variable {M : Type v} [Group M] [Finite M] {H : Subgroup M} {p : ℕ} [Fact p.Prime]
  {g : H} (hg : ∀ h : H, h ∈ Subgroup.zpowers g)

include hg

/-- **IV(10.22), Exercise 8**, second isomorphism. Let `H` be a cyclic subgroup of order `m` with
generator `g` of the finite group `M`. The evaluation at `g` exhibits `ℤ_(p)[u_m]` as the
localization of `R(H)` at the prime ideal `q(H, p)` of `A(M)` if and only if `p` does not divide
`m`. -/
theorem exercise_IV_10_22_8_subgroup :
    (letI := (evalGenerator {n : ℕ | ¬ p ∣ n} g (isPrimitiveRoot_rootOfUnity H)).toAlgebra
    IsLocalization (markComplement H p) (rootRing (rootOfUnity H) {n : ℕ | ¬ p ∣ n})) ↔
      ¬ p ∣ Nat.card H :=
  isLocalization_primeIdeal_iff hg (isPrimitiveRoot_rootOfUnity H)

/-- **IV(10.22), Exercise 8**, the action of `NH/H`. If `n` normalizes `H` and `n⁻¹ g n = g^a`,
then under the second isomorphism `n` acts on `ℤ_(p)[u_m]` by the automorphism with
`u_m ↦ u_m^a`. -/
theorem exercise_IV_10_22_8_action (hp : ¬ p ∣ Nat.card H)
    (n : Subgroup.normalizer (H : Set M)) {a : ℕ} (ha : (n : M)⁻¹ * g * n = (g : M) ^ a) :
    ∃ σ : rootRing (rootOfUnity H) {n : ℕ | ¬ p ∣ n} ≃+*
        rootRing (rootOfUnity H) {n : ℕ | ¬ p ∣ n},
      σ ⟨_, self_mem_rootRing _ _⟩ = ⟨_, self_mem_rootRing _ _⟩ ^ a ∧
      ∀ x : repRing ℂ H,
        σ (evalGenerator {n : ℕ | ¬ p ∣ n} g (isPrimitiveRoot_rootOfUnity H) x) =
          evalGenerator {n : ℕ | ¬ p ∣ n} g (isPrimitiveRoot_rootOfUnity H) (conjRepRing n x) :=
  exists_ringEquiv_rootRing hg (isPrimitiveRoot_rootOfUnity H) hp n ha

/-- **IV(10.22), Exercise 8**, the kernel of the action of `NH/H`: an element `n` acts trivially if
and only if it centralizes `H`. -/
theorem exercise_IV_10_22_8_kernel (n : Subgroup.normalizer (H : Set M)) :
    (∀ x : repRing ℂ H, repRingCharacter ℂ H (conjRepRing n x) g = repRingCharacter ℂ H x g) ↔
      (n : M) ∈ Subgroup.centralizer (H : Set M) :=
  character_conjRepRing_iff hg (isPrimitiveRoot_rootOfUnity H) n

end Subgroup

section Splitting

variable (G : Type v) [Group G] [Finite G] (X : Type w) [MulAction G X]

/-- **IV(10.22), Exercise 10**, for a finite `G`-set `X`. Let `m = |G|`. Restriction to the fixed
point sets of the cyclic subgroups induces an isomorphism of `K_G(X)[m⁻¹]` with
`(∏ (E_C⁻¹R(C) ⊗ K(X^C))^{WC})[m⁻¹]`, where `C` runs through the conjugacy classes of cyclic
subgroups. -/
theorem exercise_IV_10_22_10 [Finite X] :
    ∃ e : LocalizedModule (cardPowers G) (DiscreteK ℂ G X) ≃ₗ[Localization (cardPowers G)]
        LocalizedModule (cardPowers G) (∀ o : CyclicClass G, cyclicFunctions o.1.out X),
      ∀ x s, e (LocalizedModule.mk x s) = LocalizedModule.mk (cyclicRestriction G X x) s :=
  ⟨cyclicSplitting G X, localizedCyclicRestriction_mk G X⟩

/-- For **IV(10.22), Exercise 10**: for a nontrivial group the product without inversion of `m` is
not isomorphic to `K_G(X)[m⁻¹]`. -/
theorem exercise_IV_10_22_10_order [Nontrivial G] [Nonempty X] :
    ¬ Nonempty (LocalizedModule (cardPowers G) (DiscreteK ℂ G X) ≃+
      ∀ o : CyclicClass G, cyclicFunctions o.1.out X) :=
  not_nonempty_addEquiv_cyclicFunctions G X

end Splitting

end TomDieck
