module

public import TopComb.EulerCharacteristic.NilpotentOrbits
public import TopComb.EulerCharacteristic.TrivialFactor

/-!
# Chapter IV, Section 1: the group `U'(G)` of compact `G`-ENRs

T. tom Dieck, *Transformation Groups*, IV (1.12)–(1.14), pp. 230–231, for a compact Lie group `G`.

* A compact `G`-ENR is `TopComb.CompactGENR G`; `X^H/NH` is `TopComb.FixedOrbitSpace H X`, and
  `χ(X^H/NH)` is `TopComb.fixedOrbitEulerChar H X`. The Euler characteristic is defined by the ranks
  of integral Čech cohomology (`TopComb.Cech.eulerChar`); for Euclidean neighbourhood retracts Čech
  and singular cohomology agree (`eulerChar_eq_singular`).
* `U'(G)` is `TopComb.EulerClassGroup G`, with the class `u'(X) = EulerClassGroup.of X`, and
  `χ_c(X_(H)/G) = χ(GX^H/G, GX^{>H}/G)` is `TopComb.orbitTypeEulerChar X (OrbitType.mk H)`.
* `TopComb.ClosedOrbitType G` is the set of the conjugacy classes `(H)` of closed subgroups.
* `U(G)` is `TopComb.UniversalAdditiveGroup G`; `X⁺` is `X.plus`. The assumption
  `FiniteFixedOrbits G` holds for compact Lie groups
  (`TopComb.FiniteFixedOrbits.of_isFiniteDimRealLieGroup`).
* The class of a finite `G`-complex in `U'(G)` is `EulerClassGroup.ofComplex`. The group `U''(G)` of
  classes of finite `G`-complexes is identified with `U'(G)` by `complexes_surjective`.
-/

@[expose] public section

open TopComb TopologicalSpace

namespace TomDieck

universe u

/-- **Čech and singular cohomology**: the Euler characteristic of an ENR is the alternating sum of
the ranks of its singular cohomology groups. -/
theorem eulerChar_eq_singular {X : Type} [TopologicalSpace X] (h : IsENR X) :
    Cech.eulerChar X ∅ = ∑ᶠ j : ℕ, (-1) ^ j * (Module.finrank ℤ
      ((TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (Cech.intCoeff.{0}) j) : ℤ) :=
  h.eulerChar_eq_singular

section Group

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The group `U'(G)`** (p. 230): two compact `G`-ENRs have the same class in `U'(G)` if and only
if `χ(X^H/NH) = χ(Y^H/NH)` for all closed subgroups `H`; every element of `U'(G)` is a class;
disjoint union of representatives is the addition; and for some compact ENR `K` with trivial action,
`X × K` represents the additive inverse of `u'(X)`. -/
theorem group_classes :
    (∀ X Y : CompactGENR G, EulerClassGroup.of X = EulerClassGroup.of Y ↔ ∀ H : Subgroup G,
      IsClosed (H : Set G) → fixedOrbitEulerChar H X = fixedOrbitEulerChar H Y) ∧
    (∀ x : EulerClassGroup G, ∃ X : CompactGENR G, EulerClassGroup.of X = x) ∧
    (∀ X Y : CompactGENR G,
      EulerClassGroup.of X + EulerClassGroup.of Y = EulerClassGroup.of (X.sum hG.out Y)) ∧
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (hK : IsENR K),
      ∀ X : CompactGENR G, EulerClassGroup.of (X.prod hG.out (.trivial hG.out K hK)) =
        -EulerClassGroup.of X :=
  ⟨fun _ _ => EulerClassGroup.of_eq_of_iff, EulerClassGroup.of_surjective,
    EulerClassGroup.of_add_of, negComplex.space, inferInstance, isENR_negComplex.2,
    isENR_negComplex.1, fun X => (EulerClassGroup.neg_of X).symm⟩

/-- **The additive inverse** (p. 230): if `K` is a compact ENR with trivial `G`-action and Euler
characteristic `χ(K) = -1`, then `X × K` represents the additive inverse of `u'(X)`. -/
theorem group_inverse {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] (X : CompactGENR G) {K : Type}
    [TopologicalSpace K] [CompactSpace K] (hK : IsENR K) (hχ : Cech.eulerChar K ∅ = -1) :
    EulerClassGroup.of (X.prod hG.out (.trivial hG.out K hK)) = -EulerClassGroup.of X := by
  rw [EulerClassGroup.of_prod_trivial, hχ, neg_one_smul]

/-- **Proposition (1.12)(i)** (p. 230). `U'(G)` is the free abelian group with basis `u'(G/H)`,
where `H` runs through a complete set of conjugacy classes of closed subgroups of `G`. -/
theorem proposition_IV_1_12_i [IsTopologicalGroup G] :
    ∃ b : Module.Basis (ClosedOrbitType G) ℤ (EulerClassGroup G),
      ∀ (H : Subgroup G) (hH : IsClosed (H : Set G)),
        b (.mk H hH) = EulerClassGroup.of (.orbit hG.out H hH) :=
  ⟨EulerClassGroup.basis G, fun _ hH =>
    (EulerClassGroup.basis_apply _).trans (EulerClassGroup.of_orbit hH).symm⟩

/-- **Proposition (1.12)(ii)** (p. 230). For each compact `G`-ENR `X` the relation
`u'(X) = ∑_(H) χ_c(X_(H)/G) u'(G/H)` holds, where `χ_c(X_(H)/G) = χ(GX^H/G, GX^{>H}/G)`; only
finitely many terms are different from zero. -/
theorem proposition_IV_1_12_ii (X : CompactGENR G) :
    (Function.support fun o : ClosedOrbitType G => orbitTypeEulerChar X o.1).Finite ∧
      EulerClassGroup.of X = ∑ᶠ o : ClosedOrbitType G, orbitTypeEulerChar X o.1 •
        EulerClassGroup.of (.orbit hG.out o.1.out o.2) :=
  EulerClassGroup.of_eq_finsum X

/-- **The display in the proof of (1.12)** (p. 230): for a compact `G`-ENR `X` and a closed subgroup
`K`, `χ(X^K/NK) = ∑_(H) χ_c(X_(H)/G) |(G/H)^K/NK|`, the sum over the orbit types of `X`. -/
theorem display_IV_1_12 (X : CompactGENR G) {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    fixedOrbitEulerChar K X = ∑ o ∈ (X.isGENR.finite_range_orbitTypeOf hG.out).toFinset,
      orbitTypeEulerChar X o * fixedOrbitNumber K o :=
  X.isGENR.eulerChar_fixedOrbitSpace hG.out hK

/-- **`U''(G) → U'(G)` is surjective** (p. 230): every element of `U'(G)` is the class of a finite
`G`-complex. (By the definition of the classes the map is injective.) -/
theorem complexes_surjective (x : EulerClassGroup G) :
    ∃ Y : FiniteGComplex G, EulerClassGroup.ofComplex Y = x :=
  EulerClassGroup.exists_finiteGComplex x

variable [IsTopologicalGroup G] [T2Space G] [FiniteFixedOrbits G]

/-- **The isomorphism `ι`** (pp. 230–231): there is an isomorphism `ι` from the group of classes
onto `U(G)` with `ι(u''(Y)) = u(Y⁺)` for finite `G`-complexes `Y`. It satisfies `χ_H ι = χ''_H`, where
`χ''_H` is the homomorphism `u''(Y) ↦ χ(Y^H/NH)`. -/
theorem iota_isomorphism : ∃ ι : EulerClassGroup G ≃+ UniversalAdditiveGroup G,
    (∀ Y : FiniteGComplex G,
      ι (EulerClassGroup.ofComplex Y) = UniversalAdditiveGroup.of G Y.plus) ∧
    ∀ (H : Subgroup G) (hH : IsClosed (H : Set G)) (X : CompactGENR G),
      orbitEulerHom hH (ι (EulerClassGroup.of X)) = fixedOrbitEulerChar H X :=
  ⟨EulerClassGroup.universalEquiv G, EulerClassGroup.universalEquiv_ofComplex, fun _ hH _ =>
    EulerClassGroup.orbitEulerHom_universalEquiv hH _⟩

/-- **Proposition (1.13)** (p. 231), for the representatives which are finite `G`-complexes. The
cartesian product of finite `G`-complexes is compatible with the equivalence relation, and there is
exactly one biadditive multiplication `μ` on the group of classes with `μ(u'(X), u'(Y)) = u'(X × Y)`
for finite `G`-complexes `X`, `Y`. It is commutative, and `u'(pt)` is a unit. More generally, for a
compact `G`-ENR `X` the class `u'(X × Y)` depends only on `X` and on the class of the finite
`G`-complex `Y`. -/
theorem proposition_IV_1_13 :
    (∀ (X : CompactGENR G) (Y Y' : FiniteGComplex G),
      EulerClassGroup.ofComplex Y = EulerClassGroup.ofComplex Y' →
        EulerClassGroup.of (X.prod hG.out (.ofFiniteGComplex hG.out Y)) =
          EulerClassGroup.of (X.prod hG.out (.ofFiniteGComplex hG.out Y'))) ∧
    (∃! μ : EulerClassGroup G →+ EulerClassGroup G →+ EulerClassGroup G,
      ∀ X Y : FiniteGComplex G, μ (EulerClassGroup.ofComplex X) (EulerClassGroup.ofComplex Y) =
        EulerClassGroup.of ((CompactGENR.ofFiniteGComplex hG.out X).prod hG.out
          (.ofFiniteGComplex hG.out Y))) ∧
    (∀ x y : EulerClassGroup G,
      EulerClassGroup.mulHom G x y = EulerClassGroup.mulHom G y x) ∧
    ∀ y : EulerClassGroup G,
      EulerClassGroup.mulHom G (EulerClassGroup.of EulerClassGroup.point) y = y :=
  ⟨fun X _ _ h => EulerClassGroup.of_prod_congr X h,
    ⟨EulerClassGroup.mulHom G, EulerClassGroup.mulHom_ofComplex, EulerClassGroup.eq_mulHom⟩,
    EulerClassGroup.mulHom_comm, EulerClassGroup.point_mulHom⟩

/-- **Proposition (1.14)** (p. 231). Suppose `NH/H` is not finite. Then `[G/H]` is nilpotent: for
every element `x`, in particular for `x = 1` and for `x = [G/H]`, a power of the multiplication by
`[G/H]` annihilates `x`. The multiplication is the one of `proposition_IV_1_13`. -/
theorem proposition_IV_1_14 {H : Subgroup G} (hH : IsClosed (H : Set G))
    (hinf : ¬ Finite (NormalizerQuotient H)) (x : EulerClassGroup G) :
    ∃ k : ℕ, (EulerClassGroup.mulHom G (EulerClassGroup.of (.orbit hG.out H hH)))^[k] x = 0 :=
  EulerClassGroup.exists_iterate_mulHom_orbit_eq_zero hH (not_finite_iff_infinite.1 hinf) x

omit [IsTopologicalGroup G] [T2Space G] [FiniteFixedOrbits G] in
/-- **Proposition (1.14), for the powers `(G/H)ᵏ`** (p. 231). There is a number `N` such that for
every closed subgroup `H` with `NH/H` not finite and every `k > N` the class of the cartesian power
`(G/H)ᵏ`, with the diagonal action, is zero. -/
theorem proposition_IV_1_14_powers :
    ∃ N : ℕ, ∀ (H : Subgroup G) (hH : IsClosed (H : Set G)), ¬ Finite (NormalizerQuotient H) →
      ∀ k, N < k → EulerClassGroup.of (.orbitPow hG.out H hH k) = 0 := by
  obtain ⟨N, hN⟩ := EulerClassGroup.exists_forall_of_orbitPow_eq_zero (G := G)
  exact ⟨N, fun H hH h k hk => hN H hH (not_finite_iff_infinite.1 h) k hk⟩

end Group

/-- **Proposition (1.13)** (p. 231) for finite groups: `ι` carries the product induced by the
cartesian product of finite `G`-complexes to the product of the ring `U(G)` of (1.10). -/
theorem proposition_IV_1_13_finite {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [Finite G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] :
    ∃ ι : EulerClassGroup G ≃+ UniversalAdditiveGroup G,
      (∀ Y : FiniteGComplex G,
        ι (EulerClassGroup.ofComplex Y) = UniversalAdditiveGroup.of G Y.plus) ∧
      ∀ x y, ι (EulerClassGroup.mulHom G x y) = ι x * ι y :=
  ⟨EulerClassGroup.universalEquiv G, EulerClassGroup.universalEquiv_ofComplex,
    EulerClassGroup.universalEquiv_mulHom⟩

end TomDieck
