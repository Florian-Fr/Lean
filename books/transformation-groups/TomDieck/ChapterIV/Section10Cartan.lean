module

public import TopComb.BurnsideRing.CartanFiniteness
public import TopComb.BurnsideRing.CartanBundleSupport

/-!
# Chapter IV, Section 10, Cartan subgroups and equivariant K-theory

T. tom Dieck, *Transformation Groups*, pp. 242, 247–248, 291–292.
We use the split Grothendieck ring `TauCeti.repRing k G` of finite-dimensional
representations and its character map. Linearization of G-sets, IV (2.7)–(2.8),
gives the Burnside ring action in IV (10.20).

We prove IV (10.19) for all compact Lie groups by applying the slice theorem to
conjugation near each element. For IV (10.20) and
(10.21) the group is finite. The K-theory result is in degree zero on discrete
G-sets, with vector bundles as functors from the action groupoid to finite-dimensional
complex vector spaces. It also holds algebraically for any R(G)-module. The
statements for compact G-spaces are in `Section10Continuous` (finite groups) and `Section10KTheoryLie`
(compact Lie groups).
-/

@[expose] public section

open TopComb TopComb.BurnsideRing TauCeti MulAction
open scoped ContDiff Manifold

namespace TomDieck

section Linearization

variable {G : Type*} [Group G] [Finite G]

/-- **IV(2.7)** for finite groups. The complex permutation character of a Burnside
class comes from the corresponding rational virtual representation. -/
theorem display_IV_2_7 (x : BurnsideRing G) (g : G) :
    repRingCharacter ℂ G (linearization ℂ G x) g =
      (repRingCharacter ℚ G (linearization ℚ G x) g : ℂ) := by
  rw [character_linearization, character_linearization, Rat.cast_intCast]

/-- **IV(2.8)**. The homomorphism to the rational representation ring sends a
finite G-set to the class of the permutation representation on its points. -/
theorem display_IV_2_8 (S : Type*) [MulAction G S] [Finite S] :
    linearization ℚ G (classOf S) = permutationClass ℚ S :=
  linearization_classOf ℚ S

/-- **IV(2.22), Exercise 5**. Evaluating the character of χ_G at an element is
the mark at the cyclic subgroup it generates. -/
theorem exercise_IV_2_22_5 (x : BurnsideRing G) (g : G) :
    repRingCharacter ℂ G (linearization ℂ G x) g = (mark (Subgroup.zpowers g) x : ℂ) :=
  character_linearization ℂ x g

end Linearization

section Cartan

variable {G : Type*} [TopologicalSpace G] [Group G]

/-- **IV(10.18)** for finite groups. A Cartan subgroup is cyclic, and p-regularity
means that its order is prime to p. -/
theorem definition_IV_10_18 [Finite G] [DiscreteTopology G] (S : Subgroup G) (p : ℕ) :
    (IsCartanSubgroup S ↔ IsCyclic S) ∧
    (IsPRegularCartan p S ↔ IsCyclic S ∧ ¬ p ∣ Nat.card S) :=
  ⟨isCartanSubgroup_iff S, isPRegularCartan_iff S⟩

/-- **IV(10.19)**. The Cartan subgroups of a compact Lie group fall into
finitely many conjugacy classes. -/
theorem proposition_IV_10_19 [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    Set.Finite (OrbitType.mk '' {S : Subgroup G | IsCartanSubgroup S}) :=
  finite_cartanClasses_of_compactLie hG

/-- **IV(10.19)** for finite groups. -/
theorem proposition_IV_10_19_finite [Finite G] :
    Set.Finite (OrbitType.mk '' {S : Subgroup G | IsCartanSubgroup S}) :=
  finite_cartanClasses

/-- **IV(10.19)** for a compact locally connected group with central identity component. -/
theorem proposition_IV_10_19_central [IsTopologicalGroup G] [CompactSpace G]
    [LocallyConnectedSpace G] (hc : Subgroup.connectedComponentOfOne G ≤ Subgroup.center G) :
    Set.Finite (OrbitType.mk '' {S : Subgroup G | IsCartanSubgroup S}) :=
  (finite_cartanSubgroups_of_central hc).image _

/-- **IV(10.19)** for compact connected Lie groups. There is exactly one conjugacy
class, the class of maximal tori. -/
theorem proposition_IV_10_19_connected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [ChartedSpace H G] [LieGroup I ∞ G] [CompactSpace G] [ConnectedSpace G] :
    (∀ S : Subgroup G, IsCartanSubgroup S ↔ Lie.IsMaximalTorus S) ∧
    ∃ o : OrbitType G, OrbitType.mk '' {S : Subgroup G | IsCartanSubgroup S} = {o} :=
  ⟨isCartanSubgroup_iff_isMaximalTorus I, cartanClasses_eq_singleton I⟩

variable [Finite G] [DiscreteTopology G]

/-- **IV(10.20)** for finite groups. The representation ring localized at q(H,p)
is nonzero exactly when the p-residual H_p is a p-regular Cartan subgroup. -/
theorem proposition_IV_10_20 (H : Subgroup G) (p : ℕ) [Fact p.Prime] :
    Nontrivial (LocalizedModule (primeIdeal H p).primeCompl (repRing ℂ G)) ↔
      IsPRegularCartan p (pResidual p H) :=
  (nontrivial_localizedModule_repRing_iff ℂ H).trans (isPRegularCartan_iff _).symm

/-- **IV(10.20)** for finite groups, characteristic-zero primes. -/
theorem proposition_IV_10_20_zero (H : Subgroup G) :
    letI := primeIdeal_isPrime H (p := 0) (Or.inr rfl)
    Nontrivial (LocalizedModule (primeIdeal H 0).primeCompl (repRing ℂ G)) ↔
      IsCartanSubgroup H :=
  (nontrivial_localizedModule_repRing_zero_iff ℂ H).trans (isCartanSubgroup_iff H).symm

end Cartan

section Splitting

variable {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]

/-- **IV(10.21)** for modules over the representation ring of a finite group. -/
theorem corollary_IV_10_21_module (M : Type*) [AddCommGroup M] [Module (BurnsideRing G) M]
    [Module (repRing ℂ G) M] [IsScalarTower (BurnsideRing G) (repRing ℂ G) M] :
    Function.Bijective (pToCartan G p M) :=
  (cartanProductEquiv M ℂ p).bijective

/-- **IV(10.21)** in degree zero for finite groups on discrete G-sets. The canonical
maps to the localizations at p-regular Cartan classes form a ring isomorphism. -/
theorem corollary_IV_10_21 (X : Type*) [MulAction G X] :
    ∃ e : LocalizedModule (pSubmonoid G p) (DiscreteK ℂ G X) ≃+*
      ∀ i : RegularCartanClass G p,
        LocalizedModule (primeIdeal i.val.out p).primeCompl (DiscreteK ℂ G X),
      ∀ x i, e x i = pToMark _ i.val.out p x :=
  ⟨discreteKCartanEquiv ℂ G X p, discreteKCartanEquiv_apply ℂ G X⟩

/-- The splitting is natural under equivariant pullback. -/
theorem corollary_IV_10_21_natural {X Y : Type*} [MulAction G X] [MulAction G Y] (f : X →[G] Y)
    (x : LocalizedModule (pSubmonoid G p) (DiscreteK ℂ G Y)) (i : RegularCartanClass G p) :
    discreteKCartanEquiv ℂ G X p (LocalizedModule.map _ (pullKLinear ℂ f) x) i =
      LocalizedModule.map _ (pullKLinear ℂ f) (discreteKCartanEquiv ℂ G Y p x i) :=
  discreteKCartanEquiv_natural ℂ f x i

/-- A p-regular Cartan factor of a finite G-set is nonzero precisely if that
subgroup fixes a point. -/
theorem corollary_IV_10_21_factor (X : Type*) [MulAction G X] [Finite X]
    (i : RegularCartanClass G p) :
    Nontrivial (LocalizedModule (primeIdeal i.val.out p).primeCompl (DiscreteK ℂ G X)) ↔
      Nonempty (fixedPointsSet i.val.out X) := by
  rw [nontrivial_localizedModule_discreteK_iff, pResidual_eq_self_of_not_dvd_card i.2.2,
    and_iff_right i.2]

end Splitting

end TomDieck
