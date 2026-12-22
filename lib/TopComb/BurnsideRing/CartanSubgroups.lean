module

public import TopComb.Mackey.Hyperelementary
public import TopComb.BurnsideRing.ModuleBlocks
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Cartan subgroups and primes of the Burnside ring

T. tom Dieck, *Transformation Groups*, IV (10.18)–(10.20). We define the topological
notions and identify them for finite discrete groups. In this case the p-regular Cartan
subgroups are precisely the cyclic subgroups of order prime to p. Their conjugacy
classes correspond to the primes q(H,p) that can be detected by cyclic subgroups.
-/

@[expose] public section

noncomputable section

namespace TopComb.BurnsideRing

open MulAction
open scoped Pointwise

variable {G : Type*} [Group G] {p : ℕ}

/-- IV (10.18). A closed subgroup with finite Weyl group and a dense cyclic subgroup. -/
def IsCartanSubgroup [TopologicalSpace G] (S : Subgroup G) : Prop :=
  IsClosed (S : Set G) ∧ Finite S.WeylGroup ∧ ∃ g : S, Dense (Subgroup.zpowers g : Set S)

/-- A p-regular Cartan subgroup has component group of order prime to p. -/
def IsPRegularCartan [TopologicalSpace G] (p : ℕ) (S : Subgroup G) : Prop :=
  IsCartanSubgroup S ∧ ¬ p ∣ Nat.card (ConnectedComponents S)

/-- The algebraic condition for a regular Cartan subgroup of a finite group. -/
def IsFiniteRegularCartan (p : ℕ) (S : Subgroup G) : Prop :=
  IsCyclic S ∧ ¬ p ∣ Nat.card S

/-- The conjugacy classes of p-regular Cartan subgroups for finite G. -/
abbrev RegularCartanClass (G : Type*) [Group G] (p : ℕ) :=
  {o : OrbitType G // IsFiniteRegularCartan p o.out}

lemma isFiniteRegularCartan_congr {S T : Subgroup G} (h : S.IsConjugate T) :
    IsFiniteRegularCartan p S ↔ IsFiniteRegularCartan p T := by
  obtain ⟨g, rfl⟩ := Subgroup.isConjugate_iff.mp h
  have e : S ≃* (MulAut.conj g • S : Subgroup G) :=
    S.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
  rw [IsFiniteRegularCartan, IsFiniteRegularCartan, e.isCyclic, Nat.card_congr e.toEquiv]

variable [Finite G]

/-- For finite discrete groups a Cartan subgroup is precisely a cyclic subgroup. -/
theorem isCartanSubgroup_iff [TopologicalSpace G] [DiscreteTopology G] (S : Subgroup G) :
    IsCartanSubgroup S ↔ IsCyclic S := by
  have hc (g : S) : Dense (Subgroup.zpowers g : Set S) ↔ Subgroup.zpowers g = ⊤ := by
    rw [dense_iff_closure_eq, (Set.toFinite _).isClosed.closure_eq]
    change (Subgroup.zpowers g : Set S) = ((⊤ : Subgroup S) : Set S) ↔ _
    exact SetLike.coe_set_eq
  simp only [IsCartanSubgroup, (Set.toFinite (S : Set G)).isClosed, true_and,
    show Finite S.WeylGroup from inferInstance, hc, isCyclic_iff_exists_zpowers_eq_top]

theorem isPRegularCartan_iff [TopologicalSpace G] [DiscreteTopology G] (S : Subgroup G) :
    IsPRegularCartan p S ↔ IsFiniteRegularCartan p S := by
  have hi : Function.Injective (ConnectedComponents.mk : S → ConnectedComponents S) := by
    intro x y h
    have := ConnectedComponents.coe_eq_coe'.mp h
    rwa [connectedComponent_eq_singleton, Set.mem_singleton_iff] at this
  have e := Equiv.ofBijective _ ⟨hi, ConnectedComponents.surjective_coe⟩
  rw [IsPRegularCartan, IsFiniteRegularCartan, isCartanSubgroup_iff, Nat.card_congr e.symm]

/-- IV (10.19) in the finite case. -/
theorem finite_cartanClasses [TopologicalSpace G] :
    Set.Finite (OrbitType.mk '' {S : Subgroup G | IsCartanSubgroup S}) :=
  Set.toFinite _

omit [Finite G] in
lemma pResidual_eq_self_of_not_dvd_card {S : Subgroup G} (hS : ¬ p ∣ Nat.card S) :
    pResidual p S = S := by
  refine le_antisymm (pResidual_le _) fun x hx => mem_pResidual_of hx ?_
  exact fun h => hS (h.trans (Subgroup.orderOf_dvd_natCard S hx))

variable [Fact p.Prime]

/-- Two subgroups define the same prime at p precisely when their p-residuals are conjugate. -/
theorem primeIdeal_eq_iff_isConjugate_pResidual {H K : Subgroup G} :
    primeIdeal H p = primeIdeal K p ↔ (pResidual p H).IsConjugate (pResidual p K) := by
  constructor
  · intro h
    obtain ⟨D, hHD, hD, he, hDH⟩ := exists_defining (p := p) H
    obtain ⟨h₁, h₂⟩ := (primeIdeal_eq_iff hD K).mp (he.trans h)
    obtain ⟨g, hg⟩ := OrbitType.mk_le_mk_iff.mp h₂
    have hK := pResidual_eq_of_isSubconjugate hg (p := p)
      (by rw [OrbitType.mk_conj_smul]; exact h₁)
    rw [pResidual_conj, ← pResidual_eq_of_le hDH hHD] at hK
    exact Subgroup.isConjugate_symm ⟨g, hK⟩
  · intro h
    rw [← primeIdeal_pResidual H, ← primeIdeal_pResidual K]
    exact primeIdeal_eq_of_isConjugate h p

/-- The cyclic primes at p are indexed without repetitions by the regular Cartan classes. -/
theorem regularCartanClass_eq {i j : RegularCartanClass G p}
    (h : primeIdeal i.val.out p = primeIdeal j.val.out p) : i = j := by
  rw [primeIdeal_eq_iff_isConjugate_pResidual, pResidual_eq_self_of_not_dvd_card i.2.2,
    pResidual_eq_self_of_not_dvd_card j.2.2] at h
  exact Subtype.ext (by simpa only [OrbitType.mk_out] using OrbitType.mk_eq_mk_iff.mpr h)

/-- A prime can be defined by a cyclic subgroup if and only if its residual
subgroup is a p-regular Cartan subgroup. -/
theorem exists_zpowers_primeIdeal_iff (H : Subgroup G) :
    (∃ g : G, primeIdeal (Subgroup.zpowers g) p = primeIdeal H p) ↔
      IsFiniteRegularCartan p (pResidual p H) := by
  constructor
  · rintro ⟨g, hg⟩
    have hc : IsCyclic (Subgroup.zpowers g) :=
      (Subgroup.isCyclic_iff_exists_zpowers_eq _).mpr ⟨g, rfl⟩
    have := Subgroup.isCyclic_of_le (pResidual_le (p := p) (Subgroup.zpowers g))
    exact (isFiniteRegularCartan_congr (primeIdeal_eq_iff_isConjugate_pResidual.mp hg)).mp
      ⟨this, not_dvd_card_pResidual⟩
  · intro h
    obtain ⟨g, hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq _).mp h.1
    exact ⟨g, by rw [hg, primeIdeal_pResidual]⟩

end TopComb.BurnsideRing
