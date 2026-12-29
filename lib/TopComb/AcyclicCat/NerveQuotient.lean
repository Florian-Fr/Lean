module

public import TopComb.AcyclicCat.FixedCategory
public import TopComb.AcyclicCat.QuotientBooleanLattice
public import TopComb.AcyclicCat.QuotientInvariants
public import TopComb.AcyclicCat.QuotientRestriction

/-!
# Group actions on posets and on acyclic categories

E. Babson and D. N. Kozlov, *Group actions on posets*, arXiv:math/0310055.

Let a group `G` act on a category `K`, and let `K/G` be the colimit of the action in the category of
categories. The nerve of the projection induces the canonical map `λ : Δ(K)/G ⟶ Δ(K/G)`
(`TopComb.AcyclicCat.quotientNerveMap`). In the paper a category is *loopfree* if it has no
isomorphisms and no endomorphisms except for the identities; this is
`TopComb.AcyclicCat.IsAcyclicCat`. A partially ordered set is a category with at most one arrow
between any two objects.

* `TopComb.AcyclicCat.conditionC1At_iff_injective` (Theorem 3.4): for each `t ≥ 2`, Condition
  `(C_t)` holds if and only if `λ` is injective on the simplices of dimension at most `t`.
* `TopComb.AcyclicCat.isIso_quotientNerveMap_iff_conditionC1` (Theorem 3.4): `λ` is an isomorphism
  if and only if Condition `(C_t)` holds for all `t ≥ 2`.
* `TopComb.AcyclicCat.conditionSR_iff_isAcyclicCat` (Proposition 3.13): for a loopfree category,
  Condition (SR) holds if and only if the action is regular and `K/G` is a partially ordered set.
* `TopComb.AcyclicCat.conditionSt_dual_bdAction` (Proposition 3.14): the action on the barycentric
  subdivision satisfies Condition (S), for the arrows from larger to smaller chains.
* `TopComb.AcyclicCat.finrank_homology_nerve_quotientCat` (Proposition 4.1),
  `TopComb.AcyclicCat.card_mul_trispEulerChar_orbitSSet_nerve` (Proposition 4.2),
  `TopComb.AcyclicCat.card_mul_nerveMoebius_quotientCat` (Proposition 4.4): Betti numbers, Euler
  characteristic and Möbius function of the quotient.
-/

@[expose] public section

open CategoryTheory Opposite Simplicial SSet

universe u v w v'

namespace TopComb.AcyclicCat

variable {C : Type u} [Category.{v} C] {G : Type w} [Group G] {ρ : G →* End (Cat.of C)}

/-! ### The conditions on chains -/

/-- The chain `(m₁, …, mₙ)` with the identity of its first object in front. -/
def idCons {n : ℕ} (s : ComposableArrows C n) : ComposableArrows C (n + 1) :=
  s.precomp (𝟙 s.left)

theorem chainArrow_idCons_zero {n : ℕ} (s : ComposableArrows C n) :
    chainArrow (idCons s) 0 = Arrow.mk (𝟙 s.left) := rfl

theorem chainArrow_idCons_succ {n : ℕ} (s : ComposableArrows C n) (i : Fin n) :
    chainArrow (idCons s) i.succ = chainArrow s i := rfl

/-- Condition `(C_{t+1})` implies Condition `(C_t)`: put an identity in front of the chains. -/
theorem ConditionC1At.of_succ {k : ℕ} (h : ConditionC1At ρ (k + 1)) : ConditionC1At ρ k := by
  cases k with
  | zero => exact conditionC1At_zero ρ
  | succ k =>
    intro s s' hs hl
    have h0 : ∀ i : Fin (k + 2),
        chainArrow (idCons s) i.castSucc = chainArrow (idCons s') i.castSucc := fun i => by
      induction i using Fin.cases with
      | zero => exact congrArg (fun a : Arrow C => Arrow.mk (𝟙 a.left)) (hs 0)
      | succ i => exact hs i
    obtain ⟨g, h1, h2⟩ := h (idCons s) (idCons s') h0 hl
    exact ⟨g, fun i => h1 i.succ, h2⟩

theorem ConditionC1At.of_le {k l : ℕ} (h : ConditionC1At ρ l) (hkl : k ≤ l) :
    ConditionC1At ρ k := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ l _ ih => exact ih h.of_succ

variable (ρ) in
/-- **The conditions `(C_t)` and the canonical map**: E. Babson and D. N. Kozlov, *Group actions on
posets*, Theorem 3.4 (arXiv:math/0310055). For each `t = k + 1 ≥ 2`, Condition `(C_t)` holds if and
only if the canonical map `λ : Δ(K)/G ⟶ Δ(K/G)` is injective on the `t`-skeleton, that is, on the
simplices of dimension at most `t`. -/
theorem conditionC1At_iff_injective {k : ℕ} (hk : 1 ≤ k) : ConditionC1At ρ k ↔
    ∀ n ≤ k + 1, Function.Injective ((quotientNerveMap ρ).app (op ⦋n⦌)) := by
  refine ⟨fun h n hn => ?_, fun h => conditionC1At_of_injective (h (k + 1) le_rfl)⟩
  cases n with
  | zero => exact (quotientNerveMap_bijective_zero ρ).1
  | succ n =>
    exact quotientNerveMap_injective_of_conditionC1At (h.of_le hk).conditionR fun l hl =>
      h.of_le (hl.trans (Nat.le_of_succ_le_succ hn))

/-- **The nerve and the quotient**: E. Babson and D. N. Kozlov, *Group actions on posets*, Theorem
3.4, last clause (arXiv:math/0310055). The canonical map `λ : Δ(K)/G ⟶ Δ(K/G)` is an isomorphism if
and only if Condition `(C_t)` holds for all `t ≥ 2`. -/
theorem isIso_quotientNerveMap_iff_conditionC1 :
    IsIso (quotientNerveMap ρ) ↔ ConditionC1 ρ :=
  isIso_quotientNerveMap_iff.trans (conditionC1_iff_conditionC2 ρ).symm

/-! ### Quotients that are partially ordered sets -/

/-- With Condition (SR) the orbits of the objects are antichains. -/
theorem ConditionSR.hasAntichainOrbits (h : ConditionSR ρ) : HasAntichainOrbits ρ := by
  intro g x f
  obtain ⟨g', hg⟩ := h (𝟙 x) f ⟨g, rfl⟩
  have h1 : (act ρ g').obj x = x := congrArg (fun a : Arrow C => a.left) hg
  have h2 : (act ρ g').obj x = (act ρ g).obj x := congrArg (fun a : Arrow C => a.right) hg
  exact h2.symm.trans h1

/-- **Quotients that are partially ordered sets**: E. Babson and D. N. Kozlov, *Group actions on
posets*, Proposition 3.13 (arXiv:math/0310055). Let `G` act on a loopfree category `K`. Condition
(SR) holds if and only if the action is regular and `K/G` is a partially ordered set, that is, a
loopfree category with at most one arrow between any two objects. -/
theorem conditionSR_iff_isAcyclicCat [IsAcyclicCat C] : ConditionSR ρ ↔
    ConditionR ρ ∧ IsAcyclicCat (QuotientCat ρ) ∧ Quiver.IsThin (QuotientCat ρ) :=
  ⟨fun h => ⟨h.conditionR, isAcyclicCat_quotientCat_iff.2 h.hasAntichainOrbits,
    ((conditionSR_iff ρ).1 h).2⟩, fun h => (conditionSR_iff ρ).2 ⟨h.1, h.2.2⟩⟩

variable (ρ) in
/-- **Barycentric subdivisions**: E. Babson and D. N. Kozlov, *Group actions on posets*, Proposition
3.14 (arXiv:math/0310055). The action on the barycentric subdivision satisfies Condition (S). Here
the arrows go from a chain to its subchains, as in the paper, and all sets in the condition can be
chosen as `{1}`, since a group element that fixes a chain also fixes its subchains. For the arrows
in the other direction the action satisfies the strong Condition (S), see
`TopComb.AcyclicCat.strongConditionSt_simplexPosetAction`. -/
theorem conditionSt_dual_bdAction : ConditionSt (orderAction (dualOrderAction (bdAction ρ))) := by
  refine ⟨fun _ => {1}, ⟨fun m g hg => ?_, fun _ => subset_rfl, fun _ _ _ => subset_rfl,
    fun m g hg => ⟨1, rfl, ?_⟩⟩⟩
  · obtain rfl : g = 1 := hg
    exact one_mem _
  · have h1 : bdAction ρ g m.right.ofDual = m.right.ofDual :=
      simplexPosetAction_eq_of_le (OrderDual.ofDual_le_ofDual.2 (leOfHom m.hom)) hg
    rw [actArrow_one]
    exact (Arrow.ext hg h1 (Subsingleton.elim _ _)).symm

/-- The canonical map for the action on the barycentric subdivision, with the arrows from a chain to
its subchains, is an isomorphism. -/
theorem isIso_quotientNerveMap_dual_bdAction :
    IsIso (quotientNerveMap (orderAction (dualOrderAction (bdAction ρ)))) :=
  isIso_quotientNerveMap_iff.2 (conditionSt_dual_bdAction ρ).conditionC2

/-! ### Homology, Euler characteristic and Möbius function -/

/-- **Betti numbers of the quotient**: E. Babson and D. N. Kozlov, *Group actions on posets*,
Proposition 4.1 (arXiv:math/0310055). Let a finite group `G` act on a category `K` such that
Condition (C) holds, and let `k` be a field in which the order of `G` is invertible. If the homology
of `Δ(K)` in degree `n` is finite-dimensional, then the dimension of the homology of `Δ(K/G)` is the
multiplicity `|G|⁻¹ ∑ χ(g)` of the trivial character in the character `χ` of `G` on the homology of
`Δ(K)`. The homology is finite-dimensional if `Δ(K)` has finitely many nondegenerate simplices and
the coefficients are finite-dimensional. -/
theorem finrank_homology_nerve_quotientCat {k : Type v'} [Field k] [Fintype G]
    (A : ModuleCat.{max u v v'} k) (n : ℕ) (h : ConditionC1 ρ) (hG : (Nat.card G : k) ≠ 0)
    [Module.Finite k ((nerve C).homology A n : ModuleCat.{max u v v'} k)] :
    (Module.finrank k ((nerve (QuotientCat ρ)).homology A n : ModuleCat.{max u v v'} k) : k) =
      (Nat.card G : k)⁻¹ * ∑ g : G, (ssetHomologyRep (nerveAction ρ) A n).character g := by
  rw [← finrank_homology_orbitSSet (nerveAction ρ) A n hG]
  let e := (SSet.homologyFunctor A n).mapIso
    (quotientNerveIso ((conditionC1_iff_conditionC2 ρ).1 h))
  exact congrArg _ e.toLinearEquiv.finrank_eq.symm

/-- The homology of `Δ(K/G)` is the invariant part of the homology of `Δ(K)`, if Condition (C) holds
and the order of the finite group `G` is invertible in the ring of the coefficients. -/
theorem nonempty_homology_nerve_quotientCat_equiv {k : Type v'} [CommRing k] [Finite G]
    (A : ModuleCat.{max u v v'} k) (n : ℕ) (h : ConditionC1 ρ) (hG : IsUnit (Nat.card G : k)) :
    Nonempty ((ssetHomologyRep (nerveAction ρ) A n).invariants ≃ₗ[k]
      ((nerve (QuotientCat ρ)).homology A n : ModuleCat.{max u v v'} k)) :=
  ⟨(quotientHomologyEquiv (nerveAction ρ) A n hG).trans
    ((SSet.homologyFunctor A n).mapIso
      (quotientNerveIso ((conditionC1_iff_conditionC2 ρ).1 h))).toLinearEquiv⟩

variable (ρ) in
/-- **The Euler characteristic of the quotient**: E. Babson and D. N. Kozlov, *Group actions on
posets*, Proposition 4.2 (arXiv:math/0310055). Let a finite group `G` act on a finite loopfree
category `K`. Then `|G| χ(Δ(K)/G) = ∑ χ(Δ(K_g))`, where `K_g` is the subcategory of the objects and
arrows that are fixed by `g`. -/
theorem card_mul_trispEulerChar_orbitSSet_nerve [IsAcyclicCat C] [Finite C]
    [∀ x y : C, Finite (x ⟶ y)] [Fintype G] :
    (Nat.card G : ℤ) * trispEulerChar (orbitSSet (nerveAction ρ)) =
      ∑ g : G, trispEulerChar (nerve (FixedCat (act ρ g))) := by
  have := finite_nerve_of_isAcyclicCat C
  rw [card_mul_trispEulerChar_orbitSSet]
  exact Finset.sum_congr rfl fun g _ => (trispEulerChar_eq_of_iso (fixedNerveIso (act ρ g))).symm

/-- **The Möbius function of a category** whose nerve has finitely many nondegenerate simplices: the
reduced Euler characteristic of the nerve; E. Babson and D. N. Kozlov, *Group actions on posets*,
Definition 4.3 (arXiv:math/0310055). -/
noncomputable def nerveMoebius (K : Type u) [Category.{v} K] : ℤ := reducedTrispEulerChar (nerve K)

/-- Let `K` be obtained from a finite loopfree category by deleting an initial object `s` and a
terminal object `t ≠ s`. The Möbius function of `K` is the value at the arrow `s ⟶ t` of the inverse
of the function `ζ` in the incidence algebra, which is given by the recursion
`TopComb.AcyclicCat.moebius_eq_neg_sum`. -/
theorem nerveMoebius_deletion [IsAcyclicCat C] [Finite C] [∀ x y : C, Finite (x ⟶ y)] {s t : C}
    (hs : Limits.IsInitial s) (ht : Limits.IsTerminal t) (hst : s ≠ t) :
    nerveMoebius (Deletion C {s, t}) = moebius ℤ C (ht.from s) :=
  (moebius_eq_reducedTrispEulerChar hs ht hst).symm

/-- **The Möbius function of the quotient**: E. Babson and D. N. Kozlov, *Group actions on posets*,
Proposition 4.4 (arXiv:math/0310055). Let a finite group `G` act on a finite loopfree category `K`
such that Condition (C) holds. Then `|G| μ(K/G) = ∑ μ(K_g)`. -/
theorem card_mul_nerveMoebius_quotientCat [IsAcyclicCat C] [Finite C]
    [∀ x y : C, Finite (x ⟶ y)] [Fintype G] (h : ConditionC1 ρ) :
    (Nat.card G : ℤ) * nerveMoebius (QuotientCat ρ) =
      ∑ g : G, nerveMoebius (FixedCat (act ρ g)) := by
  have h1 := card_mul_trispEulerChar_orbitSSet_nerve ρ
  rw [trispEulerChar_eq_of_iso (quotientNerveIso ((conditionC1_iff_conditionC2 ρ).1 h)),
    Nat.card_eq_fintype_card] at h1
  simp only [nerveMoebius, reducedTrispEulerChar, Finset.sum_sub_distrib, mul_sub, h1,
    Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]

end TopComb.AcyclicCat
