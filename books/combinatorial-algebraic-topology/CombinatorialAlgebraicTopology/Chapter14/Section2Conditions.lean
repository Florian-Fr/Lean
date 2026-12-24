module

public import TopComb.AcyclicCat.QuotientRestriction
public import TopComb.AcyclicCat.QuotientSubdivision

/-!
# Chapter 14: Condition (St) and quotients that are posets

D. N. Kozlov, *Combinatorial Algebraic Topology*, Sections 14.3.3 and 14.3.4, pp. 254–257.

**Direction.** `∂^• m` is the source and `∂_• m` the target of the morphism `m`. In the book a poset
is a category with an arrow `a → b` for `a > b`; here it has an arrow `x ⟶ y` for `x ≤ y`. So the
category given here by the poset `Bd P` is the category `(Bd P)^op` of the book. The category
`C_{≤ x}` of the morphisms with source `x` is `Under x`.
-/

@[expose] public section

open CategoryTheory Opposite Simplicial TopComb TopComb.AcyclicCat

universe w v u v' u'

namespace CombinatorialAlgebraicTopology

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] (ρ : G →* End (Cat.of C))

/-- **Condition (St)** (p. 254). There are sets `S m ⊆ G` for the morphisms `m` of `C`, where an
object is seen as its identity, such that for all `m`: (1) `S m ⊆ Stab(m)`; (2)
`S m ⊆ S (∂^• m) ⊆ S m'` for all `m'` with `∂_• m' = ∂^• m`; (3) `S (∂^• m)` acts transitively on
the set of all `g(m)` with `g ∈ Stab(∂^• m)`, that is, any two elements of this set are related by
an element of `S (∂^• m)`. -/
theorem condition_St : ConditionSt ρ ↔ ∃ S : Arrow C → Set G,
    (∀ m, S m ⊆ {g | actArrow ρ g m = m}) ∧
    (∀ m, S m ⊆ S (Arrow.mk (𝟙 m.left)) ∧
      ∀ m' : Arrow C, m'.right = m.left → S (Arrow.mk (𝟙 m.left)) ⊆ S m') ∧
    ∀ m : Arrow C, ∀ g g' : G, (act ρ g).obj m.left = m.left → (act ρ g').obj m.left = m.left →
      ∃ s ∈ S (Arrow.mk (𝟙 m.left)), actArrow ρ s (actArrow ρ g m) = actArrow ρ g' m := by
  refine exists_congr fun S => ⟨fun h => ?_, fun ⟨h₁, h₂, h₃⟩ => ?_⟩
  · exact ⟨h.subset_stabilizer, fun m => ⟨h.subset_left m, h.left_subset m⟩,
      fun m g g' hg hg' => h.exists_eq_of_mem m hg hg'⟩
  · refine ⟨h₁, fun m => (h₂ m).1, fun m => (h₂ m).2, fun m g hg => ?_⟩
    obtain ⟨s, hs, h⟩ := h₃ m 1 g (act_one_obj ρ _) hg
    exact ⟨s, hs, by rwa [actArrow_one] at h⟩

/-- **Proposition 14.16** (p. 254). Condition (St) implies Condition (C). -/
theorem proposition_14_16 (h : ConditionSt ρ) : ConditionC1 ρ ∧ ConditionC2 ρ :=
  ⟨h.conditionC1, h.conditionC2⟩

/-- **The strong Condition (St)** (p. 254), which is Condition (St) for the stabilizers
`S m = Stab(m)`, says that `Stab(∂_• m) ⊆ Stab(m)` for all morphisms `m`. -/
theorem strong_condition_St :
    StrongConditionSt ρ ↔ ∀ m : Arrow C, ∀ g : G, (act ρ g).obj m.right = m.right →
      actArrow ρ g m = m :=
  strongConditionSt_iff.trans (forall₂_congr fun _ _ => imp_congr_left mem_arrowStabilizer_id_iff)

/-- **The strong Condition (St)** (p. 254) implies Condition (St). -/
theorem strong_condition_St_implies (h : StrongConditionSt ρ) : ConditionSt ρ := h.conditionSt

/-- **Proposition 14.18 (1)** (pp. 254–255). Conditions (C) and (St) are inherited by the
restriction of a group action to a subcategory. The subcategory `D` with the restricted action is
given by an equivariant functor `F : D ⥤ C` that is injective on morphisms. -/
theorem proposition_14_18_1 {D : Type u'} [Category.{v'} D] (σ : G →* End (Cat.of D)) (F : D ⥤ C)
    (h : ∀ g, act σ g ⋙ F = F ⋙ act ρ g) (hF : Function.Injective F.mapArrow.obj) :
    (ConditionC1 ρ → ConditionC1 σ) ∧ (ConditionC2 ρ → ConditionC2 σ) ∧
      (ConditionSt ρ → ConditionSt σ) :=
  ⟨fun hρ => hρ.of_injective h hF, fun hρ => hρ.of_injective h hF, fun hρ => hρ.of_injective h hF⟩

/-- **Proposition 14.18 (1)** (pp. 254–255), for full subcategories. If a set of objects is mapped
into itself by the group, then Conditions (C) and (St) are inherited by the action on the full
subcategory with these objects. -/
theorem proposition_14_18_1_full (P : ObjectProperty C)
    (hP : ∀ (g : G) (x : C), P x → P ((act ρ g).obj x)) :
    (ConditionC1 ρ → ConditionC1 (restrictAction ρ P hP)) ∧
      (ConditionSt ρ → ConditionSt (restrictAction ρ P hP)) :=
  ⟨fun h => conditionC1_restrictAction h P hP, fun h => conditionSt_restrictAction h P hP⟩

/-- **Proposition 14.18 (2)** (p. 255). Let the sets `S m` satisfy the three properties in Condition
(St), let `x` be an object of `C`, and let `H` be a subgroup of `G` with `S x ⊆ H ⊆ Stab(x)`. Then
the action of `H` on `C_{≤ x}` satisfies Condition (St). -/
theorem proposition_14_18_2 {S : Arrow C → Set G} (hS : IsStFamily ρ S) (x : C) (H : Subgroup G)
    (hSH : S (Arrow.mk (𝟙 x)) ⊆ H) (hH : ∀ g ∈ H, (act ρ g).obj x = x) :
    ConditionSt (underAction ρ x H hH) :=
  ⟨_, hS.under hSH⟩

/-- **Proposition 14.18 (3)** (p. 255). The strong Condition (St) is inherited by subgroups. -/
theorem proposition_14_18_3 (h : StrongConditionSt ρ) (H : Subgroup G) :
    StrongConditionSt (ρ.comp H.subtype) := h.subgroup H

/-- **Condition (SR)** (p. 256): if `∂^• x = ∂^• y` and `G(∂_• x) = G(∂_• y)`, then
`G(x) = G(y)`. -/
theorem condition_SR : ConditionSR ρ ↔ ∀ ⦃a b c : C⦄ (x : a ⟶ b) (y : a ⟶ c),
    (∃ g, (act ρ g).obj b = c) → ∃ g, actArrow ρ g (Arrow.mk x) = Arrow.mk y := Iff.rfl

/-- **Proposition 14.21** (p. 256). Condition (SR) holds if and only if the action is regular and
`C/G` is a poset, that is, there is at most one morphism between any two objects of `C/G`. -/
theorem proposition_14_21 :
    ConditionSR ρ ↔ ConditionR ρ ∧ Quiver.IsThin (QuotientCat ρ) := conditionSR_iff ρ

/-- **Proposition 14.21** (p. 256), with an isomorphism to a poset. If the quotient is acyclic, for
example if `C` or `G` is finite, then Condition (SR) holds if and only if the action is regular and
the functor from `C/G` to the poset of its objects is an isomorphism. -/
theorem proposition_14_21_iso [IsAcyclicCat (QuotientCat ρ)] :
    ConditionSR ρ ↔ ConditionR ρ ∧ (toObjects (QuotientCat ρ)).IsIso := by
  rw [conditionSR_iff, isIso_toObjects_iff]

section Poset

variable {P : Type u} [PartialOrder P] (φ : G →* (P ≃o P))

/-- **Condition (SRP)** (p. 257): if `a ≥ b` and `a ≥ c`, and there is an element `g` of `G` with
`g(b) = c`, then there is an element `g'` of `G` with `g'(a) = a` and `g'(b) = c`. In other words,
for `a ≥ b` the stabilizer of `a` acts transitively on the elements of `G b` below `a`. -/
theorem condition_SRP :
    (ConditionSRP φ ↔ ∀ ⦃a b c : P⦄, a ≥ b → a ≥ c → (∃ g, φ g b = c) →
      ∃ g, φ g a = a ∧ φ g b = c) ∧
    (ConditionSRP φ ↔ ∀ ⦃a b : P⦄, a ≥ b → ∀ g g', a ≥ φ g b → a ≥ φ g' b →
      ∃ h, φ h a = a ∧ φ h (φ g b) = φ g' b) :=
  ⟨Iff.rfl, conditionSRP_iff_transitive⟩

/-- **Condition (SRP)** (p. 257) is Condition (SR) for a poset. -/
theorem condition_SRP_iff_SR : ConditionSR (orderAction φ) ↔ ConditionSRP φ :=
  conditionSR_orderAction_iff

/-- **Proposition 14.22** (p. 257), the action. An action on a poset induces an action on its
barycentric subdivision; the element `g` maps the chain `a₁ < ⋯ < aₜ` to `g(a₁) < ⋯ < g(aₜ)`. -/
theorem proposition_14_22_action (g : G) (s : Bd P) :
    ∃ h : (bdAction (orderAction φ) g s).dim = s.dim, ∀ i : Fin (s.dim + 1),
      (bdAction (orderAction φ) g s).simplex.obj (i.cast (congrArg (· + 1) h.symm)) =
        φ g (s.simplex.obj i) :=
  ⟨rfl, fun _ => rfl⟩

/-- **Proposition 14.22** (p. 257), the poset. Let a group `G` act on a poset `P`, and let `P` or
`G` be finite. Then `(Bd P)/G` is a poset: the functor from the acyclic category `(Bd P)/G` to the
poset of its objects is an isomorphism. -/
theorem proposition_14_22_poset (h : Finite P ∨ Finite G) :
    IsAcyclicCat (QuotientCat (orderAction (bdAction (orderAction φ)))) ∧
      (toObjects (QuotientCat (orderAction (bdAction (orderAction φ))))).IsIso := by
  have hρ : HasAntichainOrbits (orderAction φ) := by
    obtain _ | _ := h
    exacts [.of_finite_objects, .of_finite_group]
  exact ⟨inferInstance, isIso_toObjects_iff.2 (isThin_quotientCat_bdAction hρ)⟩

/-- **Proposition 14.22** (p. 257), the nerves. The canonical map
`Δ(Bd P)/G → Δ((Bd P)/G)` is an isomorphism. -/
theorem proposition_14_22 :
    IsIso (quotientNerveMap (orderAction (bdAction (orderAction φ)))) :=
  isIso_quotientNerveMap_iff.2 (conditionC2_simplexPosetAction (nerveAction (orderAction φ)))

/-- **Proposition 14.22** (p. 257), the conditions in the proof. The action on the barycentric
subdivision satisfies the strong Condition (St), for the arrows `x ⟶ y` with `x ≤ y`, and, if `P` or
`G` is finite, Condition (SRP). -/
theorem proposition_14_22_conditions :
    StrongConditionSt (orderAction (bdAction (orderAction φ))) ∧
      (Finite P ∨ Finite G → ConditionSRP (bdAction (orderAction φ))) := by
  refine ⟨strongConditionSt_simplexPosetAction _, fun h => ?_⟩
  have hρ : HasAntichainOrbits (orderAction φ) := by
    obtain _ | _ := h
    exacts [.of_finite_objects, .of_finite_group]
  exact conditionSRP_bdAction hρ

end Poset

/-- **Proposition 14.22** (p. 257), for acyclic categories. Let a group `G` act on an acyclic
category `C` with finitely many objects, or let `G` be finite. Then `(Bd C)/G` is a poset, and the
canonical map `Δ(Bd C)/G → Δ((Bd C)/G)` is an isomorphism. -/
theorem proposition_14_22_acyclic [IsAcyclicCat C] (h : Finite C ∨ Finite G) :
    (toObjects (QuotientCat (orderAction (bdAction ρ)))).IsIso ∧
      IsIso (quotientNerveMap (orderAction (bdAction ρ))) := by
  have hρ : HasAntichainOrbits ρ := by
    obtain _ | _ := h
    exacts [.of_finite_objects, .of_finite_group]
  exact ⟨isIso_toObjects_iff.2 (isThin_quotientCat_bdAction hρ),
    isIso_quotientNerveMap_iff.2 (conditionC2_simplexPosetAction (nerveAction ρ))⟩

end CombinatorialAlgebraicTopology
