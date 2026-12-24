module

public import TopComb.AcyclicCat.QuotientTrisp

/-!
# Chapter 14: The canonical map from the quotient of the nerve to the nerve of the quotient

D. N. Kozlov, *Combinatorial Algebraic Topology*, Sections 14.3.1–14.3.3, pp. 250–253.

Let `ρ` be an action of a group `G` on a category `C`. The simplices of the nerve `Δ(C)` are the
chains `(m₁, …, mₜ)` of composable morphisms, `s : ComposableArrows C t`, and `chainArrow s i` is
the morphism `mᵢ₊₁`. A simplex of `Δ(C)/G = orbitSSet (nerveAction ρ)` is the orbit
`G(m₁, …, mₜ) = chainOrbit ρ s`. The canonical map is `λ = quotientNerveMap ρ`.

The simplices of the simplicial set `Δ(C)` include the chains with identities. The simplices of the
trisp `Δ(C)` are the chains without identities. For the trisps the canonical map is
`quotientGluingMap ρ`, and `proposition_14_11_trisp` and `theorem_14_14_trisp` are the statements
for the trisps.

**Notation.** `∂^• m` is the source and `∂_• m` the target of the morphism `m`. The composition
`x ∘ y` of the book for `∂_• x = ∂^• y` is `x ≫ y`.
-/

@[expose] public section

open CategoryTheory Opposite Simplicial TopComb TopComb.AcyclicCat

universe w v u

namespace CombinatorialAlgebraicTopology

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] (ρ : G →* End (Cat.of C))

/-- **Section 14.3.1** (p. 251). The canonical map is given by
`λ(G(n₁, …, nₜ)) = ([n₁], …, [nₜ])`. -/
theorem section_14_3_1 {t : ℕ} (s : ComposableArrows C t) (i : Fin t) :
    chainArrow (C := QuotientCat ρ) ((quotientNerveMap ρ).app (op ⦋t⦌) (chainOrbit ρ s)) i =
      Arrow.mk ((quotientπ ρ).map (chainArrow s i).hom) :=
  chainArrow_quotientNerveMap s i

/-- **Section 14.3.1** (p. 250). On the 0-skeletons the canonical map is an isomorphism. -/
theorem section_14_3_1_vertices :
    Function.Bijective ((quotientNerveMap ρ).app (op ⦋0⦌)) :=
  quotientNerveMap_bijective_zero ρ

/-- **Section 14.3.1** (p. 250). The canonical map is the unique map that is compatible with the
projections from `Δ(C)`; this is the universal property of `Δ(C)/G`. -/
theorem section_14_3_1_unique (f : orbitSSet (nerveAction ρ) ⟶ nerve (QuotientCat ρ)) :
    orbitsπ (nerveAction ρ) ≫ f = nerveQuotientπ ρ ↔ f = quotientNerveMap ρ := by
  have h : orbitsπ (nerveAction ρ) ≫ quotientNerveMap ρ = nerveQuotientπ ρ := orbitsπ_desc _ _ _
  refine ⟨fun hf => orbits_hom_ext (hf.trans h.symm), ?_⟩
  rintro rfl
  exact h

/-- **Proposition 14.11** (p. 251). The canonical map `λ : Δ(C)/G → Δ(C/G)` is surjective, for every
category `C` and every group `G`. -/
theorem proposition_14_11 (t : ℕ) : Function.Surjective ((quotientNerveMap ρ).app (op ⦋t⦌)) :=
  quotientNerveMap_surjective ρ t

/-- **Proposition 14.11** (p. 251), for the trisps. The canonical map of the trisps is surjective:
every chain of `C/G` without identities is the image of a chain of `C` without identities. -/
theorem proposition_14_11_trisp [IsAcyclicCat C] [IsAcyclicCat (QuotientCat ρ)] (t : ℕ) :
    Function.Surjective ((quotientGluingMap ρ).app (op ⦋t⦌ₛ)) :=
  quotientGluingMap_surjective ρ t

/-- **Condition (R)** (p. 251): if `∂_• x = ∂^• yₐ = ∂^• y_b` and `G(yₐ) = G(y_b)`, then
`G(x ∘ yₐ) = G(x ∘ y_b)`. -/
theorem condition_R : ConditionR ρ ↔ ∀ ⦃a b c d : C⦄ (x : a ⟶ b) (ya : b ⟶ c) (yb : b ⟶ d),
    (∃ g, actArrow ρ g (Arrow.mk ya) = Arrow.mk yb) →
      ∃ g, actArrow ρ g (Arrow.mk (x ≫ ya)) = Arrow.mk (x ≫ yb) := Iff.rfl

/-- The orbits of two morphisms are equal if and only if a group element maps one to the other. -/
theorem section_14_2_2_orbits (m n : Arrow C) :
    (Set.range fun g => actArrow ρ g m) = (Set.range fun g => actArrow ρ g n) ↔
      ∃ g, actArrow ρ g m = n := by
  constructor
  · intro h
    exact (Set.ext_iff.1 h n).2 ⟨1, actArrow_one ρ n⟩
  · intro h
    have h' : SameArrowOrbit ρ m n := h
    ext a
    exact ⟨fun ha => h'.symm.trans ha, fun ha => h'.trans ha⟩

/-- **Definition 14.12** (p. 251). An action is regular if it satisfies Condition (R), here in terms
of the orbits `G(m) = {g(m) | g ∈ G}`. -/
theorem definition_14_12 : ConditionR ρ ↔ ∀ ⦃a b c d : C⦄ (x : a ⟶ b) (ya : b ⟶ c) (yb : b ⟶ d),
    (Set.range fun g => actArrow ρ g (Arrow.mk ya)) =
        (Set.range fun g => actArrow ρ g (Arrow.mk yb)) →
      (Set.range fun g => actArrow ρ g (Arrow.mk (x ≫ ya))) =
        Set.range fun g => actArrow ρ g (Arrow.mk (x ≫ yb)) := by
  simp only [section_14_2_2_orbits]
  exact Iff.rfl

/-- **Proposition 14.13** (p. 252). An action satisfies Condition (R) if and only if the canonical
map is injective on the 1-skeletons. -/
theorem proposition_14_13 :
    ConditionR ρ ↔ ∀ t ≤ 1, Function.Injective ((quotientNerveMap ρ).app (op ⦋t⦌)) :=
  conditionR_iff_injective_of_le_one

/-- **Proposition 14.13** (p. 252), on the morphisms. An action satisfies Condition (R) if and only
if `[m] = G(m)` for all morphisms `m` of `C`. -/
theorem proposition_14_13_orbits :
    ConditionR ρ ↔ ∀ m n : Arrow C,
      Arrow.mk ((quotientπ ρ).map m.hom) = Arrow.mk ((quotientπ ρ).map n.hom) ↔
        ∃ g, actArrow ρ g m = n := by
  rw [conditionR_iff_injective, quotientNerveMap_injective_one_iff]
  constructor
  · exact fun h m n => ⟨fun hmn => h m.hom n.hom (quotientπ_map_eq_iff.1 hmn),
      fun hmn => quotientπ_map_eq_iff.2 (SameArrowOrbit.homRel (f := m.hom) (f' := n.hom) hmn)⟩
  · exact fun h a b a' b' f f' hf => (h (Arrow.mk f) (Arrow.mk f')).1 (quotientπ_map_eq_iff.2 hf)

/-- **Condition (C1)** (p. 252): let `t ≥ 2`, and let `(m₁, …, mₜ₋₁, mₐ)` and `(m₁, …, mₜ₋₁, m_b)`
be composable chains with `G(mₐ) = G(m_b)`. Then there is an element `g` of `G` with `g(mₐ) = m_b`
and `g(mᵢ) = mᵢ` for all `i ≤ t - 1`. Here `t = k + 1`. -/
theorem condition_C1 : ConditionC1 ρ ↔ ∀ k ≥ 1, ∀ s s' : ComposableArrows C (k + 1),
    (∀ i : Fin k, chainArrow s i.castSucc = chainArrow s' i.castSucc) →
      (∃ g, actArrow ρ g (chainArrow s (Fin.last k)) = chainArrow s' (Fin.last k)) →
        ∃ g, (∀ i : Fin k, actArrow ρ g (chainArrow s i.castSucc) = chainArrow s i.castSucc) ∧
          actArrow ρ g (chainArrow s (Fin.last k)) = chainArrow s' (Fin.last k) := Iff.rfl

/-- **Condition (C2)** (p. 252): the canonical map `λ : Δ(C)/G → Δ(C/G)` is injective. -/
theorem condition_C2 :
    ConditionC2 ρ ↔ ∀ t, Function.Injective ((quotientNerveMap ρ).app (op ⦋t⦌)) := Iff.rfl

/-- **Theorem 14.14** (p. 252). Conditions (C1) and (C2) are equivalent. -/
theorem theorem_14_14 : ConditionC1 ρ ↔ ConditionC2 ρ := conditionC1_iff_conditionC2 ρ

/-- **Theorem 14.14** (p. 252), for the trisps. Condition (C1) holds if and only if the canonical
map of the trisps is injective. -/
theorem theorem_14_14_trisp [IsAcyclicCat C] [IsAcyclicCat (QuotientCat ρ)] :
    ConditionC1 ρ ↔ ∀ t, Function.Injective ((quotientGluingMap ρ).app (op ⦋t⦌ₛ)) :=
  (conditionC1_iff_conditionC2 ρ).trans (quotientGluingMap_injective_iff ρ).symm

/-- **Condition (C)** (p. 253). The canonical map `λ` is an isomorphism if and only if Condition (C)
holds. -/
theorem condition_C : ConditionC1 ρ ↔ IsIso (quotientNerveMap ρ) :=
  (conditionC1_iff_conditionC2 ρ).trans isIso_quotientNerveMap_iff.symm

/-- **Condition (C)** (p. 253), for the spaces. If Condition (C) holds, then the orbit space of the
realization of `Δ(C)` is homeomorphic to the realization of `Δ(C/G)`. The homeomorphism maps the
orbit of a point `x` to the image of `x` under the map that is induced by the projection
`C ⥤ C/G`. -/
theorem condition_C_homeomorph (h : ConditionC1 ρ) :
    ∃ e : RealizationOrbits (nerveAction ρ) ≃ₜ |nerve (QuotientCat ρ)|,
      ∀ x : |nerve C|, e (Quotient.mk _ x) = SSet.toTop.map (nerveQuotientπ ρ) x :=
  ⟨quotientNerveHomeomorph ((conditionC1_iff_conditionC2 ρ).1 h),
    fun x => quotientNerveHomeomorph_mk _ x⟩

end CombinatorialAlgebraicTopology
