module

public import TopComb.EquivariantHomotopy.StableStemSplittingLie.StableOrbitCategoryLie

/-!
# Chapter IV, Section 8: the induction category of a compact Lie group and stable maps

T. tom Dieck, *Transformation Groups*, IV (8.1)–(8.3), pp. 271–273, and (8.14), Exercise 3, p. 278,
for compact Lie groups `G`.

`TopComb.RetractSpans G` is the induction category `Ω(G)`: the objects are the homogeneous spaces
`G/H` of the closed subgroups `H`, and the morphisms from `G/H` to `G/K` are the elements of
`U(G; G/H × G/K)`. The composition is defined as in (8.3), and it is given on representatives by the
pullback of (8.2).

**Exercise 3.** `TopComb.LieStableOrbits G` is the category with the objects `G/H` and with the
elements of `ω₀ᴳ((G/H)⁺; (G/K)⁺)` as morphisms. The functor from the induction category is the
identity on objects and surjective on morphisms. It is not injective on morphisms in general: a
diagram `G/H ← G/L → G/K` is mapped to zero if the `H`-map `H/L → G/K` belongs to a subgroup `L` of
`H` with infinite `N_H L/L`. For a finite group the functor is an isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory MulAction TopComb TopComb.RetractClassGroupOver

namespace TomDieck

attribute [local instance] finiteFixedOrbits_of_fact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **IV(8.1)** (p. 271) **for compact Lie groups**: the composition
`U(G; G/H₁ × G/H₂) × U(G; G/H₂ × G/H₃) → U(G; G/H₁ × G/H₃)` is bilinear. -/
theorem display_IV_8_1_lie (H₁ H₂ H₃ : RetractSpans G) :
    (∀ (a a' : H₁ ⟶ H₂) (b : H₂ ⟶ H₃), (a + a') ≫ b = a ≫ b + a' ≫ b) ∧
      ∀ (a : H₁ ⟶ H₂) (b b' : H₂ ⟶ H₃), a ≫ (b + b') = a ≫ b + a ≫ b' :=
  ⟨fun a a' b ↦ Preadditive.add_comp _ _ _ a a' b, fun a b b' ↦ Preadditive.comp_add _ _ _ a b b'⟩

/-- **IV(8.2)** (p. 271) **for compact Lie groups**: the composite of the morphisms which are
represented by `(α, β₁) : A → G/H₁ × G/H₂` and `(β₂, γ) : B → G/H₂ × G/H₃` is represented by the
pullback `A ×_{G/H₂} B → G/H₁ × G/H₃`. -/
theorem display_IV_8_2_lie (H₁ H₂ H₃ : RetractSpans G)
    (A : CompactGENROver (orbitProduct H₁.subgroup.toSubgroup (cosetSpace H₂.subgroup.toSubgroup)))
    (B : CompactGENROver (orbitProduct H₂.subgroup.toSubgroup
      (cosetSpace H₃.subgroup.toSubgroup))) :
    (show H₁ ⟶ H₂ from of A) ≫ (show H₂ ⟶ H₃ from of B) =
      (show H₁ ⟶ H₃ from of (A.spanPullback H₂.subgroup.isClosed_toSubgroup B)) :=
  spanComp_of H₂.subgroup.isClosed_toSubgroup A B

/-- **IV(8.3)** (p. 272) **for compact Lie groups**: the composition is the composite of the
isomorphisms `U(G; G/H₁ × G/H₂) ≅ U(H₂; G/H₁)` and `U(G; G/H₂ × G/H₃) ≅ U(H₂; G/H₃)`, of the product
with values in `U(H₂; G/H₁ × G/H₃)`, of the induction to `U(G; G ×_{H₂} (G/H₁ × G/H₃))` and of the
homomorphism induced by the projection to `G/H₁ × G/H₃`. -/
theorem display_IV_8_3_lie (H₁ H₂ H₃ : RetractSpans G)
    (a : RetractSpans.Spans H₁.subgroup H₂.subgroup)
    (b : RetractSpans.Spans H₂.subgroup H₃.subgroup) :
    (show H₁ ⟶ H₂ from a) ≫ (show H₂ ⟶ H₃ from b) = (show H₁ ⟶ H₃ from
      map (pairAction H₂.subgroup.toSubgroup H₁.subgroup.toSubgroup
        (cosetSpace H₃.subgroup.toSubgroup)) (induceEquiv _ H₂.subgroup.isClosed_toSubgroup (diagMul
          (sliceEquiv (cosetSpace H₁.subgroup.toSubgroup) H₂.subgroup.isClosed_toSubgroup
            (map (orbitProduct.swap H₁.subgroup.toSubgroup H₂.subgroup.toSubgroup) a))
          (sliceEquiv (cosetSpace H₃.subgroup.toSubgroup) H₂.subgroup.isClosed_toSubgroup b)))) :=
  (RetractSpans.comp_def (H := H₁) (K := H₂) (J := H₃) a b).trans (by rw [spanComp])

/-- **IV(8.14), Exercise 3, for compact Lie groups** (p. 278): the category with the objects `G/H`
and the morphisms `ω₀ᴳ((G/H)⁺; (G/K)⁺)` is a quotient category of the induction category `Ω(G)`:
the functor `Q = TopComb.RetractSpans.toStable G : Ω(G) ⥤ TopComb.LieStableOrbits G` is additive,
the identity on objects and surjective on morphisms. For `u ∈ U(G; G/H × G/K)` the value of the
stable map `Q(u)` at the coset `eH` is the image of `u` under
`U(G; G/H × G/K) ≅ U(H; G/K) → ω₀ᴴ((G/K)⁺)`, where the second homomorphism maps the class of
`f : H/L → G/K` to the element `x(f)` of II(8.13), Exercise 7. -/
theorem exercise_IV_8_14_3_lie : (RetractSpans.toStable G).Additive ∧
    (∀ H, ((RetractSpans.toStable G).obj H).subgroup = H.subgroup) ∧
    (∀ H K : RetractSpans G,
      Function.Surjective ((RetractSpans.toStable G).map : (H ⟶ K) → _)) ∧
    ∀ (H K : RetractSpans G) (u : RetractSpans.Spans H.subgroup K.subgroup),
      LiePlusClasses.evaluation H.subgroup.toSubgroup ((1 : G) : G ⧸ H.subgroup.toSubgroup)
        smul_unitCoset (show LieStableOrbits.StableMaps H.subgroup K.subgroup from
          (RetractSpans.toStable G).map (show H ⟶ K from u)) =
        toLieClasses (GSpaceCat.res (subgroupInclusionHom H.subgroup.toSubgroup)
          (cosetSpace K.subgroup.toSubgroup)) (sliceEquiv (cosetSpace K.subgroup.toSubgroup)
            H.subgroup.isClosed_toSubgroup u) :=
  ⟨inferInstance, fun _ ↦ rfl, fun _ _ ↦ Functor.map_surjective _,
    fun H K ↦ RetractSpans.evaluation_stableMap H.subgroup K.subgroup⟩

/-- **IV(8.14), Exercise 3, the congruence**: a morphism `u ∈ U(G; G/H × G/K)` of the induction
category is mapped to zero if and only if the coordinates of its image in `U(H; G/K)` with respect
to the classes of the `H`-maps `H/L → G/K` with finite `N_H L/L` are zero. -/
theorem exercise_IV_8_14_3_kernel_lie {H K : RetractSpans G} (u : H ⟶ K) :
    (RetractSpans.toStable G).map u = 0 ↔ ∀ c : ComponentClass H.subgroup.toSubgroup
      (GSpaceCat.res (subgroupInclusionHom H.subgroup.toSubgroup)
        (cosetSpace K.subgroup.toSubgroup)), c.orbitType.HasFiniteWeylGroup →
          (basis _).repr (sliceEquiv (cosetSpace K.subgroup.toSubgroup)
            H.subgroup.isClosed_toSubgroup u) c = 0 :=
  RetractSpans.toStable_map_eq_zero_iff u

/-- **IV(8.14), Exercise 3, for finite groups**: the functor is bijective on morphisms. -/
theorem exercise_IV_8_14_3_finite_lie [Finite G] (H K : RetractSpans G) :
    Function.Bijective ((RetractSpans.toStable G).map : (H ⟶ K) → _) :=
  RetractSpans.bijective_toStable_map_of_finite H K

end TomDieck
