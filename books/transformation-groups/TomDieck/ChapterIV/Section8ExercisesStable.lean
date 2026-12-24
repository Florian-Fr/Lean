module

public import TopComb.Mackey.StableOrbits.AssociatedBundles
public import TopComb.Mackey.StableOrbits.StableOrbitCategory

/-!
# Chapter IV, Section 8, Exercises 3 and 7

T. tom Dieck, *Transformation Groups*, IV (8.14), pp. 278–279, for finite groups `G`.

**Exercise 3.** `TopComb.StableOrbits G` is the category with the objects `G/H` and with the groups
`ω₀ᴳ((G/H)⁺; (G/K)⁺)` as groups of morphisms, and `TopComb.OrbitSpans G` is the induction category
`Ω(G)` on the objects `G/H`. For a finite group `G` the functor from the induction category is
bijective on morphisms, so that the category of orbits and stable maps is isomorphic to the
induction category.

**Exercise 7.** `TopComb.GlobalMackey.GlobalGroup` is the category `Ω` of Exercise 5 for finite
groups. For a finite `(G, H)`-set `E` with free right action the bundle `E ×_H V → E/H` is
`TopComb.BisetSections.assocBundle`, and the transfer `K_G(E/H) → R(G)` of the finite covering
`E/H → Point` is the direct image of bundles, that is, the representation of `G` on the space of
sections, `TopComb.EquivariantVectorBundle.pointTransfer`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MulAction TauCeti TopComb TopComb.BurnsideRing TopComb.BurnsideOver
  TopComb.GlobalMackey TopComb.StableClasses TopComb.BisetSections

namespace TomDieck

universe w

/-! ### Exercise 3 -/

section Exercise3

attribute [local instance] StableGSet.discreteTopology StableGSet.isDiscrete

variable (G : Type) [Group G] [Finite G]

/-- **IV(8.14), Exercise 3**: for a finite group `G`, the category with the objects `G/H` and the
morphisms `ω₀ᴳ((G/H)⁺; (G/K)⁺)` is a quotient category of the induction category: there is a functor
which is the identity on objects and surjective on morphisms. For finite `G` it is moreover
injective on morphisms, so that the kernel is zero. -/
theorem exercise_IV_8_14_3 : ∃ Q : OrbitSpans G ⥤ StableOrbits G, (∀ H : Subgroup G, Q.obj H = H) ∧
    ∀ H K : OrbitSpans G, Function.Bijective (Q.map : (H ⟶ K) → (Q.obj H ⟶ Q.obj K)) :=
  ⟨orbitSpansToStable G, fun _ ↦ rfl, bijective_orbitSpansToStable_map⟩

/-- **IV(8.14), Exercise 3, for finite** `G`-**sets**: the functor from the category of finite
`G`-sets and the groups `A(G; S × T)` to the category of finite `G`-sets and the groups
`ω₀ᴳ(S⁺; T⁺)` is additive, it has an inverse functor, and it sends the span `S ←α Z →β T` to the
composite of the transfer of `α` and the map `β⁺`. -/
theorem exercise_IV_8_14_3_sets :
    (StableGSet.ofBurnside.{0, w} G).Additive ∧
    (∃ R : StableGSet.{0, w} G ⥤ BurnsideCat.{0, w} G,
      StableGSet.ofBurnside.{0, w} G ⋙ R = 𝟭 _ ∧ R ⋙ StableGSet.ofBurnside.{0, w} G = 𝟭 _) ∧
    ∀ (S T Z : Action FintypeCat.{w} G) (α : Z ⟶ S) (β : Z ⟶ T),
      (StableGSet.ofBurnside.{0, w} G).map (BurnsideCat.transfer α ≫ BurnsideCat.ordinary β) =
        (compose (classOfMap _ _ (AddBasepoint.map (ofHom (BurnsideCat.toHom β))))
          (transferOf (ofHom (BurnsideCat.toHom α))) : StableGSet.StableMaps S T) :=
  ⟨inferInstance, ⟨_, StableGSet.ofBurnside_comp_toBurnside⟩, fun _ _ _ α β ↦
    ((StableGSet.ofBurnside.{0, w} G).map_comp _ _).trans
      (congrArg₂ (fun a b ↦ a ≫ b) (StableGSet.ofBurnside_map_transfer α)
        (StableGSet.ofBurnside_map_ordinary β))⟩

end Exercise3

/-! ### Exercise 7 -/

section Exercise7

/-- **IV(8.14), Exercise 7**: the complex representation ring is a contravariant additive functor
`R : Ω → Ab` with the values `R(G)` on objects, for which the class of a finite `(G, H)`-set `E`
with free right action acts by the composite `R(H) → K_G(E/H) → R(G)` of `V ↦ E ×_H V` and the
transfer of `E/H → Point`. -/
theorem exercise_IV_8_14_7 :
    (globalRepresentationRing ℂ).Additive ∧
    (∀ G : GlobalGroup.{0}, (globalRepresentationRing ℂ).obj (.op G) =
      AddCommGrpCat.of (repRing ℂ G.carrier)) ∧
    ∀ (G H : GlobalGroup.{0}) [TopologicalSpace G.carrier] [DiscreteTopology G.carrier],
      (∀ (E : Type) [MulAction (G.carrier × H.carrier) E] [Finite E]
        (hE : RightFree G.carrier H.carrier E) (x : repRing ℂ H.carrier),
        (globalRepresentationRing ℂ).map
          (.op (⟨classOf E, classOf_mem_rightFreePart hE⟩ : G ⟶ H)) x =
            EquivariantVectorBundle.pointTransfer ℂ G.carrier (RightQuotient G.carrier H.carrier E)
              (assocHom E x)) :=
  ⟨inferInstance, fun _ ↦ rfl, fun _ _ _ _ E _ _ hE x ↦
    (DFunLike.congr_fun (repHom_classOf ℂ E hE) x).trans (pointTransfer_assocHom E x).symm⟩

/-- **IV(8.14), Exercise 7, the values on bundles**: the first map sends `V` to the class of the
bundle `E ×_H V → E/H`, whose points are the classes `[e, v]` with `[e h⁻¹, h v] = [e, v]` and with
the action `g [e, v] = [g e, v]`, and the second map sends the class of a bundle to the
representation on its space of sections. -/
theorem exercise_IV_8_14_7_bundles {G H : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [Group H] (E : Type) [MulAction (G × H) E] [Finite E] (hE : RightFree G H E) (V : FDRep ℂ H) :
    assocHom (G := G) E (SplitK0.of V) =
      Algebra.GrothendieckAddGroup.of (assocBundle (G := G) E V.ρ).cls ∧
    (∃ q : E → V → (assocBundle (G := G) E V.ρ).Total,
      (∀ e, ∃ L : V ≃ₗ[ℂ] (assocBundle (G := G) E V.ρ).Fiber (rightMk G H e),
        ∀ v, q e v = ⟨rightMk G H e, L v⟩) ∧
      (∀ p, ∃ e v, q e v = p) ∧
      (∀ e e' v v', q e v = q e' v' ↔ ∃ h : H, e' = ((1 : G), h) • e ∧ v' = V.ρ h v) ∧
      ∀ (g : G) e v, g • q e v = q ((g, (1 : H)) • e) v) ∧
    ∀ F : EquivariantVectorBundle.{0, 0, 0, 0} ℂ G (RightQuotient G H E),
      EquivariantVectorBundle.pointTransfer ℂ G (RightQuotient G H E)
        (Algebra.GrothendieckAddGroup.of F.cls) = SplitK0.of (FDRep.of F.sectionRep) :=
  ⟨assocHom_of E V, ⟨assocPoint V.ρ hE, fun e ↦ ⟨assocFiberEquiv V.ρ hE e, fun _ ↦ rfl⟩,
    exists_assocPoint_eq V.ρ hE, fun _ _ _ _ ↦ assocPoint_eq_iff V.ρ hE, smul_assocPoint V.ρ hE⟩,
    EquivariantVectorBundle.pointTransfer_cls⟩

/-- **IV(8.14), Exercise 7, restriction and induction**: the bundle `G ×_K H` over `G/K` of a
homomorphism `φ : K → H` acts by the restriction along `φ` followed by the induction from `K` to
`G`. In particular the restriction morphisms act by restriction and the induction morphisms act by
induction of representations. -/
theorem exercise_IV_8_14_7_induction (G H : GlobalGroup.{0}) :
    (∀ (K : Subgroup G.carrier) (φ : K →* H.carrier) (x : repRing ℂ H.carrier),
      (globalRepresentationRing ℂ).map (bundleHom K φ).op x =
        repRingInd ℂ K (repRingRes ℂ φ x)) ∧
    (∀ (K : Subgroup G.carrier) (x : repRing ℂ K),
      (globalRepresentationRing ℂ).map (inductionHom G K).op x = repRingInd ℂ K x) ∧
    ∀ (φ : G.carrier →* H.carrier) (x : repRing ℂ H.carrier),
      (globalRepresentationRing ℂ).map (restrictionHom φ).op x = repRingRes ℂ φ x :=
  ⟨map_bundleHom, map_inductionHom G, map_restrictionHom⟩

end Exercise7

end TomDieck
