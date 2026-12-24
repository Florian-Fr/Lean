module

public import TopComb.Covering.PrincipalCharts
public import TopComb.Trisp.FixedSimplices
public import TopComb.Trisp.Quotient

/-!
# Free actions of finite groups on trisps

Let a finite group `G` act on a trisp `S` such that no element except the unit element fixes a
vertex. Then `G` acts freely on the space of `S`, and the map from the space of `S` to the space of
the quotient trisp `S / G` is a principal covering (`TopComb.GluingData.isQuotientCoveringMap`).

* `TopComb.GluingData.spaceMulAction ρ`: the action of `G` on the space of `S`;
* `TopComb.GluingData.orbitSpaceMap ρ`: the map from the space of `S` to the space of `S / G`;
* `TopComb.GluingData.isFreeAction_space`: the action on the space is free.
-/

@[expose] public section

noncomputable section

universe u w

open CategoryTheory Opposite Convexity Topology MulAction
open scoped Simplicial

namespace TopComb.GluingData

variable {G : Type w} [Group G] {S T U : GluingData.{u}}

/-- The map of spaces induced by the identity. -/
@[simp]
theorem spaceMap_id (S : GluingData.{u}) : spaceMap (𝟙 S) = 𝟙 S.Space :=
  space_hom_ext fun _ s t ↦ spaceMap_point (𝟙 S) s t

/-- The map of spaces induced by a composition. -/
theorem spaceMap_comp (φ : S ⟶ T) (ψ : T ⟶ U) :
    spaceMap (φ ≫ ψ) = spaceMap φ ≫ spaceMap ψ :=
  space_hom_ext fun _ s t ↦ by
    rw [spaceMap_point, ConcreteCategory.comp_apply, spaceMap_point, spaceMap_point]
    rfl

variable (ρ : G →* End S)

/-- The action of `G` on the space of a trisp given by an action on the trisp. -/
@[instance_reducible]
def spaceMulAction : MulAction G S.Space where
  smul g x := spaceMap (ρ g).asHom x
  one_smul x := by
    change spaceMap (ρ 1).asHom x = x
    rw [map_one]
    exact ConcreteCategory.congr_hom (spaceMap_id S) x
  mul_smul g h x := by
    change spaceMap (ρ (g * h)).asHom x = spaceMap (ρ g).asHom (spaceMap (ρ h).asHom x)
    rw [map_mul]
    exact ConcreteCategory.congr_hom (spaceMap_comp (ρ h).asHom (ρ g).asHom) x

/-- The action on a point of a simplex. -/
theorem smul_point (g : G) {n : ℕ} (s : S.Simplex n) (t : StdSimplex ℝ (Fin (n + 1))) :
    letI := spaceMulAction ρ
    g • point s t = point ((ρ g).asHom.app _ s) t :=
  spaceMap_point (ρ g).asHom s t

/-- The map from the space of a trisp to the space of the quotient trisp. -/
def orbitSpaceMap : C(S.Space, (orbitGluing ρ).Space) :=
  (spaceMap (T := orbitGluing ρ) (orbitsπ ρ)).hom

/-- The value of the map to the space of the quotient trisp on a point of a simplex. -/
theorem orbitSpaceMap_point {n : ℕ} (s : S.Simplex n) (t : StdSimplex ℝ (Fin (n + 1))) :
    orbitSpaceMap ρ (point s t) = point (S := orbitGluing ρ) ((orbitsπ ρ).app _ s) t :=
  spaceMap_point (T := orbitGluing ρ) (orbitsπ ρ) s t

/-- The map to the space of the quotient trisp corresponds to the projection to the orbit space. -/
theorem orbitGluingSpaceHomeomorph_orbitSpaceMap (x : S.Space) :
    orbitGluingSpaceHomeomorph ρ (orbitSpaceMap ρ x) =
      Quotient.mk (topOrbitSetoid (realizationAction (toSSetAction ρ)))
        (realizationHomeomorph S x) := by
  refine (orbitsRealizationHomeomorph (toSSetAction ρ)).injective ?_
  rw [orbitGluingSpaceHomeomorph, Homeomorph.trans_apply, Homeomorph.apply_symm_apply,
    orbitsRealizationHomeomorph_mk, Homeomorph.trans_apply]
  have h1 : realizationHomeomorph (orbitGluing ρ) (orbitSpaceMap ρ x) = _ :=
    realizationHomeomorph_naturality (T := orbitGluing ρ) (orbitsπ ρ) x
  rw [h1]
  have h2 : mapSSet (T := orbitGluing ρ) (orbitsπ ρ) ≫ orbitsToSSetHom ρ =
      orbitsπ (toSSetAction ρ) :=
    toSSet_hom_ext fun n s ↦
      (congrArg ((orbitsToSSetHom ρ).app _) (mapSSet_ofSimplex (T := orbitGluing ρ) _ s)).trans
        (orbitsToSSetHom_ofSimplex ρ s)
  exact ConcreteCategory.congr_hom ((SSet.toTop.map_comp _ _).symm.trans
    (congrArg SSet.toTop.map h2)) (realizationHomeomorph S x)

/-- The fibres of the map to the space of the quotient trisp are the orbits. -/
theorem orbitSpaceMap_eq_iff {x y : S.Space} :
    letI := spaceMulAction ρ
    orbitSpaceMap ρ x = orbitSpaceMap ρ y ↔ x ∈ orbit G y := by
  let := spaceMulAction ρ
  rw [← (orbitGluingSpaceHomeomorph ρ).injective.eq_iff, orbitGluingSpaceHomeomorph_orbitSpaceMap,
    orbitGluingSpaceHomeomorph_orbitSpaceMap, Quotient.eq]
  refine exists_congr fun g ↦ ?_
  rw [← (realizationHomeomorph S).injective.eq_iff]
  exact Eq.congr_left (realizationHomeomorph_naturality (ρ g).asHom y).symm

/-- The map to the space of the quotient trisp is a quotient map. -/
theorem isQuotientMap_orbitSpaceMap : IsQuotientMap (orbitSpaceMap ρ) := by
  have h : orbitSpaceMap ρ = (orbitGluingSpaceHomeomorph ρ).symm ∘
      (Quotient.mk (topOrbitSetoid (realizationAction (toSSetAction ρ)))) ∘
        realizationHomeomorph S := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, ← orbitGluingSpaceHomeomorph_orbitSpaceMap,
      Homeomorph.symm_apply_apply]
  rw [h]
  exact (orbitGluingSpaceHomeomorph ρ).symm.isQuotientMap.comp
    (isQuotientMap_quotient_mk'.comp (realizationHomeomorph S).isQuotientMap)

/-- If no element of `G` except the unit element fixes a vertex of the trisp, then the action on the
space is free. -/
theorem isFreeAction_space (hρ : ∀ (g : G) (v : S.Simplex 0), (ρ g).asHom.app _ v = v → g = 1) :
    letI := spaceMulAction ρ
    IsFreeAction G S.Space := by
  let := spaceMulAction ρ
  intro g x hx
  have h1 : realizationHomeomorph S x ∈
      Function.fixedPoints (SSet.toTop.map (mapSSet (ρ g).asHom)) :=
    (realizationHomeomorph_naturality (ρ g).asHom x).symm.trans
      (congrArg (realizationHomeomorph S) hx)
  rw [← range_toTop_fixedSubcomplex] at h1
  obtain ⟨z, -⟩ := h1
  obtain ⟨n, y, t, -⟩ := exists_toTopObjMk z
  -- the first vertex of the simplex is fixed
  let v : S.toSSet _⦋0⦌ := vertexAt y.1 0
  have hv : (mapSSet (ρ g).asHom).app _ v = v :=
    (vertexAt_app (mapSSet (ρ g).asHom) y.1 0).symm.trans
      (congrArg (vertexAt · 0) ((mem_fixedSubcomplex _).1 y.2))
  obtain ⟨v', hv'⟩ := (mem_nonDegenerate_iff v).1 (by simp)
  rw [← hv', mapSSet_ofSimplex] at hv
  exact hρ g v' (ofSimplex_injective hv)

/-- The space of a trisp is a Hausdorff space. -/
instance t2Space_space (S : GluingData.{u}) : T2Space S.Space :=
  (realizationHomeomorph S).symm.t2Space

/-- **The covering given by a free action on a trisp.** Let a finite group act on a trisp such that
no element except the unit element fixes a vertex. Then the map from the space of the trisp to the
space of the quotient trisp is a covering whose fibres are the orbits, and each point has a
neighbourhood which is disjoint from its translates. -/
theorem isQuotientCoveringMap [Finite G]
    (hρ : ∀ (g : G) (v : S.Simplex 0), (ρ g).asHom.app _ v = v → g = 1) :
    letI := spaceMulAction ρ
    IsQuotientCoveringMap (orbitSpaceMap ρ) G := by
  let := spaceMulAction ρ
  have : ContinuousConstSMul G S.Space := ⟨fun g ↦ (spaceMap (ρ g).asHom).hom.continuous⟩
  exact
    { toIsQuotientMap := isQuotientMap_orbitSpaceMap ρ
      toContinuousConstSMul := this
      apply_eq_iff_mem_orbit := orbitSpaceMap_eq_iff ρ
      disjoint := (isFreeAction_space ρ hρ).isQuotientCoveringMap_of_finite.disjoint }

end TopComb.GluingData
