module

public import TopComb.EquivariantHomotopy.CohomotopyModules.TheoryModules
public import TopComb.EquivariantHomotopy.CohomotopyProductsLie.LineSigns

/-!
# The elements of maps of representation spheres over a class of representations

Let `𝒜` be a class of complex representations of a group `G`. A pointed `G`-map `f : S^V → S^W` with
`V, W ∈ 𝒜` defines an element of the ring `CohomotopyRingOver 𝒜` of the stable maps of spheres. The
element of a composite is the product of the elements. On the values `F(X)` of a functor with
suspension isomorphisms the element of `f` acts by the map induced by `f ∧ id` (T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, III §3, p. 193–194).

* `CohomotopyRingOver.ofSphereMap`, `CohomotopyRingOver.ofSphereMap_comp`: the elements.
* `IsGradedActionStable.sphereHom`: the morphism `f ∧ id : S^V ∧ X → S^W ∧ X`.
* `SuspensionFunctorOver.along_ofSphereMap`: the action.
* `CohomotopyRingOver.one_eq_ofDegree`, `CohomotopyRingOver.ofDegree_mul`,
  `CohomotopyRingOver.sign_ofDegree`: the ring in terms of the groups `ω_b`, `b ∈ R × ℤ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

universe u v w

namespace TopComb

open PointedGSpace DegreePairOver StableClassesOver AdmissibleReps

variable {G : Type u} [Group G] {𝒜 : AdmissibleReps G} {U V W : ComplexRep G}

/-- The stable map over the class `𝒜` of a pointed `G`-map `f : S^V → S^W`. -/
def SphereMap.stableOver (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (f : SphereMap V W) :
    CohomotopyRingOver.Maps (DegreePairOver.ofReps hV hW) :=
  StableClassesOver.ofMap 𝒜 _ _
    (smashLeft onePoint_smul_infty onePoint_smul_infty (ZeroSphere.fix.{u} G) f.marked)

theorem SphereMap.stableOver_comp (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (k : SphereMap V W)
    (f : SphereMap U V) :
    SphereMap.stableOver hU hW (k.comp f) = k.stableOver hV hW ⊚ₛ f.stableOver hU hV := by
  refine Eq.trans ?_ (StableClassesOver.ofMap_comp _ _)
  refine congrArg (StableClassesOver.ofMap 𝒜 _ _) (Smash.map_ext fun x y ↦ ?_)
  refine congrArg (fun z ↦ (Smash.mk ((markSphere W).1 (k.1 z)) y :
    RepSuspension G (GradedRep.Space ⟨W, 0⟩) (ZeroSphere.fix.{u} G))) ?_
  exact (unmarkSphere_markSphere V _).symm

/-- Homotopic maps have the same stable class. -/
theorem SphereMap.stableOver_congr (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) {f f' : SphereMap V W}
    (h : PointedEquivariantHomotopic f f') : f.stableOver hV hW = f'.stableOver hV hW := by
  have h1 : PointedEquivariantHomotopic f.marked f'.marked :=
    (PointedEquivariantHomotopic.refl _).comp (h.comp (.refl _))
  have h2 := smashLeft_homotopic onePoint_smul_infty onePoint_smul_infty (ZeroSphere.fix.{u} G) h1
  exact StableClassesOver.ofMap_congr h2

namespace CohomotopyRingOver

/-- **The element of the ring of a pointed `G`-map** `f : S^V → S^W`, of degree `V - W`, for
`V, W ∈ 𝒜`. -/
def ofSphereMap (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (f : SphereMap V W) : CohomotopyRingOver 𝒜 :=
  ofPair (DegreePairOver.ofReps hV hW) (f.stableOver hV hW)

/-- The element of a composite of maps of spheres is the product of the elements. -/
theorem ofSphereMap_comp (hU : U ∈ 𝒜) (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (k : SphereMap V W)
    (f : SphereMap U V) :
    ofSphereMap hU hW (k.comp f) = ofSphereMap hV hW k * ofSphereMap hU hV f :=
  (congrArg (ofPair (DegreePairOver.ofReps hU hW))
    (SphereMap.stableOver_comp hU hV hW k f)).trans (ofPair_mul _ _).symm

/-- Homotopic maps have the same element. -/
theorem ofSphereMap_congr (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) {f f' : SphereMap V W}
    (h : PointedEquivariantHomotopic f f') : ofSphereMap hV hW f = ofSphereMap hV hW f' :=
  congrArg (ofPair (DegreePairOver.ofReps hV hW)) (SphereMap.stableOver_congr hV hW h)

/-! ### The ring in terms of the groups `ω_b` -/

theorem ofDegree_mul (a b : 𝒜.RepGroup × ℤ) (x : Maps (StableOver.pairOf a))
    (y : Maps (StableOver.pairOf b)) :
    ∃ z : Maps (StableOver.pairOf (a + b)), ofDegree a x * ofDegree b y = ofDegree (a + b) z := by
  obtain ⟨R, z, h, h1⟩ := exists_ofPair_mul _ _ x y
  rw [StableOver.degree_pairOf, StableOver.degree_pairOf,
    ← StableOver.degree_pairOf (a + b)] at h
  refine ⟨DegreePairOver.transition _ _ h z, ?_⟩
  rw [← ofPair_pairOf, ← ofPair_pairOf, ← ofPair_pairOf, ofPair_transition, h1]

theorem one_eq_ofDegree :
    ∃ z : Maps (StableOver.pairOf (0 : 𝒜.RepGroup × ℤ)), 1 = ofDegree 0 z := by
  have h : DegreePairOver.degree (GradedRepOver.zero 𝒜, GradedRepOver.zero 𝒜) =
      (StableOver.pairOf (0 : 𝒜.RepGroup × ℤ)).degree := by
    rw [StableOver.degree_pairOf]
    exact sub_self _
  exact ⟨DegreePairOver.transition _ _ h _, by
    rw [← ofPair_pairOf, ofPair_transition]
    exact one_eq _⟩

theorem sign_ofDegree (b : 𝒜.RepGroup × ℤ) (z : Maps (StableOver.pairOf b)) :
    sign (ofDegree b z) = ((Int.negOnePow b.2 : ℤˣ) : ℤ) • ofDegree b z := by
  rw [← ofPair_pairOf, sign_ofPair, DegreePairOver.sign, StableOver.degree_pairOf]

end CohomotopyRingOver

variable {C : ObjectProperty (PointedGSpace.{u} G)}

/-- The morphism `f ∧ id : S^V ∧ X → S^W ∧ X` of a pointed `G`-map `f : S^V → S^W`. -/
abbrev IsGradedActionStable.sphereHom (hC : IsGradedActionStable 𝒜 C) (hV : V ∈ 𝒜) (hW : W ∈ 𝒜)
    (f : SphereMap V W) (X : C.FullSubcategory) :
    hC.suspension.repObj hV X ⟶ hC.suspension.repObj hW X :=
  ObjectProperty.homMk (smashLeft onePoint_smul_infty onePoint_smul_infty X.obj.smul_pt f)

/-- The class of the stable map of `f` along the map `x ↦ 1 ∧ x`. -/
theorem cap_pointMap_stableOver [C.IsClosedUnderIsomorphisms] (hC : IsGradedActionStable 𝒜 C)
    (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (f : SphereMap V W) (X : C.FullSubcategory) :
    DegreePairOver.cap (pointMap X.obj) (DegreePairOver.ofReps hV hW) (f.stableOver hV hW) =
      StableClassesOver.ofMap 𝒜 (hC.sph ⟨⟨V, 0⟩, hV⟩ X).obj.smul_pt
        (hC.sph ⟨⟨W, 0⟩, hW⟩ X).obj.smul_pt
          (map (SuspensionFunctorOver.markedHom hV hW (hC.sphereHom hV hW f X)).hom) :=
  StableClassesOver.cap_ofMap X.obj.smul_pt fun _ _ ↦ ⟨_, _, _, rfl, rfl, rfl⟩

/-- **The action of the element of a map `f : S^V → S^W`** is the map induced by
`f ∧ id : S^V ∧ X → S^W ∧ X`, under the suspension isomorphisms. -/
theorem SuspensionFunctorOver.along_ofSphereMap [C.IsClosedUnderIsomorphisms]
    {hC : IsGradedActionStable 𝒜 C} {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟]
    {F : C.FullSubcategory ⥤ 𝒟} (S : SuspensionFunctorOver hC F) (hF : IsHalfExact F)
    (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (f : SphereMap V W) (X : C.FullSubcategory) :
    S.along hF (Y := X) (Y' := X) (pointMap X.obj) (CohomotopyRingOver.ofSphereMap hV hW f) ≫
        S.rep W hW X =
      S.rep V hV X ≫ F.map (hC.sphereHom hV hW f X) :=
  S.along_of_cap_eq_ofMap hF hV hW (cap_pointMap_stableOver hC hV hW f X)

end TopComb
