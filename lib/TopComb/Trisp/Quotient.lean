module

public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Topology.Homeomorph.Quotient
public import TopComb.Trisp.Realization

/-!
# Quotients of trisps by group actions

An action of a group `G` on an object `X` of a category is a homomorphism `ρ : G →* End X`. For a
functor `X` with values in sets, for example a simplicial set or gluing data of a trisp, the orbits
of the values of `X` form a functor `TopComb.orbits ρ`. For gluing data `S` this is the quotient
`X/G` of the trisp: its simplices are the orbits of simplices, and the gluing maps are
`B_f [σ] = [B_f σ]` (`TopComb.GluingData.face_orbitsπ`).

## Main statements

* `TopComb.isColimitOrbits`: the orbits are the colimit of the action;
* `TopComb.orbitsπ_mem_nonDegenerate_iff` and `TopComb.isTrisp_orbits`: for an action on a trisp the
  quotient is a trisp, and the nondegenerate simplices of the quotient are the orbits of the
  nondegenerate simplices;
* `TopComb.GluingData.orbitsToSSetIso`: the quotients of gluing data and of simplicial sets agree;
* `TopComb.GluingData.isRegular_orbits`: if the trisp is regular and every group element `g` fixes
  the common vertices of `g σ` and `σ`, for all simplices `σ`, then the quotient is regular;
* `TopComb.orbitsRealizationHomeomorph`: the realization of the quotient is the orbit space of the
  realization.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 14.1.
-/

@[expose] public noncomputable section

universe u v w v' u'

open CategoryTheory Limits Opposite

open scoped Simplicial

namespace TopComb

/-! ### Orbits of functors with values in sets -/

section Functor

variable {C : Type u'} [Category.{v'} C] {G : Type w} [Group G]

section

variable {X : C ⥤ Type u} (ρ : G →* End X)

/-- The action of `G` on the values of a functor `X` given by a homomorphism from `G` to the
endomorphisms of `X`. -/
@[instance_reducible]
def valueMulAction (c : C) : MulAction G (X.obj c) where
  smul g x := (ρ g).asHom.app c x
  one_smul x := by
    change (ρ 1).asHom.app c x = x
    rw [map_one]
    rfl
  mul_smul g h x := by
    change (ρ (g * h)).asHom.app c x = (ρ g).asHom.app c ((ρ h).asHom.app c x)
    rw [map_mul]
    rfl

/-- The equivalence relation on the values of `X` whose classes are the orbits. -/
@[instance_reducible]
def orbitSetoid (c : C) : Setoid (X.obj c) :=
  letI := valueMulAction ρ c
  MulAction.orbitRel G (X.obj c)

/-- Two elements are equivalent if a group element maps one to the other. -/
theorem orbitSetoid_iff {c : C} {x y : X.obj c} :
    (orbitSetoid ρ c).r x y ↔ ∃ g : G, (ρ g).asHom.app c y = x := Iff.rfl

/-- **The functor of orbits** of an action of `G` on a functor with values in sets. -/
def orbits : C ⥤ Type u where
  obj c := Quotient (orbitSetoid ρ c)
  map f := ↾(Quotient.map (X.map f) fun x y ⟨g, hg⟩ =>
    ⟨g, (NatTrans.naturality_apply (ρ g).asHom f y).trans (congrArg (X.map f) hg)⟩)
  map_id c := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    induction z using Quotient.ind
    exact congrArg (Quotient.mk _) (by simp)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    induction z using Quotient.ind
    exact congrArg (Quotient.mk _) (by simp)

/-- The quotient map to the functor of orbits. -/
def orbitsπ : X ⟶ orbits ρ where
  app c := ↾(Quotient.mk (orbitSetoid ρ c))
  naturality _ _ _ := rfl

/-- The quotient map is surjective. -/
theorem orbitsπ_surjective (c : C) : Function.Surjective ((orbitsπ ρ).app c) :=
  Quotient.mk_surjective

/-- Two elements have the same image in the quotient exactly when they lie in one orbit. -/
theorem orbitsπ_eq_iff {c : C} {x y : X.obj c} :
    (orbitsπ ρ).app c x = (orbitsπ ρ).app c y ↔ ∃ g : G, (ρ g).asHom.app c y = x :=
  (Quotient.eq (r := orbitSetoid ρ c)).trans (orbitSetoid_iff ρ)

/-- Group elements act by injective maps. -/
theorem asHom_app_injective (g : G) (c : C) : Function.Injective ((ρ g).asHom.app c) :=
  letI := valueMulAction ρ c
  MulAction.injective g

/-- The quotient map is invariant. -/
@[reassoc (attr := simp)]
theorem asHom_orbitsπ (g : G) : (ρ g).asHom ≫ orbitsπ ρ = orbitsπ ρ := by
  ext c x
  exact (orbitsπ_eq_iff ρ).mpr ⟨g, rfl⟩

variable {Y : C ⥤ Type u}

/-- An invariant map factors through the orbits. -/
def orbitsDesc (f : X ⟶ Y) (hf : ∀ g, (ρ g).asHom ≫ f = f) : orbits ρ ⟶ Y where
  app c := ↾(Quotient.lift (f.app c) (by
    rintro x y ⟨g, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hf g) c) y))
  naturality c d θ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    induction z using Quotient.ind
    exact NatTrans.naturality_apply f θ _

/-- The factorization of an invariant map through the orbits. -/
@[reassoc (attr := simp)]
theorem orbitsπ_desc (f : X ⟶ Y) (hf : ∀ g, (ρ g).asHom ≫ f = f) :
    orbitsπ ρ ≫ orbitsDesc ρ f hf = f := rfl

variable {ρ} in
/-- Maps out of the functor of orbits are determined by their composites with the quotient map. -/
theorem orbits_hom_ext {f g : orbits ρ ⟶ Y} (h : orbitsπ ρ ≫ f = orbitsπ ρ ≫ g) : f = g := by
  ext c z
  obtain ⟨x, rfl⟩ := orbitsπ_surjective ρ c z
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h c) x

/-- The quotient map as a cocone of the diagram of the action. -/
def orbitsCocone : Cocone (SingleObj.functor ρ) where
  pt := orbits ρ
  ι := { app := fun _ => orbitsπ ρ
         naturality := fun _ _ g => (asHom_orbitsπ ρ g).trans (Category.comp_id _).symm }

/-- **The quotient is the colimit of the action.** -/
def isColimitOrbits : IsColimit (orbitsCocone ρ) where
  desc s := orbitsDesc ρ (s.ι.app (SingleObj.star G)) fun g =>
    s.w (j := SingleObj.star G) (j' := SingleObj.star G) g
  fac _ _ := rfl
  uniq _ _ hm := orbits_hom_ext ((hm (SingleObj.star G)).trans rfl)

end

end Functor

/-! ### Quotients of simplicial sets -/

section SSet

variable {G : Type w} [Group G] {X : SSet.{u}} (ρ : G →* End X)

/-- The quotient of a simplicial set by a group action. -/
abbrev orbitSSet : SSet.{u} := orbits ρ

/-- The orbit of a simplex is nondegenerate exactly when the simplex is. -/
theorem orbitsπ_mem_nonDegenerate_iff {n : ℕ} (x : X _⦋n⦌) :
    (orbitsπ ρ).app _ x ∈ (orbitSSet ρ).nonDegenerate n ↔ x ∈ X.nonDegenerate n := by
  rw [← not_iff_not, ← SSet.mem_degenerate_iff_notMem_nonDegenerate,
    ← SSet.mem_degenerate_iff_notMem_nonDegenerate]
  constructor
  · rintro ⟨m, hm, f, z, hz⟩
    obtain ⟨y, rfl⟩ := orbitsπ_surjective ρ _ z
    obtain ⟨g, hg⟩ := (orbitsπ_eq_iff ρ (x := x) (y := X.map f.op y)).mp hz.symm
    exact ⟨m, hm, f, (ρ g).asHom.app _ y,
      (NatTrans.naturality_apply (ρ g).asHom f.op y).symm.trans hg⟩
  · rintro ⟨m, hm, f, y, rfl⟩
    exact ⟨m, hm, f, (orbitsπ ρ).app _ y, rfl⟩

/-- **The quotient of a trisp by a group action is a trisp.** -/
instance isTrisp_orbits [IsTrisp X] : IsTrisp (orbitSSet ρ) where
  map_mem_nonDegenerate f _ z hz := by
    obtain ⟨x, rfl⟩ := orbitsπ_surjective ρ _ z
    exact (orbitsπ_mem_nonDegenerate_iff ρ _).mpr
      (IsTrisp.map_mem_nonDegenerate X f ((orbitsπ_mem_nonDegenerate_iff ρ x).mp hz))

/-- The quotient of a regular trisp is regular if, for every group element `g` and every simplex
`x`, the element `g` fixes the common vertices of `g x` and `x`. -/
theorem nonsingular_orbits [X.Nonsingular] (hρ : ∀ (g : G) (n : ℕ) (x : X _⦋n⦌)
    (i j : Fin (n + 1)), (ρ g).asHom.app _ (vertexAt x i) = vertexAt x j →
      (ρ g).asHom.app _ (vertexAt x j) = vertexAt x j) : (orbitSSet ρ).Nonsingular := by
  refine nonsingular_iff_injective_vertexAt.mpr fun n z hz i j h => ?_
  obtain ⟨x, rfl⟩ := orbitsπ_surjective ρ _ z
  have hx := (orbitsπ_mem_nonDegenerate_iff ρ x).mp hz
  obtain ⟨g, hg⟩ := (orbitsπ_eq_iff ρ (x := vertexAt x i) (y := vertexAt x j)).mp h
  have h₁ := hρ g n x j i hg
  exact (injective_vertexAt hx (asHom_app_injective ρ g _ (hg.trans h₁.symm))).symm

end SSet

/-! ### Realization -/

section Realization

variable {G : Type w} [Group G]

/-- The equivalence relation of the orbits on a topological space with an action given by a
homomorphism to the endomorphisms. -/
@[instance_reducible]
def topOrbitSetoid {T : TopCat.{u}} (ρ : G →* End T) : Setoid T where
  r x y := ∃ g : G, (ρ g).asHom y = x
  iseqv := by
    have h1 : ∀ x : T, (ρ 1).asHom x = x := fun x => by rw [map_one]; rfl
    have hm : ∀ (g h : G) (x : T), (ρ (g * h)).asHom x = (ρ g).asHom ((ρ h).asHom x) :=
      fun g h x => by rw [map_mul]; rfl
    refine ⟨fun x => ⟨1, h1 x⟩, ?_, ?_⟩
    · rintro x y ⟨g, rfl⟩
      exact ⟨g⁻¹, by rw [← hm, inv_mul_cancel, h1]⟩
    · rintro x y z ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨g * h, hm g h z⟩

variable {X : SSet.{u}} (ρ : G →* End X)

/-- The action on the realization induced by an action on a simplicial set. -/
abbrev realizationAction : G →* End |X| := (SSet.toTop.mapEnd X).comp ρ

/-- The space of orbits of the realization. -/
abbrev RealizationOrbits : Type u := Quotient (topOrbitSetoid (realizationAction ρ))

/-- The quotient map onto the space of orbits. -/
def realizationOrbitsπ : |X| ⟶ TopCat.of (RealizationOrbits ρ) :=
  TopCat.ofHom ⟨Quotient.mk (topOrbitSetoid (realizationAction ρ)), continuous_quotient_mk'⟩

/-- The quotient map onto the space of orbits is invariant. -/
theorem realizationAction_orbitsπ (g : G) :
    SSet.toTop.map (ρ g).asHom ≫ realizationOrbitsπ ρ = realizationOrbitsπ ρ := by
  ext x
  exact Quotient.sound (s := topOrbitSetoid (realizationAction ρ)) ⟨g, rfl⟩

/-- The map from the orbit space of the realization to the realization of the quotient. -/
def orbitsRealizationMap : TopCat.of (RealizationOrbits ρ) ⟶ |orbitSSet ρ| :=
  TopCat.ofHom ⟨Quotient.lift (SSet.toTop.map (Y := orbitSSet ρ) (orbitsπ ρ)) (by
    rintro x y ⟨g, rfl⟩
    exact ConcreteCategory.congr_hom ((SSet.toTop.map_comp _ _).symm.trans
      (congrArg SSet.toTop.map (asHom_orbitsπ ρ g))) y),
    Continuous.quotient_lift (by fun_prop) _⟩

/-- The map from the realization of the quotient to the orbit space of the realization. -/
def orbitsRealizationInv : |orbitSSet ρ| ⟶ TopCat.of (RealizationOrbits ρ) :=
  (sSetTopAdj.homEquiv (orbitSSet ρ) _).symm
    (orbitsDesc ρ (sSetTopAdj.homEquiv X _ (realizationOrbitsπ ρ)) fun g => by
      rw [← Adjunction.homEquiv_naturality_left, realizationAction_orbitsπ])

/-- The realization of the quotient map, followed by the map to the orbit space, is the quotient
map. -/
theorem map_orbitsπ_inv : SSet.toTop.map (Y := orbitSSet ρ) (orbitsπ ρ) ≫ orbitsRealizationInv ρ =
    realizationOrbitsπ ρ := by
  rw [orbitsRealizationInv, ← Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_eq]
  rfl

/-- **The realization of the quotient is the orbit space of the realization.** -/
def orbitsRealizationHomeomorph : RealizationOrbits ρ ≃ₜ |orbitSSet ρ| :=
  TopCat.homeoOfIso
    { hom := orbitsRealizationMap ρ
      inv := orbitsRealizationInv ρ
      hom_inv_id := by
        ext z
        induction z using Quotient.ind
        exact ConcreteCategory.congr_hom (map_orbitsπ_inv ρ) _
      inv_hom_id := by
        refine (sSetTopAdj.homEquiv _ _).injective (orbits_hom_ext ?_)
        rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left,
          ← Category.assoc, map_orbitsπ_inv]
        rfl }

/-- The homeomorphism sends the orbit of a point to its image in the realization of the quotient. -/
@[simp]
theorem orbitsRealizationHomeomorph_mk (x : |X|) :
    orbitsRealizationHomeomorph ρ (Quotient.mk _ x) =
      SSet.toTop.map (Y := orbitSSet ρ) (orbitsπ ρ) x := rfl

end Realization

/-! ### Quotients of gluing data -/

namespace GluingData

variable {G : Type w} [Group G] {S : GluingData.{u}} (ρ : G →* End S)

/-- **The quotient of gluing data by a group action**: the simplices are the orbits of simplices. -/
abbrev orbitGluing : GluingData.{u} := orbits ρ

/-- **The gluing maps of the quotient**: `B_f [σ] = [B_f σ]`. -/
theorem face_orbitsπ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (s : S.Simplex n) :
    face (S := orbitGluing ρ) f ((orbitsπ ρ).app _ s) = (orbitsπ ρ).app _ (face f s) := rfl

/-- The vertices of the orbit of a simplex are the orbits of its vertices. -/
theorem vertex_orbitsπ {n : ℕ} (s : S.Simplex n) (i : Fin (n + 1)) :
    vertex (S := orbitGluing ρ) ((orbitsπ ρ).app _ s) i = (orbitsπ ρ).app _ (vertex s i) := rfl

/-- Maps of gluing data are compatible with vertices. -/
theorem app_vertex {T : GluingData.{u}} (φ : S ⟶ T) {n : ℕ} (s : S.Simplex n) (i : Fin (n + 1)) :
    vertex (φ.app _ s) i = φ.app _ (vertex s i) :=
  (app_face φ (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) s).symm

/-- **Condition (S1) holds for every action on a trisp**: if a group element fixes a simplex, then
it fixes the vertices of the simplex. -/
theorem vertex_fixed {n : ℕ} {s : S.Simplex n} {g : G} (h : (ρ g).asHom.app _ s = s)
    (i : Fin (n + 1)) : (ρ g).asHom.app _ (vertex s i) = vertex s i :=
  (app_vertex (ρ g).asHom s i).symm.trans (congrArg (vertex · i) h)

/-- **Condition (S2)**: for every group element `g` and every simplex `s`, the element `g` fixes the
common vertices of `g s` and `s`. -/
def FixesCommonVertices : Prop :=
  ∀ (g : G) (n : ℕ) (s : S.Simplex n) (i j : Fin (n + 1)),
    vertex ((ρ g).asHom.app _ s) i = vertex s j → (ρ g).asHom.app _ (vertex s j) = vertex s j

/-- **The quotient of a regular trisp by an action with Condition (S2) is regular.** -/
theorem isRegular_orbits (hS : S.IsRegular) (hρ : FixesCommonVertices ρ) :
    (orbitGluing ρ).IsRegular := by
  intro n z i j h
  obtain ⟨s, rfl⟩ := orbitsπ_surjective ρ _ z
  rw [vertex_orbitsπ, vertex_orbitsπ, orbitsπ_eq_iff] at h
  obtain ⟨g, hg⟩ := h
  have h₁ := hρ g n s j i ((app_vertex _ s j).trans hg)
  exact (hS n s (asHom_app_injective ρ g _ (hg.trans h₁.symm))).symm

/-- The action on the simplicial set of a trisp that is given by an action on the gluing data. -/
abbrev toSSetAction : G →* End S.toSSet := (toSSetFunctor.mapEnd S).comp ρ

/-- The map from the simplicial set of the quotient of the gluing data to the quotient of the
simplicial set. -/
def orbitsToSSetHom : (orbitGluing ρ).toSSet ⟶ orbitSSet (toSSetAction ρ) :=
  desc (S := orbitGluing ρ) (X := orbitSSet (toSSetAction ρ))
    (orbitsDesc ρ (homEquiv S _ (orbitsπ (toSSetAction ρ))) fun g => by
      ext n s
      exact (orbitsπ_eq_iff (toSSetAction ρ)).mpr
        ⟨g, mapSSet_ofSimplex (ρ g).asHom (n := n.unop.len) s⟩)

/-- The orbit of a simplex of the gluing data is sent to its orbit in the simplicial set. -/
theorem orbitsToSSetHom_ofSimplex {n : ℕ} (s : S.Simplex n) :
    (orbitsToSSetHom ρ).app _ (ofSimplex (S := orbitGluing ρ) ((orbitsπ ρ).app _ s)) =
      (orbitsπ (toSSetAction ρ)).app _ (ofSimplex s) :=
  desc_ofSimplex (S := orbitGluing ρ) (X := orbitSSet (toSSetAction ρ)) _ _

/-- The map from the quotient of the simplicial set to the simplicial set of the quotient of the
gluing data. -/
def orbitsToSSetInv : orbitSSet (toSSetAction ρ) ⟶ (orbitGluing ρ).toSSet :=
  orbitsDesc (toSSetAction ρ) (Y := (orbitGluing ρ).toSSet) (mapSSet (orbitsπ ρ)) fun g =>
    (toSSetFunctor.map_comp _ _).symm.trans (congrArg mapSSet (asHom_orbitsπ ρ g))

/-- **The quotient of a trisp, described by gluing data, is the quotient of the simplicial set.** -/
def orbitsToSSetIso : (orbitGluing ρ).toSSet ≅ orbitSSet (toSSetAction ρ) where
  hom := orbitsToSSetHom ρ
  inv := orbitsToSSetInv ρ
  hom_inv_id := by
    refine toSSet_hom_ext fun n z => ?_
    obtain ⟨s, rfl⟩ := orbitsπ_surjective ρ _ z
    exact (congrArg (ConcreteCategory.hom ((orbitsToSSetInv ρ).app _))
      (orbitsToSSetHom_ofSimplex ρ s)).trans (mapSSet_ofSimplex (T := orbitGluing ρ) _ s)
  inv_hom_id := by
    refine orbits_hom_ext (toSSet_hom_ext fun n s => ?_)
    exact (congrArg (ConcreteCategory.hom ((orbitsToSSetHom ρ).app _))
      (mapSSet_ofSimplex (T := orbitGluing ρ) (orbitsπ ρ) s)).trans
        (orbitsToSSetHom_ofSimplex ρ s)

/-- The space of the quotient of a trisp is the orbit space of the realization of the trisp. -/
def orbitGluingSpaceHomeomorph :
    (orbitGluing ρ).Space ≃ₜ RealizationOrbits (toSSetAction ρ) :=
  ((realizationHomeomorph (orbitGluing ρ)).trans
    (TopCat.homeoOfIso (SSet.toTop.mapIso (orbitsToSSetIso ρ)))).trans
      (orbitsRealizationHomeomorph (toSSetAction ρ)).symm

end GluingData

end TopComb
