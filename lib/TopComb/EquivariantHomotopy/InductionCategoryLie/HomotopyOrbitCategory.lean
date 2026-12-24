module

public import Mathlib.CategoryTheory.Quotient
public import TopComb.EquivariantComparison.GSpaceCat
public import TopComb.EquivariantHomotopy.InductionCategoryLie.OrbitMorphisms

/-!
# The homotopy category of the orbit category and the induction category

Let `G` be a compact Lie group with the orbit category `Or(G)` (`TopComb.OrbitCat G`) and the
induction category `Ω(G)` (`TopComb.RetractSpans G`).

* `TopComb.HomotopyOrbitCat G`: the homotopy category `π₀ Or(G)`. The objects are the orbits `G/H`
  of the closed subgroups, and the morphisms are the `G`-homotopy classes of `G`-maps
  (`TopComb.HomotopyOrbitCat.homEquiv`).
* `TopComb.HomotopyOrbitCat.ordinaryFunctor`: the covariant functor `π₀ Or(G) ⥤ Ω(G)`, `β ↦ β`.
* `TopComb.HomotopyOrbitCat.transferFunctor`: the contravariant functor from `π₀ Or(G)` to `Ω(G)`,
  `α ↦ α^!`.
* `TopComb.RetractSpans.OrbitDiagram H K`: the diagrams `G/H ← G/L → G/K` with their equivalence
  relation, and `TopComb.RetractSpans.diagramBasis H K`: the group `U(G; G/H × G/K)` is free abelian
  on the equivalence classes.

T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(8.4)–(8.7), pp. 273–274.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction

namespace TopComb

attribute [local instance] finiteFixedOrbits_of_fact

/-! ### The homotopy category of the orbit category -/

section HomotopyCategory

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- The relation of `G`-homotopy on the morphisms of the orbit category. -/
def orbitHomotopyRel : HomRel (OrbitCat G) :=
  fun _ _ f f' ↦ EquivariantHomotopic (OrbitCat.toMap f) (OrbitCat.toMap f')

instance : Congruence (orbitHomotopyRel G) where
  equivalence := EquivariantHomotopic.equivalence _ _ _
  comp_left f _ _ h := h.comp_right (OrbitCat.toMap f)
  comp_right f h := h.comp_left (OrbitCat.toMap f)

/-- **The homotopy category** `π₀ Or(G)` of the orbit category: the homogeneous spaces `G/H` of the
closed subgroups and the `G`-homotopy classes of `G`-maps (tom Dieck, *Transformation Groups*, IV,
p. 273). -/
abbrev HomotopyOrbitCat : Type _ := CategoryTheory.Quotient (orbitHomotopyRel G)

namespace HomotopyOrbitCat

variable {G}

/-- The orbit `G/H` as an object of the homotopy category. -/
abbrev of (H : OrbitCat G) : HomotopyOrbitCat G := (Quotient.functor (orbitHomotopyRel G)).obj H

/-- The class of a morphism of the orbit category. -/
abbrev homMk {H K : OrbitCat G} (f : H ⟶ K) : of H ⟶ of K :=
  (Quotient.functor (orbitHomotopyRel G)).map f

/-- Two `G`-maps define the same morphism of `π₀ Or(G)` if and only if they are `G`-homotopic. -/
theorem homMk_eq_iff {H K : OrbitCat G} (f f' : H ⟶ K) :
    homMk f = homMk f' ↔ EquivariantHomotopic (OrbitCat.toMap f) (OrbitCat.toMap f') :=
  Quotient.functor_map_eq_iff _ f f'

/-- Every morphism of `π₀ Or(G)` is the class of a `G`-map. -/
theorem homMk_surjective {H K : OrbitCat G} : Function.Surjective (homMk : (H ⟶ K) → _) :=
  (Quotient.functor (orbitHomotopyRel G)).map_surjective

/-- The morphisms `G/H → G/K` of `π₀ Or(G)` are the `G`-homotopy classes of `G`-maps. -/
def homEquiv (H K : OrbitCat G) :
    EquivariantHomotopyClasses G (G ⧸ H.sub) (G ⧸ K.sub) ≃ (of H ⟶ of K) :=
  Equiv.ofBijective (_root_.Quotient.lift (fun f ↦ homMk (OrbitCat.ofMap f)) fun f f' h ↦
    (homMk_eq_iff (OrbitCat.ofMap f) (OrbitCat.ofMap f')).2 h)
    ⟨fun a b h ↦ by
      induction a using EquivariantHomotopyClasses.ind with | h f => ?_
      induction b using EquivariantHomotopyClasses.ind with | h f' => ?_
      exact EquivariantHomotopyClasses.mk_eq_mk_iff.2 ((homMk_eq_iff _ _).1 h), fun b ↦ by
      obtain ⟨f, rfl⟩ := homMk_surjective b
      exact ⟨.mk (OrbitCat.toMap f), rfl⟩⟩

/-- The bijection maps the homotopy class of `f` to the morphism of `f`. -/
theorem homEquiv_mk {H K : OrbitCat G} (f : H ⟶ K) :
    homEquiv H K (.mk (OrbitCat.toMap f)) = homMk f := rfl

end HomotopyOrbitCat

end HomotopyCategory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

open RetractSpans

namespace HomotopyOrbitCat

omit [CompactSpace G] [T2Space G] hG [IsTopologicalGroup G] in
/-- The orbit `G/H` as an object of the induction category. -/
def _root_.TopComb.OrbitCat.toSpans (H : OrbitCat G) : RetractSpans G :=
  ⟨.mk H.sub H.isClosed_sub⟩

omit [CompactSpace G] [T2Space G] hG in
/-- A morphism of the orbit category as a map of `G`-spaces. -/
def _root_.TopComb.OrbitCat.toGMap {H K : OrbitCat G} (f : H ⟶ K) :
    H.toSpans.orbit ⟶ K.toSpans.orbit := (GSpaceCat.homEquiv _ _).symm (OrbitCat.toMap f)

variable (G) in
/-- The functor `Or(G) ⥤ Ω(G)` which maps `β` to the ordinary morphism of `β`. -/
def _root_.TopComb.OrbitCat.ordinaryFunctor : OrbitCat G ⥤ RetractSpans G where
  obj H := H.toSpans
  map f := ordinary (OrbitCat.toGMap f)
  map_id H := ordinary_id H.toSpans
  map_comp f f' := ordinary_comp (OrbitCat.toGMap f) (OrbitCat.toGMap f')

variable (G) in
/-- **The ordinary morphisms** (tom Dieck, *Transformation Groups*, IV.(8.6), p. 273): the covariant
functor `π₀ Or(G) ⥤ Ω(G)`, the identity on the orbits, which maps the class of `β : G/L → G/K` to
the diagram `G/L = G/L → G/K`. -/
def ordinaryFunctor : HomotopyOrbitCat G ⥤ RetractSpans G :=
  CategoryTheory.Quotient.lift _ (OrbitCat.ordinaryFunctor G) fun _ _ f f' h ↦
    (ordinary_congr ((GSpaceCat.gHomotopic_iff (f := OrbitCat.toGMap f)
      (g := OrbitCat.toGMap f')).2 h)).symm

/-- The functor maps the class of `f` to the ordinary morphism of `f`. -/
theorem ordinaryFunctor_map {H K : OrbitCat G} (f : H ⟶ K) :
    (ordinaryFunctor G).map (homMk f) = ordinary (OrbitCat.toGMap f) :=
  CategoryTheory.Quotient.lift_map_functor_map _ _ _ f

variable (G) in
/-- **The transfer morphisms** (tom Dieck, *Transformation Groups*, IV.(8.5), (8.7), pp. 273–274):
the contravariant functor from `π₀ Or(G)` to `Ω(G)`, the identity on the orbits, which maps the
class of `α : G/L → G/H` to the diagram `G/H ← G/L = G/L`. -/
def transferFunctor : (HomotopyOrbitCat G)ᵒᵖ ⥤ RetractSpans G :=
  (ordinaryFunctor G ⋙ dualFunctor G).leftOp

/-- The functor maps the class of `f` to the transfer morphism `f^!`. -/
theorem transferFunctor_map {H K : OrbitCat G} (f : H ⟶ K) :
    (transferFunctor G).map (homMk f).op = transfer (OrbitCat.toGMap f) :=
  (congrArg dual (ordinaryFunctor_map f)).trans (dual_ordinary _)

end HomotopyOrbitCat

/-! ### Diagrams of orbits -/

namespace RetractSpans

open RetractClassGroupOver

/-- **The diagrams** `G/H ← G/L → G/K`, for closed subgroups `L`. -/
structure OrbitDiagram (H K : RetractSpans G) where
  /-- The orbit `G/L`. -/
  vertex : RetractSpans G
  /-- The map `G/L → G/H`. -/
  left : vertex.orbit ⟶ H.orbit
  /-- The map `G/L → G/K`. -/
  right : vertex.orbit ⟶ K.orbit

namespace OrbitDiagram

variable {H K : RetractSpans G}

omit [CompactSpace G] [T2Space G] hG in
/-- **The equivalence of diagrams** (tom Dieck, *Transformation Groups*, IV, p. 273): there is an
isomorphism `σ : G/L → G/L'` which makes the diagram commutative up to `G`-homotopy. -/
def Equivalent (d d' : OrbitDiagram H K) : Prop :=
  ∃ σ : d.vertex.orbit ≅ d'.vertex.orbit, GSpaceCat.GHomotopic (σ.hom ≫ d'.left) d.left ∧
    GSpaceCat.GHomotopic (σ.hom ≫ d'.right) d.right

omit [CompactSpace G] [T2Space G] hG in
/-- The equivalence of diagrams is an equivalence relation. -/
theorem equivalence_equivalent : Equivalence (Equivalent : OrbitDiagram H K → _ → Prop) where
  refl _ := ⟨Iso.refl _, GSpaceCat.gHomotopic_refl _, GSpaceCat.gHomotopic_refl _⟩
  symm := by
    rintro d d' ⟨σ, h, h'⟩
    refine ⟨σ.symm, ?_, ?_⟩
    · have := (h.comp_left σ.inv).symm
      rwa [Iso.inv_hom_id_assoc] at this
    · have := (h'.comp_left σ.inv).symm
      rwa [Iso.inv_hom_id_assoc] at this
  trans := by
    rintro d d' d'' ⟨σ, h₁, h₁'⟩ ⟨τ, h₂, h₂'⟩
    refine ⟨σ ≪≫ τ, ?_, ?_⟩
    · rw [Iso.trans_hom, Category.assoc]
      exact (h₂.comp_left σ.hom).trans h₁
    · rw [Iso.trans_hom, Category.assoc]
      exact (h₂'.comp_left σ.hom).trans h₁'

variable (H K) in
/-- The equivalence relation on the diagrams `G/H ← G/L → G/K`. -/
instance diagramSetoid : Setoid (OrbitDiagram H K) := ⟨Equivalent, equivalence_equivalent⟩

omit [CompactSpace G] [T2Space G] hG in
/-- The object of the component category `π₀(G, G/H × G/K)` of a diagram. -/
def component (d : OrbitDiagram H K) :
    OrbitComponent G (orbitProduct H.subgroup.toSubgroup K.orbit) :=
  ⟨d.vertex.subgroup.toSubgroup, d.vertex.subgroup.isClosed_toSubgroup,
    .mk (GSpaceCat.homEquiv _ _ (orbitProduct.lift d.left d.right))⟩

omit [CompactSpace G] [T2Space G] hG in
/-- The point `(α(eL), β(eL))` of a diagram. -/
def point (d : OrbitDiagram H K) : orbitProduct H.subgroup.toSubgroup K.orbit :=
  (orbitProduct.lift d.left d.right).toFun ((1 : G) : G ⧸ d.vertex.subgroup.toSubgroup)

omit [CompactSpace G] [T2Space G] hG in
/-- The point `(α(eL), β(eL))` is fixed by `L`. -/
theorem point_mem (d : OrbitDiagram H K) : d.point ∈ fixedSet d.vertex.subgroup.toSubgroup
    (orbitProduct H.subgroup.toSubgroup K.orbit) :=
  OrbitComponent.map_one_mem_fixedSet
    (GSpaceCat.homEquiv _ _ (orbitProduct.lift d.left d.right))

omit [CompactSpace G] [T2Space G] hG in
/-- The object of a diagram in the component category is the object of the point `(α(eL), β(eL))`.
-/
theorem component_eq_ofPoint (d : OrbitDiagram H K) :
    d.component = .ofPoint _ d.vertex.subgroup.isClosed_toSubgroup d.point_mem :=
  OrbitComponent.eq_ofPoint (α := d.component) ⟨_, rfl, rfl⟩

omit [CompactSpace G] [T2Space G] hG in
/-- Two diagrams are equivalent if and only if the objects of the component category are
isomorphic. -/
theorem equivalent_iff {d d' : OrbitDiagram H K} :
    Equivalent d d' ↔ ComponentClass.mk d.component = ComponentClass.mk d'.component := by
  rw [ComponentClass.mk_eq_mk_iff]
  constructor
  · rintro ⟨σ, h, h'⟩
    have h1 : GSpaceCat.GHomotopic (σ.hom ≫ orbitProduct.lift d'.left d'.right)
      (orbitProduct.lift d.left d.right) := gHomotopic_lift h h'
    have h2 : GSpaceCat.GHomotopic (σ.inv ≫ orbitProduct.lift d.left d.right)
        (orbitProduct.lift d'.left d'.right) := by
      have := (h1.comp_left σ.inv).symm
      rwa [Iso.inv_hom_id_assoc] at this
    refine ⟨⟨⟨GSpaceCat.homEquiv _ _ σ.hom, EquivariantHomotopyClasses.mk_eq_mk_iff.2
      (GSpaceCat.gHomotopic_iff.1 h1)⟩, ⟨GSpaceCat.homEquiv _ _ σ.inv,
        EquivariantHomotopyClasses.mk_eq_mk_iff.2 (GSpaceCat.gHomotopic_iff.1 h2)⟩, ?_, ?_⟩⟩
    · exact Subtype.ext (congrArg (GSpaceCat.homEquiv _ _) σ.hom_inv_id)
    · exact Subtype.ext (congrArg (GSpaceCat.homEquiv _ _) σ.inv_hom_id)
  · rintro ⟨σ⟩
    have h1 : GSpaceCat.GHomotopic
        ((GSpaceCat.homEquiv d.vertex.orbit d'.vertex.orbit).symm σ.hom.1 ≫
          orbitProduct.lift d'.left d'.right) (orbitProduct.lift d.left d.right) :=
      GSpaceCat.gHomotopic_iff.2 (EquivariantHomotopyClasses.mk_eq_mk_iff.1 σ.hom.2)
    refine ⟨⟨(GSpaceCat.homEquiv d.vertex.orbit d'.vertex.orbit).symm σ.hom.1,
      (GSpaceCat.homEquiv d'.vertex.orbit d.vertex.orbit).symm σ.inv.1, ?_, ?_⟩,
      h1.comp_right (orbitProduct.fst _ _), h1.comp_right (orbitProduct.snd _ _)⟩
    · exact congrArg (fun f : d.component ⟶ d.component ↦
        (GSpaceCat.homEquiv d.vertex.orbit d.vertex.orbit).symm f.1) σ.hom_inv_id
    · exact congrArg (fun f : d'.component ⟶ d'.component ↦
        (GSpaceCat.homEquiv d'.vertex.orbit d'.vertex.orbit).symm f.1) σ.inv_hom_id

variable (H K) in
/-- The equivalence classes of diagrams `G/H ← G/L → G/K` are the isomorphism classes of objects of
the component category `π₀(G, G/H × G/K)`. -/
def classEquiv : _root_.Quotient (diagramSetoid H K) ≃
    ComponentClass G (orbitProduct H.subgroup.toSubgroup K.orbit) :=
  Equiv.ofBijective (_root_.Quotient.lift (fun d ↦ ComponentClass.mk d.component)
    fun _ _ h ↦ equivalent_iff.1 h) ⟨by
      rintro ⟨d⟩ ⟨d'⟩ h
      exact Quotient.sound (equivalent_iff.2 h), fun c ↦ by
      obtain ⟨⟨L, hL, x⟩, rfl⟩ := c.exists_mk_eq
      induction x using EquivariantHomotopyClasses.ind with | h x => ?_
      let f : cosetSpace L ⟶ orbitProduct H.subgroup.toSubgroup K.orbit :=
        (GSpaceCat.homEquiv _ _).symm x
      exact ⟨.mk _ ⟨⟨.mk L hL⟩, f ≫ orbitProduct.fst _ _, f ≫ orbitProduct.snd _ _⟩, rfl⟩⟩

omit [CompactSpace G] [T2Space G] hG in
/-- The bijection maps the class of a diagram to the class of its object of the component category.
-/
theorem classEquiv_mk (d : OrbitDiagram H K) :
    classEquiv H K (Quotient.mk _ d) = ComponentClass.mk d.component := rfl

end OrbitDiagram

/-- The morphism of a diagram is the basis element of its class. -/
theorem span_eq_orbitClass {H K : RetractSpans G} (d : OrbitDiagram H K) :
    (show Spans H.subgroup K.subgroup from span d.left d.right) =
      orbitClass _ (ComponentClass.mk d.component) := by
  rw [d.component_eq_ofPoint]
  refine Eq.trans ?_ (of_orbit d.vertex.subgroup.isClosed_toSubgroup d.point_mem)
  refine of_eq_of_bijective (Z := orbitOver d.left d.right) (𝟙 _) Function.bijective_id fun q ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact (apply_mk_eq_smul _ (GSpaceCat.homEquiv _ _ (orbitProduct.lift d.left d.right)) g).symm

/-- **`U(G; G/H × G/K)` is the free abelian group on the equivalence classes of the diagrams**
`G/H ← G/L → G/K` (tom Dieck, *Transformation Groups*, Proposition IV.(8.4), p. 273). -/
def diagramBasis (H K : RetractSpans G) :
    Module.Basis (_root_.Quotient (OrbitDiagram.diagramSetoid H K)) ℤ (H ⟶ K) :=
  (basis (orbitProduct H.subgroup.toSubgroup K.orbit)).reindex (OrbitDiagram.classEquiv H K).symm

/-- The basis element of the class of a diagram is the morphism of the diagram. -/
theorem diagramBasis_mk {H K : RetractSpans G} (d : OrbitDiagram H K) :
    diagramBasis H K (Quotient.mk _ d) = span d.left d.right := by
  refine Eq.trans ?_ (span_eq_orbitClass d).symm
  rw [← basis_apply]
  exact Module.Basis.reindex_apply _ _ _

/-- **Induction on morphisms**: a property of morphisms `G/H → G/K` which holds for the diagrams
`G/H ← G/L → G/K` and is compatible with sums and negatives holds for all morphisms. -/
theorem hom_induction {H K : RetractSpans G} {P : (H ⟶ K) → Prop} (a : H ⟶ K)
    (span : ∀ (L : RetractSpans G) (α : L.orbit ⟶ H.orbit) (β : L.orbit ⟶ K.orbit), P (span α β))
    (zero : P 0) (add : ∀ a b, P a → P b → P (a + b)) (neg : ∀ a, P a → P (-a)) : P a := by
  let S : AddSubgroup (H ⟶ K) :=
    { carrier := {a | P a}
      zero_mem' := zero
      add_mem' := add _ _
      neg_mem' := neg _ }
  have h : a ∈ Submodule.span ℤ (range (diagramBasis H K)) := (diagramBasis H K).mem_span a
  have h' : Submodule.span ℤ (range (diagramBasis H K)) ≤ AddSubgroup.toIntSubmodule S := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨d⟩, rfl⟩
    exact (congrArg P (diagramBasis_mk d)).mpr (span _ _ _)
  exact h' h

end RetractSpans

end TopComb
