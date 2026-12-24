module

public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Cat
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Sums.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Topology.Category.TopCat.Basic
public import TauCeti.Algebra.Homology.LinearYoneda
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap
public import TopComb.Graph.LoopGraphCat
public import TopComb.Simplicial.CategoricalProduct

/-!
# Chapter 4, Section 3: Functors

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 4.3, pp. 68–71: Definitions 4.28 and 4.30,
Examples 4.29 and 4.31, Proposition 4.32 and group actions as functors.

A contravariant functor from `C₁` to `C₂` is a functor from the opposite category `C₁ᵒᵖ` to `C₂`.
The category of small categories is `Cat` of Mathlib, and its morphisms are functors. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopComb TauCeti

universe w v v' v'' u u' u''

namespace CombinatorialAlgebraicTopology

/-! ### Functors -/

/-- **Definition 4.28** (p. 68): a functor sends identities to identities and composites to
composites, and every pair of maps of the objects and of the morphisms with these properties is a
functor. -/
theorem definition_4_28 {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] :
    (∀ F : C ⥤ D, (∀ a, F.map (𝟙 a) = 𝟙 (F.obj a)) ∧
      ∀ {a b c : C} (m₁ : a ⟶ b) (m₂ : b ⟶ c), F.map (m₁ ≫ m₂) = F.map m₁ ≫ F.map m₂) ∧
    ∀ (o : C → D) (m : ∀ {x y : C}, (x ⟶ y) → (o x ⟶ o y)), (∀ a, m (𝟙 a) = 𝟙 (o a)) →
      (∀ {a b c : C} (m₁ : a ⟶ b) (m₂ : b ⟶ c), m (m₁ ≫ m₂) = m m₁ ≫ m m₂) →
      ∃! F : C ⥤ D, F.obj = o ∧ ∀ {x y : C} (f : x ⟶ y), HEq (F.map f) (m f) := by
  refine ⟨fun F => ⟨F.map_id, F.map_comp⟩, fun o m h₁ h₂ =>
    ⟨{ obj := o, map := m, map_id := h₁, map_comp := h₂ }, ⟨rfl, fun _ => HEq.rfl⟩, ?_⟩⟩
  rintro F ⟨hF, hm⟩
  exact Functor.hext (fun x => congrFun hF x) fun _ _ f => hm f

/-- **The composition of functors** (p. 68): the identity maps form a functor, and functors can be
composed. The composition is associative, and the identity functors are neutral. -/
theorem section_4_3_composition {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {E : Type u''} [Category.{v''} E] {E' : Type w} [Category.{v} E'] (F : C ⥤ D) (G : D ⥤ E)
    (H : E ⥤ E') :
    (∀ x, (F ⋙ G).obj x = G.obj (F.obj x)) ∧ (F ⋙ G) ⋙ H = F ⋙ G ⋙ H ∧
      𝟭 C ⋙ F = F ∧ F ⋙ 𝟭 D = F :=
  ⟨fun _ => rfl, rfl, rfl, rfl⟩

/-- The forgetful functor from the category of graphs to the category of sets: it sends a graph to
the set of its vertices. -/
def graphsForget : LoopGraphCat.{u} ⥤ Type u where
  obj X := X.carrier
  map f := TypeCat.ofHom (LoopGraphCat.hom f)

/-- The forgetful functor from the category of abstract simplicial complexes to the category of
sets: it sends a complex to the set of its vertices. -/
noncomputable def complexesForget : SimplicialComplexCat.{u} ⥤ Type u where
  obj X := X.carrier
  map f := TypeCat.ofHom (SimplicialComplexCat.vertexMap f)

/-- **Example 4.29 (1)** (p. 68), forgetful functors from **Top**, **Grp**, **Graphs** and **ASC**
to **Sets**, and from vector spaces to abelian groups. They send an object to the underlying set or
group and a morphism to the same map, and they are faithful. -/
theorem example_4_29_1 (k : Type v) [Field k] :
    ((∀ X : TopCat.{u}, (forget TopCat).obj X = X) ∧ (forget TopCat.{u}).Faithful) ∧
    ((∀ G : GrpCat.{u}, (forget GrpCat).obj G = G) ∧ (forget GrpCat.{u}).Faithful) ∧
    ((∀ X, graphsForget.{u}.obj X = X.carrier) ∧ graphsForget.{u}.Faithful) ∧
    ((∀ X, complexesForget.{u}.obj X = X.carrier) ∧ complexesForget.{u}.Faithful) ∧
    ((∀ V : ModuleCat.{u} k, (forget₂ (ModuleCat k) AddCommGrpCat).obj V = AddCommGrpCat.of V) ∧
      (forget₂ (ModuleCat.{u} k) AddCommGrpCat).Faithful) := by
  refine ⟨⟨fun _ => rfl, inferInstance⟩, ⟨fun _ => rfl, inferInstance⟩, ⟨fun _ => rfl, ⟨?_⟩⟩,
    ⟨fun _ => rfl, ⟨?_⟩⟩, fun _ => rfl, inferInstance⟩
  · exact fun {X Y f g} h => LoopGraphCat.hom_ext fun v => congrArg (fun t => t v) h
  · exact fun {X Y f g} h => SimplicialComplexCat.hom_ext fun v => congrArg (fun t => t v) h

/-- The functor that sends a group `G` to its group algebra over the complex numbers. -/
noncomputable def groupAlgebra : GrpCat.{u} ⥤ AlgCat.{u} ℂ where
  obj G := AlgCat.of ℂ (MonoidAlgebra ℂ G)
  map f := AlgCat.ofHom (MonoidAlgebra.mapDomainAlgHom ℂ ℂ f.hom)
  map_id _ := by
    ext
    simp
  map_comp _ _ := by
    ext
    simp

/-- **Example 4.29 (2)** (p. 68), universal functors: the functor from **Sets** to **Grp** that
sends a set to the free group on it, the functor from **Sets** to **Vectₖ** that sends a set `S` to
the vector space with a basis indexed by `S`, and the functor from **Grp** to the `ℂ`-algebras that
sends a group to its group algebra. The first two are left adjoint to the forgetful functors. -/
theorem example_4_29_2 (k : Type u) [Field k] :
    ((∀ S : Type u, GrpCat.free.obj S = GrpCat.of (FreeGroup S)) ∧
      Nonempty (GrpCat.free.{u} ⊣ forget GrpCat)) ∧
    ((∀ S : Type u, (ModuleCat.free k).obj S = ModuleCat.of k (S →₀ k)) ∧
      Nonempty (ModuleCat.free.{u} k ⊣ forget (ModuleCat k))) ∧
    ∀ G H : GrpCat.{u}, groupAlgebra.obj G = AlgCat.of ℂ (MonoidAlgebra ℂ G) ∧
      ∀ (f : G ⟶ H) (g : G) (a : ℂ), groupAlgebra.map f (MonoidAlgebra.single g a) =
        (MonoidAlgebra.single (f g) a : MonoidAlgebra ℂ H) :=
  ⟨⟨fun _ => rfl, ⟨GrpCat.adj⟩⟩, ⟨fun _ => rfl, ⟨ModuleCat.adj k⟩⟩, fun _ _ => ⟨rfl, fun _ _ _ =>
    MonoidAlgebra.mapDomain_single⟩⟩

/-- **Example 4.29 (3)** (p. 68): a homomorphism `φ` from a group `G` to a group `H` induces a
functor between the categories of the groups, which sends the morphism `g` to the morphism `φ g`.
Every functor between these categories is obtained in this way from exactly one homomorphism. -/
theorem example_4_29_3 (G : Type u) (H : Type v) [Group G] [Group H] :
    (∀ (φ : G →* H) (g : G), φ.toFunctor.map (X := SingleObj.star G) (Y := SingleObj.star G) g =
      φ g) ∧
    Function.Bijective (fun φ : G →* H => φ.toFunctor) :=
  ⟨fun _ _ => rfl, (SingleObj.mapHom G H).bijective⟩

/-! ### The category of small categories -/

/-- **Definition 4.30** (p. 69): the morphisms of the category **Cat** of the small categories are
the functors, with the composition of functors. -/
theorem definition_4_30 (C D E : Type u) [Category.{v} C] [Category.{v} D] [Category.{v} E] :
    ∃ (e : (Cat.of C ⟶ Cat.of D) ≃ (C ⥤ D)) (e' : (Cat.of D ⟶ Cat.of E) ≃ (D ⥤ E))
      (e'' : (Cat.of C ⟶ Cat.of E) ≃ (C ⥤ E)), ∀ F G, e'' (F ≫ G) = e F ⋙ e' G :=
  ⟨(Functor.equivCatHom C D).symm, (Functor.equivCatHom D E).symm, (Functor.equivCatHom C E).symm,
    fun _ _ => rfl⟩

/-- **The remarks (1)–(3) after Definition 4.30** (p. 69): two categories are isomorphic in **Cat**
if and only if there are functors between them that are inverse to each other. The empty category is
an initial object of **Cat**, and a category with one object, whose only morphism is the identity,
is a terminal object. -/
theorem definition_4_30_objects :
    (∀ C D : Type u, ∀ [Category.{v} C] [Category.{v} D], Nonempty (Cat.of C ≅ Cat.of D) ↔
      ∃ (F : C ⥤ D) (G : D ⥤ C), F ⋙ G = 𝟭 C ∧ G ⋙ F = 𝟭 D) ∧
    (∀ C : Type u, ∀ [Category.{v} C], IsEmpty C → Nonempty (IsInitial (Cat.of C))) ∧
    ∀ C : Type u, ∀ [Category.{v} C] (x : C), (∀ y, y = x) → (∀ f : x ⟶ x, f = 𝟙 x) →
      Nonempty (IsTerminal (Cat.of C)) := by
  refine ⟨fun C D _ _ => ⟨?_, ?_⟩, fun C _ hC => ?_, fun C _ x hx hf => ?_⟩
  · rintro ⟨e⟩
    exact ⟨e.hom.toFunctor, e.inv.toFunctor, congrArg Cat.Hom.toFunctor e.hom_inv_id,
      congrArg Cat.Hom.toFunctor e.inv_hom_id⟩
  · rintro ⟨F, G, h₁, h₂⟩
    exact ⟨⟨F.toCatHom, G.toCatHom, Cat.ext h₁, Cat.ext h₂⟩⟩
  · refine ⟨IsInitial.ofUniqueHom (fun D => Functor.toCatHom
      { obj := fun c => hC.elim c
        map := fun {c} => hC.elim c
        map_id := fun c => hC.elim c
        map_comp := fun {c} => hC.elim c }) fun D m => Cat.ext ?_⟩
    exact Functor.hext (fun c => hC.elim c) fun c => hC.elim c
  · refine ⟨IsTerminal.ofUniqueHom (fun D => ((Functor.const D).obj x).toCatHom)
      fun D m => Cat.ext (Functor.hext (fun c => hx _) fun c c' f => ?_)⟩
    have h : ∀ (y z : C) (g : y ⟶ z), HEq g (𝟙 x) := by
      intro y z g
      obtain rfl := hx y
      obtain rfl := hx z
      exact heq_of_eq (hf g)
    exact h _ _ _

/-- **The remark (4) after Definition 4.30** (p. 69): the coproduct of two categories in **Cat** is
their disjoint union. Its objects are the elements of the disjoint union of the sets of objects;
there are no morphisms between objects of different categories, and the morphisms between two
objects of the same category are the ones of this category. -/
theorem definition_4_30_coproduct (C D : Type u) [Category.{v} C] [Category.{v} D] :
    (∀ a b : C, Function.Bijective
      ((Sum.inl_ C D).map : (a ⟶ b) → ((Sum.inl a : C ⊕ D) ⟶ Sum.inl b))) ∧
    (∀ a b : D, Function.Bijective
      ((Sum.inr_ C D).map : (a ⟶ b) → ((Sum.inr a : C ⊕ D) ⟶ Sum.inr b))) ∧
    (∀ (a : C) (b : D), IsEmpty ((Sum.inl a : C ⊕ D) ⟶ Sum.inr b) ∧
      IsEmpty ((Sum.inr b : C ⊕ D) ⟶ Sum.inl a)) ∧
    Nonempty (IsColimit (BinaryCofan.mk (P := Cat.of (C ⊕ D))
      (Sum.inl_ C D).toCatHom (Sum.inr_ C D).toCatHom)) := by
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b =>
    ⟨⟨fun f => hom_inl_inr_false C D (X := a) (Y := b) f⟩,
    ⟨fun f => hom_inr_inl_false C D (X := a) (Y := b) f⟩⟩, ⟨BinaryCofan.isColimitMk
      (fun s => (s.inl.toFunctor.sum' s.inr.toFunctor).toCatHom) (fun s => Cat.ext rfl)
      (fun s => Cat.ext rfl) fun s m h₁ h₂ => Cat.ext ?_⟩⟩
  · exact ⟨fun f g h => congrArg ULift.down h, fun f => ⟨f.down, rfl⟩⟩
  · exact ⟨fun f g h => congrArg ULift.down h, fun f => ⟨f.down, rfl⟩⟩
  · have h₁' : Sum.inl_ C D ⋙ m.toFunctor = s.inl.toFunctor := congrArg Cat.Hom.toFunctor h₁
    have h₂' : Sum.inr_ C D ⋙ m.toFunctor = s.inr.toFunctor := congrArg Cat.Hom.toFunctor h₂
    refine Functor.hext (fun x => ?_) fun x y f => ?_
    · rcases x with x | x
      exacts [Functor.congr_obj h₁' x, Functor.congr_obj h₂' x]
    · rcases x with x | x <;> rcases y with y | y
      exacts [Functor.hcongr_hom h₁' f.down, (hom_inl_inr_false C D f).elim,
        (hom_inr_inl_false C D (X := y) (Y := x) f).elim, Functor.hcongr_hom h₂' f.down]

/-- **The remark (5) after Definition 4.30** (p. 69): the product of two categories in **Cat** has
the pairs of objects as objects and the pairs of morphisms as morphisms, and the projections are
functors. -/
theorem definition_4_30_product (C D : Type u) [Category.{v} C] [Category.{v} D] :
    (∀ a b : C × D, (a ⟶ b) = ((a.1 ⟶ b.1) × (a.2 ⟶ b.2))) ∧
    Nonempty (IsLimit (BinaryFan.mk (P := Cat.of (C × D))
      (CategoryTheory.Prod.fst C D).toCatHom (CategoryTheory.Prod.snd C D).toCatHom)) :=
  ⟨fun _ _ => rfl, ⟨Cat.isLimitProdCone (Cat.of C) (Cat.of D)⟩⟩

/-- **Contravariant functors** (p. 69): the functors from `C₁ᵒᵖ` to `C₂` correspond to the functors
from `C₁` to `C₂ᵒᵖ`. They send a morphism from `x` to `y` to a morphism from the image of `y` to the
image of `x`. -/
theorem section_4_3_contravariant {C₁ : Type u} [Category.{v} C₁] {C₂ : Type u'}
    [Category.{v'} C₂] :
    Function.Bijective (fun F : C₁ᵒᵖ ⥤ C₂ => F.rightOp) ∧
    ∀ F : C₁ᵒᵖ ⥤ C₂, (∀ x, F.rightOp.obj x = .op (F.obj (.op x))) ∧
      ∀ {x y : C₁} (m : x ⟶ y), (F.rightOp.map m).unop = F.map m.op :=
  ⟨⟨fun _ _ h => congrArg Functor.leftOp h, fun F => ⟨F.leftOp, rfl⟩⟩, fun _ => ⟨fun _ => rfl,
    fun _ => rfl⟩⟩

/-- The contravariant functor that sends a vector space to its dual space. -/
def dualSpace (k : Type u) [Field k] : (ModuleCat.{u} k)ᵒᵖ ⥤ ModuleCat.{u} k where
  obj V := ModuleCat.of k (Module.Dual k V.unop)
  map f := ModuleCat.ofHom f.unop.hom.dualMap

/-- **Example 4.31 (1)** (p. 70): the dualizing functor sends a vector space `V` to its dual space
and a linear map `f` from `V` to `W` to the linear map `f*` with `f*(w*)(v) = w*(f(v))`; it is
contravariant. -/
theorem example_4_31_1 (k : Type u) [Field k] :
    (∀ V : ModuleCat.{u} k, (dualSpace k).obj (.op V) = ModuleCat.of k (Module.Dual k V)) ∧
    ∀ {V W : ModuleCat.{u} k} (f : V ⟶ W) (w : Module.Dual k W) (v : V),
      (show Module.Dual k V from ((dualSpace k).map f.op).hom w) v = w (f v) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

/-- **Example 4.31 (2)** (p. 70): taking the inverse is a contravariant functor from the category of
a group to itself. -/
theorem example_4_31_2 (G : Type u) [Group G] :
    ∃ F : (SingleObj G)ᵒᵖ ⥤ SingleObj G, ∀ g : SingleObj.star G ⟶ SingleObj.star G,
      F.map g.op = (g⁻¹ : G) :=
  ⟨{ obj := fun _ => SingleObj.star G
     map := fun g => (g.unop⁻¹ : G)
     map_id := fun _ => inv_one
     map_comp := fun g h => mul_inv_rev (G := G) g.unop h.unop }, fun _ => rfl⟩

/-! ### Homology and cohomology as functors -/

section Homology

variable (R : Type u) [CommRing R]

/-- The chain map of the simplicial chain complexes that is induced by a simplicial map `f` from `X`
to `Y`, for linear orders `a` of the vertices of `X` and `b` of the vertices of `Y`. -/
noncomputable def simplicialChainMap {X Y : SimplicialComplexCat.{u}} (a : LinearOrder X.carrier)
    (b : LinearOrder Y.carrier) (f : X ⟶ Y) :
    orderedSimplicialChainComplex X.complex R ⟶ orderedSimplicialChainComplex Y.complex R :=
  orderedSimplicialChainComplexMap R
    ⟨SimplicialComplexCat.vertexMap f, fun _ h => SimplicialComplexCat.image_mem f h⟩

/-- The identity of a complex induces the identity of its simplicial chain complex. -/
theorem simplicialChainMap_id {X : SimplicialComplexCat.{u}} (a : LinearOrder X.carrier) :
    simplicialChainMap R a a (𝟙 X) = 𝟙 _ :=
  (congrArg (orderedSimplicialChainComplexMap R) (DFunLike.ext _ _ fun v => by
    rw [PreAbstractSimplicialComplex.SimplicialMap.id_apply]; rfl)).trans
    (orderedSimplicialChainComplexMap_id R)

/-- The chain map induced by a composite of simplicial maps is the composite of the chain maps. -/
theorem simplicialChainMap_comp {X Y Z : SimplicialComplexCat.{u}} (a : LinearOrder X.carrier)
    (b : LinearOrder Y.carrier) (c : LinearOrder Z.carrier) (f : X ⟶ Y) (g : Y ⟶ Z) :
    simplicialChainMap R a c (f ≫ g) = simplicialChainMap R a b f ≫ simplicialChainMap R b c g :=
  (congrArg (orderedSimplicialChainComplexMap R) (DFunLike.ext _ _ fun v => by
    rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply]; rfl)).trans
    (orderedSimplicialChainComplexMap_comp R _ _)

variable (o o' : ∀ X : SimplicialComplexCat.{u}, LinearOrder X.carrier)

/-- The simplicial chain complex as a functor on the category of abstract simplicial complexes. The
chain groups of a complex are written with a linear order of its vertices, and `o` is a choice of
such orders. -/
noncomputable def simplicialChains :
    SimplicialComplexCat.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ where
  obj X := letI := o X; orderedSimplicialChainComplex X.complex R
  map {X Y} f := simplicialChainMap R (o X) (o Y) f
  map_id X := simplicialChainMap_id R (o X)
  map_comp {X Y Z} f g := simplicialChainMap_comp R (o X) (o Y) (o Z) f g

/-- The functor of the simplicial chain complexes does not depend on the orders of the vertices, up
to isomorphism. -/
theorem simplicialChains_iso : Nonempty (simplicialChains R o ≅ simplicialChains R o') := by
  have h : ∀ (o o' : ∀ X : SimplicialComplexCat.{u}, LinearOrder X.carrier) X,
      simplicialChainMap R (o X) (o' X) (𝟙 X) ≫ simplicialChainMap R (o' X) (o X) (𝟙 X) = 𝟙 _ :=
    fun o o' X => by
      rw [← simplicialChainMap_comp, Category.comp_id, simplicialChainMap_id]
  refine ⟨NatIso.ofComponents (fun X => ⟨simplicialChainMap R (o X) (o' X) (𝟙 X),
    simplicialChainMap R (o' X) (o X) (𝟙 X), h o o' X, h o' o X⟩) fun {X Y} f => ?_⟩
  change simplicialChainMap R (o X) (o Y) f ≫ simplicialChainMap R (o Y) (o' Y) (𝟙 Y) =
    simplicialChainMap R (o X) (o' X) (𝟙 X) ≫ simplicialChainMap R (o' X) (o' Y) f
  rw [← simplicialChainMap_comp, ← simplicialChainMap_comp, Category.comp_id, Category.id_comp]

/-- **Homology as a functor** (p. 70): the `d`-th homology group with coefficients in a commutative
ring `R`, as a functor from the category of abstract simplicial complexes to the category of
`R`-modules. -/
noncomputable def simplicialHomologyFunctor (d : ℕ) : SimplicialComplexCat.{u} ⥤ ModuleCat.{u} R :=
  simplicialChains R o ⋙ HomologicalComplex.homologyFunctor _ _ d

/-- The `d`-th cohomology group with coefficients in a commutative ring `R`, as a contravariant
functor from the category of abstract simplicial complexes to the category of abelian groups. -/
noncomputable def simplicialCohomologyFunctor (d : ℕ) :
    SimplicialComplexCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (simplicialChains R o).op ⋙ TauCeti.ChainComplex.linearYonedaFunctor R (ModuleCat.of R R) ⋙
    HomologicalComplex.homologyFunctor _ _ d ⋙ forget₂ (ModuleCat R) AddCommGrpCat

/-- **Homology as a functor** (p. 70): the homology functor sends a complex to the homology of its
simplicial chain complex, and a simplicial map to the homomorphism of the homology groups that is
induced by its chain map. -/
theorem section_4_3_homology (d : ℕ) :
    (∀ X, (simplicialHomologyFunctor R o d).obj X =
      (letI := o X; orderedSimplicialChainComplex X.complex R).homology d) ∧
    ∀ {X Y : SimplicialComplexCat.{u}} (f : X ⟶ Y), (simplicialHomologyFunctor R o d).map f =
      HomologicalComplex.homologyMap (simplicialChainMap R (o X) (o Y) f) d :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- **Proposition 4.32** (p. 70): for every commutative ring `R` and every `d` there is a
contravariant functor from **ASC** to **Ab** that sends an abstract simplicial complex to its `d`-th
cohomology group with coefficients in `R`. This group is the cohomology of the cochain complex whose
groups are the homomorphisms from the simplicial chain groups to `R`. A simplicial map `f` induces
the homomorphism of the cohomology groups that comes from the composition of the cochains with the
chain map of `f`. The functor does not depend on the orders of the vertices, up to isomorphism. -/
theorem proposition_4_32 (d : ℕ) :
    (∀ X, (simplicialCohomologyFunctor R o d).obj (.op X) = AddCommGrpCat.of
      (((letI := o X; orderedSimplicialChainComplex X.complex R).linearYonedaObj R
        (ModuleCat.of R R)).homology d)) ∧
    (∀ {X Y : SimplicialComplexCat.{u}} (f : X ⟶ Y), ∃ φ :
      (letI := o Y; orderedSimplicialChainComplex Y.complex R).linearYonedaObj R
          (ModuleCat.of R R) ⟶
        (letI := o X; orderedSimplicialChainComplex X.complex R).linearYonedaObj R
          (ModuleCat.of R R),
      (∀ n (c : (letI := o Y; orderedSimplicialChainComplex Y.complex R).X n ⟶ ModuleCat.of R R),
        φ.f n c = (simplicialChainMap R (o X) (o Y) f).f n ≫ c) ∧
      (simplicialCohomologyFunctor R o d).map f.op =
        (forget₂ (ModuleCat R) AddCommGrpCat).map (HomologicalComplex.homologyMap φ d)) ∧
    Nonempty (simplicialCohomologyFunctor R o d ≅ simplicialCohomologyFunctor R o' d) := by
  refine ⟨fun _ => rfl, fun f => ⟨(TauCeti.ChainComplex.linearYonedaFunctor R
    (ModuleCat.of R R)).map (simplicialChainMap R (o _) (o _) f).op, fun _ _ => rfl, rfl⟩, ?_⟩
  obtain ⟨e⟩ := simplicialChains_iso R o' o
  exact ⟨Functor.isoWhiskerRight (NatIso.op e) _⟩

end Homology

/-! ### Group actions as functors -/

/-- **Group actions as functors** (p. 70): an action of a group `G` on an object `X` of a category,
that is a homomorphism `φ` from `G` to the monoid of the morphisms from `X` to itself, is the same
as a functor from the category of `G` that maps its object to `X`. The elements of `G` act as
automorphisms. If `F` is a functor, then the composite of `F` with the functor of the action is the
induced action on `F(X)` (p. 71). -/
theorem section_4_3_actions (G : Type u) [Group G] {C : Type u'} [Category.{v'} C] :
    (∀ (X : C) (φ : G →* End X), (SingleObj.functor φ).obj (SingleObj.star G) = X ∧
      ∀ g : G, (SingleObj.functor φ).map (X := SingleObj.star G) (Y := SingleObj.star G) g =
        (φ g).asHom ∧ IsIso (φ g).asHom) ∧
    (∀ A : SingleObj G ⥤ C, ∃! φ : G →* End (A.obj (SingleObj.star G)), SingleObj.functor φ = A) ∧
    ∀ {D : Type u''} [Category.{v''} D] (F : C ⥤ D) (X : C) (φ : G →* End X),
      SingleObj.functor φ ⋙ F = SingleObj.functor ((F.mapEnd X).comp φ) := by
  refine ⟨fun X φ => ⟨rfl, fun g => ⟨rfl, (φ g⁻¹).asHom, ?_, ?_⟩⟩, fun A => ?_, fun F X φ => rfl⟩
  · have h : φ g⁻¹ * φ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    exact congrArg End.asHom h
  · have h : φ g * φ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    exact congrArg End.asHom h
  · refine ⟨⟨⟨fun g => .of (A.map (X := SingleObj.star G) (Y := SingleObj.star G) g), ?_⟩, ?_⟩,
      ?_, ?_⟩
    · exact End.ext (A.map_id (SingleObj.star G))
    · exact fun g h => End.ext (A.map_comp (X := SingleObj.star G) (Y := SingleObj.star G)
        (Z := SingleObj.star G) h g)
    · rfl
    · rintro φ hφ
      refine MonoidHom.ext fun g => End.ext ?_
      exact eq_of_heq (Functor.hcongr_hom hφ (X := SingleObj.star G) (Y := SingleObj.star G) g)

end CombinatorialAlgebraicTopology
