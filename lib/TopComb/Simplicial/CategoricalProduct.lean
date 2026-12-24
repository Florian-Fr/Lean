module

public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity

/-!
# The category of abstract simplicial complexes and its products

* `TopComb.SimplicialComplexCat`: the category of abstract simplicial complexes and simplicial maps.
  The vertices of a complex are the elements of its vertex type (Mathlib's
  `AbstractSimplicialComplex`).
* `SimplicialComplexCat.nonempty_iso_iff`: two complexes are isomorphic in the category if and only
  if there is a bijection of the vertices that preserves and reflects faces.
* `categoricalProduct K L`: the complex on `V × W` whose faces are the finite sets with both
  projections faces; it is `PreAbstractSimplicialComplex.categoricalProd`, as an
  `AbstractSimplicialComplex`. The triangulation `AbstractSimplicialComplex.orderedProd` of
  `|K| × |L|`, for ordered vertex sets, is a different complex.
* `existsUnique_simplicialMap_prod`, `SimplicialComplexCat.isLimitProd`: **the complex
  `categoricalProduct K L`, with its two projections, is the product of `K` and `L` in the
  category**.
* `categoricalProduct_top`: the product of two full simplices is the full simplex on the product of
  the vertex sets.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Example 4.12, p. 62;
  Definition 4.25 and Proposition 4.26, p. 67.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits PreAbstractSimplicialComplex

universe u

namespace TopComb

variable {V W X : Type*}

/-! ### The product complex -/

/-- The categorical product of two abstract simplicial complexes: the vertices are the pairs of
vertices, and a finite set of pairs is a face if both projections are faces. -/
def categoricalProduct [DecidableEq V] [DecidableEq W] (K : AbstractSimplicialComplex V)
    (L : AbstractSimplicialComplex W) : AbstractSimplicialComplex (V × W) where
  toPreAbstractSimplicialComplex :=
    K.toPreAbstractSimplicialComplex.categoricalProd L.toPreAbstractSimplicialComplex
  singleton_mem p := by
    change Finset.image Prod.fst {p} ∈ K.faces ∧ Finset.image Prod.snd {p} ∈ L.faces
    rw [Finset.image_singleton, Finset.image_singleton]
    exact ⟨K.singleton_mem _, L.singleton_mem _⟩

@[simp] theorem mem_categoricalProduct [DecidableEq V] [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W} {σ : Finset (V × W)} :
    σ ∈ categoricalProduct K L ↔ σ.image Prod.fst ∈ K ∧ σ.image Prod.snd ∈ L := Iff.rfl

/-- The categorical product of two full simplices is a full simplex. -/
theorem categoricalProduct_top [DecidableEq V] [DecidableEq W] :
    categoricalProduct (⊤ : AbstractSimplicialComplex V) (⊤ : AbstractSimplicialComplex W) = ⊤ := by
  ext σ
  change (σ.image Prod.fst).Nonempty ∧ (σ.image Prod.snd).Nonempty ↔ σ.Nonempty
  simp

/-- **The universal property of the categorical product**: for simplicial maps `q₁ : M → K` and
`q₂ : M → L` there is exactly one simplicial map `q` to the product with `p₁ ∘ q = q₁` and
`p₂ ∘ q = q₂`. -/
theorem existsUnique_simplicialMap_prod [DecidableEq V] [DecidableEq W]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    {M : PreAbstractSimplicialComplex X} (q₁ : SimplicialMap M K) (q₂ : SimplicialMap M L) :
    ∃! q : SimplicialMap M (K.categoricalProd L),
      (SimplicialMap.fst K L).comp q = q₁ ∧ (SimplicialMap.snd K L).comp q = q₂ := by
  refine ⟨SimplicialMap.prodMk q₁ q₂, ⟨DFunLike.ext _ _ fun _ => ?_, DFunLike.ext _ _ fun _ => ?_⟩,
    ?_⟩
  · rw [SimplicialMap.comp_apply]
    rfl
  · rw [SimplicialMap.comp_apply]
    rfl
  · rintro q ⟨rfl, rfl⟩
    refine DFunLike.ext _ _ fun x => ?_
    change q x = ((SimplicialMap.fst K L).comp q x, (SimplicialMap.snd K L).comp q x)
    rw [SimplicialMap.comp_apply, SimplicialMap.comp_apply]
    rfl

/-! ### The category -/

/-- The category of abstract simplicial complexes, with simplicial maps as morphisms. -/
structure SimplicialComplexCat : Type (u + 1) where
  /-- The bundled complex on a vertex type. -/
  of ::
  /-- The type of vertices. -/
  carrier : Type u
  /-- The complex. -/
  complex : AbstractSimplicialComplex carrier

namespace SimplicialComplexCat

/-- The simplicial maps between two complexes. The definition of a simplicial map uses decidable
equality of the vertices of the target, which is taken from classical logic here; `ofMap` and
`image_mem` serve for every choice. -/
abbrev Map (X Y : SimplicialComplexCat.{u}) : Type u :=
  @SimplicialMap X.carrier Y.carrier (Classical.decEq _) X.complex.toPreAbstractSimplicialComplex
    Y.complex.toPreAbstractSimplicialComplex

/-- The map of vertices underlying a simplicial map. -/
def Map.toFun {X Y : SimplicialComplexCat.{u}} (f : Map X Y) : X.carrier → Y.carrier :=
  @SimplicialMap.toFun _ _ (Classical.decEq _) _ _ f

theorem Map.image_mem {X Y : SimplicialComplexCat.{u}} [inst : DecidableEq Y.carrier] (f : Map X Y)
    {σ : Finset X.carrier} (h : σ ∈ X.complex) : σ.image f.toFun ∈ Y.complex := by
  obtain rfl : inst = Classical.decEq _ := Subsingleton.elim _ _
  exact @SimplicialMap.map_face' _ _ (Classical.decEq _) _ _ f σ h

/-- A map of the vertices that sends faces to faces is a simplicial map. -/
def Map.mk {X Y : SimplicialComplexCat.{u}} [inst : DecidableEq Y.carrier]
    (f : X.carrier → Y.carrier) (hf : ∀ σ ∈ X.complex, σ.image f ∈ Y.complex) : Map X Y :=
  @SimplicialMap.mk _ _ (Classical.decEq _) _ _ f fun σ hσ => by
    obtain rfl : inst = Classical.decEq _ := Subsingleton.elim _ _
    exact hf σ hσ

open Classical in
noncomputable instance : Category SimplicialComplexCat.{u} where
  Hom := Map
  id X := Map.mk id fun σ hσ => by rwa [Finset.image_id]
  comp f g := Map.mk (g.toFun ∘ f.toFun) fun σ hσ => by
    rw [← Finset.image_image]
    exact g.image_mem (f.image_mem hσ)

variable {X Y Z : SimplicialComplexCat.{u}}

/-- The map of vertices underlying a morphism. -/
def vertexMap (f : X ⟶ Y) : X.carrier → Y.carrier := Map.toFun f

/-- Morphisms send faces to faces. -/
theorem image_mem [DecidableEq Y.carrier] (f : X ⟶ Y) {σ : Finset X.carrier} (h : σ ∈ X.complex) :
    σ.image (vertexMap f) ∈ Y.complex := Map.image_mem f h

/-- A map of the vertices that sends faces to faces, as a morphism. -/
def ofMap [DecidableEq Y.carrier] (f : X.carrier → Y.carrier)
    (hf : ∀ σ ∈ X.complex, σ.image f ∈ Y.complex) : X ⟶ Y := Map.mk f hf

@[simp] theorem vertexMap_ofMap [DecidableEq Y.carrier] (f : X.carrier → Y.carrier)
    (hf : ∀ σ ∈ X.complex, σ.image f ∈ Y.complex) : vertexMap (ofMap f hf : X ⟶ Y) = f := rfl

@[simp] theorem vertexMap_id : vertexMap (𝟙 X) = id := rfl

@[simp] theorem vertexMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    vertexMap (f ≫ g) = vertexMap g ∘ vertexMap f := rfl

/-- Two morphisms that agree on the vertices are equal. -/
@[ext] theorem hom_ext {f g : X ⟶ Y} (h : ∀ v, vertexMap f v = vertexMap g v) : f = g :=
  @SimplicialMap.ext _ _ (Classical.decEq _) _ _ _ _ (funext h)

/-- A bijection of the vertices that preserves and reflects faces is an isomorphism. -/
noncomputable def isoOfEquiv (e : X.carrier ≃ Y.carrier)
    (he : ∀ σ : Finset X.carrier, σ.map e.toEmbedding ∈ Y.complex ↔ σ ∈ X.complex) : X ≅ Y := by
  classical
  exact
  { hom := ofMap e fun σ hσ => by
      have h := (he σ).2 hσ
      rwa [Finset.map_eq_image] at h
    inv := ofMap e.symm fun σ hσ => by
      refine (he _).1 ?_
      rw [Finset.map_eq_image, Finset.image_image]
      simpa using hσ
    hom_inv_id := hom_ext fun v => e.symm_apply_apply v
    inv_hom_id := hom_ext fun v => e.apply_symm_apply v }

/-- **Isomorphisms.** Two complexes are isomorphic in the category if and only if there is a
bijection between their vertices under which the faces correspond. -/
theorem nonempty_iso_iff : Nonempty (X ≅ Y) ↔ ∃ e : X.carrier ≃ Y.carrier,
    ∀ σ : Finset X.carrier, σ.map e.toEmbedding ∈ Y.complex ↔ σ ∈ X.complex := by
  classical
  refine ⟨?_, fun ⟨e, he⟩ => ⟨isoOfEquiv e he⟩⟩
  rintro ⟨i⟩
  have h₁ (v : X.carrier) : vertexMap i.inv (vertexMap i.hom v) = v :=
    congrFun (congrArg vertexMap i.hom_inv_id) v
  have h₂ (v : Y.carrier) : vertexMap i.hom (vertexMap i.inv v) = v :=
    congrFun (congrArg vertexMap i.inv_hom_id) v
  refine ⟨⟨vertexMap i.hom, vertexMap i.inv, h₁, h₂⟩, fun σ => ?_⟩
  rw [Finset.map_eq_image]
  refine ⟨fun h => ?_, fun h => image_mem i.hom h⟩
  have h' := image_mem i.inv h
  rw [Finset.image_image] at h'
  have h₃ : vertexMap i.inv ∘ vertexMap i.hom = id := funext h₁
  change σ.image (vertexMap i.inv ∘ vertexMap i.hom) ∈ X.complex at h'
  rwa [h₃, Finset.image_id] at h'

/-! ### Terminal and initial objects, products -/

/-- The complex with one vertex. -/
def pointObj : SimplicialComplexCat.{u} := of PUnit ⊤

instance : DecidableEq pointObj.{u}.carrier := inferInstanceAs (DecidableEq PUnit)

/-- The complex with one vertex is a terminal object. -/
noncomputable def isTerminalPoint : IsTerminal pointObj.{u} :=
  IsTerminal.ofUniqueHom (fun X => ofMap (Y := pointObj) (fun _ => PUnit.unit) fun σ hσ => by
      change Finset.Nonempty _
      exact Finset.image_nonempty.2 (X.complex.isRelLowerSet_faces hσ).1)
    fun _ _ => hom_ext fun _ => rfl

/-- The complex without vertices. -/
def emptyObj : SimplicialComplexCat.{u} := of PEmpty ⊥

/-- The complex without vertices is an initial object. -/
noncomputable def isInitialEmpty : IsInitial emptyObj.{u} := by
  classical
  exact IsInitial.ofUniqueHom (fun X => ofMap (fun v => v.elim) fun σ hσ => by
      obtain ⟨v, _⟩ := (emptyObj.complex.isRelLowerSet_faces hσ).1
      exact v.elim)
    fun _ _ => hom_ext fun v => v.elim

open Classical in
/-- The categorical product of two complexes, with its projections. -/
noncomputable def prodFan (X Y : SimplicialComplexCat.{u}) : BinaryFan X Y :=
  BinaryFan.mk (P := of (X.carrier × Y.carrier) (categoricalProduct X.complex Y.complex))
    (ofMap Prod.fst fun _ h => h.1) (ofMap Prod.snd fun _ h => h.2)

/-- **The categorical product of two simplicial complexes is their product in the category of
abstract simplicial complexes.** -/
noncomputable def isLimitProd (X Y : SimplicialComplexCat.{u}) : IsLimit (prodFan X Y) := by
  classical
  refine BinaryFan.isLimitMk (fun s => ofMap (fun v => (vertexMap s.fst v, vertexMap s.snd v))
    fun σ hσ => ?_) (fun _ => rfl) (fun _ => rfl) fun s m h₁ h₂ => hom_ext fun v => ?_
  · refine mem_categoricalProduct.2 ?_
    rw [Finset.image_image, Finset.image_image]
    exact ⟨image_mem s.fst hσ, image_mem s.snd hσ⟩
  · exact Prod.ext (congrFun (congrArg vertexMap h₁) v) (congrFun (congrArg vertexMap h₂) v)

instance : HasTerminal SimplicialComplexCat.{u} := isTerminalPoint.hasTerminal

instance : HasInitial SimplicialComplexCat.{u} := isInitialEmpty.hasInitial

instance : HasBinaryProducts SimplicialComplexCat.{u} :=
  have (X Y : SimplicialComplexCat.{u}) : HasLimit (pair X Y) := ⟨⟨⟨_, isLimitProd X Y⟩⟩⟩
  hasBinaryProducts_of_hasLimit_pair _

instance : HasFiniteProducts SimplicialComplexCat.{u} :=
  hasFiniteProducts_of_has_binary_and_terminal

end SimplicialComplexCat

end TopComb
