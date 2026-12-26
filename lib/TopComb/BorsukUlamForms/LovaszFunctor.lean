module

public import TopComb.Index.BoxComplexRetraction
public import Mathlib.CategoryTheory.Functor.Basic

/-!
# The functor of J. W. Walker

For a finite graph `G` the order complex `L(G)` of the closed sets of vertices has a free
involution, which sends a set to the set of its common neighbors. J. W. Walker proved that `L` is a
functor from the category of finite graphs to the category of spaces with a free involution and of
equivariant homotopy classes of equivariant maps.

A graph homomorphism `g : G → H` does not preserve closed sets, and the map `A ↦ CN²(g(A))` of the
closed sets does not commute with the involutions. The equivariant map `|L(G)| → |L(H)|` is here the
composition of the embedding `|L(G)| → |B(G)|` into the box complex, of the map `|B(G)| → |B(H)|`
induced by `g`, and of the retraction `|B(H)| → |L(H)|`. The box complex is a functor to spaces with
involutions, and the retraction followed by the embedding is equivariantly homotopic to the
identity. So this composition is compatible with the composition of homomorphisms up to equivariant
homotopy.

* `equivariantHomotopic_embedding_retraction`: the retraction of the box complex to the Lovász
  complex and the embedding are inverse to each other up to equivariant homotopy.
* `inducedMap g`: the equivariant map `|L(G)| → |L(H)|` of a homomorphism `g`.
* `AntipodalityCat`: the category of spaces with a free involution; its morphisms are the homotopy
  classes of equivariant maps.
* `FiniteGraphCat`: the category of finite graphs.
* `lovaszFunctor`: **the functor of Walker** `FiniteGraphCat ⥤ AntipodalityCat`.

## References

* J. W. Walker, *From graphs to ortholattices and equivariant maps*, J. Combin. Theory Ser. B 35
  (1983), 171–192.
* P. Csorba, C. Lange, I. Schurr, A. Wassmer, *Box complexes, neighborhood complexes, and the
  chromatic number*, J. Combin. Theory Ser. A 108 (2004), 159–168, arXiv:math/0310339.
* A. Björner, *Topological methods*, in: Handbook of Combinatorics (R. L. Graham, M. Grötschel,
  L. Lovász, eds.), Elsevier, 1995, pp. 1819–1872, Section 4.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex CategoryTheory TopComb.Lovasz

namespace TopComb.BorsukUlamForms

universe u

/-! ### The box complex as a functor -/

section Box

variable {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}

/-- The map of the box complexes of a homomorphism moves the coordinates of a point. -/
theorem boxEquivariantMap_val (g : G →g H) (x : (boxComplex G).Realization) :
    (boxEquivariantMap g x).1 = Finsupp.mapDomain (shoresMap g) x.1 := by
  let := Classical.decEq W
  exact PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val (boxMap g) x

variable (G) in
theorem boxEquivariantMap_id :
    boxEquivariantMap (SimpleGraph.Hom.id : G →g G) =
      EquivariantMap.id ℤˣ (boxComplex G).Realization := by
  refine EquivariantMap.ext fun x => Subtype.ext ?_
  rw [boxEquivariantMap_val, show shoresMap (SimpleGraph.Hom.id : G →g G) = id from
    funext fun v => by rcases v with v | v <;> rfl, Finsupp.mapDomain_id]
  rfl

theorem boxEquivariantMap_comp (h : H →g K) (g : G →g H) :
    boxEquivariantMap (h.comp g) = (boxEquivariantMap h).comp (boxEquivariantMap g) := by
  refine EquivariantMap.ext fun x => Subtype.ext ?_
  rw [EquivariantMap.comp_apply, boxEquivariantMap_val, boxEquivariantMap_val,
    boxEquivariantMap_val, ← Finsupp.mapDomain_comp]
  congr 1
  funext v
  rcases v with v | v <;> rfl

end Box

/-! ### The equivariant map of a homomorphism -/

section Maps

variable {V W U : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype U]
  [DecidableEq U] (G : SimpleGraph V) [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
  {K : SimpleGraph U} [DecidableRel K.Adj]

/-- The map `straighten` of the box complex as an equivariant map. -/
def straightenEquivariant :
    EquivariantMap ℤˣ (boxComplex G).Realization (boxComplex G).Realization where
  toContinuousMap := straighten G
  map_smul' g p := by
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_smul, one_smul]
    · change cut _ _ = _ • cut _ _
      rw [neg_cut, shoreMass_neg, boxRetract_neg]

theorem equivariantHomotopic_id_straighten :
    EquivariantHomotopic (EquivariantMap.id ℤˣ (boxComplex G).Realization)
      (straightenEquivariant G) := by
  refine ⟨⟨(straightenHomotopy G).toHomotopy, fun t g p => ?_⟩⟩
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [one_smul, one_smul]
  · refine Subtype.ext (Finsupp.ext fun x => ?_)
    rw [boxComplex_neg_one_smul_apply]
    change (Nerve.realizationLine t _ _ (support_union_cut_mem (G := G) _)).1 x =
      (Nerve.realizationLine t _ _ (support_union_cut_mem (G := G) _)).1 (Shores.swap x)
    rw [Nerve.realizationLine_apply, Nerve.realizationLine_apply]
    have h := (straightenEquivariant G).map_smul (-1) p
    exact congrArg₂ (· + ·) (congrArg _ (boxComplex_neg_one_smul_apply p x))
      (congrArg _ ((congrArg (fun q : (boxComplex G).Realization => q.1 x) h).trans
        (boxComplex_neg_one_smul_apply _ x)))

theorem equivariantHomotopic_straighten :
    EquivariantHomotopic (straightenEquivariant G)
      ((lovaszEmbedding G).comp (lovaszRetraction G)) := by
  refine ⟨⟨(moveCutHomotopy G).toHomotopy, fun t g p => ?_⟩⟩
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [one_smul, one_smul]
  · change cut _ _ = _ • cut _ _
    rw [neg_cut, shoreMass_neg, boxRetract_neg]
    congr 1
    ring

/-- **The box complex and the Lovász complex are equivariantly homotopy equivalent** by the
retraction and the embedding: the composition `|B(G)| → |L(G)| → |B(G)|` is equivariantly homotopic
to the identity (P. Csorba, C. Lange, I. Schurr and A. Wassmer). -/
theorem equivariantHomotopic_embedding_retraction :
    EquivariantHomotopic ((lovaszEmbedding G).comp (lovaszRetraction G))
      (EquivariantMap.id ℤˣ (boxComplex G).Realization) :=
  ((equivariantHomotopic_id_straighten G).trans (equivariantHomotopic_straighten G)).symm

/-- The composition `|L(G)| → |B(G)| → |L(G)|` is the identity. -/
theorem retraction_comp_embedding :
    (lovaszRetraction G).comp (lovaszEmbedding G) =
      EquivariantMap.id ℤˣ (lovaszComplex G).Realization :=
  EquivariantMap.ext fun z => boxRetract_cut (1 / 2) z

variable {G}

/-- **The equivariant map of a graph homomorphism** `g : G → H` between the Lovász complexes. -/
def inducedMap (g : G →g H) :
    EquivariantMap ℤˣ (lovaszComplex G).Realization (lovaszComplex H).Realization :=
  (lovaszRetraction H).comp ((boxEquivariantMap g).comp (lovaszEmbedding G))

variable (G) in
theorem inducedMap_id : inducedMap (SimpleGraph.Hom.id : G →g G) =
    EquivariantMap.id ℤˣ (lovaszComplex G).Realization := by
  rw [inducedMap, boxEquivariantMap_id, EquivariantMap.id_comp, retraction_comp_embedding]

theorem equivariantHomotopic_inducedMap_comp (h : H →g K) (g : G →g H) :
    EquivariantHomotopic (inducedMap (h.comp g)) ((inducedMap h).comp (inducedMap g)) := by
  rw [inducedMap, boxEquivariantMap_comp]
  exact (((equivariantHomotopic_embedding_retraction H).symm.comp_right
    ((boxEquivariantMap g).comp (lovaszEmbedding G))).comp_left (boxEquivariantMap h)).comp_left
      (lovaszRetraction K)

end Maps

/-! ### The categories -/

/-- **An antipodality space**: a topological space with a free involution, the action of `-1`. -/
structure AntipodalityCat where
  /-- The points of the space. -/
  carrier : Type u
  [topology : TopologicalSpace carrier]
  [action : MulAction ℤˣ carrier]
  [continuous_smul : ContinuousConstSMul ℤˣ carrier]
  /-- The involution has no fixed points. -/
  free : IsFreeAction ℤˣ carrier

attribute [instance] AntipodalityCat.topology AntipodalityCat.action
  AntipodalityCat.continuous_smul

/-- The composition of homotopy classes of equivariant maps. -/
def compClasses {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction ℤˣ X] [MulAction ℤˣ Y] [MulAction ℤˣ Z] (a : EquivariantHomotopyClasses ℤˣ X Y)
    (b : EquivariantHomotopyClasses ℤˣ Y Z) : EquivariantHomotopyClasses ℤˣ X Z :=
  Quotient.map₂ (fun f g => g.comp f)
    (fun _ f' h _ _ h' => (h.comp_left _).trans (h'.comp_right f')) a b

/-- The category of antipodality spaces and of the homotopy classes of equivariant maps, for
homotopies through equivariant maps. -/
instance : Category AntipodalityCat.{u} where
  Hom X Y := EquivariantHomotopyClasses ℤˣ X.carrier Y.carrier
  id X := .mk (.id ℤˣ X.carrier)
  comp := compClasses
  id_comp f := by
    induction f using Quotient.ind
    rfl
  comp_id f := by
    induction f using Quotient.ind
    rfl
  assoc f g h := by
    induction f using Quotient.ind
    induction g using Quotient.ind
    induction h using Quotient.ind
    rfl

/-- A finite graph. -/
structure FiniteGraphCat where
  /-- The set of the vertices. -/
  vertices : Type u
  [fintype : Fintype vertices]
  [decidableEq : DecidableEq vertices]
  /-- The graph. -/
  graph : SimpleGraph vertices
  [decidableRel : DecidableRel graph.Adj]

attribute [instance] FiniteGraphCat.fintype FiniteGraphCat.decidableEq FiniteGraphCat.decidableRel

/-- The category of finite graphs; the morphisms are the graph homomorphisms. -/
instance : Category FiniteGraphCat.{u} where
  Hom G H := G.graph →g H.graph
  id _ := SimpleGraph.Hom.id
  comp g h := h.comp g

/-- **The functor of J. W. Walker**: it sends a finite graph `G` to the realization of the complex
`L(G)` with the involution given by the common neighbors, and a homomorphism `g` to the equivariant
homotopy class of `inducedMap g`. -/
def lovaszFunctor : FiniteGraphCat.{u} ⥤ AntipodalityCat.{u} where
  obj G := { carrier := (lovaszComplex G.graph).Realization
             free := isFreeAction_lovaszComplex G.graph }
  map g := .mk (inducedMap g)
  map_id G := congrArg _ (inducedMap_id G.graph)
  map_comp g h := EquivariantHomotopyClasses.mk_eq_mk_iff.2
    (equivariantHomotopic_inducedMap_comp h g)

end TopComb.BorsukUlamForms
