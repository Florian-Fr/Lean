module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2.Finsupp

@[expose] public section

/-!
# Drawings of graphs in a topological space

A multigraph with vertex set `V` and edge set `E`, loops allowed, is given by the map
`ends : E → Sym2 V` that sends an edge to the unordered pair of its ends; for a simple graph `G`
this is the inclusion `G.edgeSet → Sym2 V`.

* `TopComb.GraphDrawing ends X`: a **drawing** in a space `X` without self-intersections. The
  vertices are different points, an edge is a continuous image of the interval `[0,1]` that joins
  the points of its ends, is injective on the open interval, and whose interior avoids the points
  of the vertices and the interiors of the other edges. The arcs are arbitrary continuous curves,
  without any smoothness or tameness.
* `TopComb.edgeGraph ends S`: the simple graph on `V` in which two vertices are adjacent if an
  edge of `S` joins them. Its components are those of the multigraph with the edges `S`.
* `TopComb.GraphDrawing.support`: the union of the points of all vertices and of the arcs of a set
  `S` of edges. `TopComb.GraphDrawing.regions`: the regions into which the drawing of the edges in
  `S` divides `X`, that is, the connected components of the complement of the support.
* `TopComb.GraphDrawing.restrict`, `TopComb.GraphDrawing.map`: the drawing of a subgraph, and the
  image of a drawing under an injective continuous map.
-/

noncomputable section

open Set Topology unitInterval

namespace TopComb

/-! ### The components of a set -/

/-- The connected components of a subset `U` of a space, as subsets of the space. -/
def components {X : Type*} [TopologicalSpace X] (U : Set X) : Set (Set X) :=
  (fun x => connectedComponentIn U x) '' U

section Components

variable {X : Type*} [TopologicalSpace X] {U F : Set X}

/-- The components of `U` correspond to the connected components of the subspace `U`. -/
def connectedComponentsEquivComponents (U : Set X) :
    ConnectedComponents U ≃ components U :=
  Equiv.ofBijective (Quotient.lift (fun x : U => (⟨connectedComponentIn U x, x, x.2, rfl⟩ :
      components U)) fun x y h => Subtype.ext (by
        have h : connectedComponent x = connectedComponent y := h
        simp only [connectedComponentIn_eq_image x.2, connectedComponentIn_eq_image y.2]
        exact congrArg (Subtype.val '' ·) h)) ⟨fun a b => Quotient.inductionOn₂ a b fun x y h => by
      have h : connectedComponentIn U x = connectedComponentIn U y := congrArg Subtype.val h
      rw [connectedComponentIn_eq_image x.2, connectedComponentIn_eq_image y.2] at h
      exact Quotient.sound (Subtype.val_injective.image_injective h),
    fun ⟨_, x, hx, h⟩ => ⟨Quotient.mk _ ⟨x, hx⟩, Subtype.ext h⟩⟩

/-- A homeomorphism carries components to components. -/
theorem components_image {Y : Type*} [TopologicalSpace Y] (h : X ≃ₜ Y) (U : Set X) :
    components (h '' U) = (h '' ·) '' components U := by
  rw [components, components, image_image, image_image]
  exact image_congr fun x hx => (h.image_connectedComponentIn hx).symm

theorem nonempty_of_mem_components (hF : F ∈ components U) : F.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hF
  exact ⟨x, mem_connectedComponentIn hx⟩

theorem subset_of_mem_components (hF : F ∈ components U) : F ⊆ U := by
  obtain ⟨x, -, rfl⟩ := hF
  exact connectedComponentIn_subset U x

theorem isPreconnected_of_mem_components (hF : F ∈ components U) : IsPreconnected F := by
  obtain ⟨x, -, rfl⟩ := hF
  exact isPreconnected_connectedComponentIn

/-- A component contains every connected subset that it meets. -/
theorem subset_of_mem_components_of_nonempty (hF : F ∈ components U) {C : Set X}
    (hC : IsPreconnected C) (hCU : C ⊆ U) (h : (F ∩ C).Nonempty) : C ⊆ F := by
  obtain ⟨x, -, rfl⟩ := hF
  obtain ⟨y, hy, hyC⟩ := h
  refine Subset.trans ?_ (connectedComponentIn_eq hy).ge
  exact hC.subset_connectedComponentIn hyC hCU

/-- Two components with a common point are equal. -/
theorem eq_of_mem_components {F' : Set X} (hF : F ∈ components U) (hF' : F' ∈ components U)
    (h : (F ∩ F').Nonempty) : F = F' :=
  (subset_of_mem_components_of_nonempty hF' (isPreconnected_of_mem_components hF)
    (subset_of_mem_components hF) (inter_comm F F' ▸ h)).antisymm
    (subset_of_mem_components_of_nonempty hF (isPreconnected_of_mem_components hF')
      (subset_of_mem_components hF') h)

/-- A nonempty connected subset that contains every connected subset that it meets is a
component. -/
theorem mem_components_of_forall (hne : F.Nonempty) (hFU : F ⊆ U) (hF : IsPreconnected F)
    (h : ∀ C : Set X, IsPreconnected C → C ⊆ U → (F ∩ C).Nonempty → C ⊆ F) : F ∈ components U := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, hFU hx, (h _ isPreconnected_connectedComponentIn (connectedComponentIn_subset U x)
    ⟨x, hx, mem_connectedComponentIn (hFU hx)⟩).antisymm (hF.subset_connectedComponentIn hx hFU)⟩

/-- Every nonempty connected subset of `U` lies in a component. -/
theorem exists_components_superset {C : Set X} (hne : C.Nonempty) (hC : IsPreconnected C)
    (hCU : C ⊆ U) : ∃ F ∈ components U, C ⊆ F := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨_, ⟨x, hCU hx, rfl⟩, hC.subset_connectedComponentIn hx hCU⟩

/-- **A criterion for components in a locally connected space**: the components of an open set `U`
are the nonempty connected open subsets whose frontier is disjoint from `U`. -/
theorem mem_components_iff [LocallyConnectedSpace X] (hU : IsOpen U) :
    F ∈ components U ↔
      F.Nonempty ∧ F ⊆ U ∧ IsPreconnected F ∧ IsOpen F ∧ Disjoint (frontier F) U := by
  constructor
  · intro hF
    have ho : IsOpen F := by
      obtain ⟨x, -, rfl⟩ := hF
      exact hU.connectedComponentIn
    refine ⟨nonempty_of_mem_components hF, subset_of_mem_components hF,
      isPreconnected_of_mem_components hF, ho, disjoint_left.2 fun x hx hxU => ?_⟩
    have hx' := mem_connectedComponentIn hxU
    obtain ⟨y, hy, hyF⟩ := mem_closure_iff.1 hx.1 _ (hU.connectedComponentIn (x := x)) hx'
    have h : connectedComponentIn U x = F := eq_of_mem_components ⟨x, hxU, rfl⟩ hF ⟨y, hy, hyF⟩
    exact hx.2 (ho.interior_eq.symm ▸ h ▸ hx')
  · rintro ⟨hne, hFU, hF, ho, hd⟩
    refine mem_components_of_forall hne hFU hF fun C hC hCU h =>
      hC.subset_of_closure_inter_subset ho (inter_comm F C ▸ h) ?_
    rintro x ⟨hx, hxC⟩
    by_contra hxF
    exact disjoint_left.1 hd ⟨hx, fun h => hxF (interior_subset h)⟩ (hCU hxC)

end Components

/-! ### Multigraphs -/

universe u v w

variable {V : Type u} {E : Type v}

/-- The simple graph of a set `S` of edges of a multigraph `ends : E → Sym2 V`: two different
vertices are adjacent if an edge of `S` joins them. -/
def edgeGraph (ends : E → Sym2 V) (S : Set E) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (ends '' S)

variable {ends : E → Sym2 V}

theorem edgeGraph_adj {S : Set E} {x y : V} :
    (edgeGraph ends S).Adj x y ↔ (∃ e ∈ S, ends e = s(x, y)) ∧ x ≠ y := by
  rw [edgeGraph, SimpleGraph.fromEdgeSet_adj]
  rfl

theorem edgeGraph_mono {S S' : Set E} (h : S ⊆ S') : edgeGraph ends S ≤ edgeGraph ends S' :=
  SimpleGraph.fromEdgeSet_mono (image_mono h)

/-- The ends of an edge of `S` are in the same component. -/
theorem reachable_of_mem_ends {S : Set E} {e : E} (he : e ∈ S) {x y : V} (hx : x ∈ ends e)
    (hy : y ∈ ends e) : (edgeGraph ends S).Reachable x y := by
  by_cases h : x = y
  · exact h ▸ .refl _
  · exact SimpleGraph.Adj.reachable
      (edgeGraph_adj.2 ⟨⟨e, he, ((Sym2.mem_and_mem_iff h).1 ⟨hx, hy⟩)⟩, h⟩)

/-- **A drawing** of the multigraph `ends : E → Sym2 V` in a space `X`, without
self-intersections. -/
structure GraphDrawing (ends : E → Sym2 V) (X : Type w) [TopologicalSpace X] where
  /-- The point of a vertex. -/
  point : V → X
  /-- The curve of an edge. -/
  arc : E → C(I, X)
  /-- Different vertices have different points. -/
  point_injective : Function.Injective point
  /-- The curve of an edge joins the points of its ends. -/
  arc_ends : ∀ e, s(arc e 0, arc e 1) = (ends e).map point
  /-- The curve of an edge is injective on the open interval. -/
  arc_injOn : ∀ e, InjOn (arc e) (Ioo 0 1)
  /-- The interior of an edge contains no vertex. -/
  arc_ne_point : ∀ e, ∀ t ∈ Ioo (0 : I) 1, ∀ v, arc e t ≠ point v
  /-- The interiors of different edges are disjoint. -/
  arc_ne_arc : ∀ e e', e ≠ e' → ∀ t ∈ Ioo (0 : I) 1, ∀ t' ∈ Ioo (0 : I) 1, arc e t ≠ arc e' t'

namespace GraphDrawing

variable {X : Type w} [TopologicalSpace X] (D : GraphDrawing ends X)

/-- The union of the points of all vertices and of the curves of the edges in `S`. -/
def support (S : Set E) : Set X :=
  range D.point ∪ ⋃ e ∈ S, range (D.arc e)

/-- **The regions** into which the drawing of the vertices and of the edges in `S` divides the
space: the connected components of the complement of the support. -/
def regions (S : Set E) : Set (Set X) :=
  components (D.support S)ᶜ

/-- The interior of an edge in the drawing. -/
def interior (e : E) : Set X :=
  D.arc e '' Ioo 0 1

variable {D} {S : Set E}

theorem point_mem_support (v : V) : D.point v ∈ D.support S :=
  Or.inl (mem_range_self v)

theorem arc_mem_support {e : E} (he : e ∈ S) (t : I) : D.arc e t ∈ D.support S :=
  Or.inr (mem_biUnion he (mem_range_self t))

variable (D)

theorem support_mono {S S' : Set E} (h : S ⊆ S') : D.support S ⊆ D.support S' :=
  union_subset_union_right _ (biUnion_subset_biUnion_left h)

theorem isCompact_support [Finite V] (hS : S.Finite) : IsCompact (D.support S) :=
  (finite_range D.point).isCompact.union
    (hS.isCompact_biUnion fun e _ => isCompact_range (D.arc e).continuous)

theorem mem_Ioo_or (t : I) : t ∈ Ioo (0 : I) 1 ∨ t = 0 ∨ t = 1 := by
  by_cases h₀ : t = 0
  · exact Or.inr (Or.inl h₀)
  · by_cases h₁ : t = 1
    · exact Or.inr (Or.inr h₁)
    · exact Or.inl ⟨unitInterval.pos_iff_ne_zero.2 h₀, unitInterval.lt_one_iff_ne_one.2 h₁⟩

variable {D}

/-- The end points of a curve are the points of the ends of the edge. -/
theorem exists_mem_ends (e : E) {t : I} (ht : t = 0 ∨ t = 1) :
    ∃ v ∈ ends e, D.point v = D.arc e t := by
  have h : D.arc e t ∈ s(D.arc e 0, D.arc e 1) := by
    rcases ht with rfl | rfl <;> simp
  rwa [D.arc_ends, Sym2.mem_map] at h

theorem point_mem_range_arc {e : E} {v : V} (hv : v ∈ ends e) : D.point v ∈ range (D.arc e) := by
  have h : D.point v ∈ (ends e).map D.point := Sym2.mem_map.2 ⟨v, hv, rfl⟩
  rw [← D.arc_ends, Sym2.mem_iff] at h
  exact h.elim (fun h => ⟨0, h.symm⟩) fun h => ⟨1, h.symm⟩

/-- A vertex on the curve of an edge is an end of the edge. -/
theorem mem_ends_of_arc_eq {e : E} {t : I} {v : V} (h : D.arc e t = D.point v) : v ∈ ends e := by
  obtain ⟨v', hv', h'⟩ := D.exists_mem_ends e
    ((mem_Ioo_or t).resolve_left fun ht => D.arc_ne_point e t ht v h)
  rwa [← D.point_injective (h'.trans h)]

theorem range_arc_subset (e : E) : range (D.arc e) ⊆ range D.point ∪ D.interior e := by
  rintro _ ⟨t, rfl⟩
  rcases mem_Ioo_or t with ht | ht
  · exact Or.inr (mem_image_of_mem _ ht)
  · obtain ⟨v, -, hv⟩ := D.exists_mem_ends e ht
    exact Or.inl ⟨v, hv⟩

/-- The support is the disjoint union of the points of the vertices and the interiors of the
edges. -/
theorem support_eq (S : Set E) : D.support S = range D.point ∪ ⋃ e ∈ S, D.interior e := by
  refine Subset.antisymm (union_subset subset_union_left (iUnion₂_subset fun e he =>
    (range_arc_subset e).trans (union_subset_union_right _ (subset_biUnion_of_mem he))))
    (union_subset_union_right _ (iUnion₂_mono fun e _ => image_subset_range _ _))

theorem interior_nonempty (e : E) : (D.interior e).Nonempty :=
  (nonempty_Ioo.2 zero_lt_one).image _

theorem isPreconnected_interior (e : E) : IsPreconnected (D.interior e) :=
  isPreconnected_Ioo.image _ (D.arc e).continuous.continuousOn

/-- The interior of an edge is disjoint from the drawing of the other edges. -/
theorem disjoint_interior_support {e : E} (he : e ∉ S) :
    Disjoint (D.interior e) (D.support S) := by
  rw [support_eq, disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ (⟨v, hv⟩ | h)
  · exact D.arc_ne_point e t ht v hv.symm
  · obtain ⟨e', he', t', ht', h⟩ := mem_iUnion₂.1 h
    exact D.arc_ne_arc e e' (fun h => he (h ▸ he')) t ht t' ht' h.symm

theorem support_insert (e : E) (S : Set E) :
    D.support (insert e S) = D.support S ∪ D.interior e := by
  rw [support_eq, support_eq, biUnion_insert, union_comm (D.interior e), union_assoc]

/-! ### Subgraphs and images -/

/-- **The drawing of a subgraph**: a multigraph `ends'` with injective maps of the vertices and of
the edges to those of `ends`, compatible with the ends. -/
@[simps]
def restrict (D : GraphDrawing ends X) {V' E' : Type*} {ends' : E' → Sym2 V'} (i : V' → V)
    (j : E' → E) (hi : Function.Injective i) (hj : Function.Injective j)
    (h : ∀ e, ends (j e) = (ends' e).map i) : GraphDrawing ends' X where
  point v := D.point (i v)
  arc e := D.arc (j e)
  point_injective := D.point_injective.comp hi
  arc_ends e := by rw [D.arc_ends, h, Sym2.map_map]; rfl
  arc_injOn e := D.arc_injOn (j e)
  arc_ne_point e t ht v := D.arc_ne_point (j e) t ht (i v)
  arc_ne_arc e e' he := D.arc_ne_arc (j e) (j e') (hj.ne he)

/-- **The image of a drawing** under an injective continuous map. -/
@[simps]
def map (D : GraphDrawing ends X) {Y : Type*} [TopologicalSpace Y] (f : C(X, Y))
    (hf : Function.Injective f) : GraphDrawing ends Y where
  point v := f (D.point v)
  arc e := f.comp (D.arc e)
  point_injective := hf.comp D.point_injective
  arc_ends e := by
    refine (congrArg (Sym2.map f) (D.arc_ends e)).trans ?_
    rw [Sym2.map_map]
    rfl
  arc_injOn e := hf.injOn.comp (D.arc_injOn e) (mapsTo_univ _ _)
  arc_ne_point e t ht v h := D.arc_ne_point e t ht v (hf h)
  arc_ne_arc e e' he t ht t' ht' h := D.arc_ne_arc e e' he t ht t' ht' (hf h)

theorem support_map {Y : Type*} [TopologicalSpace Y] (f : C(X, Y)) (hf : Function.Injective f) :
    (D.map f hf).support S = f '' D.support S := by
  rw [support, support, image_union, image_iUnion₂, ← range_comp]
  exact congrArg₂ (· ∪ ·) rfl (iUnion₂_congr fun e _ => (range_comp f (D.arc e) :
    range (f ∘ D.arc e) = _))

/-- A homeomorphism does not change the regions. -/
theorem regions_map {Y : Type*} [TopologicalSpace Y] (h : X ≃ₜ Y) :
    (D.map (h : C(X, Y)) h.injective).regions S = (h '' ·) '' D.regions S := by
  rw [regions, support_map, regions, ← components_image, image_compl_eq h.bijective]
  rfl

end GraphDrawing

end TopComb
