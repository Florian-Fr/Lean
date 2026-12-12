module

public import TopComb.Connectivity.Polyhedron
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.NDRPair

/-!
# Polyhedra of precomplexes in the full simplex

The nerve toolkit works with precomplexes (Mathlib's `PreAbstractSimplicialComplex`), which need
not contain every vertex: deletions, links and joins of subcomplexes are precomplexes. The
polyhedron of a precomplex `P` on `ι` is taken inside the weak realization of the full simplex
`⊤` on `ι`, as `TopComb.Nerve.Poly P := poly ⊤ P`. Every ambient complex containing `P` gives a
homeomorphic space (`TopComb.Nerve.polyHomeomorph`).
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex

namespace TopComb.Nerve

variable {ι : Type*}

/-- The polyhedron of a precomplex `P`, inside the weak realization of the full simplex on its
vertex type. -/
abbrev Poly (P : PreAbstractSimplicialComplex ι) : Type _ :=
  ↥(poly (⊤ : AbstractSimplicialComplex ι) P)

/-- The polyhedron of `P` inside an ambient complex `K ⊇ P` is homeomorphic to `Poly P`. -/
def polyHomeomorph (P : PreAbstractSimplicialComplex ι) {K : AbstractSimplicialComplex ι}
    (hK : P ≤ K.toPreAbstractSimplicialComplex) : Poly P ≃ₜ poly K P :=
  P.topRealizationHomeomorph hK

/-- The realization of an abstract simplicial complex is the polyhedron of its underlying
precomplex. -/
def realizationHomeomorph (K : AbstractSimplicialComplex ι) :
    Realization K ≃ₜ Poly K.toPreAbstractSimplicialComplex :=
  ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr (poly_self K).symm)).trans
    (polyHomeomorph _ le_rfl).symm

theorem isClosed_poly_top (P : PreAbstractSimplicialComplex ι) :
    IsClosed (poly (⊤ : AbstractSimplicialComplex ι) P) :=
  isClosed_poly _ (PreAbstractSimplicialComplex.le_top P)

/-- An injective relabeling of the vertices is a homeomorphism of polyhedra. -/
def relabelHomeomorph {α β : Type*} [DecidableEq β] (P : PreAbstractSimplicialComplex α)
    (f : α ↪ β) : Poly P ≃ₜ Poly (P.map f) :=
  P.relabelingHomeomorph f (PreAbstractSimplicialComplex.le_top P)
    (PreAbstractSimplicialComplex.le_top _)

/-- Equal precomplexes have homeomorphic polyhedra. -/
def congrHomeomorph {P Q : PreAbstractSimplicialComplex ι} (h : P = Q) : Poly P ≃ₜ Poly Q :=
  Homeomorph.setCongr (by rw [h])

/-- The preimage of a precomplex along an embedding of vertex types. -/
def comap {α β : Type*} (f : α ↪ β) (P : PreAbstractSimplicialComplex β) :
    PreAbstractSimplicialComplex α where
  faces := {s | s.map f ∈ P}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨Finset.map_nonempty.1 (P.isRelLowerSet_faces hs).1, fun t hts ht => ?_⟩
    exact (P.isRelLowerSet_faces hs).2 (Finset.map_subset_map.2 hts) ht.map

theorem mem_comap {α β : Type*} {f : α ↪ β} {P : PreAbstractSimplicialComplex β}
    {s : Finset α} : s ∈ comap f P ↔ s.map f ∈ P :=
  Iff.rfl

/-- The barycentric support of the image of a point under `PreCx.polyHomeomorph`. -/
theorem support_polyHomeomorph (K : AbstractSimplicialComplex ι)
    {P : PreAbstractSimplicialComplex ι} (hP : P ≤ K.toPreAbstractSimplicialComplex)
    (y : (PreCx.toCx P).Realization) :
    ((PreCx.polyHomeomorph K hP y : poly K P) : K.Realization).1.support =
      y.1.support.map (Function.Embedding.subtype _) := by
  classical
  have h : ((PreCx.polyHomeomorph K hP y : poly K P) : K.Realization).1 =
      Finsupp.mapDomain (Function.Embedding.subtype _) y.1 :=
    PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val _ _ (PreCx.toCx_map P) rfl
      hP y
  rw [h, Finsupp.mapDomain_support_of_injective (Function.Embedding.subtype _).injective,
    Finset.map_eq_image]

/-- Inside the polyhedron of `N`, the points with support in `M` (the polyhedron of `M ⊓ N`)
form a cofibration. -/
theorem hasHomotopyExtensionProperty_support_mem (M N : PreAbstractSimplicialComplex ι) :
    TauCeti.HasHomotopyExtensionProperty {p : Poly N | (p : Realization ⊤).1.support ∈ M} := by
  let e := PreCx.polyHomeomorph (⊤ : AbstractSimplicialComplex ι)
    (PreAbstractSimplicialComplex.le_top N)
  have h := ((PreCx.toCx N).hasHomotopyExtensionProperty_setOf_support_mem
    (comap (Function.Embedding.subtype _) M)).image e
  convert h using 1
  ext p
  constructor
  · intro hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    change (e.symm p).1.support.map _ ∈ M
    rw [← support_polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top N),
      e.apply_symm_apply]
    exact hp
  · rintro ⟨y, hy, rfl⟩
    change (e y : Realization ⊤).1.support ∈ M
    rw [support_polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top N)]
    exact hy

end TopComb.Nerve
