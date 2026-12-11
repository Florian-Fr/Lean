module

public import TopComb.Cohomology.DoubleCover.SheetCup
public import TopologicalFLM.FacetAction
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.Sheets
open TopComb

open CategoryTheory Convexity AbstractSimplicialComplex Height Height.DoubleCover
open scoped Simplicial
variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V}

/-- A tuple of vertices carried by one face defines an affine singular simplex. -/
def faceMap {n : ℕ} (v : Fin (n+1) → V) (h : Finset.univ.image v ∈ K) :
    PreAbstractSimplicialComplex.SimplicialMap
      (⊤ : AbstractSimplicialComplex (Fin (n+1))).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex :=
  ⟨v, fun {a} ha => K.isRelLowerSet_faces.mem_of_le h
    (Finset.image_subset_image (Finset.subset_univ a)) ((show a.Nonempty from ha).image v)⟩

def affine {n : ℕ} (v : Fin (n+1) → V) (h : Finset.univ.image v ∈ K) :
    (Sing K.Realization) _⦋n⦌ :=
  ((TopCat.of K.Realization).toSSetObjEquiv _).symm
    ((faceMap v h).realizationMap.comp ⟨realizationTopHomeomorphStdSimplex.symm,realizationTopHomeomorphStdSimplex.symm.continuous⟩)

theorem affine_weights {n : ℕ} (v : Fin (n+1) → V) (h : Finset.univ.image v ∈ K)
    (z : StdSimplex ℝ (Fin (n+1))) :
    (((TopCat.of K.Realization).toSSetObjEquiv _ (affine v h) z).val) = z.weights.mapDomain v := by
  rw [affine,Equiv.apply_symm_apply,ContinuousMap.comp_apply,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  apply congrArg (Finsupp.mapDomain v)
  ext i
  exact realizationTopHomeomorphStdSimplex_symm_apply_val z i

theorem affine_vertex {n : ℕ} (v : Fin (n+1) → V) (h : Finset.univ.image v ∈ K) (i : Fin (n+1)) :
    vertexAt (affine v h) i = K.vertex (v i) := by
  apply Subtype.ext
  rw [vertexAt,affine_weights,StdSimplex.weights_single, Finsupp.mapDomain_single, vertex_val]

/-- Restricting an affine simplex along an ordinal map reindexes its tuple of vertices. -/
theorem affine_face {m n : ℕ} (v : Fin (n+1) → V) (h : Finset.univ.image v ∈ K) (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (h' : Finset.univ.image (fun i => v (θ i)) ∈ K) :
    (Sing K.Realization).map θ.op (affine v h) = affine (fun i => v (θ i)) h' := by
  apply ((TopCat.of K.Realization).toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  rw [TopCat.toSSetObjEquiv_naturality_apply,affine_weights,affine_weights,StdSimplex.weights_map]
  exact (Finsupp.mapDomain_comp ..).symm

theorem affine_action {n : ℕ} (t : Involution K) (v : Fin (n+1) → V) (h : Finset.univ.image v ∈ K)
    (h' : Finset.univ.image (fun i => t.s (v i)) ∈ K) :
    (singMap t.map).app _ (affine v h) = affine (fun i => t.s (v i)) h' := by
  apply ((TopCat.of K.Realization).toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,ContinuousMap.comp_apply,affine_weights]
  change (t.simplicialMap.realizationMap _).val = _
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,affine_weights]
  exact (Finsupp.mapDomain_comp ..).symm

end TopologicalFLM.Algorithms.Sheets
