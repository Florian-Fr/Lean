module

public import TopologicalFLM.AffineFaceSimplex
public import TopologicalFLM.OrbitFaceOrder
public import TopologicalFLM.SheetSigns

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.Sheets
open TopComb

open CategoryTheory Height Height.DoubleCover
open scoped Simplicial
variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K)

private theorem affine_congr {n : ℕ} {v w : Fin (n+1) → V} (h : v = w)
    {hv : Finset.univ.image v ∈ K} {hw : Finset.univ.image w ∈ K} :
    affine v hv = affine w hw := by subst w; rfl

/-- The affine singular simplex on the vertices of a face, in the order used by the solver. -/
def liftedFace (a : Finset V) (ha : a ∈ K) {n : ℕ} (h : a.card = n+1) :
    (Sing K.Realization) _⦋n⦌ :=
  affine (FaceOrder.vertex t.s a h) ((FaceOrder.image_univ t.s a h).symm ▸ ha)

/-- A face and its antipodal translate give one singular simplex in the quotient. -/
def orbitSimplex (a : Finset V) (ha : a ∈ K) {n : ℕ} (h : a.card = n+1) :
    (Sing (QuotientSpace t)) _⦋n⦌ :=
  (singMap (OrbitCover.projection t.map)).app _ (liftedFace t a ha h)

theorem orbitSimplex_flip (a : Finset V) (ha : a ∈ K) {n : ℕ} (h : a.card = n+1)
    (h' : (a.image t.s).card = n+1) :
    orbitSimplex t (a.image t.s) (t.simplicial a ha) h' = orbitSimplex t a ha h := by
  let p := OrbitCover.projection t.map
  let v := FaceOrder.vertex t.s a h
  have eq := FaceOrder.vertex_flip t ha h h'
  have h'v : Finset.univ.image (fun i => t.s (v i)) ∈ K := by
    rw [show (fun i => t.s (v i)) = _ from eq, FaceOrder.image_univ]
    exact t.simplicial a ha
  have lifted : (singMap t.map).app _ (liftedFace t a ha h) =
      liftedFace t (a.image t.s) (t.simplicial a ha) h' :=
    (affine_action t v _ h'v).trans (affine_congr eq)
  change (singMap p).app _ (liftedFace _ _ _ _) = (singMap p).app _ (liftedFace _ _ _ _)
  rw [← lifted]
  apply ((TopCat.of (QuotientSpace t)).toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro z
  exact (OrbitCover.same_fiber t.map t.map_involutive).2 (Or.inr rfl)

/-- The face obtained by deleting the vertex indexed by i. -/
def deleted (a : Finset V) {n : ℕ} (h : a.card = n+2) (i : Fin (n+2)) : Finset V :=
  a.erase (FaceOrder.vertex t.s a h i)

theorem deleted_card (a : Finset V) {n : ℕ} (h : a.card = n+2) (i : Fin (n+2)) :
    (deleted t a h i).card = n+1 := by
  have hv := (FaceOrder.mem_iff t.s a h _).2 ⟨i,rfl⟩
  rw [deleted,Finset.card_erase_of_mem hv,h]
  omega

theorem deleted_mem (a : Finset V) (ha : a ∈ K) {n : ℕ} (h : a.card = n+2) (i : Fin (n+2)) :
    deleted t a h i ∈ K :=
  K.isRelLowerSet_faces.mem_of_le ha (Finset.erase_subset _ _)
    (Finset.card_pos.mp (by rw [deleted_card]; omega))

theorem orbitSimplex_face (a : Finset V) (ha : a ∈ K) {n : ℕ} (h : a.card = n+2) (i : Fin (n+2)) :
    (Sing (QuotientSpace t)).δ i (orbitSimplex t a ha h) =
      orbitSimplex t (deleted t a h i) (deleted_mem t a ha h i) (deleted_card t a h i) := by
  let v := FaceOrder.vertex t.s a h
  have eq : (fun j => v (SimplexCategory.δ i j)) =
      FaceOrder.vertex t.s (deleted t a h i) (deleted_card t a h i) :=
    FaceOrder.vertex_delete t ha h i _
  have hv : Finset.univ.image (fun j => v (SimplexCategory.δ i j)) ∈ K := by
    rw [eq,FaceOrder.image_univ]
    exact deleted_mem t a ha h i
  unfold orbitSimplex
  rw [← SSet.δ_naturality_apply]
  apply congrArg
  exact (affine_face v _ (SimplexCategory.δ i) hv).trans (affine_congr eq)

/-- Every actual ordered orbit face has the cup-power value tested by the height algorithm. -/
theorem orbitSimplex_cupValue (a : Finset V) (ha : a ∈ K) {n : ℕ} (h : a.card = n+2) :
    cycleValue (cupCycles (sheetCocycle t) n) (orbitSimplex t a ha h) =
      BinaryElimination.bit (changes t.s (ordered t.s a)) := by
  rw [← FaceOrder.list_vertex t.s a h]
  exact value_eq_changes t n (liftedFace t a ha h) _ (affine_vertex _ _)

end TopologicalFLM.Algorithms.Sheets
