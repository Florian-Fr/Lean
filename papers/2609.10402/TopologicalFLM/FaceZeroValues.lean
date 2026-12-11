module

public import TopologicalFLM.SingularFaceProducts
public import TopologicalFLM.WordExpansion
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

@[expose] public section
noncomputable section

namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb

open CategoryTheory MonoidalCategory TauCeti FieldMatrix
open Height (Sing)
open Height.DoubleCover (vertexAt)
attribute [local instance 1500] ModuleCat.instLinear
set_option backward.isDefEq.respectTransparency false

variable {F V : Type} [Field F] [LinearOrder V] {K : AbstractSimplicialComplex V}
variable (fs : Facets V) (h : Presentation fs)
variable (full : ∀ a, a ∈ faces fs ↔ a ∈ K)

include full in
theorem face_word {s : Finset V} (hs : s ∈ K) : ∃ w ∈ fs, w.toFinset = s := by
  exact List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_erase.mp ((full s).mpr hs)).2)

include h full in
theorem singleton_listed (v : V) : [v] ∈ level fs 0 := by
  obtain ⟨w,hw,he⟩ := face_word fs full (K.singleton_mem v)
  have hv : v ∈ w := List.mem_toFinset.mp (he ▸ Finset.mem_singleton_self _)
  exact mem_level.mpr ⟨h.closed _ hw [v] (List.singleton_sublist.mpr hv) (by simp),rfl⟩

theorem boundaries_zero : B F fs 0 = ⊥ := space_nil _

omit [LinearOrder V] in
theorem singleton_of_level {w : List V} (hw : w ∈ level fs 0) : ∃ v, w = [v] :=
  List.length_eq_one_iff.mp (mem_level.mp hw).2

omit [Field F] [LinearOrder V] in
private theorem pairwise_same {f : V → F} {w : List V}
    (h : w.Pairwise (fun i j => f i = f j)) {i j : V} (hi : i ∈ w) (hj : j ∈ w) : f i = f j :=
  h.forall_of_forall_of_flip (R := fun i j => f i = f j) (fun _ _ => rfl) (h.imp (fun e => e.symm)) hi hj

include h full in
theorem cycle_constant_on_edge (x : Vec F (faceWidth fs 0)) (hx : x ∈ Z F fs 0) {i j : V}
    (hedge : ({i,j} : Finset V) ∈ K) : eval (level fs 0) x [i] = eval (level fs 0) x [j] := by
  obtain ⟨w,hw,he⟩ := face_word fs full hedge
  apply pairwise_same (w := w) (f := fun v => eval (level fs 0) x [v])
  · apply List.pairwise_of_forall_sublist
    intro a b sub
    have hp : [a,b] ∈ level fs 1 := mem_level.mpr ⟨h.closed _ hw _ sub (by simp),rfl⟩
    have hz := (cycles_iff ..).mp hx _ hp
    exact (sub_eq_zero.mp (by simpa [delta_cons] using hz)).symm
  · exact List.mem_toFinset.mp (he ▸ Finset.mem_insert_self ..)
  · exact List.mem_toFinset.mp (he ▸ (by simp : j ∈ ({i,j} : Finset V)))

/-- Evaluation on the affine 0-simplex of a vertex is singular degree-zero evaluation. -/
theorem cycleWord_vertex (z : (singularCx F K.Realization).cycles 0) (v : V) :
    cycleWord 0 z [v] = singularCohomologyZeroEval (X := TopCat.of K.Realization) (K.vertex v)
      ((singularCx F K.Realization).homologyπ 0 z) := by
  let tuple : Fin 1 → V := fun _ => v
  have ht : Finset.univ.image tuple ∈ K := by
    have hs : ({v} : Finset V) ∈ K := K.singleton_mem v
    simpa [tuple] using hs
  have ha : TopCat.toSSetObj₀Equiv (Sheets.affine tuple ht) = K.vertex v := by
    rw [TopCat.toSSetObj₀Equiv_apply]
    exact (congrArg ((TopCat.of K.Realization).toSSetObjEquiv _ (Sheets.affine tuple ht))
      (Subsingleton.elim _ _)).trans (Sheets.affine_vertex tuple ht 0)
  have hsing := (TopCat.toSSetObj₀Equiv (X := TopCat.of K.Realization)).eq_symm_apply.mpr ha
  change pullWord 0 _ (List.ofFn tuple) = _
  rw [pull_ofFn _ _ tuple ht,hsing,cochainValuesEquiv_apply]
  exact (singularCohomologyZeroEval_homologyπ (X := TopCat.of K.Realization) (k := F) (K.vertex v) z).symm

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
