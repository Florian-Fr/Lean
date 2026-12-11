module

public import TopologicalFLM.FaceZeroValues
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cell
public import Mathlib.Data.List.Sort

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb

open AbstractSimplicialComplex FieldMatrix
variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V}

def cellWord {d : ℕ} (c : RealizationCell K d) : List V := List.ofFn c.vertexEmbedding

theorem cellWord_set {d : ℕ} (c : RealizationCell K d) : (cellWord c).toFinset = c.val.val := by
  have e : (cellWord c).toFinset = Finset.univ.image c.vertexEmbedding := by
    ext i;simp only [cellWord,List.mem_toFinset,List.mem_ofFn,Finset.mem_image,Finset.mem_univ,true_and]
  exact e.trans c.image_vertexEmbedding

theorem cellWord_sorted {d : ℕ} (c : RealizationCell K d) : (cellWord c).Pairwise (· < ·) :=
  List.pairwise_ofFn.mpr c.strictMono_vertexEmbedding

theorem cellWord_delete {d : ℕ} (c : RealizationCell K (d+1)) (i : Fin (d+2)) :
    (cellWord c).eraseIdx i.val = cellWord (c.face i) := by
  rw [cellWord,Sheets.Tuples.erase_ofFn,cellWord,c.vertexEmbedding_face];rfl

/-- The coordinates of a face list relative to the increasing cellular orientation. -/
structure OrderedPresentation (fs : Facets V) (K : AbstractSimplicialComplex V) : Prop where
  presentation : Presentation fs
  carried : ∀ w ∈ fs, w.toFinset ∈ K
  full : ∀ a, a ∈ faces fs ↔ a ∈ K
  sorted : ∀ w ∈ fs, w.Pairwise (· < ·)

variable {fs : Facets V} (P : OrderedPresentation fs K)

include P in
theorem in_level (d : ℕ) (c : RealizationCell K d) : cellWord c ∈ level fs d := by
  obtain ⟨w,hw,he⟩ := face_word fs P.full c.val.property
  have sort := P.sorted w hw
  have perm := List.perm_of_nodup_nodup_toFinset_eq ((cellWord_sorted c).imp (fun h => ne_of_lt h))
    (sort.imp (fun h => ne_of_lt h)) ((cellWord_set c).trans he.symm)
  have eq := perm.eq_of_pairwise' (cellWord_sorted c) sort
  exact mem_level.mpr ⟨eq ▸ hw,List.length_ofFn⟩

include P in
theorem exists_cell {d : ℕ} {w : List V} (hw : w ∈ level fs d) :
    ∃ c : RealizationCell K d, cellWord c = w := by
  obtain ⟨hm,hl⟩ := mem_level.mp hw
  have sort := P.sorted w hm
  have hn : w.Nodup := sort.imp (fun h => ne_of_lt h)
  let c : RealizationCell K d := ⟨⟨w.toFinset,P.carried w hm⟩,(List.toFinset_card_of_nodup hn).trans hl⟩
  have perm := List.perm_of_nodup_nodup_toFinset_eq ((cellWord_sorted c).imp (fun h => ne_of_lt h)) hn (cellWord_set c)
  exact ⟨c,perm.eq_of_pairwise' (cellWord_sorted c) sort⟩

theorem cellWord_injective (d : ℕ) : Function.Injective (cellWord : RealizationCell K d → List V) := by
  intro c b eq
  exact RealizationCell.ext ((cellWord_set c).symm.trans ((congrArg List.toFinset eq).trans (cellWord_set b)))

include P

/-- The face index and the CW-cell index describe the very same ordered vertex word. -/
def indexCell (d : ℕ) : Fin (faceWidth fs d) ≃ RealizationCell K d where
  toFun i := (exists_cell P (List.get_mem (level fs d) i)).choose
  invFun c := (List.mem_iff_get.mp (in_level P d c)).choose
  left_inv i := (level_nodup P.presentation _).get_inj_iff.mp
    ((List.mem_iff_get.mp (in_level P d _)).choose_spec.trans
      (exists_cell P (List.get_mem (level fs d) i)).choose_spec)
  right_inv c := cellWord_injective d ((exists_cell P (List.get_mem (level fs d) (List.mem_iff_get.mp (in_level P d c)).choose)).choose_spec.trans
    (List.mem_iff_get.mp (in_level P d c)).choose_spec)

theorem indexCell_word (d : ℕ) (i : Fin (faceWidth fs d)) : cellWord (indexCell P d i) = (level fs d).get i :=
  (exists_cell P (List.get_mem (level fs d) i)).choose_spec

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
