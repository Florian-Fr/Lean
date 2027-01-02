import HananiTutteGenusThree.GridFaceUnique
import HananiTutteGenusThree.GridCounts

namespace HananiTutteGenusThree.Grid
open HananiTutteGenusThree.Ribbon

set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false

namespace GridRotation

variable {F : Type} [DecidableEq F] [Fintype F] (R : GridRotation F)

/-- The face cycles partition precisely the directed darts. -/
noncomputable def faceCoordinatesEquiv : (Σ f : F, Fin (R.faceLength f)) ≃ Dart := by
  let p : (Σ f : F, Fin (R.faceLength f)) → Dart :=
    fun q => (R.ribbon.face_cycle q.1).pos q.2
  refine Equiv.ofBijective p ⟨?_,?_⟩
  · rintro ⟨f,i⟩ ⟨g,j⟩ h
    have hf : R.ribbon.face (p ⟨f,i⟩)=f := ((R.ribbon.face_cycle f).cover _).2 ⟨i,rfl⟩
    have hg : R.ribbon.face (p ⟨g,j⟩)=g := ((R.ribbon.face_cycle g).cover _).2 ⟨j,rfl⟩
    have he : f=g := hf.symm.trans ((congrArg R.ribbon.face h).trans hg)
    subst g
    have hij : i=j := (R.ribbon.face_cycle f).inj h
    subst j
    rfl
  · intro d
    obtain ⟨i,hi⟩ := ((R.ribbon.face_cycle (R.ribbon.face d)).cover d).1 rfl
    exact ⟨⟨R.ribbon.face d,i⟩,hi⟩

theorem sum_faceLength : ∑ f : F, R.faceLength f = 4003992 := by
  have h : Fintype.card (Σ f : F, Fin (R.faceLength f))=4003992 :=
    (Fintype.card_congr R.faceCoordinatesEquiv).trans card_darts
  simpa only [Fintype.card_sigma,Fintype.card_fin] using h

theorem face_count_of_genus (g : Nat) (hχ : R.ribbon.surface.eulerChar=2-2*(g:Int)) :
    (Fintype.card F : Int)=999994-2*(g:Int) := by
  have h := R.ribbon.eulerChar_ribbon
  rw [card_vertices,card_edges,card_darts,hχ] at h
  omega

/-- Direct full-graph count. Four-face orbits contribute one good cell each; every
other face uses at least one extra dart. -/
theorem short_faces_count (g : Nat) (hg:g≤3) (hχ:R.ribbon.surface.eulerChar=2-2*(g:Int)) :
    995948≤Fintype.card (R.ShortFace) := by
  classical
  have hf := R.face_count_of_genus g hχ
  have hsum := R.sum_faceLength
  have hineq : (∑ f : F, (4 + if R.faceLength f≠4 then 1 else 0)) ≤ ∑ f : F, R.faceLength f := by
    apply Finset.sum_le_sum
    intro f _
    have h := R.faceLength_ge_four f
    split_ifs <;> omega
  let L := (Finset.univ : Finset F).filter (fun f => R.faceLength f≠4)
  have hcLong : L.card=Fintype.card F-Fintype.card (R.ShortFace) := by
    have he : Fintype.card {f : F // R.faceLength f≠4}=L.card :=
      Fintype.card_of_subtype L (by intro f; simp [L])
    exact he.symm.trans (Fintype.card_subtype_compl (fun f : F=>R.faceLength f=4))
  have hshort : Fintype.card (R.ShortFace)≤Fintype.card F :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Finset.sum_boole,hsum] at hineq
  change Fintype.card F*4+L.card≤4003992 at hineq
  rw [hcLong] at hineq
  omega

noncomputable def goodCells : Finset Cell :=
  Finset.univ.image R.faceCell

noncomputable def badCells : Finset Cell := Finset.univ \ R.goodCells

theorem goodCells_card : R.goodCells.card=Fintype.card (R.ShortFace) := by
  unfold goodCells
  rw [Finset.card_image_of_injective _ R.faceCell_injective,Finset.card_univ]

theorem badCells_count (g : Nat) (hg:g≤3) (hχ:R.ribbon.surface.eulerChar=2-2*(g:Int)) :
    R.badCells.card≤4052 := by
  have h := R.short_faces_count g hg hχ
  have hcell : Fintype.card Cell=1000000 := by
    have hn : Nat.card Cell=1000000 := by rw [Nat.card_prod,Nat.card_fin]
    exact (Nat.card_eq_fintype_card (α:=Cell)).symm.trans hn
  unfold badCells
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,hcell,R.goodCells_card]
  omega

end GridRotation

abbrev Block := Fin 86 × Fin 86
abbrev BlockOffset := Fin 9 × Fin 9

def blockCell (b : Block) (u : BlockOffset) : Cell :=
  (⟨110+9*b.1.val+u.1.val,by omega⟩,⟨110+9*b.2.val+u.2.val,by omega⟩)

/-- The 7396 blocks are pairwise disjoint, each consisting of 81 actual cells. -/
theorem block_disjoint {b c : Block} {u v : BlockOffset} (h:blockCell b u=blockCell c v) : b=c := by
  have h1 := congrArg (fun x : Cell => x.1.val) h
  have h2 := congrArg (fun x : Cell => x.2.val) h
  change 110+9*b.1.val+u.1.val=110+9*c.1.val+v.1.val at h1
  change 110+9*b.2.val+u.2.val=110+9*c.2.val+v.2.val at h2
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem blockCell_injective (b : Block) : Function.Injective (blockCell b) := by
  intro u v h
  have h1 := congrArg (fun x : Cell => x.1.val) h
  have h2 := congrArg (fun x : Cell => x.2.val) h
  change 110+9*b.1.val+u.1.val=110+9*b.1.val+v.1.val at h1
  change 110+9*b.2.val+u.2.val=110+9*b.2.val+v.2.val at h2
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

namespace GridRotation
variable {F : Type} [DecidableEq F] [Fintype F] (R : GridRotation F)

/-- Every full-grid rotation of genus at most three has a 9-by-9 block all of whose
unit squares are four-dart faces. This is the symbolic pigeonhole argument, not a
finite enumeration of graph rotations. -/
theorem exists_all_facial_block (g : Nat) (hg:g≤3) (hχ:R.ribbon.surface.eulerChar=2-2*(g:Int)) :
    ∃ b : Block, ∀ u : BlockOffset, blockCell b u∈R.goodCells := by
  classical
  have hb := R.badCells_count g hg hχ
  by_contra! hn
  choose u hu using hn
  let q : Block → {c : Cell // c ∉ R.goodCells} := fun b => ⟨blockCell b (u b),hu b⟩
  have hinj : Function.Injective q := fun b c h => block_disjoint (congrArg Subtype.val h)
  have hh := Fintype.card_le_of_injective q hinj
  have hbad : Fintype.card {c : Cell // c ∉ R.goodCells}=R.badCells.card :=
    Fintype.card_of_subtype R.badCells (by intro c; simp only [badCells,Finset.mem_sdiff,Finset.mem_univ,true_and])
  have hB : Fintype.card Block=7396 := by
    have hn : Nat.card Block=7396 := by rw [Nat.card_prod,Nat.card_fin]
    exact (Nat.card_eq_fintype_card (α:=Block)).symm.trans hn
  rw [hB,hbad] at hh
  omega

#print axioms exists_all_facial_block

end GridRotation
end HananiTutteGenusThree.Grid
