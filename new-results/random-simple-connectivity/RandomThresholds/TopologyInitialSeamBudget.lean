import RandomThresholds.TopologyOptimizedAtlas
import RandomThresholds.TopologyMismatchCount
import RandomThresholds.PlanarEnumerationInitialRepair

/-! General initial seam cuts of a dual-connected pure support:
actual sheet count, normalized role bound, and capped-sheet genus sum. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F) (Q : Set E)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]

noncomputable local instance : Fintype (X.SeamSplitEdge Q) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.seamCut Q).NormalVertex :=
  Fintype.ofSurjective (Quotient.mk (X.seamCut Q).linkSetoid) Quotient.mk_surjective
noncomputable local instance : Fintype (X.seamCut Q).SheetClass := Fintype.ofFinite _

variable (he : ∀ e : E, ∃ f j, (X.boundary f j).1=e)
variable (hq : ∀ e : E,e∉Q → X.degree e=2)

include he in
theorem generalSeam_every_edge (e : X.SeamSplitEdge Q) :
    ∃ f j, ((X.seamCut Q).boundary f j).1=e := by
  rcases e with e|q
  · obtain ⟨f,j,hj⟩ := he e.1
    exact ⟨f,((X.seamCut_uncut_incident Q e f).mpr ⟨j,hj⟩)⟩
  · exact ⟨q.1.1,(X.seamCut_copy_incident Q q q.1.1).mpr rfl⟩

include he in
theorem generalSeam_normalMap_surjective :
    Function.Surjective (X.seamCut_projection Q).normalMap := by
  intro c
  obtain ⟨⟨e,b⟩,rfl⟩ := Quotient.exists_rep c
  obtain ⟨f,j,hj⟩ := he e
  refine ⟨Quotient.mk _ (X.seamSide Q f j,b),?_⟩
  change Quotient.mk X.linkSetoid (X.seamProjection Q (X.seamSide Q f j),b)=_
  rw [X.seamProjection_side,hj]

theorem generalSeam_split_edge_budget :
    Nat.card (X.SeamSplitEdge Q) ≤ Nat.card E+Nat.card (X.SeamSideCopy Q) := by
  have h := Nat.card_le_card_of_injective (fun e : KeptSeamEdge Q => e.1) Subtype.val_injective
  change Nat.card (KeptSeamEdge Q ⊕ X.SeamSideCopy Q) ≤ _
  rw [Nat.card_sum]
  omega

include he in
theorem generalSeam_normalized_chi_lower :
    X.normalizedChi-(Nat.card (X.SeamSideCopy Q) : ℤ) ≤ (X.seamCut Q).normalizedChi := by
  have hV := Nat.card_le_card_of_surjective _ (X.generalSeam_normalMap_surjective Q he)
  have hE := X.generalSeam_split_edge_budget Q
  unfold normalizedChi
  omega

theorem generalSeam_normalized_vertex_budget :
    Nat.card (X.seamCut Q).NormalVertex ≤ Nat.card X.NormalVertex+2*Nat.card (X.SeamSideCopy Q) := by
  have hV := X.seam_cut_normalized_vertices Q
  have hE := X.generalSeam_split_edge_budget Q
  omega

theorem generalSeam_sheet_without_cut (hc : X.DualConnected) (c : (X.seamCut Q).SheetClass)
    (h : ∀ q : X.SeamSideCopy Q,(X.seamCut Q).faceClass q.1.1≠c) :
    ∀ f : F,(X.seamCut Q).faceClass f=c := by
  obtain ⟨f,hf⟩ := Quotient.exists_rep c
  have step {a b : F} (ha : (X.seamCut Q).faceClass a=c) (hab : X.FaceAdj a b) :
      (X.seamCut Q).faceClass b=c := by
    obtain ⟨e,⟨i,hi⟩,⟨j,hj⟩⟩ := hab
    have hq : e∉Q := by
      intro h'
      exact h ⟨(a,i),by rw [hi]; exact h'⟩ ha
    have HIT := (X.seamCut Q).faceClass_adj (.inl ⟨e,hq⟩)
      ((X.seamCut_uncut_incident Q ⟨e,hq⟩ a).mpr ⟨i,hi⟩)
      ((X.seamCut_uncut_incident Q ⟨e,hq⟩ b).mpr ⟨j,hj⟩)
    exact HIT.symm.trans ha
  intro g
  have H := faceReach_of_eqv X (hc.2 f g)
  have H' {a b : F} (p : Relation.ReflTransGen X.FaceAdj a b) :
      (X.seamCut Q).faceClass a=c → (X.seamCut Q).faceClass b=c := by
    induction p with
    | refl => exact id
    | tail _ h ih => intro ha; exact step (ih ha) h
  exact H' H hf

theorem generalSeam_sheet_count (hc : X.DualConnected) :
    Nat.card (X.seamCut Q).SheetClass ≤ Nat.card (X.SeamSideCopy Q)+1 := by
  classical
  by_cases H : ∀ c : (X.seamCut Q).SheetClass, ∃ q : X.SeamSideCopy Q,(X.seamCut Q).faceClass q.1.1=c
  · choose f hf using H
    have hi : Function.Injective f := fun c d h => (hf c).symm.trans
      ((congrArg (fun q : X.SeamSideCopy Q => (X.seamCut Q).faceClass q.1.1) h).trans (hf d))
    exact (Nat.card_le_card_of_injective f hi).trans (Nat.le_add_right _ _)
  · push Not at H
    obtain ⟨c,hc'⟩ := H
    have hall := X.generalSeam_sheet_without_cut Q hc c hc'
    have hs : Subsingleton (X.seamCut Q).SheetClass := ⟨fun a b => by
      obtain ⟨f,hf⟩ := Quotient.exists_rep a
      obtain ⟨g,hg⟩ := Quotient.exists_rep b
      exact hf.symm.trans ((hall f).trans ((hall g).symm.trans hg))⟩
    have hcard : Nat.card (X.seamCut Q).SheetClass≤1 := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff_subsingleton.mpr hs
    omega

end TriComplex
end RandomThresholds
