import RandomThresholds.TopologyFlagMod2Code
import RandomThresholds.LocalGlobalRelativeAtlas
import RandomThresholds.LocalGlobalFlagClosedAtlas

/-! Actual relative role code for every bounded flag local certificate.
Each current partition block is charged through one child candidate,
not through independent choices of its original labels. -/
namespace RandomThresholds
open Finset PlanarEnumeration Pruning TriComplex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n)) (S : Finset (FlagQFace G P))
noncomputable local instance relativeFlagFace : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
noncomputable local instance relativeFlagEdge : Fintype (FlagSupportEdge G P S) := Fintype.ofFinite _
noncomputable local instance relativeFlagVertex : Fintype ((FlagQX G P).SupportVertex (↑S : Set (FlagQFace G P))) := Fintype.ofFinite _

def MergePartition.classFiber (P : MergePartition (Fin n)) (c : Fin n) : Finset (Fin n) :=
  univ.filter (fun v=>P.classLabel v=c)

theorem MergePartition.classFiber_label (P : MergePartition (Fin n)) (v : Fin n) :
    P.classFiber (P.classLabel v)=P.block v := by
  ext w
  simp only [MergePartition.classFiber,mem_filter,mem_univ,true_and,P.classLabel_eq_iff]
  exact ⟨fun h=>h ▸ P.mem_block w,fun h=>P.block_unique (P.block_mem v) h⟩

theorem MergePartition.classFiber_disjoint (P : MergePartition (Fin n)) (a b : Fin n) (h : a≠b) :
    Disjoint (P.classFiber a) (P.classFiber b) := by
  rw [Finset.disjoint_left]
  intro v ha hb
  exact h ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

theorem boundedMarkedAtlas_role_limit {q W D : ℕ} (A : BoundedMarkedAtlas q W D) : W≤q+D := by
  have hp := A.1.property.1
  have hc := A.2.2.1.fixed_card
  have h := Fintype.card_le_of_injective
    (Subtype.val : A.2.2.1.fixed→Fin A.1.val.roles) Subtype.val_injective
  change Fintype.card A.2.2.1.fixed≤Fintype.card (Fin A.1.val.roles) at h
  rw [hc,Fintype.card_fin] at h
  exact h.trans hp

def flagRelativeTopTests {q D L b : ℕ} {κ : Type*}
    (C : κ→TestedCandidate (Fin n) (Sym2 (Fin n)))
    (A : RelativeMarkedAtlas q D L b) (x : Fin q→κ×Fin n) : Finset (Sym2 (Fin n)) :=
  flagDecodedEdgeTests (relativeMarkedAtlasTriangles A C x)

theorem flag_bounded_to_relative {D L b : ℕ} {κ : Type*}
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Sym2 (Fin n)))
    (A : BoundedMarkedAtlas (flagSupportQ G P S) (flagTestLabels G P S).card D)
    (l : Fin (flagTestLabels G P S).card→Fin n)
    (hl : univ.image l=flagTestLabels G P S)
    (hA : boundedMarkedTriangles A l=literalTestSupport (fun f : (↑S : Set (FlagQFace G P))=>flagLiftFaceTest G P f.val))
    (tag : Fin b→Fin n) (htag : ∀ i,tag i∈flagTestLabels G P S)
    (hCover : ∀ V∈P.blocks,∃ a∈F,(C a).labels=V)
    (hL : PartitionSmall L P) :
    ∃ (B : RelativeMarkedAtlas (flagSupportQ G P S) D L b)
      (y : Fin (flagSupportQ G P S)→κ×Fin n),
      (∀ i,y i∈firstRoleCandidates F C) ∧
      (Set.univ : Set (Fin (flagSupportQ G P S))).PairwiseDisjoint (fun i=>(C (y i).1).labels) ∧
      (∀ i,(C (y i).1).labels∈P.blocks) ∧
      flagRelativeTopTests C B y=flagActualTests G P S ∧
      relativeMarkedAtlasTag B C y=univ.image tag := by
  have hq : (univ.image (P.classLabel ∘ l)).card=flagSupportQ G P S := by
    rw [← image_image,hl,flagTestLabels_projected]
  have hW : flagSupportQ G P S≤(flagTestLabels G P S).card := by
    change ((FlagQX G P).supportLabels (↑S : Set (FlagQFace G P))).card≤_
    rw [← flagTestLabels_projected G P S]
    exact card_image_le
  have hW' := boundedMarkedAtlas_role_limit A
  obtain ⟨R,y,hF,hBlock,hDis,hSame,hDec⟩ := exists_childRoleCode (L:=L) F C P.classLabel
    P.classFiber l hq
    (fun i=>by rw [P.classFiber_label]; exact P.mem_block _)
    (fun i=>by rw [P.classFiber_label]; exact hCover _ (P.block_mem _))
    (fun i=>by rw [P.classFiber_label]; exact Nat.le_of_lt (hL _ (P.block_mem _)))
    P.classFiber_disjoint
  have hTag (i : Fin b) : ∃ j,l j=tag i := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (hl.symm ▸ htag i)
    exact ⟨j,hj⟩
  choose t ht using hTag
  let B := relativeMarkedAtlasOf hW hW' A R t
  refine ⟨B,y,hF,hDis,?_,?_,?_⟩
  · intro i
    rw [hBlock,P.classFiber_label]
    exact P.block_mem _
  · unfold flagRelativeTopTests
    rw [relativeMarkedAtlasOf_triangles,hDec,hA,flagDecodedEdgeTests_literal]
  · rw [relativeMarkedAtlasOf_tag,hDec]
    unfold rootAtlasTag
    congr 1
    funext i
    exact ht i
end
end RandomThresholds
