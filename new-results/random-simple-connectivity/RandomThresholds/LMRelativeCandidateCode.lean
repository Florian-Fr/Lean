import RandomThresholds.LMRelativeMarginCode
import RandomThresholds.LocalGlobalRelativeAtlas
import RandomThresholds.LocalGlobalActualSparseEvent
namespace RandomThresholds
open Finset PlanarEnumeration Pruning LocalGlobal
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {n W q D L b : ℕ} {κ : Type*}
theorem lm_actual_relative_candidate_code
    (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n))
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Finset (Fin n)))
    (hcover : LMSparseCovered Y P F C L)
    (A : BoundedOrdinaryAtlas q W D) (l : Fin W→Fin n)
    (U : Finset (Finset (Fin n))) (r : Fin b→Fin n)
    (hW : q≤W) (hW' : W≤q+D)
    (hq : (univ.image (P.classLabel ∘ l)).card=q)
    (hA : boundedOrdinaryTriangles A l=U)
    (hr : ∀ i,r i∈univ.image l)
    (hcross : ∀ t∈U,∀ B∈P.blocksUsed (univ.image (P.classLabel ∘ l)),¬t⊆B)
    (hreal : Y∈testEvent U) (hvalid : ∀ t∈U,t.card=3) :
    ∃ (a : RelativeOrdinaryAtlas q D L b) (x : Fin q→κ×Fin n),
      (∀ i,x i∈firstRoleCandidates F C) ∧
      (∀ i,(C (x i).1).Internal id) ∧
      (∀ i,(C (x i).1).tests⊆sparseLMUniverse n) ∧
      (∀ i,Y∈testEvent (C (x i).1).tests) ∧
      (Set.univ : Set (Fin q)).PairwiseDisjoint (fun i=>(C (x i).1).labels) ∧
      (∀ t∈U,∀ i,¬t⊆(C (x i).1).labels) ∧
      relativeOrdinaryAtlasTriangles a C x=U ∧
      relativeOrdinaryAtlasTag a C x=univ.image r ∧
      U⊆sparseLMUniverse n ∧ Y∈testEvent U := by
  classical
  let F' := F.filter (fun k=>(C k).Internal id ∧
    (C k).tests⊆sparseLMUniverse n ∧ Y∈testEvent (C k).tests)
  let blocks : Fin n→Finset (Fin n) := fun u=>if P.classLabel u=u then P.block u else ∅
  have hb (v : Fin n) : blocks (P.classLabel v)=P.block v := by
    simp only [blocks,P.classLabel_idem,ite_true]
    exact P.block_unique (P.block_mem v) (P.classLabel_mem v)
  have hdisj : ∀ a b : Fin n,a≠b→Disjoint (blocks a) (blocks b) := by
    intro a b hab
    by_cases ha : P.classLabel a=a <;> by_cases hb' : P.classLabel b=b
    · simp only [blocks,ha,hb',ite_true]
      apply P.disjoint (P.block_mem a) (P.block_mem b)
      intro he
      exact hab (ha.symm.trans (((P.classLabel_eq_iff a b).mpr he).trans hb'))
    · simp [blocks,hb']
    · simp [blocks,ha]
    · simp [blocks,ha]
  have hF' (i : Fin W) : ∃ k∈F',(C k).labels=blocks (P.classLabel (l i)) := by
    obtain ⟨k,hk,he,hi,hv,ht⟩:=hcover.2 _ (P.block_mem (l i))
    exact ⟨k,mem_filter.mpr ⟨hk,hi,hv,ht⟩,(hb _).symm ▸ he⟩
  obtain ⟨R,x,hx,hxB,hxd,hxclass,hdecode⟩:=exists_childRoleCode F' C P.classLabel blocks l hq
    (fun i=>hb (l i) ▸ P.mem_block (l i)) hF'
    (fun i=>hb (l i) ▸ hcover.1 _ (P.block_mem (l i))) hdisj
  have hxx (i : Fin q) := mem_filter.mp (firstRoleCandidates_mem.mp (hx i)).1
  choose tag htag using fun i=>mem_image.mp (hr i)
  let a := relativeOrdinaryAtlasOf hW hW' A R tag
  refine ⟨a,x,?_,?_,?_,?_,hxd,?_,?_,?_,?_,hreal⟩
  · intro i
    exact firstRoleCandidates_mem.mpr ⟨(hxx i).1,(firstRoleCandidates_mem.mp (hx i)).2⟩
  · exact fun i=>(hxx i).2.1
  · exact fun i=>(hxx i).2.2.1
  · exact fun i=>(hxx i).2.2.2
  · intro t ht i
    rw [hxB,hb]
    apply hcross t ht
    unfold MergePartition.blocksUsed
    apply mem_image.mpr
    refine ⟨P.classLabel (l (R.1.representative i)),mem_image.mpr ⟨_,mem_univ _,rfl⟩,?_⟩
    exact P.block_unique (P.block_mem _) (P.classLabel_mem _)
  · rw [show a=relativeOrdinaryAtlasOf hW hW' A R tag from rfl,relativeOrdinaryAtlasOf_triangles,hdecode,hA]
  · rw [show a=relativeOrdinaryAtlasOf hW hW' A R tag from rfl,relativeOrdinaryAtlasOf_tag,hdecode]
    unfold rootAtlasTag
    congr 1
    funext i
    exact (htag i).2
  · intro t ht
    simp [sparseLMUniverse,hvalid t ht]
#print axioms lm_actual_relative_candidate_code
end
end RandomThresholds
