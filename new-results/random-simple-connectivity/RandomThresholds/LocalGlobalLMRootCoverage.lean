import RandomThresholds.LMRelativeValidCode
import RandomThresholds.LMRelativeLiteralCode
import RandomThresholds.LMRelativeBudgets
import RandomThresholds.LocalGlobalFlagRootLabels
import RandomThresholds.LowerThresholdAssembly

/-! Actual LM rooted minimum mod-two support, including all paid digon
tests, faithful quotient root labels, and exact tagged relative bins. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000
namespace RandomThresholds
open Finset TriComplex LocalGlobal PlanarEnumeration Pruning
open scoped Classical
noncomputable section

namespace TriComplex
variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F)

theorem pure_support_label_count_le_six (S : Finset F) :
    (X.supportLabels (↑S:Set F)).card≤6*S.card := by
  let Q := X.supportComplex (↑S:Set F)
  letI : Fintype (X.SupportEdge (↑S:Set F)) := Fintype.ofFinite _
  letI : Fintype (↑S : Set F) := Fintype.ofFinite _
  have hE : Nat.card (X.SupportEdge (↑S:Set F)) ≤ Nat.card ((↑S:Set F)×Fin 3) := by
    apply Nat.card_le_card_of_surjective (fun p : (↑S:Set F)×Fin 3 => (Q.boundary p.1 p.2).1)
    intro e
    obtain ⟨f,i,hi⟩ := X.support_every_edge _ e
    exact ⟨(f,i),hi⟩
  rw [Nat.card_prod,Nat.card_fin] at hE
  have hF : Nat.card (↑S:Set F)=S.card := by simp
  have hN : Nat.card Q.NormalVertex≤Nat.card ((X.SupportEdge (↑S:Set F))×Bool) :=
    Nat.card_le_card_of_surjective (Quotient.mk Q.linkSetoid) Quotient.mk_surjective
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool] at hN
  have hq := X.supportLabels_le_normalized (↑S:Set F)
  change (X.supportLabels (↑S:Set F)).card≤Nat.card Q.NormalVertex at hq
  omega
end TriComplex

variable {n : ℕ} (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n))
noncomputable local instance : Finite (LMEdge Y P) := by unfold LMEdge TriComplex.FoldedEdge; infer_instance
noncomputable local instance : Fintype (LMEdge Y P) := Fintype.ofFinite _
noncomputable local instance : Fintype (LMTrigon Y P) := Fintype.ofFinite _

/-- The faithful actual quotient retains every singleton root label
in the chosen original trigon/digon test range. -/
theorem lm_root_label_in_test_range
    (C : (LMX Y).ActualCycle 3) (hi : Function.Injective (P.classLabel ∘ C.vertices))
    (x : LMTrigon Y P→ZMod 2) (S : Finset (LMTrigon Y P))
    (D : Finset (LMDigon Y P))
    (hS : (↑S:Set (LMTrigon Y P))={f | x f≠0})
    (hx : (LMQ Y P).boundary2 x=(LMQ Y P).mod2WordChain
      (List.ofFn (C.project P.classLabel hi).darts))
    (hProj : (lmRelativeLabels Y P S D).image P.classLabel=lmRelativeClasses Y P S)
    (hD : ∀ i,C.vertices i∉partitionExceptionalLabels P) (i : Fin 3) :
    C.vertices i∈lmRelativeLabels Y P S D := by
  have h := (LMQ Y P).actualCycle_vertex_in_mod2_support (C.project P.classLabel hi) x hx i
  rw [← hS] at h
  change P.classLabel (C.vertices i)∈lmRelativeClasses Y P S at h
  rw [← hProj] at h
  obtain ⟨v,hv,hcls⟩ := mem_image.mp h
  have hb := (P.classLabel_eq_iff v (C.vertices i)).mp hcls
  have hs := P.block_singleton_of_nonexceptional (hD i)
  have hm := P.mem_block v
  rw [hb,hs] at hm
  exact (mem_singleton.mp hm) ▸ hv

theorem lm_root_relative_test_count (S : Finset (LMTrigon Y P))
    (U : Finset (Finset (Fin n))) (L : ℕ)
    (hL : PartitionSmall L P)
    (hvalid : ∀ t∈U,t.card=3)
    (hsub : ∀ t∈U,t⊆mergeUnion (P.blocksUsed (lmRelativeClasses Y P S))) :
    U.card≤(6*S.card*L)^3 := by
  let V := mergeUnion (P.blocksUsed (lmRelativeClasses Y P S))
  have hU : U⊆V.powersetCard 3 := by
    intro t ht
    exact mem_powersetCard.mpr ⟨hsub t ht,hvalid t ht⟩
  have hq : (lmRelativeClasses Y P S).card≤6*S.card :=
    (LMQ Y P).pure_support_label_count_le_six S
  have hcard : (P.blocksUsed (lmRelativeClasses Y P S)).card=(lmRelativeClasses Y P S).card := by
    apply P.blocksUsed_card
    intro v hv
    obtain ⟨e,b,rfl⟩ := ((LMQ Y P).supportLabels_mem_iff _ _).mp hv
    exact lm_folded_endpoint_fixed Y P e.val b
  have hV : V.card≤6*S.card*L := by
    unfold V mergeUnion
    refine card_biUnion_le.trans ?_
    calc
      _≤∑ _b∈P.blocksUsed (lmRelativeClasses Y P S),L :=
        sum_le_sum fun b hb=> (hL b (P.blocksUsed_subset _ hb)).le
      _=(P.blocksUsed (lmRelativeClasses Y P S)).card*L := by simp
      _≤_ := by rw [hcard]; exact Nat.mul_le_mul_right L hq
  calc
    _≤(V.powersetCard 3).card := card_le_card hU
    _=V.card.choose 3 := card_powersetCard _ _
    _≤V.card^3 := Nat.choose_le_pow _ _
    _≤_ := Nat.pow_le_pow_left hV _

abbrev LMRootAtlas (L : ℕ) (q _j H : ℕ) := RelativeOrdinaryAtlas q (lmSmallCodeBudget q 3 H) L 3
def lmRootBinTestCount (q _j H : ℕ) : ℕ := 2*q+H-5
def lmRootBinActive (q _j H : ℕ) : Prop := 5≤2*q+H

def lmRootTop {n L : ℕ} {κ : Type}
    (C : κ→TestedCandidate (Fin n) (Finset (Fin n)))
    (q j H : ℕ) (a : LMRootAtlas L q j H) (x : Fin q→κ×Fin n) : Finset (Finset (Fin n)) :=
  relativeOrdinaryAtlasTriangles a C x

def lmRootTag {n L : ℕ} {κ : Type}
    (C : κ→TestedCandidate (Fin n) (Finset (Fin n)))
    (q j H : ℕ) (a : LMRootAtlas L q j H) (x : Fin q→κ×Fin n) : Finset (Fin n) :=
  relativeOrdinaryAtlasTag a C x

def lmRootBin {n : ℕ} {κ : Type} (F : Finset κ)
    (C : κ→TestedCandidate (Fin n) (Finset (Fin n))) (L q H : ℕ) :
    Finset (RelativeGridIndex (LMRootAtlas L) (κ×Fin n)) :=
  relativeGridFamily (LMRootAtlas L) lmRootBinTestCount lmRootBinActive id (↑(sparseLMUniverse n):Set _)
    (firstRoleCandidates F C) (fun _ _ _=>@Finset.univ _ (Fintype.ofFinite _))
    (firstRoleCandidate C) (lmRootTop C) q 0 H

/-- Each actual LM root certificate yields a valid realized ordinary
relative code with precisely its original root tag. -/
theorem lm_actual_root_relative_coverage {n L N : ℕ} {κ : Type}
    (Y : Set (Finset (Fin n))) (E : ∀ m,Set (Finset (Fin m))→Finset (Finset (Fin m))→Prop)
    (root : Finset (Fin n))
    (hroot : Y∈lmActualRootEvent E (fun _=>L) (fun _=>N) n root)
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Finset (Fin n)))
    (hCover : ∀ P : MergePartition (Fin n),PartitionCertified (E n Y) P→PartitionSmall L P→
      LMSparseCovered Y P F C L) :
    ∃ q<6*N+1, ∃ H<(6*N*L)^3+6, ∃ x∈lmRootBin F C L q H,
      relativeGridTag (lmRootTag C) x=root ∧
      Y∈testEvent (relativeGridTests (firstRoleCandidate C) (lmRootTop C) x) := by
  classical
  obtain ⟨hRoot,hAbsent,P,hCert,hSmall,hDis,Cycle,hCycle,hi,hMinCert⟩ := hroot
  letI : Finite (LMEdge Y P) := by unfold LMEdge TriComplex.FoldedEdge; infer_instance
  letI : Fintype (LMEdge Y P) := Fintype.ofFinite _
  letI : Fintype (LMTrigon Y P) := Fintype.ofFinite _
  obtain ⟨x,hMin,_,hDual,hChi,hFree,hN⟩ := hMinCert
  change LMTrigon Y P→ZMod 2 at x
  let S : Finset (LMTrigon Y P) := univ.filter (fun f=>x f≠0)
  have hScard : S.card≤N := by
    dsimp [S]
    convert hN using 1
    congr 1
  have hS : (↑S:Set (LMTrigon Y P))={f | x f≠0} := by
    ext f
    simp [S]
  letI : Fintype (↑S : Set (LMTrigon Y P)) := Fintype.ofFinite _
  letI : Fintype ((LMQ Y P).SupportEdge (↑S:Set (LMTrigon Y P))) := Fintype.ofFinite _
  letI : Fintype ((LMQ Y P).SupportVertex (↑S:Set (LMTrigon Y P))) := Fintype.ofFinite _
  have hDual' : (LMSupport Y P S).DualConnected := by
    change ((LMQ Y P).supportComplex (↑S:Set _)).DualConnected
    exact hS.symm ▸ hDual
  have hChi' : (LMSupport Y P S).normalizedChi≤1 := by
    change ((LMQ Y P).supportComplex (↑S:Set _)).normalizedChi≤1
    exact hS.symm ▸ hChi
  let freeBound (T : Set (LMTrigon Y P)) : Prop :=
    letI : Fintype T := Fintype.ofFinite _
    letI : Fintype ((LMQ Y P).SupportEdge T) := Fintype.ofFinite _
    ((LMQ Y P).supportComplex T).freeEdges.card≤3
  have hFree0 : freeBound {f | x f≠0} := hFree
  have hFree' : (LMSupport Y P S).freeEdges.card≤3 := by
    change freeBound (↑S:Set _)
    exact hS.symm ▸ hFree0
  obtain ⟨D,A,l,hreal,hvalid,hbudget,hW,hWq,hProj,hl,hA,hcross⟩ :=
    lm_relative_small_code_crossing Y P S 3 hDual' hChi' hFree'
  let q := (lmRelativeClasses Y P S).card
  let U := lmActualTests Y P S D
  let W := lmRelativeLabels Y P S D
  let H := ((U.card:ℤ)-2*q+3+2).toNat
  let B := lmSmallCodeBudget q 3 H
  have hqN : q<6*N+1 := by
    have h := (LMQ Y P).pure_support_label_count_le_six S
    change q≤6*S.card at h
    omega
  have hr : U.card=2*q+H-5 := by change (U.card:ℤ)=2*(q:ℤ)-3-2+H at hbudget; omega
  have hActive : lmRootBinActive q 0 H := by unfold lmRootBinActive; omega
  have hU := lm_root_relative_test_count Y P S U L hSmall hvalid (fun t ht=>(hcross t ht).1)
  have hHN : H<(6*N*L)^3+6 := by
    have hU' : U.card≤(6*N*L)^3 := hU.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 6 hScard)) 3)
    change (U.card:ℤ)=2*(q:ℤ)-3-2+H at hbudget
    omega
  have hTag : ∀ i,Cycle.vertices i∈W := by
    intro i
    exact lm_root_label_in_test_range Y P Cycle hi x S D hS hMin.1 hProj
      (fun i hn=>Finset.disjoint_left.mp hDis (hCycle i) hn) i
  have hW' : W.card≤q+B := by
    change W.card≤q+H at hWq
    have hHB : H≤B := by
      dsimp [B,lmSmallCodeBudget,nearSurfaceRoleBound]
      omega
    exact hWq.trans (Nat.add_le_add_left hHB q)
  have hq' : (univ.image (P.classLabel ∘ l)).card=q := by rw [← image_image,hl,hProj]
  have hTag' : ∀ i,Cycle.vertices i∈univ.image l := fun i=>hl.symm ▸ hTag i
  obtain ⟨a,y,hValid,hy,htag⟩ := lm_actual_relative_valid_code (D:=B) (r₀:=2*q+H-5)
    Y P F C (hCover P hCert hSmall) A l U Cycle.vertices hW hW' hq' hA hTag'
      (by rw [← image_image,hl,hProj]; exact fun t ht=>(hcross t ht).2)
      hreal hvalid (by rw [hr])
  have hrootCard := (mem_powersetCard.mp hRoot).2
  have hsub : univ.image Cycle.vertices⊆root := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact hCycle i
  have hcc : (univ.image Cycle.vertices).card=3 := by rw [card_image_of_injective _ Cycle.vertices_inj,card_univ,Fintype.card_fin]
  have he := eq_of_subset_of_card_le hsub (by rw [hrootCard,hcc])
  refine ⟨q,hqN,H,hHN,relativeGridInjection q 0 H (a,y),?_,?_,?_⟩
  · unfold lmRootBin
    apply relativeGridFamily_mem _ _ _ _ _ _ _ _ hActive
    exact hValid
  · exact htag.trans he
  · exact hy

#print axioms lm_root_label_in_test_range
#print axioms lm_actual_root_relative_coverage
end
end RandomThresholds
