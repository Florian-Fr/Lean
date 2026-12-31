import RandomThresholds.LMRelativeCandidateCode
import RandomThresholds.RelativeGoodBins
namespace RandomThresholds
open Finset PlanarEnumeration Pruning LocalGlobal
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {n W q D L b r₀ : ℕ} {κ : Type}
theorem lm_actual_relative_valid_code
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
    (hreal : Y∈testEvent U) (hvalid : ∀ t∈U,t.card=3)
    (hr₀ : r₀≤U.card) :
    ∃ (a : RelativeOrdinaryAtlas q D L b) (x : Fin q→κ×Fin n),
      RelativeValid q r₀ id (↑(sparseLMUniverse n):Set _) (firstRoleCandidates F C)
        (@Finset.univ _ (Fintype.ofFinite _)) (firstRoleCandidate C) (fun a x=>relativeOrdinaryAtlasTriangles a C x) (a,x) ∧
      Y∈testEvent (relativeGoodTests (firstRoleCandidate C) (fun a x=>relativeOrdinaryAtlasTriangles a C x) (a,x)) ∧
      relativeOrdinaryAtlasTag a C x=univ.image r := by
  classical
  letI : Fintype (RelativeOrdinaryAtlas q D L b) := Fintype.ofFinite _
  obtain ⟨a,x,hx,hi,hu,ht,hd,hc,he,htag,hu',ht'⟩ :=
    lm_actual_relative_candidate_code Y P F C hcover A l U r hW hW' hq hA hr hcross hreal hvalid
  refine ⟨a,x,⟨mem_univ _,hx,hi,hd,?_,hu,?_,?_⟩,?_,htag⟩
  · intro t ht i
    exact hc t (he ▸ ht) i
  · change (↑(relativeOrdinaryAtlasTriangles a C x):Set (Finset (Fin n)))⊆(↑(sparseLMUniverse n):Set (Finset (Fin n)))
    rw [he]
    exact hu'
  · change r₀≤(relativeOrdinaryAtlasTriangles a C x).card
    rw [he]
    exact hr₀
  · intro t ht0
    unfold relativeGoodTests mergeCandidate at ht0
    simp only at ht0
    rcases mem_union.mp ht0 with h|h
    · obtain ⟨i,_,hi⟩:=mem_biUnion.mp h
      exact ht i t hi
    · exact ht' t (he ▸ h)
#print axioms lm_actual_relative_valid_code
end
end RandomThresholds
