import RandomThresholds.ActualFlagTests
import RandomThresholds.TopologyGraphComponents
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace RandomThresholds
open TriComplex AbstractSimplicialComplex

variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n)) (S : Finset (FlagQFace G P))
abbrev FlagSupport := (FlagQX G P).supportComplex (↑S : Set (FlagQFace G P))
abbrev FlagSupportEdge := (FlagQX G P).SupportEdge (↑S : Set (FlagQFace G P))
abbrev FlagTestRole := {e // e∈flagActualTests G P S}

theorem flag_test_injOn (t : FlagTestRole G P S) :
    Set.InjOn P.classLabel (↑t.val.toFinset : Set (Fin n)) := by
  obtain ⟨f,_,ht⟩ := mem_biUnion.mp t.property
  let L := flagFaceLift G P f
  have hn := L.class_ne G P
  change t.val∈L.tests G P at ht
  simp only [FlagFaceLift.tests,mem_insert,mem_singleton] at ht
  intro u hu v hv he
  change u∈t.val.toFinset at hu
  change v∈t.val.toFinset at hv
  rcases ht with ht|ht|ht <;> rw [ht,Sym2.toFinset_mk_eq] at hu hv <;>
    simp only [mem_insert,mem_singleton] at hu hv <;> rcases hu with rfl|rfl <;>
      rcases hv with rfl|rfl <;> first | rfl | exact False.elim (hn.1 he) |
        exact False.elim (hn.1 he.symm) | exact False.elim (hn.2.1 he) |
        exact False.elim (hn.2.1 he.symm) | exact False.elim (hn.2.2 he) |
        exact False.elim (hn.2.2 he.symm)

theorem flag_test_quotient_exists (t : FlagTestRole G P S) :
    ∃ e : FlagSupportEdge G P S,
      Sym2.map P.classLabel t.val=originalEdgeTest (FlagQK G P) e.val := by
  obtain ⟨f,hf,ht⟩ := mem_biUnion.mp t.property
  have hm : Sym2.map P.classLabel t.val ∈
      ((flagFaceLift G P f).tests G P).image (Sym2.map P.classLabel) := mem_image.mpr ⟨_,ht,rfl⟩
  rw [(flagFaceLift G P f).tests_map G P] at hm
  obtain ⟨i,_,hi⟩ := mem_image.mp hm
  exact ⟨((FlagSupport G P S).boundary ⟨f,hf⟩ i).1,hi.symm⟩

def flagTestProj (t : FlagTestRole G P S) : FlagSupportEdge G P S :=
  Classical.choose (flag_test_quotient_exists G P S t)

theorem flagTestProj_spec (t : FlagTestRole G P S) :
    Sym2.map P.classLabel t.val=originalEdgeTest (FlagQK G P) (flagTestProj G P S t).val :=
  Classical.choose_spec (flag_test_quotient_exists G P S t)

theorem flagTestProj_surj : Function.Surjective (flagTestProj G P S) := by
  intro e
  obtain ⟨t,ht,hm⟩ := mem_image.mp (flagActualTests_quotient_edges_covered G P S e)
  refine ⟨⟨t,ht⟩,?_⟩
  exact Subtype.ext (originalEdgeTest_injective _
    ((flagTestProj_spec G P S ⟨t,ht⟩).symm.trans hm))

def flagTestRep (e : FlagSupportEdge G P S) : FlagTestRole G P S :=
  Classical.choose (flagTestProj_surj G P S e)

theorem flagTestRep_spec (e : FlagSupportEdge G P S) :
    flagTestProj G P S (flagTestRep G P S e)=e :=
  Classical.choose_spec (flagTestProj_surj G P S e)

theorem flagRole_exists (t : FlagTestRole G P S) (b : Bool) :
    ∃ v∈t.val.toFinset,P.classLabel v=((FlagSupport G P S).endpoint (flagTestProj G P S t) b).val := by
  let e := flagTestProj G P S t
  have hm : ((FlagSupport G P S).endpoint e b).val ∈ Sym2.map P.classLabel t.val := by
    rw [flagTestProj_spec]
    cases b <;> simp [FlagSupport,originalEdgeTest,originalEndpoint,supportComplex,originalTriComplex,e]
  obtain ⟨v,hv,he⟩ := Sym2.mem_map.mp hm
  exact ⟨v,Sym2.mem_toFinset.mpr hv,he⟩

def flagRoleEndpoint (t : FlagTestRole G P S) (b : Bool) : Fin n :=
  Classical.choose (flagRole_exists G P S t b)

theorem flagRoleEndpoint_mem (t : FlagTestRole G P S) (b : Bool) :
    flagRoleEndpoint G P S t b∈t.val.toFinset :=
  (Classical.choose_spec (flagRole_exists G P S t b)).1

theorem flagRoleEndpoint_cls (t : FlagTestRole G P S) (b : Bool) :
    P.classLabel (flagRoleEndpoint G P S t b)=((FlagSupport G P S).endpoint (flagTestProj G P S t) b).val :=
  (Classical.choose_spec (flagRole_exists G P S t b)).2

theorem flagRoleEndpoint_eq (t : FlagTestRole G P S) (b : Bool) (v : Fin n)
    (hv : v∈t.val.toFinset)
    (he : P.classLabel v=((FlagSupport G P S).endpoint (flagTestProj G P S t) b).val) :
    flagRoleEndpoint G P S t b=v :=
  flag_test_injOn G P S t (flagRoleEndpoint_mem G P S t b) hv
    ((flagRoleEndpoint_cls G P S t b).trans he.symm)

theorem flagRoleEndpoint_covers (t : FlagTestRole G P S) (v : Fin n) (hv : v∈t.val.toFinset) :
    ∃ b,flagRoleEndpoint G P S t b=v := by
  have hx : P.classLabel v∈Sym2.map P.classLabel t.val :=
    Sym2.mem_map.mpr ⟨v,Sym2.mem_toFinset.mp hv,rfl⟩
  rw [flagTestProj_spec] at hx
  change P.classLabel v∈s((flagTestProj G P S t).val.val.1,(flagTestProj G P S t).val.val.2) at hx
  rcases Sym2.mem_iff.mp hx with h|h
  · exact ⟨false,flagRoleEndpoint_eq G P S t false v hv h⟩
  · exact ⟨true,flagRoleEndpoint_eq G P S t true v hv h⟩

end RandomThresholds
