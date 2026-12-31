import RandomThresholds.TopologyFlagRelativeCode
import RandomThresholds.LocalGlobalSharpChildWeights

/-! Exact finite relative-code bins for actual flag supports. The
union bound counts only genuinely disjoint child candidates and
crossing original graph tests. -/
namespace RandomThresholds
open Finset PlanarEnumeration Pruning TriComplex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {n q D L b : ℕ} {κ : Type*}
variable (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Sym2 (Fin n)))

abbrev FlagRelativeCodeTuple (n q D L b : ℕ) (κ : Type*) :=
  RelativeMarkedAtlas q D L b × (Fin q→κ×Fin n)

def FlagRelativeCodeValid (r : ℕ) (x : FlagRelativeCodeTuple n q D L b κ) : Prop :=
  (∀ i,x.2 i∈firstRoleCandidates F C) ∧
  (∀ i,(C (x.2 i).1).Internal Sym2.toFinset) ∧
  (Set.univ : Set (Fin q)).PairwiseDisjoint (fun i=>(C (x.2 i).1).labels) ∧
  (∀ i,∀ t∈(C (x.2 i).1).tests,¬t.IsDiag) ∧
  (∀ t∈flagRelativeTopTests C x.1 x.2,¬t.IsDiag ∧ ∀ i,¬t.toFinset⊆(C (x.2 i).1).labels) ∧
  (flagRelativeTopTests C x.1 x.2).card=r

def flagRelativeCodeTests (x : FlagRelativeCodeTuple n q D L b κ) : Finset (Sym2 (Fin n)) :=
  (mergeCandidate (fun i=>C (x.2 i).1) (flagRelativeTopTests C x.1 x.2)).tests

def flagRelativeCodeTag (x : FlagRelativeCodeTuple n q D L b κ) : Finset (Fin n) :=
  relativeMarkedAtlasTag x.1 C x.2

def flagRelativeGood (r : ℕ) : Finset (FlagRelativeCodeTuple n q D L b κ) := by
  letI : Fintype (RelativeMarkedAtlas q D L b) := Fintype.ofFinite _
  exact (univ.product (Fintype.piFinset (fun _ : Fin q=>firstRoleCandidates F C))).filter
    (fun x=>FlagRelativeCodeValid F C r x)

theorem mem_flagRelativeGood (r : ℕ) (x : FlagRelativeCodeTuple n q D L b κ) :
    x∈flagRelativeGood F C r ↔ FlagRelativeCodeValid F C r x := by
  let : Fintype (RelativeMarkedAtlas q D L b) := Fintype.ofFinite _
  unfold flagRelativeGood
  constructor
  · exact fun h=>(mem_filter.mp h).2
  · intro h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,Fintype.mem_piFinset.mpr h.1⟩,h⟩

variable (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
variable (S : Finset (FlagQFace G P))
noncomputable local instance relGoodFace : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
noncomputable local instance relGoodEdge : Fintype (FlagSupportEdge G P S) := Fintype.ofFinite _
noncomputable local instance relGoodVertex : Fintype ((FlagQX G P).SupportVertex (↑S : Set (FlagQFace G P))) := Fintype.ofFinite _

theorem flag_actual_code_relative_good
    (A : BoundedMarkedAtlas (flagSupportQ G P S) (flagTestLabels G P S).card D)
    (l : Fin (flagTestLabels G P S).card→Fin n)
    (hl : univ.image l=flagTestLabels G P S)
    (hA : boundedMarkedTriangles A l=literalTestSupport (fun f : (↑S : Set (FlagQFace G P))=>flagLiftFaceTest G P f.val))
    (tag : Fin b→Fin n) (htag : ∀ i,tag i∈flagTestLabels G P S)
    (hCover : ∀ V∈P.blocks,∃ a∈F,(C a).labels=V)
    (hL : PartitionSmall L P)
    (hInternal : ∀ a∈F,(C a).Internal Sym2.toFinset)
    (hRealized : ∀ a∈F,∀ t∈(C a).tests,t∈G.edgeSet) :
    ∃ x : FlagRelativeCodeTuple n (flagSupportQ G P S) D L b κ,
      x∈flagRelativeGood F C (flagActualTests G P S).card ∧
      flagRelativeCodeTag C x=univ.image tag ∧
      (∀ t∈flagRelativeCodeTests C x,t∈G.edgeSet) := by
  obtain ⟨B,y,hF,hDis,hBlock,hTests,hTag⟩ := flag_bounded_to_relative G P S F C A l hl hA tag htag hCover hL
  have hF' (i : Fin (flagSupportQ G P S)) := (firstRoleCandidates_mem.mp (hF i)).1
  refine ⟨⟨B,y⟩,(mem_flagRelativeGood F C _ _).2 ⟨hF,fun i=>hInternal _ (hF' i),hDis,?_,?_,?_⟩,hTag,?_⟩
  · intro i t ht
    exact SimpleGraph.not_isDiag_of_mem_edgeSet G (hRealized _ (hF' i) t ht)
  · intro t ht
    change t∈flagRelativeTopTests C B y at ht
    rw [hTests] at ht
    refine ⟨flagActualTests_notDiag G P S t ht,?_⟩
    intro i
    obtain ⟨f,hf,he⟩ := mem_biUnion.mp ht
    exact flagLift_edge_crosses G P (flagFaceLift G P f) he _ (hBlock i)
  · exact congrArg Finset.card hTests
  · intro t ht
    unfold flagRelativeCodeTests mergeCandidate at ht
    rcases mem_union.mp ht with h|h
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact hRealized _ (hF' i) _ hi
    · change t∈flagRelativeTopTests C B y at h
      rw [hTests] at h
      exact flagActualTests_realized G P S t h

end
end RandomThresholds
