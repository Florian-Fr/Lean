import RandomThresholds.TopologyFlagRelativeWeight
import RandomThresholds.PruningSmallBoundaryCode
import RandomThresholds.PruningNearSurfaceCode

/-! Actual code-exclusion coverage for near-surface and minimum
small-boundary supports, evaluated under a certified partition whose
child candidates have been realized. -/
namespace RandomThresholds
open Finset Pruning PlanarEnumeration TriComplex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {n q D L b : ℕ} {κ : Type*}
variable (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Sym2 (Fin n)))

theorem flagRelativeGood_mono {F' : Finset κ} (hF : F'⊆F) (r : ℕ) :
    flagRelativeGood (q:=q) (D:=D) (L:=L) (b:=b) F' C r⊆flagRelativeGood F C r := by
  intro x hx
  obtain ⟨hmem,hI,hDis,hD,hCross,hR⟩ := (mem_flagRelativeGood F' C r x).mp hx
  refine (mem_flagRelativeGood F C r x).mpr ⟨?_,hI,hDis,hD,hCross,hR⟩
  intro i
  obtain ⟨h1,h2⟩ := firstRoleCandidates_mem.mp (hmem i)
  exact firstRoleCandidates_mem.mpr ⟨hF h1,h2⟩

variable (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
variable (S : Finset (FlagQFace G P))
noncomputable local instance relCoverageFace : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
noncomputable local instance relCoverageEdge : Fintype (FlagSupportEdge G P S) := Fintype.ofFinite _
noncomputable local instance relCoverageVertex : Fintype ((FlagQX G P).SupportVertex (↑S : Set (FlagQFace G P))) := Fintype.ofFinite _

theorem flag_actual_code_relative_good_of_realized_cover
    (A : BoundedMarkedAtlas (flagSupportQ G P S) (flagTestLabels G P S).card D)
    (l : Fin (flagTestLabels G P S).card→Fin n)
    (hl : univ.image l=flagTestLabels G P S)
    (hA : boundedMarkedTriangles A l=literalTestSupport (fun f : (↑S : Set (FlagQFace G P))=>flagLiftFaceTest G P f.val))
    (tag : Fin b→Fin n) (htag : ∀ i,tag i∈flagTestLabels G P S)
    (hCover : ∀ V∈P.blocks,∃ a∈F,(C a).labels=V ∧ ∀ t∈(C a).tests,t∈G.edgeSet)
    (hL : PartitionSmall L P)
    (hInternal : ∀ a∈F,(C a).Internal Sym2.toFinset) :
    ∃ x : FlagRelativeCodeTuple n (flagSupportQ G P S) D L b κ,
      x∈flagRelativeGood F C (flagActualTests G P S).card ∧
      flagRelativeCodeTag C x=univ.image tag ∧
      (∀ t∈flagRelativeCodeTests C x,t∈G.edgeSet) := by
  let F' := F.filter (fun a=>∀ t∈(C a).tests,t∈G.edgeSet)
  have hsub : F'⊆F := filter_subset _ _
  have hcover : ∀ V∈P.blocks,∃ a∈F',(C a).labels=V := by
    intro V hV
    obtain ⟨a,ha,he,hr⟩ := hCover V hV
    exact ⟨a,mem_filter.mpr ⟨ha,hr⟩,he⟩
  obtain ⟨x,hx,ht,hr⟩ := flag_actual_code_relative_good F' C G P S A l hl hA tag htag
    hcover hL (fun a ha=>hInternal a (hsub ha)) (fun a ha=>(mem_filter.mp ha).2)
  exact ⟨x,flagRelativeGood_mono F C hsub _ hx,ht,hr⟩

/-- Direct deterministic witness from a failure of the small-boundary
code exclusion, in the exact finite bin indexed by q,j,H. -/
theorem flag_small_boundary_relative_coverage (j H : ℕ)
    (hCode : ∃ A : BoundedMarkedAtlas (flagSupportQ G P S) (flagTestLabels G P S).card
      (126000*nearSurfaceRoleBound (flagSupportQ G P S) (H+j+1)+2*j),
      ∃ l : Fin (flagTestLabels G P S).card→Fin n,univ.image l=flagTestLabels G P S ∧
      boundedMarkedTriangles A l=literalTestSupport (fun f : (↑S : Set (FlagQFace G P))=>flagLiftFaceTest G P f.val))
    (hCover : ∀ V∈P.blocks,∃ a∈F,(C a).labels=V ∧ ∀ t∈(C a).tests,t∈G.edgeSet)
    (hL : PartitionSmall L P) (hInternal : ∀ a∈F,(C a).Internal Sym2.toFinset) :
    ∃ x : FlagRelativeCodeTuple n (flagSupportQ G P S)
      (126000*nearSurfaceRoleBound (flagSupportQ G P S) (H+j+1)+2*j) L 0 κ,
      x∈flagRelativeGood F C (flagActualTests G P S).card ∧
      (∀ t∈flagRelativeCodeTests C x,t∈G.edgeSet) := by
  obtain ⟨A,l,hl,hA⟩ := hCode
  obtain ⟨x,hx,_,hr⟩ := flag_actual_code_relative_good_of_realized_cover F C G P S A l hl hA
    (Fin.elim0 : Fin 0→Fin n) (fun i=>Fin.elim0 i) hCover hL hInternal
  exact ⟨x,hx,hr⟩

theorem flag_near_surface_relative_coverage (R L0 : ℕ)
    (hCode : ∃ A : BoundedMarkedAtlas (flagSupportQ G P S) (flagTestLabels G P S).card
      (flagAtlasMarkLimit G P S R L0),
      ∃ l : Fin (flagTestLabels G P S).card→Fin n,univ.image l=flagTestLabels G P S ∧
      boundedMarkedTriangles A l=literalTestSupport (fun f : (↑S : Set (FlagQFace G P))=>flagLiftFaceTest G P f.val))
    (hCover : ∀ V∈P.blocks,∃ a∈F,(C a).labels=V ∧ ∀ t∈(C a).tests,t∈G.edgeSet)
    (hL : PartitionSmall L P) (hInternal : ∀ a∈F,(C a).Internal Sym2.toFinset) :
    ∃ x : FlagRelativeCodeTuple n (flagSupportQ G P S) (flagAtlasMarkLimit G P S R L0) L 0 κ,
      x∈flagRelativeGood F C (flagActualTests G P S).card ∧
      (∀ t∈flagRelativeCodeTests C x,t∈G.edgeSet) := by
  obtain ⟨A,l,hl,hA⟩ := hCode
  obtain ⟨x,hx,_,hr⟩ := flag_actual_code_relative_good_of_realized_cover F C G P S A l hl hA
    (Fin.elim0 : Fin 0→Fin n) (fun i=>Fin.elim0 i) hCover hL hInternal
  exact ⟨x,hx,hr⟩

end
end RandomThresholds
