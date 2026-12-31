import RandomThresholds.LocalGlobalFlagRootLabels
import RandomThresholds.TopologyFlagRelativeGood
import RandomThresholds.LocalGlobalRootedOverhead

/-! Actual flag rooted relative code coverage from the genuine
minimum mod-two certificate, including exact original singleton
root tag and the independent test budget r+7=3q+H. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000
namespace RandomThresholds
open Finset TriComplex AbstractSimplicialComplex PlanarEnumeration
open scoped Classical
noncomputable section

def flagRootRoleBudget (q H : ℕ) : ℕ := 126000*nearSurfaceRoleBound q (H+4+1)

theorem flagRootRoleBudget_pos (q H : ℕ) : 1≤flagRootRoleBudget q H := by
  unfold flagRootRoleBudget nearSurfaceRoleBound
  omega

theorem flagRootRoleBudget_le (q H : ℕ) :
    flagRootRoleBudget q H≤mergerRoleBudget flagMergerAtlasConstant q (H+1) := by
  have h := strict_flag_atlas_roleBudget q (H+1) (by omega)
  have hr : H+4+1≤H+1+8 := by omega
  unfold flagRootRoleBudget nearSurfaceRoleBound at *
  have hs := Nat.sqrt_le_sqrt (Nat.mul_le_mul_right q hr)
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add hr hs)).trans h

def flagRealizedCandidates {n : ℕ} {κ : Type*} (G : SimpleGraph (Fin n))
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Sym2 (Fin n))) : Finset κ :=
  F.filter fun a=>∀ t∈(C a).tests,t∈G.edgeSet

theorem flagRootRelativeGood_mono {n q D L b : ℕ} {κ : Type*}
    {F F' : Finset κ} (C : κ→TestedCandidate (Fin n) (Sym2 (Fin n))) (h : F'⊆F)
    (r : ℕ) : flagRelativeGood (q:=q) (D:=D) (L:=L) (b:=b) F' C r ⊆flagRelativeGood F C r := by
  intro x hx
  have hgood := (mem_flagRelativeGood F' C r x).mp hx
  refine (mem_flagRelativeGood F C r x).mpr ⟨?_,hgood.2⟩
  intro i
  have hi := firstRoleCandidates_mem.mp (hgood.1 i)
  exact firstRoleCandidates_mem.mpr ⟨h hi.1,hi.2⟩

abbrev FlagRootTaggedCode (n L : ℕ) (κ : Type*) :=
  Σ q : ℕ, Σ H : ℕ,FlagRelativeCodeTuple n q (flagRootRoleBudget q H) L 4 κ

def flagRootCodeEmbedding {n L : ℕ} {κ : Type*} (q H : ℕ) :
    FlagRelativeCodeTuple n q (flagRootRoleBudget q H) L 4 κ ↪ FlagRootTaggedCode n L κ :=
  ⟨fun x=>⟨q,H,x⟩,by intro x y h; cases h; rfl⟩

def flagRootBin {n : ℕ} {κ : Type*} (F : Finset κ)
    (C : κ→TestedCandidate (Fin n) (Sym2 (Fin n))) (L q H : ℕ) :
    Finset (FlagRootTaggedCode n L κ) :=
  if 7≤3*q+H then
    (flagRelativeGood (q:=q) (D:=flagRootRoleBudget q H) (L:=L) (b:=4) F C (3*q+H-7)).map
      (flagRootCodeEmbedding q H)
  else ∅

def flagRootCodeTests {n L : ℕ} {κ : Type*}
    (C : κ→TestedCandidate (Fin n) (Sym2 (Fin n))) (x : FlagRootTaggedCode n L κ) :
    Finset (Sym2 (Fin n)) := flagRelativeCodeTests C x.2.2

def flagRootCodeTag {n L : ℕ} {κ : Type*}
    (C : κ→TestedCandidate (Fin n) (Sym2 (Fin n))) (x : FlagRootTaggedCode n L κ) :
    Finset (Fin n) := flagRelativeCodeTag C x.2.2

theorem flag_actual_tests_card_le {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
    (S : Finset (FlagQFace G P)) : (flagActualTests G P S).card≤3*S.card := by
  unfold flagActualTests
  have h := card_biUnion_le (s:=S) (t:=fun f=>(flagFaceLift G P f).tests G P)
  refine h.trans ?_
  calc
    _≤∑ _f∈S,3 := sum_le_sum fun f hf=>by
      unfold FlagFaceLift.tests
      have h1 := card_insert_le (a:=s((flagFaceLift G P f).a,(flagFaceLift G P f).b))
        (s:={s((flagFaceLift G P f).b,(flagFaceLift G P f).c),s((flagFaceLift G P f).a,(flagFaceLift G P f).c)})
      have h2 : ({s((flagFaceLift G P f).b,(flagFaceLift G P f).c),s((flagFaceLift G P f).a,(flagFaceLift G P f).c)} : Finset (Sym2 (Fin n))).card≤2 := card_le_two
      omega
    _=_ := by simp [Nat.mul_comm]

theorem flag_supportQ_le_tests {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
    (S : Finset (FlagQFace G P)) : flagSupportQ G P S≤2*(flagActualTests G P S).card := by
  have h1 : flagSupportQ G P S≤(flagTestLabels G P S).card := by
    change ((FlagQX G P).supportLabels (↑S:Set _)).card≤_
    rw [← flagTestLabels_projected G P S]
    exact card_image_le
  refine h1.trans ?_
  unfold flagTestLabels
  refine card_biUnion_le.trans ?_
  calc
    _≤∑ _e∈flagActualTests G P S,2 := sum_le_sum fun e he=>by
      induction e using Sym2.ind with
      | _ a b => rw [Sym2.toFinset_mk_eq]; exact card_le_two
    _=_ := by simp [Nat.mul_comm]

/-- Actual root event gives a realized valid relative bin, preserving
the root itself and carrying its exact independent test deficit. -/
theorem flag_actual_root_relative_coverage {n L N : ℕ} {κ : Type*}
    (G : SimpleGraph (Fin n)) (E : ∀ m, SimpleGraph (Fin m)→Finset (Finset (Fin m))→Prop)
    (root : Finset (Fin n))
    (hroot : G∈flagActualRootEvent E (fun _=>L) (fun _=>N) n root)
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Sym2 (Fin n)))
    (hInternal : ∀ a∈F,(C a).Internal Sym2.toFinset)
    (hCover : ∀ P : MergePartition (Fin n),PartitionCertified (E n G) P→PartitionSmall L P→∀ V∈P.blocks,
      ∃ a∈F,(C a).labels=V ∧ ∀ t∈(C a).tests,t∈G.edgeSet) :
    ∃ q<6*N+1, ∃ H<3*N+8, ∃ x∈flagRootBin F C L q H,
      flagRootCodeTag C x=root ∧ ∀ t∈flagRootCodeTests C x,t∈G.edgeSet := by
  classical
  obtain ⟨hSquare,P,hCert,hSmall,hDis,Cycle,hCycle,hi,x,hMin,_,hDual,hChi,hFree,hN⟩ := hroot
  let S := mod2FillSupport x
  let q := flagSupportQ G P S
  let H := (flagActualTests G P S).card+7-3*q
  have hS : (↑S:Set (FlagQFace G P))={f | x f≠0} := by ext f; simp [S,mod2FillSupport]
  have hScard : S.card≤N := by
    have he : S=(Finset.univ.filter fun f=>x f≠0) := by
      ext f
      simp [S,mod2FillSupport]
    rw [he]
    exact hN

  letI : Fintype (FlagSupportEdge G P S) := Fintype.ofFinite _
  letI : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
  letI : Fintype ((FlagQX G P).SupportVertex (↑S : Set (FlagQFace G P))) := Fintype.ofFinite _
  have hDual' : (FlagSupport G P S).DualConnected := by
    change ((FlagQX G P).supportComplex (↑S:Set _)).DualConnected
    exact hS.symm ▸ hDual
  have hChi' : (FlagSupport G P S).normalizedChi≤1 := by
    change ((FlagQX G P).supportComplex (↑S:Set _)).normalizedChi≤1
    exact hS.symm ▸ hChi
  let freeBound (T : Set (FlagQFace G P)) : Prop :=
    letI : Fintype T := Fintype.ofFinite _
    letI : Fintype ((FlagQX G P).SupportEdge T) := Fintype.ofFinite _
    ((FlagQX G P).supportComplex T).freeEdges.card≤4
  have hFree0 : freeBound {f | x f≠0} := hFree
  have hFree' : (FlagSupport G P S).freeEdges.card≤4 := by
    change freeBound (↑S:Set _)
    exact hS.symm ▸ hFree0
  have hEdge := ((FlagSupport G P S).flag_small_boundary_defect_identity 4 q
    (flag_support_pure_degree G P S))
  change (Nat.card (FlagSupportEdge G P S):ℤ)-3*q+4+3=
    (FlagSupport G P S).branchSurplus+3*(Nat.card (FlagSupport G P S).NormalVertex-q : ℤ)+
      3*(1-(FlagSupport G P S).normalizedChi)+(4-(FlagSupport G P S).freeEdges.card : ℤ) at hEdge
  have hq := flag_support_label_le G P S
  have htest := flagActualTests_count_ge_edges G P S
  change Nat.card (FlagSupportEdge G P S)≤(flagActualTests G P S).card at htest
  have hdef : ((flagActualTests G P S).card:ℤ)=3*(q:ℤ)-4-3+H := by dsimp [H]; omega
  have hqN : q<6*N+1 := by
    have h1 := flag_supportQ_le_tests G P S
    have h2 := flag_actual_tests_card_le G P S
    omega
  have hHN : H<3*N+8 := by
    have h2 := flag_actual_tests_card_le G P S
    dsimp [H]
    omega
  let z := (FlagQX G P).mod2WordChain (List.ofFn ((Cycle.project _ P.classLabel hi).cycle _).darts)
  letI : Fintype (FlagQFace G P) := Fintype.ofFinite _
  have hMin' : (FlagQX G P).IsMinimumMod2Fill z x := by
    -- The original event uses the subtype enumerator, not the canonical chosen finite enumerator.
    let inst0 : Fintype (FlagQFace G P) := Subtype.fintype _
    have he : (Fintype.ofFinite (FlagQFace G P))=inst0 := Subsingleton.elim _ _
    change @IsMinimumMod2Fill _ _ _ (FlagQX G P) (Fintype.ofFinite _) _ z x
    rw [he]
    exact hMin
  obtain ⟨A,l,hl,hA⟩ := flag_mod2_minimum_marked_code G P S hMin' rfl 4 H hDual' hChi' hFree' hdef
  have htag : ∀ i,Cycle.vertices i∈flagTestLabels G P S := by
    intro i
    exact flag_root_vertex_in_original_tests G P Cycle hi x hMin'.1
      (fun i hn=>Finset.disjoint_left.mp hDis (hCycle i) hn) i
  let F' := flagRealizedCandidates G F C
  have hF' : F'⊆F := filter_subset _ _
  have hC' (V : Finset (Fin n)) (hV : V∈P.blocks) : ∃ a∈F',(C a).labels=V := by
    obtain ⟨a,ha,hA,hreal⟩ := hCover P hCert hSmall V hV
    exact ⟨a,mem_filter.mpr ⟨ha,hreal⟩,hA⟩
  obtain ⟨y,hy,hyTag,hyTests⟩ := flag_actual_code_relative_good (D:=flagRootRoleBudget q H)
    (G:=G) (P:=P) (S:=S) F' C A l hl hA Cycle.vertices htag hC' hSmall
    (fun a ha=>hInternal a (hF' ha)) (fun a ha=>(mem_filter.mp ha).2)
  have hy' := flagRootRelativeGood_mono C hF' _ hy
  have hr : (flagActualTests G P S).card=3*q+H-7 := by omega
  have hrootCard := (mem_powersetCard.mp (mem_filter.mp hSquare).1).2
  have hsub : univ.image Cycle.vertices⊆root := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact hCycle i
  have hxc : (univ.image Cycle.vertices).card=4 := by
    rw [card_image_of_injective _ Cycle.injective,card_univ,Fintype.card_fin]
  have heq := eq_of_subset_of_card_le hsub (by rw [hrootCard,hxc])
  refine ⟨q,hqN,H,hHN,⟨q,H,y⟩,?_,?_,?_⟩
  · rw [flagRootBin,ite_eq_left (by omega : 7≤3*q+H)]
    apply mem_map.mpr
    exact ⟨y,hr ▸ hy',rfl⟩
  · exact hyTag.trans heq
  · exact hyTests

#print axioms flag_actual_root_relative_coverage
#print axioms flagRootRoleBudget_le
#print axioms flag_supportQ_le_tests
end
end RandomThresholds
