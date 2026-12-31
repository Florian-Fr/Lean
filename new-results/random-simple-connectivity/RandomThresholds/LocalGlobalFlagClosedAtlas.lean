import RandomThresholds.TopologyFlagBoundedChooser
import RandomThresholds.PruningLiteralAtlasMargin
import RandomThresholds.PlanarEnumerationClosedLeafCatalogue
import RandomThresholds.PruningQuotientCap
import RandomThresholds.LocalGlobalMergerAtlasEntropy
import Mathlib.Data.Finset.Sym

/-! Actual minimum closed flag merger support supplies a bounded
marked original-lift atlas using the genuine closed-support minimum. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace RandomThresholds
open Finset PlanarEnumeration Pruning TriComplex AbstractSimplicialComplex PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n)) (S : Finset (FlagQFace G P))
noncomputable local instance : Fintype (OriginalEdge (FlagQK G P)) := Fintype.ofFinite _
noncomputable local instance : Fintype (FlagQFace G P) := Fintype.ofFinite _
noncomputable local instance : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
noncomputable local instance : Fintype (FlagSupportEdge G P S) := Fintype.ofFinite _
noncomputable local instance : Fintype ((FlagQX G P).SupportVertex (↑S : Set (FlagQFace G P))) := Fintype.ofFinite _

theorem flagLiftFaceTest_clique (f : FlagQFace G P) : flagLiftFaceTest G P f∈G.cliqueComplex := by
  let L := flagFaceLift G P f
  obtain ⟨s,hs,ha,hb,hc⟩ := L.triangle
  exact (G.cliqueComplex.isRelLowerSet_faces hs).2
    (by simp [flagLiftFaceTest,insert_subset_iff,ha,hb,hc,L]) (by simp [flagLiftFaceTest])

def flagDecodedEdgeTests (T : Finset (Finset (Fin n))) : Finset (Sym2 (Fin n)) :=
  T.biUnion fun f => f.sym2.filter fun e=>¬e.IsDiag

theorem flagLiftFaceTest_edge_decode (f : FlagQFace G P) :
    (flagLiftFaceTest G P f).sym2.filter (fun e=>¬e.IsDiag)=(flagFaceLift G P f).tests G P := by
  let L := flagFaceLift G P f
  have hc := L.class_ne G P
  have hab : L.a≠L.b := fun h=>hc.1 (congrArg P.classLabel h)
  have hbc : L.b≠L.c := fun h=>hc.2.1 (congrArg P.classLabel h)
  have hac : L.a≠L.c := fun h=>hc.2.2 (congrArg P.classLabel h)
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    change s(a,b)∈({L.a,L.b,L.c}:Finset (Fin n)).sym2.filter _ ↔ s(a,b)∈L.tests G P
    simp [Finset.mem_filter,FlagFaceLift.tests]
    aesop

theorem flagDecodedEdgeTests_literal :
    flagDecodedEdgeTests (literalTestSupport (fun f : (↑S : Set (FlagQFace G P))=>flagLiftFaceTest G P f.val)) =
      flagActualTests G P S := by
  unfold flagDecodedEdgeTests literalTestSupport flagActualTests
  ext e
  constructor
  · intro he
    obtain ⟨f,hf,h⟩ := mem_biUnion.mp he
    obtain ⟨a,_,rfl⟩ := mem_image.mp hf
    exact mem_biUnion.mpr ⟨a.val,a.property,(flagLiftFaceTest_edge_decode G P a.val) ▸ h⟩
  · intro he
    obtain ⟨f,hf,h⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨flagLiftFaceTest G P f, mem_image.mpr ⟨⟨f,hf⟩,mem_univ _,rfl⟩,
      (flagLiftFaceTest_edge_decode G P f).symm ▸ h⟩

variable {M : ℕ} (hS : (FlagQX G P).IsFlagMergerSupport M (↑S:Set _))
variable (hmin : ∀ S' : Set (FlagQFace G P),(FlagQX G P).IsFlagMergerSupport M S'→S.card≤Nat.card S')

include hS hmin in
theorem flag_closed_atlas_marks {R : ℕ} (U : FlagSafeAtlasWitness G P S R) :
    letI : Fintype U.atlas.Index := @Fintype.ofFinite _ U.atlas.finiteIndex
    letI : ∀ i,Fintype (U.atlas.Vertex i) := fun i=>@Fintype.ofFinite _ (U.atlas.finiteVertex i)
    letI : DecidableEq U.atlas.Index := Classical.decEq _
    letI : LinearOrder (Sigma U.atlas.Vertex) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    ∃ marks : Finset (U.atlas.Index×Finset (Sigma U.atlas.Vertex)),
      (∀ p∈marks,p.2∈literalSheet _ U.atlas p.1 ∧ p.2.card=3) ∧
      (∀ i r T,Represents (literalSheet _ U.atlas i) r T→LeavesHit (sheetMarks marks i) T) ∧
      marks.card≤126000*nearSurfaceRoleBound (flagSupportQ G P S) R := by
  classical
  let T := U.atlas
  let test := fun f : (↑S : Set (FlagQFace G P))=>flagLiftFaceTest G P f.val
  letI : Fintype T.Index := @Fintype.ofFinite _ T.finiteIndex
  letI : ∀ i,Fintype (T.Vertex i) := fun i=>@Fintype.ofFinite _ (T.finiteVertex i)
  letI : ∀ i,Fintype (T.Edge i) := fun i=>@Fintype.ofFinite _ (T.finiteEdge i)
  letI : ∀ i,Fintype (T.Face i) := fun i=>@Fintype.ofFinite _ (T.finiteFace i)
  letI : DecidableEq T.Index := Classical.decEq _
  letI : LinearOrder (Sigma T.Vertex) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let Sh := literalSheet test T
  let lab := literalProjectedLabel test T P.classLabel
  let aux := literalAux test T
  let lost := literalLost test T Subtype.val
  have hSh (i : T.Index) :
      @IsCombinatorialSphere (Sigma T.Vertex) LinearOrder.toDecidableEq (Sh i) 2 := by
    exact QuotientClean.sphere_change_decEq (literalSheet_sphere test T i)
  have hcover : ∀ f∈S\lost,∃ i g,g∈Sh i ∧ g.card=3 ∧
      g.image (fun v=>lab (i,v))=originalTriangleTest (FlagQK G P) f := by
    intro f hf
    exact literalSheet_projected_cover test T P.classLabel Subtype.val (originalTriangleTest (FlagQK G P))
      (fun a=>flagLiftFaceTest_projection G P a.val) ⟨f,(mem_sdiff.mp hf).1⟩ (mem_sdiff.mp hf).2
  have haux : ∀ i f,f∈Sh i→f.card=3→(i,f)∉aux→
      ∃ F∈S,originalTriangleTest (FlagQK G P) F=f.image (fun v=>lab (i,v)) ∧
        ∀ e : OriginalEdge (FlagQK G P),(FlagQX G P).incident e F →
          ({g∈(↑S:Set (FlagQFace G P)) | (FlagQX G P).incident e g}:Set _).ncard=2 := by
    intro i f hf hfc hn
    obtain ⟨a,ha,hreg⟩ := flagLiteral_safe_unmarked_origin G P S T
      (fun i f a hf j=>(U.safeFace i f a hf j).2) i f hf hfc hn
    refine ⟨a.val,a.property,ha.symm,?_⟩
    intro e he
    obtain ⟨j,hj⟩ := he
    let e' : FlagSupportEdge G P S := ⟨e,⟨a.val,a.property,j,hj⟩⟩
    have he' : ((FlagSupport G P S).boundary a j).1=e' := Subtype.ext hj
    have hd := hreg j
    rw [he',support_degree_ncard] at hd
    exact hd
  have hcap (i : T.Index) (r : Finset (Sigma T.Vertex)) (tree : BlockTree (Sigma T.Vertex))
      (htree : Represents (Sh i) r tree) (b : IrredBlock (Sigma T.Vertex)) (hb : LeafIn b tree)
      (hclean : ∀ f∈b.sphere,f.card=3→(i,f)∉aux)
      (_ : Set.InjOn (fun v=>lab (i,v)) b.sphere.vertices)
      (_ : ∀ e∈b.sphere,e.card=2→e.image (fun v=>lab (i,v))∈FlagQK G P) :
      b.root.image (fun v=>lab (i,v))∈FlagQK G P := by
    let lab0 := fun v => literalLabel test T (i,v)
    have hcleanOrig : ∀ f∈Sh i,f.card=3→f∉sheetMarks aux i→f.image lab0∈G.cliqueComplex := by
      intro f hf hfc hn
      obtain ⟨a,he⟩ := literalSheet_unmarked_original test T i f hf hfc
        (fun hm=>hn ((mem_sheetMarks _ _ _).mpr hm))
      rw [he]
      exact flagLiftFaceTest_clique G P a.val
    exact clean_actual_quotient_cap G P.classLabel lab0 htree hb
      (fun f hf hc hm=>hclean f hf hc ((mem_sheetMarks _ _ _).mp hm)) hcleanOrig
  obtain ⟨marks,hM,hactual,hhit,hbudget⟩ := closed_marked_sheet_familyK M S hS
    (fun S' hs=>by simpa only [Nat.card_coe_set_eq] using hmin S' hs)
    Sh hSh lab aux (literalSheet_aux_actual test T) lost hcover haux hcap
  refine ⟨marks,hactual,hhit,?_⟩
  rw [sum_sheetMarks_card] at hbudget
  have hb := flagLiteral_protected_mark_budget G P S T U.label_range R 0 U.vertex_bound U.aux_bound U.lost_bound
  exact hbudget.trans (by simpa [Sh,lab,aux,lost,test,flagSupportQ] using hb)

def flagMergerAtlasConstant : ℕ := 3000000

theorem flagMergerAtlasConstant_pos : 1≤flagMergerAtlasConstant := by decide

theorem strict_flag_atlas_roleBudget (q h : ℕ) (hh : 1≤h) :
    126000*nearSurfaceRoleBound q (h+8)≤mergerRoleBudget flagMergerAtlasConstant q h := by
  have hs : h*q<(Nat.sqrt (h*q)+1)^2 := (Nat.sqrt_lt').mp (by omega)
  have hR : (h+8)*q≤9*(h*q) := by nlinarith
  have hlt : (h+8)*q<(9*(Nat.sqrt (h*q)+1))^2 := by
    have h1 : 9*(h*q)<9*(Nat.sqrt (h*q)+1)^2 := Nat.mul_lt_mul_of_pos_left hs (by norm_num)
    nlinarith
  have hroot := (Nat.sqrt_lt').mpr hlt
  unfold nearSurfaceRoleBound mergerRoleBudget flagMergerAtlasConstant
  omega

include hS hmin in
/-- Strict minimum closed support has the actual bounded finite code,
with the genuine original independent tests and all original labels. -/
theorem flag_closed_bounded_atlas :
    let q := flagSupportQ G P S
    let h := (flagActualTests G P S).card-3*(q-1)
    ∃ A : BoundedMarkedAtlas q (flagTestLabels G P S).card
        (mergerRoleBudget flagMergerAtlasConstant q h),
      ∃ l : Fin (flagTestLabels G P S).card→Fin n,
        univ.image l=flagTestLabels G P S ∧
        flagDecodedEdgeTests (boundedMarkedTriangles A l)=flagActualTests G P S := by
  classical
  let q := flagSupportQ G P S
  let h := (flagActualTests G P S).card-3*(q-1)
  have hq : q≤Nat.card (FlagSupport G P S).NormalVertex := flag_support_label_le G P S
  have hq3 : 3≤q := (FlagQX G P).supportLabels_card_ge_three _ hS.2.1.1
  have he := hS.2.2.2.2
  change (Nat.card (FlagSupportEdge G P S):ℤ)>3*((Nat.card (FlagSupport G P S).NormalVertex:ℤ)-1) at he
  have ht := flagActualTests_count_ge_edges G P S
  change Nat.card (FlagSupportEdge G P S)≤(flagActualTests G P S).card at ht
  have hh : 1≤h := by dsimp [h]; omega
  have hm : ((flagActualTests G P S).card:ℤ)=3*(q:ℤ)-3+h := by dsimp [h]; omega
  have hj : (FlagSupport G P S).freeEdges.card≤0 := by
    have hempty : (FlagSupport G P S).freeEdges=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he'
      have hd := (mem_filter.mp he').2
      have htwo := hS.2.2.1 e
      change 2≤(FlagSupport G P S).degree e at htwo
      change (FlagSupport G P S).degree e=1 at hd
      omega
    simp [hempty]
  have hstrict : 3*Nat.card (FlagSupport G P S).NormalVertex≤Nat.card (FlagSupportEdge G P S)+2 := by omega
  obtain ⟨U⟩ := flag_actual_strict_safe_atlas G P S 0 h hS.2.1 hS.2.2.2.1 hj hstrict hm
  have hR : h+0+8=h+8 := by omega
  let D := mergerRoleBudget flagMergerAtlasConstant q h
  have hD : 126000*nearSurfaceRoleBound q (h+0+8)≤D := by
    rw [hR]
    exact strict_flag_atlas_roleBudget q h hh
  obtain ⟨A,l,hl,hA⟩ := FlagSafeAtlasWitness.bounded_marked_code_chooser G P S U
    (by omega) 0 (Nat.zero_le _) hS.2.2.2.1 hj D hD
    (by
      intro r trees htrees
      obtain ⟨marks,hactual,hhit,hmark⟩ := flag_closed_atlas_marks G P S hS hmin U
      exact ⟨marks,hactual,(fun i=>hhit i (r i) (trees i) (htrees i)),hmark.trans hD⟩)
  exact ⟨A,l,hl,(congrArg flagDecodedEdgeTests hA).trans (flagDecodedEdgeTests_literal G P S)⟩

def flagBoundedMergerTests {cap q W h n : ℕ}
    (A : BoundedMarkedMergerAtlas flagMergerAtlasConstant cap q W h)
    (l : Fin W→Fin n) : Finset (Sym2 (Fin n)) :=
  flagDecodedEdgeTests (boundedMarkedMergerTriangles A l)

/-- This is the concrete flag hsupply required by the global
candidate allocation certificate, restricted only to the actual
original-label cap and true test surplus cap. -/
theorem flag_top_eligible_bounded_atlas {n M cap : ℕ} (G : SimpleGraph (Fin n))
    (F : Finset (Finset (Fin n))) (E : Finset (Sym2 (Fin n)))
    (hE : FlagTopEligible G M F E)
    (hqcap : F.card≤cap) (hHcap : E.card-3*(F.card-1)≤cap^3) :
    ∃ A : BoundedMarkedMergerAtlas flagMergerAtlasConstant cap F.card
        (E.biUnion Sym2.toFinset).card (E.card-3*(F.card-1)),
      ∃ l : Fin (E.biUnion Sym2.toFinset).card→Fin n,
        flagBoundedMergerTests A l=E ∧ univ.image l=E.biUnion Sym2.toFinset := by
  have hp := flagTopEligible_properties hE
  obtain ⟨P,S,hS,hmin,hF,rfl⟩ := hE
  have hq : F.card=flagSupportQ G P S := by
    rw [hF]
    exact P.blocksUsed_card _ (fun v hv=>flag_support_label_fixed G P _ hv)
  have hh : 1≤(flagActualTests G P S).card-3*(F.card-1) := by have h:=hp.2.2.1; omega
  rw [hq] at hqcap hHcap hh ⊢
  obtain ⟨A,l,hl,hA⟩ := flag_closed_bounded_atlas G P S hS hmin
  exact ⟨⟨⟨A,hh⟩,hqcap,hHcap⟩,l,hA,hl⟩

#print axioms flag_closed_bounded_atlas
#print axioms flag_top_eligible_bounded_atlas
#print axioms flagDecodedEdgeTests_literal
#print axioms flag_closed_atlas_marks
end
end RandomThresholds
