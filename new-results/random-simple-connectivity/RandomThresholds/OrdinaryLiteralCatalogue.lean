import RandomThresholds.AtlasReconstruction
import RandomThresholds.ModelLiteralAtlases
import RandomThresholds.PruningLiteralAtlasAdapter
import RandomThresholds.PlanarEnumerationOrdinaryCatalogue
import RandomThresholds.LocalGlobalFiniteAtlas
import RandomThresholds.TopologyAtlasEuler
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open scoped Classical
namespace RandomThresholds
open PlanarEnumeration Pruning

variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}
    (test : A→Finset (Fin n)) (T : LiteralSphereAtlas test)

noncomputable local instance ordinaryLiteralInst1 : Fintype T.Index := @Fintype.ofFinite _ T.finiteIndex
noncomputable local instance ordinaryLiteralInst2 : ∀ i,Fintype (T.Vertex i) := fun i=>@Fintype.ofFinite _ (T.finiteVertex i)
noncomputable local instance ordinaryLiteralInst3 : ∀ i,Fintype (T.Edge i) := fun i=>@Fintype.ofFinite _ (T.finiteEdge i)
noncomputable local instance ordinaryLiteralInst4 : ∀ i,Fintype (T.Face i) := fun i=>@Fintype.ofFinite _ (T.finiteFace i)
noncomputable local instance ordinaryLiteralInst5 : DecidableEq T.Index := Classical.decEq _
noncomputable local instance ordinaryLiteralInst6 : ∀ i,DecidableEq (T.Vertex i) := fun _=>Classical.decEq _
noncomputable local instance ordinaryLiteralInst7 : LinearOrder (Sigma T.Vertex) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

theorem ordinary_literal_rooted : ∀ i,∃ r : RootedSphere (Sigma T.Vertex),r.sphere=literalSheet test T i := by
  intro i
  have hs := literalSheet_sphere test T i
  have he : ∃ f : Finset (Sigma T.Vertex), f∈literalSheet test T i := by
    by_contra! hn
    apply hs.ne_bot
    ext f
    exact iff_of_false (hn f) (by intro h; exact h)
  obtain ⟨f,hf⟩:=he
  obtain ⟨r,hr,_,hc⟩ := hs.isPseudomanifold.isWeakPseudomanifold.isPure.exists_coface hf
  refine ⟨⟨literalSheet test T i,r,?_,hr,hc⟩,rfl⟩
  convert hs using 1

/-- Every literal genus-repaired atlas has actual ordinary rooted-sphere
catalogues, with exactly its vertex role count and explicitly lost/erased
original faces. -/
theorem ordinary_literal_catalogue (extraTests : Finset (Finset (Fin n))) :
    ∃ (m : ℕ) (q b : Fin m→ℕ) (C : ∀ i,RootedSphereClass (Fin (q i)))
      (labels : ∀ i,Fin (q i)→Fin n) (E : ∀ i,Finset (Finset (Fin (q i))))
      (lost : Finset (Finset (Fin n))),
      m=Nat.card T.Index ∧ (∑ i,q i)=T.vertexCount test ∧
      (∀ i,3≤q i) ∧ (∀ i,(E i).card≤b i) ∧
      (∑ i,b i)≤T.auxCount test ∧ lost.card≤Nat.card T.lost+extraTests.card ∧
      lost⊆univ.image test∪extraTests ∧
      (∀ v : Fin n,(∃ i u,labels i u=v) ↔ v∈T.labelRange test) ∧
      univ.image test∪extraTests=
        (univ.biUnion fun i : Fin m=>(ordinaryChartTriangles (C i)\E i).image (fun f=>f.image (labels i)))∪lost := by
  choose R hR using ordinary_literal_rooted test T
  let aux := literalAux test T
  let L := literalLost test T test
  let S := univ.image test
  have hL : L⊆S := by
    intro f hf
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    exact mem_image.mpr ⟨a,mem_univ _,rfl⟩
  have hCover (f : Finset (Fin n)) (hf : f∈S\L) : ∃ j g,g∈(R j).sphere ∧ g.card=3 ∧
      g.image (fun v => literalLabel test T (j,v))=f := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_sdiff.mp hf).1
    have h := literalSheet_projected_cover test T id test id (fun a=>by simp)
      a (mem_sdiff.mp hf).2
    simpa only [hR, literalProjectedLabel,id_eq] using h
  have hAux (i : T.Index) (f : Finset (Sigma T.Vertex)) (hf : f∈(R i).sphere) (hc : f.card=3)
      (hn : (i,f)∉aux) : f.image (fun v => literalLabel test T (i,v))∈S := by
    obtain ⟨a,ha⟩ := literalSheet_unmarked_original test T i f (hR i ▸ hf) hc hn
    exact mem_image.mpr ⟨a,mem_univ _,ha.symm⟩
  obtain ⟨C,labels,E,hE,hlabels,hrec⟩ :=
    ordinary_sheet_catalogue_lost R (literalLabel test T) aux S L hL hCover hAux
  let m := Nat.card T.Index
  let eq : T.Index≃Fin m := (Fintype.equivFin _).trans (finCongr (Nat.card_eq_fintype_card).symm)
  let q0 := fun i=>(R i).sphere.vertices.ncard
  let q := fun i : Fin m=>q0 (eq.symm i)
  let b := fun i : Fin m=>(sheetMarks aux (eq.symm i)).card
  have hq3 (i : Fin m) : 3≤q i := by
    rw [←(R (eq.symm i)).root_card]
    change ((R (eq.symm i)).root).card ≤ ((R (eq.symm i)).sphere.vertices).ncard
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun v hv=> mem_vertices_of_mem (R (eq.symm i)).root_mem hv)
  have hV := sheetVertices_card_sum (fun i=>(R i).sphere)
  have hV' := literalSheet_vertexCount test T
  have hqsum : (∑ i,q i)=T.vertexCount test := by
    rw [show (∑ i,q i)=∑ i,q0 i from by change (∑ i,q0 (eq.symm i))=∑ i,q0 i; exact eq.symm.sum_comp q0]
    rw [← hV]
    simpa only [hR] using hV'
  have hb : (∑ i,b i)≤T.auxCount test := by
    rw [show (∑ i,b i)=∑ i,(sheetMarks aux i).card from by change (∑ i,(sheetMarks aux (eq.symm i)).card)=∑ i,(sheetMarks aux i).card; exact eq.symm.sum_comp (fun i : T.Index=>(sheetMarks aux i).card)]
    exact (sum_sheetMarks_card aux).le.trans (literalSheet_auxCount test T)
  refine ⟨m,q,b,fun i=>C (eq.symm i),fun i=>labels (eq.symm i),fun i=>E (eq.symm i),
    L∪extraTests,rfl,hqsum,hq3,fun i=>hE (eq.symm i),hb,?_,?_,?_,?_⟩
  · exact (card_union_le (s:=L) (t:=extraTests)).trans (Nat.add_le_add_right (literalLost_count test T test) _)
  · exact union_subset_union hL (Subset.refl _)
  · intro v
    have hl := hlabels v
    have hr := literalSheet_projected_roles test T id
    simp only [hR] at hl
    change (sheetVertices (literalSheet test T)).image (literalLabel test T)=_ at hr
    rw [hr] at hl
    simp only [mem_image,mem_univ,true_and] at hl
    change (∃ i u,labels (eq.symm i) u=v) ↔ ∃ p : Σ i,T.Vertex i,T.lab p.1 p.2=v
    constructor
    · rintro ⟨i,u,hu⟩
      exact hl.mpr ⟨eq.symm i,u,hu⟩
    · intro hv
      obtain ⟨i,u,hu⟩ := hl.mp hv
      let j := eq i
      have hj : eq.symm j=i := eq.symm_apply_apply i
      refine ⟨j,Fin.cast (congrArg q0 hj.symm) u,?_⟩
      dsimp [j] at hj
      generalize h : eq.symm (eq i)=i at hj
      cases hj
      simpa using hu
  · rw [show (univ.biUnion fun i : Fin m=>(ordinaryChartTriangles (C (eq.symm i))\E (eq.symm i)).image
      (fun f=>f.image (labels (eq.symm i)))) =
        univ.biUnion (fun i=>(ordinaryChartTriangles (C i)\E i).image (fun f=>f.image (labels i))) from by
      ext f
      simp only [mem_biUnion,mem_univ,true_and]
      constructor
      · rintro ⟨i,hi⟩; exact ⟨eq.symm i,hi⟩
      · rintro ⟨i,hi⟩
        have he := eq.symm_apply_apply i
        refine ⟨eq i,?_⟩
        exact he.symm ▸ hi]
    change S∪extraTests=_
    rw [hrec]
    ac_rfl


theorem ordinary_literal_code_reindex {q W W' D n : ℕ} (h : W=W')
    (a : BoundedOrdinaryAtlas q W D) (l : Fin W→Fin n)
    (V : Finset (Fin n)) (U : Finset (Finset (Fin n)))
    (hL : univ.image l=V) (hD : boundedOrdinaryTriangles a l=U) :
    ∃ (a' : BoundedOrdinaryAtlas q W' D) (l' : Fin W'→Fin n),
      univ.image l'=V ∧ boundedOrdinaryTriangles a' l'=U := by
  subst W'
  exact ⟨a,l,hL,hD⟩

set_option maxHeartbeats 2000000 in
/-- Actual ordinary local probability code, including all extra triangular
tests (e.g. original digon faces) and every vertex used by them. No
additional ambient labels are introduced. -/
theorem ordinary_literal_bounded_atlas (extraTests : Finset (Finset (Fin n)))
    (hTest : ∀ a,(test a).card=3) (hExtra : ∀ t∈extraTests,t.card=3)
    (V : Finset (Fin n)) (hV : V=(univ.image test∪extraTests).biUnion id)
    (hRange : T.labelRange test=↑((univ.image test).biUnion id))
    (qmax D : ℕ)
    (hm : Nat.card T.Index≤D) (he : 3*extraTests.card≤D)
    (hsize : T.vertexCount test+3*extraTests.card≤qmax+D)
    (hrep : T.vertexCount test+3*extraTests.card-V.card≤D)
    (herase : T.auxCount test+Nat.card T.lost+extraTests.card≤D) :
    ∃ (a : BoundedOrdinaryAtlas qmax V.card D) (l : Fin V.card→Fin n),
      univ.image l=V ∧ boundedOrdinaryTriangles a l=univ.image test∪extraTests := by
  obtain ⟨m,q,b,C,labels,E,L,hm',hq,h3,hE,hb,hL,hLsub,hlabs,hrecon⟩:=
    ordinary_literal_catalogue test T extraTests
  let extraLabels := extraTests.biUnion id
  let extra := extraLabels.card
  let additional : Fin extra→Fin n := fun i=>(extraLabels.equivFin.symm i).val
  have he' : extra≤3*extraTests.card := by
    have hh := card_biUnion_le (s:=extraTests) (t:=id)
    have hs : ∑ f∈extraTests,(id f).card=3*extraTests.card := by
      rw [show (∑ f∈extraTests,(id f).card)=∑ _∈extraTests,3 from sum_congr rfl (fun f hf=>hExtra f hf)]
      simp [mul_comm]
    rw [hs] at hh
    exact hh
  have hAdditional : ∀ v : Fin n,(∃ i,additional i=v) ↔ v∈extraLabels := by
    intro v
    constructor
    · rintro ⟨i,rfl⟩
      exact (extraLabels.equivFin.symm i).property
    · intro h
      exact ⟨extraLabels.equivFin ⟨v,h⟩,by simp [additional]⟩
  let full := flattenAtlasLabels q labels additional
  have hfull : univ.image full=V := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,_,rfl⟩:=mem_image.mp hv
      let u := (atlasRoleIndex m extra q).symm i
      have hvi : full i=(Sum.elim (fun p : Σ i : Fin m,Fin (q i)=>labels p.1 p.2) additional) u := rfl
      rw [hvi,hV]
      by_cases hu : ∃ p,u=Sum.inl p
      · obtain ⟨p,hp⟩:=hu
        rw [hp]
        have hh : labels p.1 p.2∈T.labelRange test := (hlabs _).mp ⟨p.1,p.2,rfl⟩
        rw [hRange] at hh
        obtain ⟨f,hf,hfv⟩:=mem_biUnion.mp hh
        exact mem_biUnion.mpr ⟨f,mem_union.mpr (Or.inl hf),hfv⟩
      · have hu' : ∃ j,u=Sum.inr j := by
          cases hh : u with
          | inl p => exact False.elim (hu ⟨p,hh⟩)
          | inr j => exact ⟨j,rfl⟩
        obtain ⟨j,hj⟩:=hu'
        rw [hj]
        have hj' := (hAdditional (additional j)).mp ⟨j,rfl⟩
        obtain ⟨f,hf,hfv⟩:=mem_biUnion.mp hj'
        exact mem_biUnion.mpr ⟨f,mem_union.mpr (Or.inr hf),hfv⟩
    · intro hv
      rw [hV] at hv
      obtain ⟨f,hf,hvf⟩:=mem_biUnion.mp hv
      rcases mem_union.mp hf with hf|hf
      · have hv' : v∈T.labelRange test := by
          rw [hRange]
          exact mem_biUnion.mpr ⟨f,hf,hvf⟩
        obtain ⟨i,j,hij⟩:=(hlabs v).mpr hv'
        exact mem_image.mpr ⟨atlasRoleIndex m extra q (.inl ⟨i,j⟩),mem_univ _,
          (flattenAtlasLabels_chart q labels additional i j).trans hij⟩
      · obtain ⟨i,hi⟩:=(hAdditional v).mpr (mem_biUnion.mpr ⟨f,hf,hvf⟩)
        exact mem_image.mpr ⟨atlasRoleIndex m extra q (.inr i),mem_univ _,
          (flattenAtlasLabels_extra q labels additional i).trans hi⟩
  have hL3 : ∀ f∈L,f.card=3 := by
    intro f hf
    rcases mem_union.mp (hLsub hf) with h|h
    · obtain ⟨a,_,rfl⟩:=mem_image.mp h
      exact hTest a
    · exact hExtra f h
  have hLlabels : ∀ f∈L,∀ v∈f,∃ i,full i=v := by
    intro f hf v hv
    have hh : v∈V := by rw [hV];exact mem_biUnion.mpr ⟨f,hLsub hf,hv⟩
    rw [←hfull] at hh
    obtain ⟨i,_,heq⟩:=mem_image.mp hh
    exact ⟨i,heq⟩
  obtain ⟨A,hA,hd⟩:=ordinary_atlas_reconstruction (R:=L.card) q b C labels additional E hE L hL3 hLlabels le_rfl
  change A.2.1.val=full at hA
  have hW : (univ.image full).card=V.card := congrArg Finset.card hfull
  have hms : m≤D := hm'.trans_le hm
  have hsize' : (∑ i,q i)+extra≤qmax+D := by omega
  have hrep' : (∑ i,q i)+extra-(univ.image full).card≤D := by omega
  have herase' : (∑ i,b i)+L.card≤D := by omega
  let a0 := boundedOrdinaryOf (q:=qmax) (D:=D) A.localCode hms (by omega) (by omega) hsize' hrep' herase' h3
  have hdecode : boundedOrdinaryTriangles a0 A.2.1.distinctLabels=univ.image test∪extraTests := by
    rw [boundedOrdinaryOf_decode,OrdinarySheetAtlas.localCode_decode,hd,←hrecon]
  have hl : univ.image A.2.1.distinctLabels=V := by
    rw [A.2.1.distinctLabels_image,hA,hfull]
  exact ordinary_literal_code_reindex hW a0 A.2.1.distinctLabels V _ hl hdecode

#print axioms ordinary_literal_catalogue
#print axioms ordinary_literal_bounded_atlas
end RandomThresholds
