import RandomThresholds.PlanarEnumerationRootFamily
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open RandomThresholds.Pruning
variable {V : Type} [LinearOrder V] [Finite V]

omit [Finite V] in theorem valid_family_member (b : IrredBlock V) (fam : RootFamily V)
    (hf : ValidRootFamily b fam) (p : Finset V × PC V) (hp : p∈fam) :
    p.1∈b.sphere ∧ p.1.card=3 := by
  induction fam with
  | nil => contradiction
  | cons a as ih =>
    rcases List.mem_cons.mp hp with rfl|h
    · exact ⟨hf.1,hf.2.1⟩
    · exact ih hf.2.2.2.2.2.2.2 h

/-- Forget internal decomposition of each direct child, retaining its
actual capped sphere. This gives the ordinary root-piece substitution
representation for every realized separator forest. -/
theorem family_from_forest (b : IrredBlock V) (ch : BlockForest V)
    (hv : ValidForest b ch)
    (hn : ((b.root.sort (·≤·) ++ b.introduced) ++ forestIntroduced ch).Nodup)
    (hex : ∀ f,forestExitCount f ch≤1)
    {S : PC V} (hS : RealizesForest b ch S) :
    ∃ fam : RootFamily V, ValidRootFamily b fam ∧ RealizesRootFamily b fam S := by
  cases ch with
  | nil =>
    have hEq : S=b.sphere := by
      apply sphere_eq_of_faceIndicator hS.sphere b.sphere_isSphere
      intro f
      simpa [forestExitCount,forestFacetCount] using hS.facets f
    subst S
    exact ⟨[],trivial,⟨b.sphere_isSphere,by simp,by simp [familySlotCount,familyFacetCount],by simp,by simp [familyWeight]⟩⟩
  | cons x T ch =>
    change x∈b.sphere ∧ x.card=3 ∧ x≠b.root ∧ treeRoot T=x ∧ ValidTree T ∧ ValidForest b ch at hv
    obtain ⟨hx,hx3,hxr,hTx,hT,hch⟩ := hv
    have hn' : ((b.root.sort (·≤·) ++ b.introduced) ++ (treeIntroduced T ++ forestIntroduced ch)).Nodup := hn
    have hnL := List.nodup_append'.mp hn'
    have hnR := List.nodup_append'.mp hnL.2.1
    have hsep : ∀ v∈treeIntroduced T,v∉b.sphere.vertices := by
      intro v ht hb
      exact (List.disjoint_left.mp hnL.2.2 ((mem_block_ledger b v).mpr hb)) (List.mem_append_left _ ht)
    have hnT : (introducedWithRoot T).Nodup := by
      unfold introducedWithRoot
      rw [hTx]
      apply List.nodup_append'.mpr
      refine ⟨Finset.sort_nodup _ _,hnR.1,?_⟩
      apply List.disjoint_left.mpr
      intro v hv hx'
      exact hsep v hx' (mem_vertices_of_mem hx (by simpa only [Finset.mem_sort] using hv))
    have hnch : ((b.root.sort (·≤·) ++ b.introduced) ++ forestIntroduced ch).Nodup := by
      apply List.nodup_append'.mpr
      refine ⟨hnL.1,hnR.2.1,?_⟩
      apply List.disjoint_left.mpr
      intro v hv hc
      exact (List.disjoint_left.mp hnL.2.2 hv) (List.mem_append_right _ hc)
    have hET (f : Finset V) : treeExitCount f T≤1 := by
      have hh := hex f
      change (if f=x then 1 else 0)+treeExitCount f T+forestExitCount f ch≤1 at hh
      omega
    have hEc (f : Finset V) : forestExitCount f ch≤1 := by
      have hh := hex f
      change (if f=x then 1 else 0)+treeExitCount f T+forestExitCount f ch≤1 at hh
      omega
    have he0 := hex x
    change (if x=x then 1 else 0)+treeExitCount x T+forestExitCount x ch≤1 at he0
    rw [ite_eq_left rfl] at he0
    have hrT0 : treeExitCount (treeRoot T) T=0 := by rw [hTx]; omega
    have hx0 : forestExitCount x ch=0 := by omega
    obtain ⟨A,hA⟩ := realize_forest b ch hch hnch hEc
    obtain ⟨B,hB⟩ := realize_tree T hT hnT hET hrT0
    obtain ⟨fam,hfam,hAf⟩ := family_from_forest b ch hch hnch hEc hA
    have hAx : x∈A := by
      have hh := hA.facets x
      rw [hx0] at hh
      have hp : faceIndicator b.sphere x=1 := by simp [faceIndicator,hx,hx3]
      rw [hp] at hh
      exact ((faceIndicator_pos_iff A x).mp (by omega)).1
    have hBx : x∈B := hTx ▸ hB.root
    have hI : A.vertices∩B.vertices=↑x := by
      ext v
      rw [Set.mem_inter_iff,hA.vertices,hB.vertices,introducedWithRoot,hTx,List.mem_append,Finset.mem_sort]
      change (_ ∧ _) ↔ v∈x
      constructor
      · rintro ⟨ha,hb|hb⟩
        · exact hb
        · rcases ha with ha|ha
          · exact False.elim (hsep v hb ha)
          · exact False.elim ((List.disjoint_left.mp hnR.2.2 hb) ha)
      · intro hv
        exact ⟨Or.inl (mem_vertices_of_mem hx hv),Or.inl hv⟩
    have hI0 : b.sphere.vertices∩B.vertices=↑x := by
      ext v
      constructor
      · rintro ⟨hb,hBv⟩
        have hm : v∈A.vertices∩B.vertices := ⟨(hA.vertices v).mpr (Or.inl hb),hBv⟩
        rwa [hI] at hm
      · intro hv
        exact ⟨mem_vertices_of_mem hx hv,mem_vertices_of_mem hBx hv⟩
    -- A valid family has distinct slots, and a used slot is absent.
    have hsepFam : ∀ p∈fam,x≠p.1 ∧ B.vertices∩p.2.vertices⊆b.sphere.vertices := by
      intro p hp
      have hsub : p.2.vertices⊆A.vertices := fun v hv => (hAf.vertices v).mpr (Or.inr ⟨p,hp,hv⟩)
      have hdis : B.vertices∩p.2.vertices⊆b.sphere.vertices := by
        intro v hv
        have hm : v∈A.vertices∩B.vertices := ⟨hsub hv.2,hv.1⟩
        rw [hI] at hm
        exact mem_vertices_of_mem hx hm
      refine ⟨?_,hdis⟩
      -- The old root facet x has no exit in the old actual sphere,
      -- so no member of a valid family can use it.
      intro he
      have habs : ∀ (fam : RootFamily V), ValidRootFamily b fam →
          ∀ R : PC V, RealizesRootFamily b fam R → ∀ p∈fam,p.1∉R := by
        intro fam hf
        induction fam with
        | nil => simp
        | cons q qs ih =>
          rcases q with ⟨t,C⟩
          change t∈b.sphere ∧ t.card=3 ∧ t≠b.root ∧ C.IsCombinatorialSphere 2 ∧ t∈C ∧ b.sphere.vertices∩C.vertices=↑t ∧
            (∀ p∈qs,t≠p.1 ∧ C.vertices∩p.2.vertices⊆b.sphere.vertices) ∧ ValidRootFamily b qs at hf
          obtain ⟨ht,ht3,_,hC,hCt,hI',hsp,hqs⟩ := hf
          intro R hR p hp'
          obtain ⟨L,hL⟩ := realize_root_family b qs hqs
          have hLt : t∈L := by
            have hh := hL.facets t
            rw [familySlotCount_zero (fun p hp => (hsp p hp).1)] at hh
            have h1 : faceIndicator b.sphere t=1 := by simp [faceIndicator,ht,ht3]
            rw [h1] at hh
            exact ((faceIndicator_pos_iff L t).mp (by omega)).1
          have hJ : L.vertices∩C.vertices=↑t := by
            ext v
            rw [Set.mem_inter_iff,hL.vertices]
            change (_∧_) ↔ v∈t
            constructor
            · rintro ⟨h|⟨p,hp,hpV⟩,hCv⟩
              · have hm : v∈b.sphere.vertices∩C.vertices := ⟨h,hCv⟩
                rwa [hI'] at hm
              · have hvb : v∈b.sphere.vertices := (hsp p hp).2 ⟨hCv,hpV⟩
                have hm : v∈b.sphere.vertices∩C.vertices := ⟨hvb,hCv⟩
                rwa [hI'] at hm
            · intro hv
              exact ⟨Or.inl (mem_vertices_of_mem ht hv),mem_vertices_of_mem hCt hv⟩
          let P : CappedPair t := ⟨L,C,hL.sphere,hC,intersection_of_vertex_overlap hJ hLt hCt⟩
          have hEq : (graftTriangle ht3 P).sphere=R := by
            apply sphere_eq_of_faceIndicator (graftTriangle ht3 P).sphere_isSphere hR.sphere
            intro f
            have hh := graft_facet_count ht3 P f
            change faceIndicator (graftTriangle ht3 P).sphere f+2*(if f=t then 1 else 0)=faceIndicator L f+faceIndicator C f at hh
            have hLf := hL.facets f
            have hRf := hR.facets f
            rw [familySlotCount_cons] at hRf
            change faceIndicator R f+2*(familySlotCount f qs+(if f=t then 1 else 0))=faceIndicator b.sphere f+(faceIndicator C f+familyFacetCount f qs) at hRf
            omega
          rcases List.mem_cons.mp hp' with rfl|hp'
          · exact hEq ▸ (graftTriangle ht3 P).missing
          · have hNot := ih hqs L hL p hp'
            intro hpR
            rw [← hEq] at hpR
            change p.1∈sdiffFacets L (simplex t) 2⊔sdiffFacets C (simplex t) 2 at hpR
            rcases mem_sup.mp hpR with hpL|hpC
            · exact hNot (sdiffFacets_le _ _ _ hpL)
            · have hmem : p.1∈C := sdiffFacets_le _ _ _ hpC
              -- Its three root vertices are in b, so C can only contain it when it is t.
              have hpB := (valid_family_member b qs hqs p hp').1
              have hpSub : p.1⊆t := by
                intro v hv
                have hm : v∈b.sphere.vertices∩C.vertices := ⟨mem_vertices_of_mem hpB hv,mem_vertices_of_mem hmem hv⟩
                rwa [hI'] at hm
              have hp3 := (valid_family_member b qs hqs p hp').2
              exact (hsp p hp').1 (eq_of_subset_of_card_le hpSub (by omega)).symm
      exact (habs fam hfam A hAf p hp) (he ▸ hAx)
    let P : CappedPair x := ⟨A,B,hA.sphere,hB.sphere,intersection_of_vertex_overlap hI hAx hBx⟩
    let fam' := (x,B)::fam
    have hv' : ValidRootFamily b fam' := ⟨hx,hx3,hxr,hB.sphere,hBx,hI0,hsepFam,hfam⟩
    obtain ⟨R,hR⟩ := realize_root_family b fam' hv'
    have hEq : (graftTriangle hx3 P).sphere=R := by
      apply sphere_eq_of_faceIndicator (graftTriangle hx3 P).sphere_isSphere hR.sphere
      intro f
      have hg := graft_facet_count hx3 P f
      change faceIndicator (graftTriangle hx3 P).sphere f+2*(if f=x then 1 else 0)=faceIndicator A f+faceIndicator B f at hg
      have hLf := hAf.facets f
      have hRf := hR.facets f
      change faceIndicator R f+2*familySlotCount f ((x,B)::fam)=faceIndicator b.sphere f+(faceIndicator B f+familyFacetCount f fam) at hRf
      rw [familySlotCount_cons] at hRf
      omega
    have hEq' : (graftTriangle hx3 P).sphere=S := by
      apply sphere_eq_of_faceIndicator (graftTriangle hx3 P).sphere_isSphere hS.sphere
      intro f
      have hg := graft_facet_count hx3 P f
      change faceIndicator (graftTriangle hx3 P).sphere f+2*(if f=x then 1 else 0)=faceIndicator A f+faceIndicator B f at hg
      have hAf' := hA.facets f
      have hBf := hB.facets f
      have hSf := hS.facets f
      change faceIndicator S f+2*((if f=x then 1 else 0)+treeExitCount f T+forestExitCount f ch)=faceIndicator b.sphere f+(treeFacetCount f T+forestFacetCount f ch) at hSf
      omega
    exact ⟨fam',hv',hEq.symm.trans hEq' ▸ hR⟩

#print axioms family_from_forest
end RandomThresholds.PlanarEnumeration
