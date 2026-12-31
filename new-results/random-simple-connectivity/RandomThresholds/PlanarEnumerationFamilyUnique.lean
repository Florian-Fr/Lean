import RandomThresholds.PlanarEnumerationFamilyFromTree
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

omit [Finite V] in theorem valid_family_member_all (b : IrredBlock V) (fam : RootFamily V)
    (hf : ValidRootFamily b fam) (p : Finset V × PC V) (hp : p∈fam) :
    p.1∈b.sphere ∧ p.1.card=3 ∧ p.1≠b.root ∧ p.2.IsCombinatorialSphere 2 ∧ p.1∈p.2 ∧
      b.sphere.vertices∩p.2.vertices=↑p.1 := by
  induction fam with
  | nil => contradiction
  | cons a as ih =>
    rcases List.mem_cons.mp hp with rfl|h
    · exact ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1,hf.2.2.2.2.1,hf.2.2.2.2.2.1⟩
    · exact ih hf.2.2.2.2.2.2.2 h

omit [Finite V] in theorem valid_family_slot_unique (b : IrredBlock V) (fam : RootFamily V)
    (hf : ValidRootFamily b fam) :
    (fam.map Prod.fst).Nodup := by
  induction fam with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hf.2.2.2.2.2.2.2⟩
    intro hm
    obtain ⟨p,hp,he⟩ := List.mem_map.mp hm
    exact (hf.2.2.2.2.2.2.1 p hp).1 he.symm

omit [Finite V] in theorem valid_family_cross (b : IrredBlock V) (fam : RootFamily V)
    (hf : ValidRootFamily b fam) {p q : Finset V × PC V} (hp : p∈fam) (hq : q∈fam) (hne : p.1≠q.1) :
    p.2.vertices∩q.2.vertices⊆b.sphere.vertices := by
  induction fam generalizing p q with
  | nil => contradiction
  | cons a as ih =>
    rcases List.mem_cons.mp hp with he|hpTail
    · subst p
      rcases List.mem_cons.mp hq with he|hqTail
      · subst q; exact False.elim (hne rfl)
      · exact (hf.2.2.2.2.2.2.1 q hqTail).2
    · rcases List.mem_cons.mp hq with he|hqTail
      · subst q; rw [Set.inter_comm]
        exact (hf.2.2.2.2.2.2.1 p hpTail).2
      · exact ih hf.2.2.2.2.2.2.2 hpTail hqTail hne

omit [Finite V] in theorem family_root_facet_count (b : IrredBlock V) (fam : RootFamily V)
    (hv : ValidRootFamily b fam) {f : Finset V} (hf : f∈b.sphere) (hc : f.card=3) :
    familyFacetCount f fam=familySlotCount f fam := by
  classical
  induction fam with
  | nil => rfl
  | cons p ps ih =>
    have h := valid_family_member_all b (p::ps) hv p (by simp)
    have he : f∈p.2 ↔ f=p.1 := by
      constructor
      · intro hm
        apply eq_of_subset_of_card_le _ (by rw [hc,h.2.1])
        intro v hv
        have hh : v∈b.sphere.vertices∩p.2.vertices := ⟨mem_vertices_of_mem hf hv,mem_vertices_of_mem hm hv⟩
        rwa [h.2.2.2.2.2] at hh
      · intro he
        exact he.symm ▸ h.2.2.2.2.1
    have hh := ih hv.2.2.2.2.2.2.2
    rw [familySlotCount_cons]
    change faceIndicator p.2 f+familyFacetCount f ps=_
    rw [hh]
    simp [faceIndicator,he,hc,add_comm]

omit [Finite V] in theorem family_slot_card_le_one (b : IrredBlock V) (fam : RootFamily V)
    (hf : ValidRootFamily b fam) (t : Finset V) : familySlotCount t fam≤1 := by
  have hn := valid_family_slot_unique b fam hf
  exact List.nodup_iff_count_le_one.mp hn t

omit [Finite V] in theorem family_root_facet_present_iff (b : IrredBlock V) (fam : RootFamily V)
    (hv : ValidRootFamily b fam) {S : PC V} (hS : RealizesRootFamily b fam S)
    {f : Finset V} (hf : f∈b.sphere) (hc : f.card=3) :
    f∈S ↔ ¬ ∃ p∈fam,p.1=f := by
  classical
  have hh := hS.facets f
  rw [family_root_facet_count b fam hv hf hc] at hh
  have h1 : faceIndicator b.sphere f=1 := by simp [faceIndicator,hf,hc]
  rw [h1] at hh
  have hc1 : familySlotCount f fam≤1 := family_slot_card_le_one b fam hv f
  have hslot : familySlotCount f fam=0 ↔ ¬ ∃ p∈fam,p.1=f := by
    unfold familySlotCount
    rw [List.count_eq_zero]
    simp [List.mem_map]
  rw [← hslot]
  have hface : f∈S ↔ 0<faceIndicator S f := by rw [faceIndicator_pos_iff]; simp [hc]
  rw [hface]
  omega

omit [Finite V] in theorem valid_family_perm (b : IrredBlock V) {fam fam' : RootFamily V}
    (hp : fam.Perm fam') (hf : ValidRootFamily b fam) : ValidRootFamily b fam' := by
  induction hp with
  | nil => exact hf
  | cons a hp ih =>
    refine ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1,hf.2.2.2.2.1,hf.2.2.2.2.2.1,?_,ih hf.2.2.2.2.2.2.2⟩
    intro p hp'
    exact hf.2.2.2.2.2.2.1 p (hp.mem_iff.mpr hp')
  | swap a c ch =>
    rcases a with ⟨t,B⟩
    rcases c with ⟨s,C⟩
    obtain ⟨hs,hs3,hsr,hC,hCs,hCsI,hCsep,hCtail⟩ := hf
    obtain ⟨ht,ht3,htr,hB,hBt,hBtI,hBsep,htail⟩ := hCtail
    have hts := hCsep (t,B) (by simp)
    refine ⟨ht,ht3,htr,hB,hBt,hBtI,?_,hs,hs3,hsr,hC,hCs,hCsI,?_,htail⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨hts.1.symm,by rw [Set.inter_comm]; exact hts.2⟩
      · exact hBsep p hp
    · intro p hp
      exact hCsep p (List.mem_cons_of_mem _ hp)
  | trans hp hq ihp ihq => exact ihq (ihp hf)

omit [Finite V] in theorem realizes_family_perm (b : IrredBlock V) {fam fam' : RootFamily V} {S : PC V}
    (hp : fam.Perm fam') (hS : RealizesRootFamily b fam S) : RealizesRootFamily b fam' S := by
  refine ⟨hS.sphere,?_,?_,?_,?_⟩
  · intro v; rw [hS.vertices]; simp_rw [hp.mem_iff]
  · intro f
    have h := hS.facets f
    unfold familySlotCount familyFacetCount at h ⊢
    rw [← (hp.map Prod.fst).count_eq f,← (hp.map (fun p => faceIndicator p.2 f)).sum_eq]
    exact h
  · intro e he; rw [hS.edges e he]; simp_rw [hp.mem_iff]
  · unfold familyWeight at *
    rw [← (hp.map (fun p => p.2.vertices.ncard-3)).sum_eq]
    exact hS.weight

theorem root_family_child_cut (b : IrredBlock V) (fam : RootFamily V)
    (hv : ValidRootFamily b fam) {S : PC V} (hS : RealizesRootFamily b fam S)
    (p : Finset V × PC V) (hp : p∈fam) :
    ∃ (ht : p.1.card=3) (P : CappedPair p.1), P.second=p.2 ∧
      (graftTriangle ht P).sphere=S ∧ b.root∈P.first ∧ p.1≠b.root := by
  classical
  let tail := fam.erase p
  have hp' : fam.Perm (p::tail) := List.perm_cons_erase hp
  have hV := valid_family_perm b hp' hv
  have hS' := realizes_family_perm b hp' hS
  rcases p with ⟨t,B⟩
  change t∈b.sphere ∧ t.card=3 ∧ t≠b.root ∧ B.IsCombinatorialSphere 2 ∧ t∈B ∧
    b.sphere.vertices∩B.vertices=↑t ∧
    (∀ p∈tail,t≠p.1 ∧ B.vertices∩p.2.vertices⊆b.sphere.vertices) ∧ ValidRootFamily b tail at hV
  obtain ⟨ht,ht3,htr,hB,hBt,hI,hsep,hch⟩ := hV
  obtain ⟨A,hA⟩ := realize_root_family b tail hch
  have hAt : t∈A := (family_root_facet_present_iff b tail hch hA ht ht3).mpr
    (by rintro ⟨p,hp,he⟩; exact (hsep p hp).1 he.symm)
  have hAr : b.root∈A := (family_root_facet_present_iff b tail hch hA b.root_mem b.root_card).mpr
    (by rintro ⟨p,hp,he⟩; exact (valid_family_member_all b tail hch p hp).2.2.1 he)
  have hI' : A.vertices∩B.vertices=↑t := by
    ext v
    rw [Set.mem_inter_iff,hA.vertices]
    change (_∧_) ↔ v∈t
    constructor
    · rintro ⟨h|⟨p,hp,hpV⟩,hBv⟩
      · have hm : v∈b.sphere.vertices∩B.vertices := ⟨h,hBv⟩
        rwa [hI] at hm
      · have hm : v∈b.sphere.vertices := (hsep p hp).2 ⟨hBv,hpV⟩
        have hn : v∈b.sphere.vertices∩B.vertices := ⟨hm,hBv⟩
        rwa [hI] at hn
    · intro hv
      exact ⟨Or.inl (mem_vertices_of_mem ht hv),mem_vertices_of_mem hBt hv⟩
  let P : CappedPair t := ⟨A,B,hA.sphere,hB,intersection_of_vertex_overlap hI' hAt hBt⟩
  refine ⟨ht3,P,rfl,?_,hAr,htr⟩
  apply sphere_eq_of_faceIndicator (graftTriangle ht3 P).sphere_isSphere hS.sphere
  intro f
  have hg := graft_facet_count ht3 P f
  change faceIndicator (graftTriangle ht3 P).sphere f+2*(if f=t then 1 else 0)=faceIndicator A f+faceIndicator B f at hg
  have hAf := hA.facets f
  have hSf := hS'.facets f
  rw [familySlotCount_cons] at hSf
  change faceIndicator S f+2*(familySlotCount f tail+(if f=t then 1 else 0))=faceIndicator b.sphere f+(faceIndicator B f+familyFacetCount f tail) at hSf
  omega

#print axioms root_family_child_cut
end RandomThresholds.PlanarEnumeration
