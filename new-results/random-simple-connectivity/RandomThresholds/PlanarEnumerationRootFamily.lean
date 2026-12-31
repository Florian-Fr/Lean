import RandomThresholds.PlanarEnumerationChildExtraction
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

abbrev RootFamily (V : Type) [LinearOrder V] := List (Finset V × PC V)

def ValidRootFamily (b : IrredBlock V) : RootFamily V → Prop
  | [] => True
  | (t,B)::ch => t∈b.sphere ∧ t.card=3 ∧ t≠b.root ∧ B.IsCombinatorialSphere 2 ∧ t∈B ∧
      b.sphere.vertices∩B.vertices=↑t ∧
      (∀ p∈ch,t≠p.1 ∧ B.vertices∩p.2.vertices⊆b.sphere.vertices) ∧ ValidRootFamily b ch

noncomputable def familyFacetCount (f : Finset V) (ch : RootFamily V) : ℕ :=
  (ch.map fun p => faceIndicator p.2 f).sum

def familySlotCount (f : Finset V) (ch : RootFamily V) : ℕ :=
  (ch.map Prod.fst).count f

noncomputable def familyWeight (ch : RootFamily V) : ℕ :=
  (ch.map fun p => p.2.vertices.ncard-3).sum

structure RealizesRootFamily (b : IrredBlock V) (ch : RootFamily V) (S : PC V) : Prop where
  sphere : S.IsCombinatorialSphere 2
  vertices : ∀ v,v∈S.vertices ↔ v∈b.sphere.vertices ∨ ∃ p∈ch,v∈p.2.vertices
  facets : ∀ f,faceIndicator S f+2*familySlotCount f ch=faceIndicator b.sphere f+familyFacetCount f ch
  edges : ∀ e,e.card=2 → (e∈S ↔ e∈b.sphere ∨ ∃ p∈ch,e∈p.2)
  weight : S.vertices.ncard=b.sphere.vertices.ncard+familyWeight ch

omit [Finite V] in theorem familySlotCount_zero {f : Finset V} {ch : RootFamily V}
    (h : ∀ p∈ch,f≠p.1) : familySlotCount f ch=0 := by
  unfold familySlotCount
  rw [List.count_eq_zero]
  intro hm
  obtain ⟨p,hp,he⟩ := List.mem_map.mp hm
  exact h p hp he.symm

omit [Finite V] in theorem familySlotCount_cons (f t : Finset V) (B : PC V) (ch : RootFamily V) :
    familySlotCount f ((t,B)::ch)=familySlotCount f ch+(if f=t then 1 else 0) := by
  classical
  unfold familySlotCount
  rw [List.map_cons,List.count_cons]
  by_cases h : f=t
  · subst t; simp
  · simp [h,Ne.symm h]

theorem realize_root_family (b : IrredBlock V) (ch : RootFamily V)
    (hv : ValidRootFamily b ch) : ∃ S,RealizesRootFamily b ch S := by
  induction ch with
  | nil =>
    exact ⟨b.sphere,⟨b.sphere_isSphere,by simp,by simp [familyFacetCount,familySlotCount],
      by simp,by simp [familyWeight]⟩⟩
  | cons p ch ih =>
    rcases p with ⟨t,B⟩
    change t∈b.sphere ∧ t.card=3 ∧ t≠b.root ∧ B.IsCombinatorialSphere 2 ∧ t∈B ∧
      b.sphere.vertices∩B.vertices=↑t ∧
      (∀ p∈ch,t≠p.1 ∧ B.vertices∩p.2.vertices⊆b.sphere.vertices) ∧ ValidRootFamily b ch at hv
    obtain ⟨ht,ht3,htr,hB,hBt,hI,hsep,hch⟩ := hv
    obtain ⟨A,hA⟩ := ih hch
    have hAt : t∈A := by
      have hzero := familySlotCount_zero (fun p hp => (hsep p hp).1)
      have hh := hA.facets t
      rw [hzero] at hh
      have h1 : faceIndicator b.sphere t=1 := by simp [faceIndicator,ht,ht3]
      rw [h1] at hh
      exact ((faceIndicator_pos_iff A t).mp (by omega)).1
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
    let S := (graftTriangle ht3 P).sphere
    refine ⟨S,⟨(graftTriangle ht3 P).sphere_isSphere,?_,?_,?_,?_⟩⟩
    · intro v
      rw [show S.vertices=A.vertices∪B.vertices from graft_vertices_union ht3 P,Set.mem_union,hA.vertices]
      simp only [List.mem_cons]
      constructor
      · rintro ((hv|⟨p,hp,hv⟩)|hv)
        · exact Or.inl hv
        · exact Or.inr ⟨p,Or.inr hp,hv⟩
        · exact Or.inr ⟨(t,B),Or.inl rfl,hv⟩
      · rintro (hv|⟨p,rfl|hp,hv⟩)
        · exact Or.inl (Or.inl hv)
        · exact Or.inr hv
        · exact Or.inl (Or.inr ⟨p,hp,hv⟩)
    · intro f
      have hg := graft_facet_count ht3 P f
      change faceIndicator S f+2*(if f=t then 1 else 0)=faceIndicator A f+faceIndicator B f at hg
      rw [familySlotCount_cons]
      change faceIndicator S f+2*(familySlotCount f ch+(if f=t then 1 else 0))=
        faceIndicator b.sphere f+(faceIndicator B f+familyFacetCount f ch)
      have hh := hA.facets f
      omega
    · intro e he
      rw [show e∈S ↔ e∈A∨e∈B from graft_edge_iff ht3 P he,hA.edges e he]
      simp only [List.mem_cons]
      constructor
      · rintro ((hv|⟨p,hp,hv⟩)|hv)
        · exact Or.inl hv
        · exact Or.inr ⟨p,Or.inr hp,hv⟩
        · exact Or.inr ⟨(t,B),Or.inl rfl,hv⟩
      · rintro (hv|⟨p,rfl|hp,hv⟩)
        · exact Or.inl (Or.inl hv)
        · exact Or.inr hv
        · exact Or.inl (Or.inr ⟨p,hp,hv⟩)
    · have hbudget := graft_vertex_budget ht3 P
      change S.vertices.ncard+3=A.vertices.ncard+B.vertices.ncard at hbudget
      have hB3 : 3≤B.vertices.ncard := by
        have hh := Set.ncard_le_ncard (show (↑t:Set V)⊆B.vertices from fun v hv=>mem_vertices_of_mem hBt hv)
        rwa [Set.ncard_coe_finset,ht3] at hh
      rw [hA.weight] at hbudget
      change S.vertices.ncard=b.sphere.vertices.ncard+(B.vertices.ncard-3+familyWeight ch)
      omega

omit [Finite V] in theorem root_family_same_sphere (b : IrredBlock V) (ch : RootFamily V)
    {S R : PC V} (hS : RealizesRootFamily b ch S) (hR : RealizesRootFamily b ch R) : S=R := by
  apply sphere_eq_of_faceIndicator hS.sphere hR.sphere
  intro f
  have hs := hS.facets f
  have hr := hR.facets f
  omega

#print axioms realize_root_family
end RandomThresholds.PlanarEnumeration
