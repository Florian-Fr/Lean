import RandomThresholds.PlanarEnumerationClosedLeafCounts
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex TriComplex
open PaperLib.PreAbstractSimplicialComplex RandomThresholds.Pruning
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {V : Type} [LinearOrder V] [Fintype V] {n : ℕ}
variable {K : AbstractSimplicialComplex (Fin n)} {b : IrredBlock V} {lab : V→Fin n}
variable (P : CleanLabelledPatchK K b.sphere lab) (S : Set (OriginalTriangle K))
local instance closedConnE : Fintype (OriginalEdge K) := Fintype.ofFinite _
local instance closedConnF : Fintype (OriginalTriangle K) := Fintype.ofFinite _
local instance closedConnSubF (T : Set (OriginalTriangle K)) : Fintype T := Fintype.ofFinite _
local instance closedConnSubE (T : Set (OriginalTriangle K)) :
    Fintype ((originalTriComplex K).SupportEdge T) := Fintype.ofFinite _

variable (D : ClosedLeafSupport P S)
include D

/-- Two actual old incident faces exhaust the degree-two edge's star. -/
theorem leaf_regular_pair (e : PatchE b.sphere) {f g : OriginalTriangle K}
    (hf : f∈S) (hg : g∈S) (hif : (originalTriComplex K).incident (P.labels.edge e) f)
    (hig : (originalTriComplex K).incident (P.labels.edge e) g) (hne : f≠g) :
    {t∈S | (originalTriComplex K).incident (P.labels.edge e) t}={f,g} := by
  symm
  apply Set.eq_of_subset_of_ncard_le (show ({f,g}:Set _)⊆{t∈S | (originalTriComplex K).incident (P.labels.edge e) t} from by
    intro t ht
    rcases ht with rfl|ht
    · exact ⟨hf,hif⟩
    · obtain rfl := Set.mem_singleton_iff.mp ht
      exact ⟨hg,hig⟩)
  rw [Set.ncard_pair hne,D.regular]

omit D in
theorem leaf_boundary_old_unique (e : PatchE b.sphere) (he : e.val⊆b.root) :
    ∃ f : PatchF b.sphere,f≠leafCap (b:=b) ∧ e.val⊆f.val ∧
      (∀ g : PatchF b.sphere, e.val⊆g.val → (g=leafCap (b:=b) ∨ g=f)) := by
  obtain ⟨g,hg,hgc,hgn,hsub⟩ := noncap_triangle_over_edge b e.property.1 e.property.2
  let f : PatchF b.sphere := ⟨g,hg,hgc⟩
  refine ⟨f,fun h=>hgn (congrArg Subtype.val h),hsub,?_⟩
  have hh := incident_pair_of_two b.sphere_isSphere e.property.2
    (mem_incidentFacets_iff.mpr ⟨b.root_mem,he,b.root_card⟩)
    (mem_incidentFacets_iff.mpr ⟨hg,hsub,hgc⟩) (Ne.symm hgn)
  intro a ha
  have hm := mem_incidentFacets_iff.mpr ⟨a.property.1,ha,a.property.2⟩
  rw [hh] at hm
  rcases hm with h|h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext (Set.mem_singleton_iff.mp h))

omit D in
theorem support_degree_ncard (T : Set (OriginalTriangle K))
    (e : (originalTriComplex K).SupportEdge T) :
    ((originalTriComplex K).supportComplex T).degree e=
      ({f∈T | (originalTriComplex K).incident e.val f}:Set (OriginalTriangle K)).ncard := by
  let A : Set T := {f | ((originalTriComplex K).supportComplex T).incident e f}
  have h : Subtype.val '' A={f∈T | (originalTriComplex K).incident e.val f} := by
    ext f
    constructor
    · rintro ⟨g,hg,rfl⟩
      obtain ⟨i,hi⟩:=hg
      exact ⟨g.property,i,congrArg Subtype.val hi⟩
    · rintro ⟨hf,i,hi⟩
      exact ⟨⟨f,hf⟩,⟨i,Subtype.ext hi⟩,rfl⟩
  rw [←h,Set.ncard_image_of_injective _ Subtype.val_injective]
  unfold degree
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext g
  simp [A]

theorem leaf_replacement_two_faces (hc : leafCapFace P∉S)
    (hclosed : ∀ e : (originalTriComplex K).SupportEdge S,2≤((originalTriComplex K).supportComplex S).degree e)
    (e : (originalTriComplex K).SupportEdge (leafReplacement P S)) :
    2≤((originalTriComplex K).supportComplex (leafReplacement P S)).degree e := by
  let O : Set (OriginalTriangle K) := {f∈S | (originalTriComplex K).incident e.val f}
  let N : Set (OriginalTriangle K) := {f∈leafReplacement P S | (originalTriComplex K).incident e.val f}
  let eo : (originalTriComplex K).SupportEdge S := ⟨e.val,leaf_replacement_old_edges P S D e⟩
  have hO : 2≤O.ncard := by
    have h := hclosed eo
    rwa [support_degree_ncard] at h
  rw [support_degree_ncard]
  change 2≤N.ncard
  by_cases hR : ∃ f∈leafDiskFaces P,(originalTriComplex K).incident e.val f
  · obtain ⟨f,⟨g,hg,rfl⟩,hinc⟩:=hR
    obtain ⟨a,ha,has⟩:=leaf_incident_edge_exists P g e.val hinc
    have hB := (leaf_edge_retained_iff P S D a).mp (ha.symm ▸ e.property)
    obtain ⟨p,hpn,hps,hpu⟩:=leaf_boundary_old_unique a hB
    have hgp : g=p := (hpu g has).resolve_left hg
    subst g
    have hcapinc : (originalTriComplex K).incident e.val (leafCapFace P) := ha ▸ (leaf_edge_incident_iff P a _).mpr hB
    obtain ⟨q,hq,hqn⟩ : ∃ q∈O,q≠P.labels.face p := by
      by_contra hh
      have hsub : O⊆{P.labels.face p} := by
        intro q hq
        exact Set.mem_singleton_iff.mpr (by by_contra hn;exact hh ⟨q,hq,hn⟩)
      have := Set.ncard_le_ncard hsub
      rw [Set.ncard_singleton] at this
      omega
    have hqL : q∉leafDiskFaces P := by
      rintro ⟨q',hqn',rfl⟩
      have hsub := (leaf_edge_incident_iff P a q').mp (ha.symm ▸ hq.2)
      have := (hpu q' hsub).resolve_left hqn'
      exact hqn (congrArg P.labels.face this)
    let A : Set (OriginalTriangle K) := {leafCapFace P,q}
    have hA : A⊆N := by
      rintro f (rfl|hf)
      · exact ⟨Or.inl rfl,hcapinc⟩
      · obtain rfl:=Set.mem_singleton_iff.mp hf
        exact ⟨Or.inr ⟨hq.1,hqL⟩,hq.2⟩
    have hC := Set.ncard_le_ncard hA
    rw [show A.ncard=2 from Set.ncard_pair (fun h=>hc (h.symm ▸ hq.1))] at hC
    exact hC
  · have hsub : O⊆N := by
      intro f hf
      exact ⟨Or.inr ⟨hf.1,fun h=>hR ⟨f,h,hf.2⟩⟩,hf.2⟩
    exact hO.trans (Set.ncard_le_ncard hsub)

def leaf_face_map (f : S) : leafReplacement P S :=
  if h : f.val∈leafDiskFaces P then ⟨leafCapFace P,Or.inl rfl⟩ else ⟨f.val,Or.inr ⟨f.property,h⟩⟩

theorem leaf_face_map_surj : Function.Surjective (leaf_face_map P S) := by
  intro f
  rcases f.property with h|hf
  · obtain ⟨e,p,q,hei,hpq,hp,hq,hadj⟩:=internal_adjacent_pair_exists b
    have hpL : P.labels.face p∈leafDiskFaces P := ⟨p,fun he=>hp (congrArg Subtype.val he),rfl⟩
    exact ⟨⟨_,D.selected hpL⟩,Subtype.ext (by simp [leaf_face_map,hpL,h.symm])⟩
  · exact ⟨⟨_,hf.1⟩,Subtype.ext (by simp [leaf_face_map,hf.2])⟩

theorem leaf_face_map_adj {f g : S} (ha : ((originalTriComplex K).supportComplex S).FaceAdj f g) :
    Relation.EqvGen ((originalTriComplex K).supportComplex (leafReplacement P S)).FaceAdj
      (leaf_face_map P S f) (leaf_face_map P S g) := by
  obtain ⟨e,hf,hg⟩:=ha
  have hf' : (originalTriComplex K).incident e.val f.val := by obtain ⟨i,hi⟩:=hf;exact ⟨i,congrArg Subtype.val hi⟩
  have hg' : (originalTriComplex K).incident e.val g.val := by obtain ⟨i,hi⟩:=hg;exact ⟨i,congrArg Subtype.val hi⟩
  by_cases hfL : f.val∈leafDiskFaces P <;> by_cases hgL : g.val∈leafDiskFaces P
  · simp [leaf_face_map,hfL,hgL];exact .refl _
  · let e' : (originalTriComplex K).SupportEdge (leafReplacement P S) := ⟨e.val,g.val,Or.inr ⟨g.property,hgL⟩,hg'⟩
    have hcap := (leafGermData P S D).patch_retained_cap f.val f.property hfL e' hf'
    apply Relation.EqvGen.rel
    refine ⟨e',?_,?_⟩
    · obtain ⟨i,hi⟩:=hcap
      exact ⟨i,Subtype.ext (by change ((originalTriComplex K).boundary (leaf_face_map P S f).val i).1 = e.val; simpa [leaf_face_map,hfL] using hi)⟩
    · obtain ⟨i,hi⟩:=hg'
      exact ⟨i,Subtype.ext (by change ((originalTriComplex K).boundary (leaf_face_map P S g).val i).1 = e.val; simpa [leaf_face_map,hgL] using hi)⟩
  · let e' : (originalTriComplex K).SupportEdge (leafReplacement P S) := ⟨e.val,f.val,Or.inr ⟨f.property,hfL⟩,hf'⟩
    have hcap := (leafGermData P S D).patch_retained_cap g.val g.property hgL e' hg'
    apply Relation.EqvGen.rel
    refine ⟨e',?_,?_⟩
    · obtain ⟨i,hi⟩:=hf'
      exact ⟨i,Subtype.ext (by change ((originalTriComplex K).boundary (leaf_face_map P S f).val i).1 = e.val; simpa [leaf_face_map,hfL] using hi)⟩
    · obtain ⟨i,hi⟩:=hcap
      exact ⟨i,Subtype.ext (by change ((originalTriComplex K).boundary (leaf_face_map P S g).val i).1 = e.val; simpa [leaf_face_map,hgL] using hi)⟩
  · let e' : (originalTriComplex K).SupportEdge (leafReplacement P S) := ⟨e.val,f.val,Or.inr ⟨f.property,hfL⟩,hf'⟩
    apply Relation.EqvGen.rel
    refine ⟨e',?_,?_⟩
    · obtain ⟨i,hi⟩:=hf'
      exact ⟨i,Subtype.ext (by change ((originalTriComplex K).boundary (leaf_face_map P S f).val i).1 = e.val; simpa [leaf_face_map,hfL] using hi)⟩
    · obtain ⟨i,hi⟩:=hg'
      exact ⟨i,Subtype.ext (by change ((originalTriComplex K).boundary (leaf_face_map P S g).val i).1 = e.val; simpa [leaf_face_map,hgL] using hi)⟩

theorem leaf_replacement_dual (h : ((originalTriComplex K).supportComplex S).DualConnected) :
    ((originalTriComplex K).supportComplex (leafReplacement P S)).DualConnected := by
  refine ⟨⟨⟨leafCapFace P,Or.inl rfl⟩⟩,?_⟩
  intro f g
  obtain ⟨a,rfl⟩:=leaf_face_map_surj P S D f
  obtain ⟨b,rfl⟩:=leaf_face_map_surj P S D g
  have h' := h.2 a b
  induction h' with
  | rel _ _ h=>exact leaf_face_map_adj P S D h
  | refl=>exact .refl _
  | symm _ _ _ ih=>exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih'=>exact .trans _ _ _ ih ih'

#print axioms leaf_replacement_two_faces
#print axioms leaf_replacement_dual
end
end RandomThresholds.PlanarEnumeration
