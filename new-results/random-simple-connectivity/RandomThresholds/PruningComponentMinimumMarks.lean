import RandomThresholds.PlanarEnumerationGenericCleanPatch
import RandomThresholds.PruningCleanLeafMinimum
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open RandomThresholds.Pruning
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [LinearOrder V]
variable {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}

/-- An actual unmarked leaf with globally private interior roles and
no protectedSet word vertex in its interior contradicts minimal face
support. All face/edge objects are the genuine original identities. -/
theorem component_minimum_no_clean_leaf_lostK
    {a : Fin n} {w : List (Dart (OriginalEdge K))}
    (N : MinimumNullState (originalTriComplex K) a w)
    (supportFaces : Finset (OriginalTriangle K)) (hC : supportFaces ⊆ N.state.faces)
    (hAdj : ∀ f∈supportFaces, ∀ g∈N.state.faces, ∀ e, (originalTriComplex K).incident e f →
      (originalTriComplex K).incident e g → g∈supportFaces)
    (S : I→PC V) (i : I) (hS : (S i).IsCombinatorialSphere 2)
    (lab : I×V→Fin n) (M : Finset (I×Finset V))
    (hdup : ∀ iv∈duplicateVertices (sheetVertices S) lab,
        ∃ f∈sheetMarks M iv.1, f∈S iv.1 ∧ f.card=3 ∧ iv.2∈f)
    {r : Finset V} {T : BlockTree V} (h : Represents (S i) r T)
    {b : IrredBlock V} (hb : LeafIn b T)
    (hclean : ∀ f∈b.sphere, f.card=3 → f∉sheetMarks M i)
    (P : CleanLabelledPatchK K b.sphere (fun v => lab (i,v)))
    (lost : Finset (OriginalTriangle K))
    (hcover : ∀ f∈supportFaces \ lost, ∃ j g, g∈S j ∧ g.card=3 ∧
        g.image (fun v => lab (j,v))=originalTriangleTest K f)
    (haux : ∀ j f, f∈S j → f.card=3 → (j,f)∉M →
      ∃ F∈supportFaces, originalTriangleTest K F=f.image (fun v => lab (j,v)))
    (havoidLost : ∀ v∈b.sphere.vertices, v∉b.root → ∀ F∈lost,
      lab (i,v)∉originalTriangleTest K F)
    (havoid : ∀ v∈b.sphere.vertices, v∉b.root → ∀ d∈w,
      lab (i,v)∉originalEdgeSet K d.1) : False := by
  classical
  obtain ⟨e,p,q,hei,hpq,hp,hq,hadj⟩ := internal_adjacent_pair_exists b
  let cap : PatchF b.sphere := ⟨b.root,b.root_mem,b.root_card⟩
  have hpc : p≠cap := fun hh => hp (congrArg Subtype.val hh)
  have hqc : q≠cap := fun hh => hq (congrArg Subtype.val hh)
  let Z := P.labels.cappedPatch (originalTriComplex K) b.sphere b.sphere_isSphere cap p hpc.symm
  have hfaces : ∀ f : PatchF b.sphere, f≠cap → P.labels.face f∈N.state.faces := by
    intro f hfc
    have hfn : f.val≠b.root := fun he => hfc (Subtype.ext he)
    obtain ⟨F,hF,he⟩ := haux i f.val (represented_leaf_facet h hb f.property.1 f.property.2 hfn)
      f.property.2 (fun hm => hclean f.val f.property.1 f.property.2 ((mem_sheetMarks M i f.val).mpr hm))
    have hEq := originalTriangleTest_injective K ((P.face_exact f).trans he.symm)
    exact hC (hEq.symm ▸ hF)
  have hEdges : ∀ e : PatchE b.sphere, P.labels.edge e∈N.state.edges := by
    intro e
    obtain ⟨f,hf,hfc,hfn,hsub⟩ := noncap_triangle_over_edge b e.property.1 e.property.2
    let F : PatchF b.sphere := ⟨f,hf,hfc⟩
    have hinc : (originalTriComplex K).incident (P.labels.edge e) (P.labels.face F) :=
      (original_incident_subset K _ _).mpr (by rw [P.edge_exact,P.face_exact]; exact image_subset_image hsub)
    exact N.state.closed _ (hfaces F (fun h => hfn (congrArg Subtype.val h))) _ hinc
  let Q : CleanLeafPair (originalTriComplex K) N.state := {
    patch := Z
    face_inj := P.face_inj
    edgesOld := hEdges
    facesOld := hfaces
    neighbour := q
    neighbour_ne_cap := hqc
    neighbour_ne_pivot := hpq.symm
    shared := P.labels.edge e
    shared_neighbour := (original_incident_subset K _ _).mpr (by
      change originalEdgeSet K (P.labels.edge e)⊆originalTriangleTest K (P.labels.face q)
      rw [P.edge_exact,P.face_exact]
      exact image_subset_image ((hadj q).mpr (Or.inr rfl)))
    privateEdge := by
      intro F hF hinc
      have hqC : P.labels.face q∈supportFaces := by
        obtain ⟨G,hG,he⟩ := haux i q.val
          (represented_leaf_facet h hb q.property.1 q.property.2 hq) q.property.2
          (fun hm => hclean q.val q.property.1 q.property.2 ((mem_sheetMarks M i q.val).mpr hm))
        have hEq := originalTriangleTest_injective K ((P.face_exact q).trans he.symm)
        exact hEq.symm ▸ hG
      have hFC : F∈supportFaces := hAdj _ hqC _ hF _ (by
        apply (original_incident_subset K _ _).mpr
        rw [P.edge_exact,P.face_exact]
        exact image_subset_image ((hadj q).mpr (Or.inr rfl))) hinc
      have hFn : F∉lost := by
        intro hFl
        obtain ⟨v,hve,hvr⟩ := not_subset.mp hei
        have hv := mem_vertices_of_mem e.property.1 hve
        have hs := (original_incident_subset K _ _).mp hinc
        rw [show originalEdgeSet K (P.labels.edge e)=e.val.image (fun v => lab (i,v)) from P.edge_exact e] at hs
        exact havoidLost v hv hvr F hFl (hs (mem_image_of_mem _ hve))
      obtain ⟨g,hgn,hEq⟩ := clean_leaf_private_edgeK S i hS lab M hdup h hb hclean P
         (supportFaces \ lost) hcover e hei F (mem_sdiff.mpr ⟨hFC,hFn⟩) hinc
      have hsub : originalEdgeSet K (P.labels.edge e)⊆originalTriangleTest K (P.labels.face g) := by
        rw [hEq]
        exact (original_incident_subset K _ _).mp hinc
      rw [P.edge_exact,P.face_exact] at hsub
      have hes : e.val⊆g.val := by
        intro v hv
        obtain ⟨u,hu,heq⟩ := mem_image.mp (hsub (mem_image_of_mem (fun v => lab (i,v)) hv))
        let v' : PatchV b.sphere := ⟨v,mem_vertices_of_mem e.property.1 hv⟩
        let u' : PatchV b.sphere := ⟨u,mem_vertices_of_mem g.property.1 hu⟩
        have he' : P.labels.vertex u'=P.labels.vertex v' := by rw [P.vertex_exact,P.vertex_exact]; exact heq
        have hEq' := congrArg Subtype.val (P.vertex_inj he')
        change u=v at hEq'
        rwa [hEq'] at hu
      rcases (hadj g).mp hes with rfl|rfl
      · exact Or.inl hEq.symm
      · exact Or.inr hEq.symm
    cap_not_incident := clean_cap_not_incidentK _ P e hei cap rfl
  }
  apply N.no_clean_leaf_pair Q
  intro d hd hde
  obtain ⟨v,hve,hvr⟩ := not_subset.mp hei
  have hv := mem_vertices_of_mem e.property.1 hve
  have hmem : lab (i,v)∈originalEdgeSet K Q.shared := by
    change lab (i,v)∈originalEdgeSet K (P.labels.edge e)
    rw [P.edge_exact]
    exact mem_image_of_mem _ hve
  exact havoid v hv hvr d hd (hde.symm ▸ hmem)

#print axioms component_minimum_no_clean_leaf_lostK
noncomputable def componentWordProtectedLabelsK {K : AbstractSimplicialComplex (Fin n)}
    (w : List (Dart (OriginalEdge K))) : Finset (Fin n) := by
  classical
  exact w.toFinset.biUnion (fun d => originalEdgeSet K d.1)

theorem componentWordProtectedLabelsK_card {K : AbstractSimplicialComplex (Fin n)}
    (w : List (Dart (OriginalEdge K))) :
    (componentWordProtectedLabelsK w).card≤2*w.length := by
  classical
  unfold componentWordProtectedLabelsK
  have hh := card_biUnion_le (s:=w.toFinset) (t:=fun d => originalEdgeSet K d.1)
  simp only [originalEdgeSet_card,sum_const_nat (fun _ _ => rfl)] at hh
  have hL := List.toFinset_card_le w
  omega

theorem mem_componentWordProtectedLabelsK {K : AbstractSimplicialComplex (Fin n)}
    (w : List (Dart (OriginalEdge K))) {d : Dart (OriginalEdge K)}
    (hd : d∈w) {v : Fin n} (hv : v∈originalEdgeSet K d.1) :
    v∈componentWordProtectedLabelsK w := by
  classical
  exact mem_biUnion.mpr ⟨d,List.mem_toFinset.mpr hd,hv⟩


/-- The genuine capped sheet chart of a minimum null support has a
bounded actual mark set hitting every terminal irreducible block.
Only chart geometry is an input: every original used face is represented,
all auxiliary faces are marked, and the chart has the supplied label map. -/
theorem component_minimum_marked_sheet_family_lostK
    {K : AbstractSimplicialComplex (Fin n)} {a : Fin n} {w : List (Dart (OriginalEdge K))}
    (N : MinimumNullState (originalTriComplex K) a w)
    (supportFaces : Finset (OriginalTriangle K)) (hC : supportFaces ⊆ N.state.faces)
    (hAdj : ∀ f∈supportFaces, ∀ g∈N.state.faces, ∀ e, (originalTriComplex K).incident e f →
      (originalTriComplex K).incident e g → g∈supportFaces)
    (S : I→PC V) (hS : ∀ i, (S i).IsCombinatorialSphere 2)
    (lab : I×V→Fin n) (aux : Finset (I×Finset V))
    (hOrig : ∀ jf∈aux, jf.2∈S jf.1 ∧ jf.2.card=3)
    (lost : Finset (OriginalTriangle K))
    (hcover : ∀ f∈supportFaces \ lost, ∃ j g, g∈S j ∧ g.card=3 ∧
        g.image (fun v => lab (j,v))=originalTriangleTest K f)
    (haux : ∀ j f, f∈S j → f.card=3 → (j,f)∉aux →
      ∃ F∈supportFaces, originalTriangleTest K F=f.image (fun v => lab (j,v)))
    (hcap : ∀ i r T, Represents (S i) r T → ∀ b, LeafIn b T →
      (∀ f∈b.sphere, f.card=3 → (i,f)∉aux) →
      Set.InjOn (fun v => lab (i,v)) b.sphere.vertices →
      (∀ e∈b.sphere, e.card=2 → e.image (fun v => lab (i,v))∈K) →
      b.root.image (fun v => lab (i,v))∈K) :
    ∃ M : Finset (I×Finset V), aux⊆M ∧
      (∀ jf∈M, jf.2∈S jf.1 ∧ jf.2.card=3) ∧
      (∀ i r T, Represents (S i) r T → LeavesHit (sheetMarks M i) T) ∧
      (∑ i, (sheetMarks M i).card) ≤ aux.card + 2*((sheetVertices S).card -
        ((sheetVertices S).image lab).card) + 2*w.length + 3*lost.card := by
  classical
  have hhaux : ∀ i f, f∈S i → f.card=3 → (i,f)∉aux →
      (f.image (fun v => lab (i,v))).card=3 ∧ f.image (fun v => lab (i,v))∈K := by
    intro i f hf hc hn
    obtain ⟨F,_,he⟩ := haux i f hf hc hn
    rw [← he]
    exact ⟨originalTriangleTest_card _ F,originalTriangleTest_mem _ F⟩
  obtain ⟨M0,hM0,hM0orig,hroles,hdup,hbudget⟩ :=
    global_clean_marks_exists K S hS aux lab hhaux hOrig
  let L := lost.biUnion (originalTriangleTest K)
  let protectedSet := componentWordProtectedLabelsK w ∪ L
  have hL : L.card ≤ 3*lost.card := by
    have h := card_biUnion_le (s:=lost) (t:=originalTriangleTest K)
    simp only [originalTriangleTest_card,sum_const_nat (fun _ _ => rfl)] at h
    change L.card≤lost.card*3 at h
    omega
  have hp := card_union_le (componentWordProtectedLabelsK w) L
  obtain ⟨M,hM,hMorig,hMdup,hprotect,hMbudget⟩ :=
    protect_sheet_labels S hS lab M0 protectedSet hM0orig hdup
  have hAuxM := hM0.trans hM
  refine ⟨M,hAuxM,hMorig,?_,?_⟩
  · intro i r T hT
    have hroles' : CleanLeafRoles K (S i) (sheetMarks M i) (fun v => lab (i,v)) := by
      refine ⟨?_,?_⟩
      · intro v hv u hu hn he
        obtain ⟨f,hf,hrest⟩ := (hroles i).duplicate_mark v hv u hu hn he
        exact ⟨f,(mem_sheetMarks M i f).mpr (hM ((mem_sheetMarks M0 i f).mp hf)),hrest⟩
      · intro f hf hc hn
        exact (hroles i).unmarked_face f hf hc
          (fun hm => hn ((mem_sheetMarks M i f).mpr (hM ((mem_sheetMarks M0 i f).mp hm))))
    apply leaves_hit_of_every_leaf (sheetMarks M i) T
    intro b hb
    by_contra hno
    have hclean : ∀ f∈b.sphere, f.card=3 → f∉sheetMarks M i := by
      intro f hf hc hm
      exact hno ⟨f,hm,hf,hc⟩
    have hh := clean_leaf_roles (hS i) hT hb hroles' hclean
    have hcap' := hcap i r T hT b hb
      (fun f hf hc ha => hclean f hf hc ((mem_sheetMarks M i f).mpr (hAuxM ha))) hh.1 hh.2.1
    let P := recoveredCleanLabelledPatchK (hS i) hT hb hroles' hclean hcap'
    apply component_minimum_no_clean_leaf_lostK N supportFaces hC hAdj S i (hS i) lab M hMdup hT hb hclean P lost hcover
    · intro j f hf hc hn
      exact haux j f hf hc (fun hh => hn (hAuxM hh))
    · intro v hv hvr F hF hvf
      exact clean_interior_avoids_protected S i (hS i) lab M protectedSet
        hprotect hT hb hclean hv hvr (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨F,hF,hvf⟩)))
    · intro v hv hvr d hd hvd
      exact clean_interior_avoids_protected S i (hS i) lab M protectedSet
        hprotect hT hb hclean hv hvr (mem_union.mpr (Or.inl (mem_componentWordProtectedLabelsK w hd hvd)))
  · rw [sum_sheetMarks_card] at hbudget ⊢
    have hh := componentWordProtectedLabelsK_card w
    change protectedSet.card ≤ (componentWordProtectedLabelsK w).card + L.card at hp
    omega


#print axioms component_minimum_marked_sheet_family_lostK
/-- The actual labelled sphere chart of a minimum null support can be
replaced by rooted unlabelled marked catalogue entries on its exact
numbers of vertices, assigning an original label to every role. The
support itself is reconstructed by deleting at most the auxiliary
number of chart facets. -/
theorem component_minimum_marked_sheet_catalogue_lostK
    {K : AbstractSimplicialComplex (Fin n)} {a : Fin n} {w : List (Dart (OriginalEdge K))}
    (N : MinimumNullState (originalTriComplex K) a w)
    (supportFaces : Finset (OriginalTriangle K)) (hC : supportFaces ⊆ N.state.faces)
    (hAdj : ∀ f∈supportFaces, ∀ g∈N.state.faces, ∀ e, (originalTriComplex K).incident e f →
      (originalTriComplex K).incident e g → g∈supportFaces)
    (R : I→RootedSphere V)
    (lab : I×V→Fin n) (aux : Finset (I×Finset V))
    (hOrig : ∀ jf∈aux, jf.2∈(R jf.1).sphere ∧ jf.2.card=3)
    (lost : Finset (OriginalTriangle K)) (hLost : lost⊆supportFaces)
    (hcover : ∀ f∈supportFaces \ lost, ∃ j g, g∈(R j).sphere ∧ g.card=3 ∧
        g.image (fun v => lab (j,v))=originalTriangleTest K f)
    (haux : ∀ j f, f∈(R j).sphere → f.card=3 → (j,f)∉aux →
      ∃ F∈supportFaces, originalTriangleTest K F=f.image (fun v => lab (j,v)))
    (hcap : ∀ i r T, Represents (R i).sphere r T → ∀ b, LeafIn b T →
      (∀ f∈b.sphere, f.card=3 → (i,f)∉aux) →
      Set.InjOn (fun v => lab (i,v)) b.sphere.vertices →
      (∀ e∈b.sphere, e.card=2 → e.image (fun v => lab (i,v))∈K) →
      b.root.image (fun v => lab (i,v))∈K) :
    let S := fun i => (R i).sphere
    let q := fun i => (S i).vertices.ncard
    ∃ J : I→ℕ, ∃ C : ∀ i, MarkedClass (Fin (q i)) (J i),
      ∃ labels : ∀ i, Fin (q i) → Fin n,
      ∃ erasures : ∀ i, Finset (Finset (Fin (q i))),
        (∑ i, J i) ≤ aux.card + 2*((sheetVertices S).card - ((sheetVertices S).image lab).card) + 2*w.length + 3*lost.card ∧
        (∀ i, (erasures i).card≤(sheetMarks aux i).card) ∧
        (∀ x : Fin n, x∈(sheetVertices S).image lab ↔ ∃ i v, labels i v=x) ∧
        (supportFaces.image (originalTriangleTest K)) =
          lost.image (originalTriangleTest K) ∪
            Finset.univ.biUnion (fun i => (chartTriangles (C i) \ erasures i).image (fun f => f.image (labels i))) := by
  classical
  let S := fun i => (R i).sphere
  let q := fun i => (S i).vertices.ncard
  obtain ⟨M,hM,hMorig,hLeaves,hbudget⟩ :=
    component_minimum_marked_sheet_family_lostK N supportFaces hC hAdj S (fun i => (R i).isSphere) lab aux hOrig lost hcover haux hcap
  let J := fun i => (sheetMarks M i).card
  have hC : ∀ i, ∃ e : Fin (q i)↪V, ∃ C : MarkedClass (Fin (q i)) (J i),
      ∃ p : Equiv.Perm (Fin (q i)), ((C.val.out.rooted.sphere.map p).map e)=S i := by
    intro i
    exact markedClass_restrict_fin (R i) (sheetMarks M i)
      (fun f hf => hMorig (i,f) ((mem_sheetMarks M i f).mp hf)) (hLeaves i)
  choose e C p he using hC
  let g (i : I) : Fin (q i)↪V := (p i).toEmbedding.trans (e i)
  have hg (i : I) : (C i).val.out.rooted.sphere.map (g i)=S i := by
    rw [← he i,PreAbstractSimplicialComplex.map_map]
    rfl
  let labels (i : I) (v : Fin (q i)) : Fin n := lab (i,g i v)
  let support := supportFaces.image (originalTriangleTest K)
  let erasures (i : I) := (chartTriangles (C i)).filter (fun f => f.image (labels i)∉support)
  refine ⟨J,C,labels,erasures,hbudget,?_,?_,?_⟩
  · intro i
    let em : Finset (Fin (q i))↪Finset V := ⟨Finset.map (g i),Finset.map_injective _⟩
    have hs : (erasures i).map em⊆sheetMarks aux i := by
      intro f hf
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hf
      obtain ⟨hu,hn⟩ := mem_filter.mp hu
      obtain ⟨hu,huc⟩ := (mem_chartTriangles (C i) u).mp hu
      have hm : u.map (g i)∈S i := by
        rw [← hg i,Finset.map_eq_image]
        exact mem_map_iff.mpr ⟨u,hu,rfl⟩
      apply (mem_sheetMarks aux i (u.map (g i))).mpr
      by_contra hno
      obtain ⟨F,hF,hEq⟩ := haux i _ hm (by rwa [card_map]) hno
      have hh : (u.map (g i)).image (fun v => lab (i,v))=u.image (labels i) := by
        rw [Finset.map_eq_image,image_image]
        rfl
      exact hn (mem_image.mpr ⟨F,hF,hEq.trans hh⟩)
    have hcard := card_le_card hs
    rwa [card_map] at hcard
  · intro x
    constructor
    · intro hx
      obtain ⟨⟨i,v⟩,hv,heq⟩ := mem_image.mp hx
      have hv' := (mem_sheetVertices S (i,v)).mp hv
      rw [← hg i,RandomThresholds.IrredAmbientStability.mapped_vertices,
        (C i).val.out.full_vertices] at hv'
      obtain ⟨u,_,hu⟩ := hv'
      exact ⟨i,u,by change lab (i,g i u)=x; rw [hu]; exact heq⟩
    · rintro ⟨i,u,rfl⟩
      refine mem_image.mpr ⟨(i,g i u),?_ ,rfl⟩
      apply (mem_sheetVertices S _).mpr
      rw [← hg i,RandomThresholds.IrredAmbientStability.mapped_vertices,(C i).val.out.full_vertices]
      exact ⟨u,Set.mem_univ _,rfl⟩
  · ext f
    constructor
    · intro hf
      obtain ⟨F,hF,rfl⟩ := mem_image.mp hf
      by_cases hl : F∈lost
      · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨F,hl,rfl⟩))
      apply mem_union.mpr
      right
      obtain ⟨i,u,hu,huc,hEq⟩ := hcover F (mem_sdiff.mpr ⟨hF,hl⟩)
      change u∈S i at hu
      rw [← hg i] at hu
      obtain ⟨t,ht,hte⟩ := mem_map_iff.mp hu
      have htc : t.card=3 := by rw [← card_image_of_injective _ (g i).injective,hte,huc]
      have hh : t.image (labels i)=originalTriangleTest K F := by
        change t.image ((fun v => lab (i,v)) ∘ g i)=_
        rw [← image_image,hte,hEq]
      refine mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨t,mem_sdiff.mpr
        ⟨(mem_chartTriangles (C i) t).mpr ⟨ht,htc⟩,?_⟩,hh⟩⟩
      intro her
      exact (mem_filter.mp her).2 (hh.symm ▸ mem_image.mpr ⟨F,hF,rfl⟩)
    · intro hf
      rcases mem_union.mp hf with hf|hf
      · obtain ⟨F,hF,rfl⟩ := mem_image.mp hf
        exact mem_image.mpr ⟨F,hLost hF,rfl⟩
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hf
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
      obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
      by_contra hno
      exact hn (mem_filter.mpr ⟨ht,hno⟩)


#print axioms component_minimum_marked_sheet_catalogue_lostK

end RandomThresholds.PlanarEnumeration
