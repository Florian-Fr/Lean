import RandomThresholds.PlanarEnumerationClosedLeafMinimum
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex TriComplex
open PaperLib.PreAbstractSimplicialComplex RandomThresholds.Pruning
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [LinearOrder V]
variable {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
local instance closedCatalogueE : Fintype (OriginalEdge K) := Fintype.ofFinite _
local instance closedCatalogueF : Fintype (OriginalTriangle K) := Fintype.ofFinite _

theorem closed_marked_sheet_familyK
    (Mmax : ℕ) (supportFaces : Finset (OriginalTriangle K))
    (N : (originalTriComplex K).IsFlagMergerSupport Mmax (↑supportFaces:Set _))
    (hmin : ∀ S', (originalTriComplex K).IsFlagMergerSupport Mmax S'→supportFaces.card≤S'.ncard)
    (S : I→PC V) (hS : ∀ i, (S i).IsCombinatorialSphere 2)
    (lab : I×V→Fin n) (aux : Finset (I×Finset V))
    (hOrig : ∀ jf∈aux, jf.2∈S jf.1 ∧ jf.2.card=3)
    (lost : Finset (OriginalTriangle K))
    (hcover : ∀ f∈supportFaces \ lost, ∃ j g, g∈S j ∧ g.card=3 ∧
        g.image (fun v => lab (j,v))=originalTriangleTest K f)
    (haux : ∀ j f, f∈S j → f.card=3 → (j,f)∉aux →
      ∃ F∈supportFaces, originalTriangleTest K F=f.image (fun v => lab (j,v)) ∧
        ∀ e : OriginalEdge K, (originalTriComplex K).incident e F →
          ({f∈(↑supportFaces:Set (OriginalTriangle K)) | (originalTriComplex K).incident e f}:Set _).ncard=2)
    (hcap : ∀ i r T, Represents (S i) r T → ∀ b, LeafIn b T →
      (∀ f∈b.sphere, f.card=3 → (i,f)∉aux) →
      Set.InjOn (fun v => lab (i,v)) b.sphere.vertices →
      (∀ e∈b.sphere, e.card=2 → e.image (fun v => lab (i,v))∈K) →
      b.root.image (fun v => lab (i,v))∈K) :
    ∃ M : Finset (I×Finset V), aux⊆M ∧
      (∀ jf∈M, jf.2∈S jf.1 ∧ jf.2.card=3) ∧
      (∀ i r T, Represents (S i) r T → LeavesHit (sheetMarks M i) T) ∧
      (∑ i, (sheetMarks M i).card) ≤ aux.card + 2*((sheetVertices S).card -
        ((sheetVertices S).image lab).card) + 3*lost.card := by
  classical
  have hhaux : ∀ i f, f∈S i → f.card=3 → (i,f)∉aux →
      (f.image (fun v => lab (i,v))).card=3 ∧ f.image (fun v => lab (i,v))∈K := by
    intro i f hf hc hn
    obtain ⟨F,_,he,_⟩ := haux i f hf hc hn
    rw [← he]
    exact ⟨originalTriangleTest_card _ F,originalTriangleTest_mem _ F⟩
  obtain ⟨M0,hM0,hM0orig,hroles,hdup,hbudget⟩ :=
    global_clean_marks_exists K S hS aux lab hhaux hOrig
  let L := lost.biUnion (originalTriangleTest K)
  have hL : L.card ≤ 3*lost.card := by
    have h := card_biUnion_le (s:=lost) (t:=originalTriangleTest K)
    simp only [originalTriangleTest_card,sum_const_nat (fun _ _ => rfl)] at h
    change L.card≤lost.card*3 at h
    omega
  obtain ⟨M,hM,hMorig,hMdup,hprotect,hMbudget⟩ :=
    protect_sheet_labels S hS lab M0 L hM0orig hdup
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
    have hselected : ∀ f : PatchF b.sphere, f≠leafCap (b:=b) →
        P.labels.face f∈supportFaces ∧ ∀ e : OriginalEdge K,(originalTriComplex K).incident e (P.labels.face f) →
          ({g∈(↑supportFaces:Set (OriginalTriangle K)) | (originalTriComplex K).incident e g}:Set _).ncard=2 := by
      intro f hfn
      obtain ⟨F,hF,hEq,hreg⟩:=haux i f.val (represented_leaf_facet hT hb f.property.1 f.property.2 (fun h=>hfn (Subtype.ext h)))
        f.property.2 (fun hm=>hclean f.val f.property.1 f.property.2 ((mem_sheetMarks M i f.val).mpr (hAuxM hm)))
      have he := originalTriangleTest_injective K ((P.face_exact f).trans hEq.symm)
      rw [he]
      exact ⟨hF,hreg⟩
    let D : ClosedLeafSupport P (↑supportFaces:Set _) := {
      selected := by
        rintro f ⟨g,hg,rfl⟩
        exact (hselected g hg).1
      regular := by
        intro e
        obtain ⟨f,hf,hfc,hfn,hsub⟩:=noncap_triangle_over_edge b e.property.1 e.property.2
        let f' : PatchF b.sphere := ⟨f,hf,hfc⟩
        exact (hselected f' (fun h=>hfn (congrArg Subtype.val h))).2 _ ((leaf_edge_incident_iff P e f').mpr hsub)
      privateInterior := by
        intro f hf hfn
        apply Set.disjoint_left.mpr
        intro v hv
        rintro ⟨u,⟨hu,hur⟩,rfl⟩
        have hfl : f∉lost := fun h=>clean_interior_avoids_protected S i (hS i) lab M L
          hprotect hT hb hclean hu hur (mem_biUnion.mpr ⟨f,h,hv⟩)
        have hcov : ∀ k∈(supportFaces\lost).image (originalTriangleTest K), ∃ j g,g∈S j ∧ g.card=3 ∧
            g.image (fun v=>lab (j,v))=k := by
          intro k hk
          obtain ⟨F,hF,rfl⟩:=mem_image.mp hk
          exact hcover F hF
        have hleaf := clean_leaf_support_isolation S i (hS i) lab M hMdup hT hb hclean _
          hcov hu hur (mem_image.mpr ⟨f,mem_sdiff.mpr ⟨hf,hfl⟩,rfl⟩) hv
        obtain ⟨g,hg,hgc,hgn,hge⟩:=(mem_leafOriginalFaces b (fun v=>lab (i,v)) _).mp hleaf
        let g' : PatchF b.sphere := ⟨g,hg,hgc⟩
        exact hfn ⟨g',fun h=>hgn (congrArg Subtype.val h),originalTriangleTest_injective K ((P.face_exact g').trans hge)⟩ }
    exact minimum_closed_leaf_impossible P (↑supportFaces:Set _) D Mmax N
      (fun S' h=>by simpa using hmin S' h)
  · rw [sum_sheetMarks_card] at hbudget ⊢
    omega

#print axioms closed_marked_sheet_familyK

theorem closed_marked_sheet_catalogue_lostK
    {K : AbstractSimplicialComplex (Fin n)} (Mmax : ℕ) (supportFaces : Finset (OriginalTriangle K))
    (N : (originalTriComplex K).IsFlagMergerSupport Mmax (↑supportFaces:Set _))
    (hmin : ∀ S', (originalTriComplex K).IsFlagMergerSupport Mmax S'→supportFaces.card≤S'.ncard)
    (R : I→RootedSphere V)
    (lab : I×V→Fin n) (aux : Finset (I×Finset V))
    (hOrig : ∀ jf∈aux, jf.2∈(R jf.1).sphere ∧ jf.2.card=3)
    (lost : Finset (OriginalTriangle K)) (hLost : lost⊆supportFaces)
    (hcover : ∀ f∈supportFaces \ lost, ∃ j g, g∈(R j).sphere ∧ g.card=3 ∧
        g.image (fun v => lab (j,v))=originalTriangleTest K f)
    (haux : ∀ j f, f∈(R j).sphere → f.card=3 → (j,f)∉aux →
      ∃ F∈supportFaces, originalTriangleTest K F=f.image (fun v => lab (j,v)) ∧
        ∀ e : OriginalEdge K, (originalTriComplex K).incident e F →
          ({f∈(↑supportFaces:Set (OriginalTriangle K)) | (originalTriComplex K).incident e f}:Set _).ncard=2)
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
        (∑ i, J i) ≤ aux.card + 2*((sheetVertices S).card - ((sheetVertices S).image lab).card) + 3*lost.card ∧
        (∀ i, (erasures i).card≤(sheetMarks aux i).card) ∧
        (∀ x : Fin n, x∈(sheetVertices S).image lab ↔ ∃ i v, labels i v=x) ∧
        (supportFaces.image (originalTriangleTest K)) =
          lost.image (originalTriangleTest K) ∪
            Finset.univ.biUnion (fun i => (chartTriangles (C i) \ erasures i).image (fun f => f.image (labels i))) := by
  classical
  let S := fun i => (R i).sphere
  let q := fun i => (S i).vertices.ncard
  obtain ⟨M,hM,hMorig,hLeaves,hbudget⟩ :=
    closed_marked_sheet_familyK Mmax supportFaces N hmin S (fun i => (R i).isSphere) lab aux hOrig lost hcover haux hcap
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
      obtain ⟨F,hF,hEq,_⟩ := haux i _ hm (by rwa [card_map]) hno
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


#print axioms closed_marked_sheet_catalogue_lostK

end
end RandomThresholds.PlanarEnumeration
