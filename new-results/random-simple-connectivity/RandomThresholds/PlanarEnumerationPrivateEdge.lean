import RandomThresholds.PlanarEnumerationSupportIsolation
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open RandomThresholds.Pruning
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [LinearOrder V]
variable {n : ℕ}

theorem original_incident_subset (X : AbstractSimplicialComplex (Fin n))
    (e : OriginalEdge X) (f : OriginalTriangle X) :
    (originalTriComplex X).incident e f ↔ originalEdgeSet X e⊆originalTriangleTest X f := by
  constructor
  · rintro ⟨i,hi⟩
    rw [← hi]
    exact originalBoundary_subset X f i
  · intro h
    exact originalBoundary_complete X f e h

/-- Every original used triangle incident to an internal leaf edge
belongs to the leaf; the cap itself cannot be incident to that edge. -/
theorem clean_leaf_private_edge {G : SimpleGraph (Fin n)}
    (S : I→PC V) (i : I) (hS : (S i).IsCombinatorialSphere 2)
    (lab : I×V→Fin n) (M : Finset (I×Finset V))
    (hdup : ∀ iv∈duplicateVertices (sheetVertices S) lab,
        ∃ f∈sheetMarks M iv.1, f∈S iv.1 ∧ f.card=3 ∧ iv.2∈f)
    {r : Finset V} {T : BlockTree V} (h : Represents (S i) r T)
    {b : IrredBlock V} (hb : LeafIn b T)
    (hclean : ∀ f∈b.sphere, f.card=3 → f∉sheetMarks M i)
    (P : CleanLabelledPatch G b.sphere (fun v => lab (i,v)))
    (support : Finset (OriginalTriangle G.cliqueComplex))
    (hcover : ∀ f∈support, ∃ j g, g∈S j ∧ g.card=3 ∧
        g.image (fun v => lab (j,v))=originalTriangleTest G.cliqueComplex f)
    (e : PatchE b.sphere) (he : ¬e.val⊆b.root)
    (f : OriginalTriangle G.cliqueComplex)
    (hf : f∈support)
    (hinc : (actualFlagTriComplex G).incident (P.labels.edge e) f) :
    ∃ g : PatchF b.sphere, g.val≠b.root ∧ P.labels.face g=f := by
  obtain ⟨v,hve,hvr⟩ := not_subset.mp he
  have hv : v∈b.sphere.vertices := mem_vertices_of_mem e.property.1 hve
  have hh := (original_incident_subset G.cliqueComplex (P.labels.edge e) f).mp hinc
  rw [P.edge_exact] at hh
  have hvf := hh (mem_image_of_mem (fun v => lab (i,v)) hve)
  have hsup : originalTriangleTest G.cliqueComplex f∈support.image (originalTriangleTest G.cliqueComplex) :=
    mem_image.mpr ⟨f,hf,rfl⟩
  have hcov : ∀ k∈support.image (originalTriangleTest G.cliqueComplex), ∃ j g, g∈S j ∧ g.card=3 ∧
      g.image (fun v => lab (j,v))=k := by
    intro k hk
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hk
    exact hcover f hf
  have hleaf := clean_leaf_support_isolation S i hS lab M hdup h hb hclean _ hcov hv hvr hsup hvf
  obtain ⟨g,hg,hgc,hgn,hge⟩ := (mem_leafOriginalFaces b (fun v => lab (i,v)) _).mp hleaf
  let g' : PatchF b.sphere := ⟨g,hg,hgc⟩
  exact ⟨g',hgn,originalTriangleTest_injective G.cliqueComplex ((P.face_exact g').trans hge)⟩

/-- An edge incident to a noncap leaf triangle and to no cap cannot have
both endpoints in the triangular cap. -/
theorem internal_edge_not_root {V' : Type} [LinearOrder V'] {b : IrredBlock V'}
    (e : PatchE b.sphere) (hnot : ¬ e.val ⊆ b.root) :
    ∃ v∈e.val, v∉b.root := not_subset.mp hnot

#print axioms original_incident_subset
#print axioms clean_leaf_private_edge

omit [Fintype I] [DecidableEq I] [Fintype V] in
/-- The original cap triangle does not contain any internal leaf edge;
the recovered labels are injective on the entire capped sphere. -/
theorem clean_cap_not_incident
    {G : SimpleGraph (Fin n)} {b : IrredBlock V}
    (lab : V→Fin n) (P : CleanLabelledPatch G b.sphere lab)
    (e : PatchE b.sphere) (he : ¬e.val⊆b.root)
    (cap : PatchF b.sphere) (hc : cap.val=b.root) :
    ¬(actualFlagTriComplex G).incident (P.labels.edge e) (P.labels.face cap) := by
  intro h
  have hs := (original_incident_subset G.cliqueComplex _ _).mp h
  rw [P.edge_exact,P.face_exact] at hs
  apply he
  intro v hv
  obtain ⟨w,hw,heq⟩ := mem_image.mp (hs (mem_image_of_mem lab hv))
  let v' : PatchV b.sphere := ⟨v,mem_vertices_of_mem e.property.1 hv⟩
  let w' : PatchV b.sphere := ⟨w,mem_vertices_of_mem cap.property.1 hw⟩
  have hh : P.labels.vertex w'=P.labels.vertex v' := by rw [P.vertex_exact,P.vertex_exact]; exact heq
  have hwv := congrArg Subtype.val (P.vertex_inj hh)
  change w=v at hwv
  rw [hc,hwv] at hw
  exact hw

#print axioms clean_cap_not_incident

/-- Every actual irreducible capped sphere has an internal disk edge
incident to precisely two different noncap facets. -/
theorem internal_adjacent_pair_exists (b : IrredBlock V) :
    ∃ e : PatchE b.sphere, ∃ f g : PatchF b.sphere,
      ¬e.val⊆b.root ∧ f≠g ∧ f.val≠b.root ∧ g.val≠b.root ∧
      ∀ t : PatchF b.sphere, e.val⊆t.val ↔ t=f ∨ t=g := by
  classical
  have hvex : ∃ v∈b.sphere.vertices, v∉b.root := by
    by_contra h
    push Not at h
    have hh := Set.ncard_le_ncard (show b.sphere.vertices⊆(↑b.root:Set V) from h)
    rw [Set.ncard_coe_finset,b.root_card] at hh
    have := block_vertices_ge_four b
    omega
  obtain ⟨v,hv,hvr⟩ := hvex
  obtain ⟨F,hF,hsub,hcard⟩ := b.sphere_isSphere.isPure.exists_coface hv
  have hvF := singleton_subset_iff.mp hsub
  obtain ⟨w,hw⟩ := card_pos.mp (show 0<(F.erase v).card by rw [card_erase_of_mem hvF,hcard]; decide)
  have hn := (mem_erase.mp hw).1
  have heSub : ({v,w}:Finset V)⊆F := insert_subset_iff.mpr ⟨hvF,singleton_subset_iff.mpr (mem_erase.mp hw).2⟩
  have heCard : ({v,w}:Finset V).card=2 := card_pair hn.symm
  let e : PatchE b.sphere := ⟨{v,w},(b.sphere.isRelLowerSet_faces hF).2 heSub (by simp),heCard⟩
  have he : ¬e.val⊆b.root := fun h => hvr (h (mem_insert_self _ _))
  obtain ⟨A,B,hne,hinc⟩ := all_sphere_edges b.sphere_isSphere e.property.1 e.property.2
  have hA : A∈b.sphere.incidentFacets 2 e.val := hinc.symm ▸ (by simp)
  have hB : B∈b.sphere.incidentFacets 2 e.val := hinc.symm ▸ (by simp)
  obtain ⟨hAm,hAs,hAc⟩ := mem_incidentFacets_iff.mp hA
  obtain ⟨hBm,hBs,hBc⟩ := mem_incidentFacets_iff.mp hB
  let a : PatchF b.sphere := ⟨A,hAm,hAc⟩
  let c : PatchF b.sphere := ⟨B,hBm,hBc⟩
  refine ⟨e,a,c,he,fun h => hne (congrArg Subtype.val h),
      fun h => he (h ▸ hAs),fun h => he (h ▸ hBs),?_⟩
  intro t
  have hh : e.val⊆t.val ↔ t.val∈b.sphere.incidentFacets 2 e.val :=
    ⟨fun ht => mem_incidentFacets_iff.mpr ⟨t.property.1,ht,t.property.2⟩,
      fun ht => (mem_incidentFacets_iff.mp ht).2.1⟩
  rw [hh,hinc]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  exact ⟨fun ht => ht.elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h)), fun ht => ht.elim (fun h => Or.inl (congrArg Subtype.val h)) (fun h => Or.inr (congrArg Subtype.val h))⟩

#print axioms internal_adjacent_pair_exists
end RandomThresholds.PlanarEnumeration
