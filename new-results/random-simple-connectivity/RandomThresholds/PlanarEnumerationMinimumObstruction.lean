import RandomThresholds.PlanarEnumerationPrivateEdge
import RandomThresholds.PruningCleanLeafMinimum
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open RandomThresholds.Pruning
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [LinearOrder V]
variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- An actual unmarked leaf with globally private interior roles and
no protected word vertex in its interior contradicts minimal face
support. All face/edge objects are the genuine original identities. -/
theorem minimum_no_clean_leaf
    {a : Fin n} {w : List (Dart (OriginalEdge G.cliqueComplex))}
    (N : MinimumNullState (actualFlagTriComplex G) a w)
    (S : I→PC V) (i : I) (hS : (S i).IsCombinatorialSphere 2)
    (lab : I×V→Fin n) (M : Finset (I×Finset V))
    (hdup : ∀ iv∈duplicateVertices (sheetVertices S) lab,
        ∃ f∈sheetMarks M iv.1, f∈S iv.1 ∧ f.card=3 ∧ iv.2∈f)
    {r : Finset V} {T : BlockTree V} (h : Represents (S i) r T)
    {b : IrredBlock V} (hb : LeafIn b T)
    (hclean : ∀ f∈b.sphere, f.card=3 → f∉sheetMarks M i)
    (P : CleanLabelledPatch G b.sphere (fun v => lab (i,v)))
    (hcover : ∀ f∈N.state.faces, ∃ j g, g∈S j ∧ g.card=3 ∧
        g.image (fun v => lab (j,v))=originalTriangleTest G.cliqueComplex f)
    (haux : ∀ j f, f∈S j → f.card=3 → (j,f)∉M →
      ∃ F∈N.state.faces, originalTriangleTest G.cliqueComplex F=f.image (fun v => lab (j,v)))
    (havoid : ∀ v∈b.sphere.vertices, v∉b.root → ∀ d∈w,
      lab (i,v)∉originalEdgeSet G.cliqueComplex d.1) : False := by
  classical
  obtain ⟨e,p,q,hei,hpq,hp,hq,hadj⟩ := internal_adjacent_pair_exists b
  let cap : PatchF b.sphere := ⟨b.root,b.root_mem,b.root_card⟩
  have hpc : p≠cap := fun hh => hp (congrArg Subtype.val hh)
  have hqc : q≠cap := fun hh => hq (congrArg Subtype.val hh)
  let Z := P.labels.cappedPatch (actualFlagTriComplex G) b.sphere b.sphere_isSphere cap p hpc.symm
  have hfaces : ∀ f : PatchF b.sphere, f≠cap → P.labels.face f∈N.state.faces := by
    intro f hfc
    have hfn : f.val≠b.root := fun he => hfc (Subtype.ext he)
    obtain ⟨F,hF,he⟩ := haux i f.val (represented_leaf_facet h hb f.property.1 f.property.2 hfn)
      f.property.2 (fun hm => hclean f.val f.property.1 f.property.2 ((mem_sheetMarks M i f.val).mpr hm))
    have hEq := originalTriangleTest_injective G.cliqueComplex ((P.face_exact f).trans he.symm)
    exact hEq.symm ▸ hF
  have hEdges : ∀ e : PatchE b.sphere, P.labels.edge e∈N.state.edges := by
    intro e
    obtain ⟨f,hf,hfc,hfn,hsub⟩ := noncap_triangle_over_edge b e.property.1 e.property.2
    let F : PatchF b.sphere := ⟨f,hf,hfc⟩
    have hinc : (actualFlagTriComplex G).incident (P.labels.edge e) (P.labels.face F) :=
      (original_incident_subset G.cliqueComplex _ _).mpr (by rw [P.edge_exact,P.face_exact]; exact image_subset_image hsub)
    exact N.state.closed _ (hfaces F (fun h => hfn (congrArg Subtype.val h))) _ hinc
  let Q : CleanLeafPair (actualFlagTriComplex G) N.state := {
    patch := Z
    face_inj := P.face_inj
    edgesOld := hEdges
    facesOld := hfaces
    neighbour := q
    neighbour_ne_cap := hqc
    neighbour_ne_pivot := hpq.symm
    shared := P.labels.edge e
    shared_neighbour := (original_incident_subset G.cliqueComplex _ _).mpr (by
      change originalEdgeSet G.cliqueComplex (P.labels.edge e)⊆originalTriangleTest G.cliqueComplex (P.labels.face q)
      rw [P.edge_exact,P.face_exact]
      exact image_subset_image ((hadj q).mpr (Or.inr rfl)))
    privateEdge := by
      intro F hF hinc
      obtain ⟨g,hgn,hEq⟩ := clean_leaf_private_edge S i hS lab M hdup h hb hclean P
        N.state.faces hcover e hei F hF hinc
      have hsub : originalEdgeSet G.cliqueComplex (P.labels.edge e)⊆originalTriangleTest G.cliqueComplex (P.labels.face g) := by
        rw [hEq]
        exact (original_incident_subset G.cliqueComplex _ _).mp hinc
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
    cap_not_incident := clean_cap_not_incident _ P e hei cap rfl
  }
  apply N.no_clean_leaf_pair Q
  intro d hd hde
  obtain ⟨v,hve,hvr⟩ := not_subset.mp hei
  have hv := mem_vertices_of_mem e.property.1 hve
  have hmem : lab (i,v)∈originalEdgeSet G.cliqueComplex Q.shared := by
    change lab (i,v)∈originalEdgeSet G.cliqueComplex (P.labels.edge e)
    rw [P.edge_exact]
    exact mem_image_of_mem _ hve
  exact havoid v hv hvr d hd (hde.symm ▸ hmem)

#print axioms minimum_no_clean_leaf
end RandomThresholds.PlanarEnumeration
