import RandomThresholds.PlanarEnumerationLostFaces
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex RandomThresholds.Pruning
variable {V : Type} [LinearOrder V] [Fintype V] {n : ℕ}
variable {K : AbstractSimplicialComplex (Fin n)}
variable {S : PC V} {r : Finset V} {T : BlockTree V}
variable {M : Finset (Finset V)} {lab : V→Fin n}
/-- The recovered patch is not an arbitrary embedding: it uses the exact
prescribed original vertex, edge and face identities. -/
structure CleanLabelledPatchK (K : AbstractSimplicialComplex (Fin n)) (L : PC V) (lab : V→Fin n) where
  labels : SimplicialPatchLabels (originalTriComplex K) L
  vertex_inj : Function.Injective labels.vertex
  edge_inj : Function.Injective labels.edge
  face_inj : Function.Injective labels.face
  vertex_exact : ∀ v, labels.vertex v=lab v.val
  edge_exact : ∀ e, originalEdgeSet K (labels.edge e)=e.val.image lab
  face_exact : ∀ f, originalTriangleTest K (labels.face f)=f.val.image lab

noncomputable def recoveredCleanLabelledPatchK (hS : S.IsCombinatorialSphere 2)
    (h : Represents S r T) {b : IrredBlock V} (hb : LeafIn b T)
    (roles : CleanLeafRoles K S M lab)
    (hc : ∀ f∈b.sphere, f.card=3 → f∉M)
    (hcap : b.root.image lab∈K) :
    CleanLabelledPatchK K b.sphere lab := by
  have hh := clean_leaf_roles hS h hb roles hc
  have hF : ∀ f∈b.sphere, f.card=3 → f.image lab∈K := by
    intro f hf hcard
    by_cases hn : f=b.root
    · rw [hn]; exact hcap
    · exact hh.2.2 f hf hcard hn
  let P := cleanPatchLabels K b.sphere lab hh.1 hh.2.1 hF
  exact ⟨P,fun a b h => Subtype.ext (hh.1 a.property b.property h),
    cleanEdge_inj K b.sphere lab hh.1 hh.2.1,cleanFace_inj K b.sphere lab hh.1 hF,fun _ => rfl,
    cleanEdge_spec K b.sphere lab hh.1 hh.2.1,cleanFace_spec K b.sphere lab hh.1 hF⟩


variable {I : Type} [Fintype I] [DecidableEq I]
/-- Every original used triangle incident to an internal leaf edge
belongs to the leaf; the cap itself cannot be incident to that edge. -/
theorem clean_leaf_private_edgeK 
    (S : I→PC V) (i : I) (hS : (S i).IsCombinatorialSphere 2)
    (lab : I×V→Fin n) (M : Finset (I×Finset V))
    (hdup : ∀ iv∈duplicateVertices (sheetVertices S) lab,
        ∃ f∈sheetMarks M iv.1, f∈S iv.1 ∧ f.card=3 ∧ iv.2∈f)
    {r : Finset V} {T : BlockTree V} (h : Represents (S i) r T)
    {b : IrredBlock V} (hb : LeafIn b T)
    (hclean : ∀ f∈b.sphere, f.card=3 → f∉sheetMarks M i)
    (P : CleanLabelledPatchK K b.sphere (fun v => lab (i,v)))
    (support : Finset (OriginalTriangle K))
    (hcover : ∀ f∈support, ∃ j g, g∈S j ∧ g.card=3 ∧
        g.image (fun v => lab (j,v))=originalTriangleTest K f)
    (e : PatchE b.sphere) (he : ¬e.val⊆b.root)
    (f : OriginalTriangle K)
    (hf : f∈support)
    (hinc : (originalTriComplex K).incident (P.labels.edge e) f) :
    ∃ g : PatchF b.sphere, g.val≠b.root ∧ P.labels.face g=f := by
  obtain ⟨v,hve,hvr⟩ := not_subset.mp he
  have hv : v∈b.sphere.vertices := mem_vertices_of_mem e.property.1 hve
  have hh := (original_incident_subset K (P.labels.edge e) f).mp hinc
  rw [P.edge_exact] at hh
  have hvf := hh (mem_image_of_mem (fun v => lab (i,v)) hve)
  have hsup : originalTriangleTest K f∈support.image (originalTriangleTest K) :=
    mem_image.mpr ⟨f,hf,rfl⟩
  have hcov : ∀ k∈support.image (originalTriangleTest K), ∃ j g, g∈S j ∧ g.card=3 ∧
      g.image (fun v => lab (j,v))=k := by
    intro k hk
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hk
    exact hcover f hf
  have hleaf := clean_leaf_support_isolation S i hS lab M hdup h hb hclean _ hcov hv hvr hsup hvf
  obtain ⟨g,hg,hgc,hgn,hge⟩ := (mem_leafOriginalFaces b (fun v => lab (i,v)) _).mp hleaf
  let g' : PatchF b.sphere := ⟨g,hg,hgc⟩
  exact ⟨g',hgn,originalTriangleTest_injective K ((P.face_exact g').trans hge)⟩

omit [Fintype I] [DecidableEq I] [Fintype V] in
/-- The original cap triangle does not contain any internal leaf edge;
the recovered labels are injective on the entire capped sphere. -/
theorem clean_cap_not_incidentK
     {b : IrredBlock V}
    (lab : V→Fin n) (P : CleanLabelledPatchK K b.sphere lab)
    (e : PatchE b.sphere) (he : ¬e.val⊆b.root)
    (cap : PatchF b.sphere) (hc : cap.val=b.root) :
    ¬(originalTriComplex K).incident (P.labels.edge e) (P.labels.face cap) := by
  intro h
  have hs := (original_incident_subset K _ _).mp h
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




#print axioms recoveredCleanLabelledPatchK
#print axioms clean_leaf_private_edgeK
#print axioms clean_cap_not_incidentK
end RandomThresholds.PlanarEnumeration
