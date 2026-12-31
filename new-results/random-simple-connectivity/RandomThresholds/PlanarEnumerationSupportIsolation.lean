import RandomThresholds.PlanarEnumerationGlobalMarks
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open scoped BigOperators
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [LinearOrder V]
variable {n : ℕ}

noncomputable def leafOriginalFaces (b : IrredBlock V) (lab : V→Fin n) : Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ.filter (fun f : Finset V => f∈b.sphere ∧ f.card=3 ∧ f≠b.root)).image (fun f => f.image lab)

theorem mem_leafOriginalFaces (b : IrredBlock V) (lab : V→Fin n) (f : Finset (Fin n)) :
    f∈leafOriginalFaces b lab ↔ ∃ g∈b.sphere, g.card=3 ∧ g≠b.root ∧ g.image lab=f := by
  classical
  simp only [leafOriginalFaces,mem_image,mem_filter,mem_univ,true_and]
  aesop

/-- Global clean interior labels cannot occur in any other used original
support triangle. Every support face is represented by its actual chart
triangle, and the interior-star lemma forces that chart into this leaf. -/
theorem clean_leaf_support_isolation (S : I→PC V)
    (i : I) (hS : (S i).IsCombinatorialSphere 2) (lab : I×V→Fin n)
    (M : Finset (I×Finset V))
    (hdup : ∀ iv∈duplicateVertices (sheetVertices S) lab,
        ∃ f∈sheetMarks M iv.1, f∈S iv.1 ∧ f.card=3 ∧ iv.2∈f)
    {r : Finset V} {T : BlockTree V} (h : Represents (S i) r T)
    {b : IrredBlock V} (hb : LeafIn b T)
    (hclean : ∀ f∈b.sphere, f.card=3 → f∉sheetMarks M i)
    (support : Finset (Finset (Fin n)))
    (hcover : ∀ f∈support, ∃ j g, g∈S j ∧ g.card=3 ∧ g.image (fun v => lab (j,v))=f)
    {v : V} (hv : v∈b.sphere.vertices) (hvr : v∉b.root)
    {f : Finset (Fin n)} (hf : f∈support) (hvf : lab (i,v)∈f) :
    f∈leafOriginalFaces b (fun v => lab (i,v)) := by
  obtain ⟨j,g,hg,hgc,hge⟩ := hcover f hf
  obtain ⟨w,hw,hwl⟩ := mem_image.mp (hge.symm ▸ hvf)
  have hwrole : (j,w)∈sheetVertices S :=
    (mem_sheetVertices S (j,w)).mpr (mem_vertices_of_mem hg hw)
  have he := clean_interior_global_unique S i hS lab M hdup h hb hclean hv hvr (j,w) hwrole hwl.symm
  have hj := congrArg Prod.fst he
  have hww := congrArg Prod.snd he
  dsimp at hj hww
  subst j
  subst w
  have hh := leaf_interior_facet hS h hb hv hvr hg hgc hw
  exact (mem_leafOriginalFaces b (fun v => lab (i,v)) f).mpr ⟨g,hh.1,hgc,hh.2,hge⟩

omit [Fintype I] in
/-- Every genuine noncap leaf face belongs to the original used support,
provided the supplied mark ledger flags auxiliary faces. -/
theorem clean_leaf_support_inclusion (S : I→PC V)
    (i : I) (lab : I×V→Fin n) (M : Finset (I×Finset V))
    {r : Finset V} {T : BlockTree V} (h : Represents (S i) r T)
    {b : IrredBlock V} (hb : LeafIn b T)
    (hclean : ∀ f∈b.sphere, f.card=3 → f∉sheetMarks M i)
    (support : Finset (Finset (Fin n)))
    (haux : ∀ j f, f∈S j → f.card=3 → (j,f)∉M → f.image (fun v => lab (j,v))∈support) :
    leafOriginalFaces b (fun v => lab (i,v))⊆support := by
  intro f hf
  obtain ⟨g,hg,hgc,hgn,rfl⟩ := (mem_leafOriginalFaces b (fun v => lab (i,v)) f).mp hf
  apply haux i g (represented_leaf_facet h hb hg hgc hgn) hgc
  intro hm
  exact hclean g hg hgc ((mem_sheetMarks M i g).mpr hm)

#print axioms clean_leaf_support_isolation
#print axioms clean_leaf_support_inclusion
end RandomThresholds.PlanarEnumeration
