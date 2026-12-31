import RandomThresholds.PlanarEnumerationMinimumObstruction
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open scoped BigOperators
open RandomThresholds.Pruning
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [LinearOrder V]
variable {n : ℕ}

/-- Additional protected labels (the root word vertices) can all be
marked at a cost of at most their number, because duplicate roles have
already been marked. -/
theorem protect_sheet_labels (S : I→PC V) (hS : ∀ i, (S i).IsCombinatorialSphere 2)
    (lab : I×V→Fin n) (M : Finset (I×Finset V)) (P : Finset (Fin n))
    (hOrig : ∀ jf∈M, jf.2∈S jf.1 ∧ jf.2.card=3)
    (hdup : ∀ iv∈duplicateVertices (sheetVertices S) lab,
        ∃ f∈sheetMarks M iv.1, f∈S iv.1 ∧ f.card=3 ∧ iv.2∈f) :
    ∃ M' : Finset (I×Finset V), M⊆M' ∧
      (∀ jf∈M', jf.2∈S jf.1 ∧ jf.2.card=3) ∧
      (∀ iv∈duplicateVertices (sheetVertices S) lab,
        ∃ f∈sheetMarks M' iv.1, f∈S iv.1 ∧ f.card=3 ∧ iv.2∈f) ∧
      (∀ iv∈sheetVertices S, lab iv∈P →
        ∃ f∈sheetMarks M' iv.1, f∈S iv.1 ∧ f.card=3 ∧ iv.2∈f) ∧
      M'.card≤M.card+P.card := by
  classical
  let A := sheetVertices S
  let D := duplicateVertices A lab
  let B := (A\D).filter (fun v => lab v∈P)
  have hBa : B⊆A := fun v hv => (mem_sdiff.mp (mem_filter.mp hv).1).1
  have hBd : ∀ v∈B, v∉D := fun v hv => (mem_sdiff.mp (mem_filter.mp hv).1).2
  have hBi : Set.InjOn lab (↑B : Set (I×V)) := by
    intro v hv w hw he
    by_contra hn
    exact hBd v hv ((mem_duplicateVertices A lab v).mpr ⟨hBa hv,w,hBa hw,hn,he⟩)
  have hBcard : B.card≤P.card := by
    rw [← card_image_of_injOn hBi]
    exact card_le_card (fun x hx => by obtain ⟨v,hv,rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hv).2)
  have hfac : ∀ v : B, ∃ f∈S v.val.1, f.card=3 ∧ v.val.2∈f := by
    intro v
    have hv : v.val.2∈(S v.val.1).vertices := (mem_sheetVertices S v.val).mp (hBa v.property)
    obtain ⟨f,hf,hle,hc⟩ := (hS v.val.1).isPure.exists_coface hv
    exact ⟨f,hf,hc,singleton_subset_iff.mp hle⟩
  choose mark hmark using hfac
  let markPair : B→I×Finset V := fun v => (v.val.1,mark v)
  let M' := M∪B.attach.image markPair
  have hm : M⊆M' := subset_union_left
  have hdu' : ∀ iv∈D, ∃ f∈sheetMarks M' iv.1, f∈S iv.1 ∧ f.card=3 ∧ iv.2∈f := by
    intro iv hiv
    obtain ⟨f,hf,hrest⟩ := hdup iv hiv
    exact ⟨f,(mem_sheetMarks M' iv.1 f).mpr (hm ((mem_sheetMarks M iv.1 f).mp hf)),hrest⟩
  refine ⟨M',hm,?_,hdu',?_,?_⟩
  · intro jf hjf
    rcases mem_union.mp hjf with hh|hh
    · exact hOrig jf hh
    · obtain ⟨v,_,rfl⟩ := mem_image.mp hh
      exact ⟨(hmark v).1,(hmark v).2.1⟩
  · intro iv hiv hp
    by_cases hd : iv∈D
    · exact hdu' iv hd
    · have hvB : iv∈B := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hiv,hd⟩,hp⟩
      let v : B := ⟨iv,hvB⟩
      exact ⟨mark v,(mem_sheetMarks M' iv.1 (mark v)).mpr (mem_union.mpr (Or.inr
        (mem_image.mpr ⟨v,mem_attach _ _,rfl⟩))),hmark v⟩
  · have hle := card_union_le M (B.attach.image markPair)
    have hcard := card_image_le (f:=markPair) (s:=B.attach)
    rw [card_attach] at hcard
    change M'.card ≤ M.card+(B.attach.image markPair).card at hle
    omega

/-- Any protected label occurring in the interior of an unmarked leaf
would force a marked actual incident facet. -/
theorem clean_interior_avoids_protected (S : I→PC V) (i : I)
    (hS : (S i).IsCombinatorialSphere 2) (lab : I×V→Fin n)
    (M : Finset (I×Finset V)) (P : Finset (Fin n))
    (hprotect : ∀ iv∈sheetVertices S, lab iv∈P →
        ∃ f∈sheetMarks M iv.1, f∈S iv.1 ∧ f.card=3 ∧ iv.2∈f)
    {r : Finset V} {T : BlockTree V} (h : Represents (S i) r T)
    {b : IrredBlock V} (hb : LeafIn b T)
    (hclean : ∀ f∈b.sphere, f.card=3 → f∉sheetMarks M i)
    {v : V} (hv : v∈b.sphere.vertices) (hvr : v∉b.root) : lab (i,v)∉P := by
  intro hp
  have hverts : b.sphere.vertices⊆(S i).vertices := by
    rw [← vertices_erase_triangle b.root_card b.sphere_isSphere b.root_mem]
    exact vertices_mono (represented_leaf_disk h hb).2.1
  obtain ⟨f,hm,hf,hc,hvf⟩ := hprotect (i,v) ((mem_sheetVertices S (i,v)).mpr (hverts hv)) hp
  exact hclean f (leaf_interior_facet hS h hb hv hvr hf hc hvf).1 hc hm

#print axioms protect_sheet_labels
#print axioms clean_interior_avoids_protected

noncomputable def wordProtectedLabels {G : SimpleGraph (Fin n)}
    (w : List (Dart (OriginalEdge G.cliqueComplex))) : Finset (Fin n) := by
  classical
  exact w.toFinset.biUnion (fun d => originalEdgeSet G.cliqueComplex d.1)

theorem wordProtectedLabels_card {G : SimpleGraph (Fin n)}
    (w : List (Dart (OriginalEdge G.cliqueComplex))) :
    (wordProtectedLabels w).card≤2*w.length := by
  classical
  unfold wordProtectedLabels
  have hh := card_biUnion_le (s:=w.toFinset) (t:=fun d => originalEdgeSet G.cliqueComplex d.1)
  simp only [originalEdgeSet_card,sum_const_nat (fun _ _ => rfl)] at hh
  have hL := List.toFinset_card_le w
  omega

theorem mem_wordProtectedLabels {G : SimpleGraph (Fin n)}
    (w : List (Dart (OriginalEdge G.cliqueComplex))) {d : Dart (OriginalEdge G.cliqueComplex)}
    (hd : d∈w) {v : Fin n} (hv : v∈originalEdgeSet G.cliqueComplex d.1) :
    v∈wordProtectedLabels w := by
  classical
  exact mem_biUnion.mpr ⟨d,List.mem_toFinset.mpr hd,hv⟩

/-- The genuine capped sheet chart of a minimum null support has a
bounded actual mark set hitting every terminal irreducible block.
Only chart geometry is an input: every original used face is represented,
all auxiliary faces are marked, and the chart has the supplied label map. -/
theorem minimum_marked_sheet_family
    {G : SimpleGraph (Fin n)} {a : Fin n} {w : List (Dart (OriginalEdge G.cliqueComplex))}
    (N : MinimumNullState (actualFlagTriComplex G) a w)
    (S : I→PC V) (hS : ∀ i, (S i).IsCombinatorialSphere 2)
    (lab : I×V→Fin n) (aux : Finset (I×Finset V))
    (hOrig : ∀ jf∈aux, jf.2∈S jf.1 ∧ jf.2.card=3)
    (hcover : ∀ f∈N.state.faces, ∃ j g, g∈S j ∧ g.card=3 ∧
        g.image (fun v => lab (j,v))=originalTriangleTest G.cliqueComplex f)
    (haux : ∀ j f, f∈S j → f.card=3 → (j,f)∉aux →
      ∃ F∈N.state.faces, originalTriangleTest G.cliqueComplex F=f.image (fun v => lab (j,v))) :
    ∃ M : Finset (I×Finset V), aux⊆M ∧
      (∀ jf∈M, jf.2∈S jf.1 ∧ jf.2.card=3) ∧
      (∀ i r T, Represents (S i) r T → LeavesHit (sheetMarks M i) T) ∧
      (∑ i, (sheetMarks M i).card) ≤ aux.card + 2*((sheetVertices S).card -
        ((sheetVertices S).image lab).card) + 2*w.length := by
  classical
  have hhaux : ∀ i f, f∈S i → f.card=3 → (i,f)∉aux →
      (f.image (fun v => lab (i,v))).card=3 ∧ f.image (fun v => lab (i,v))∈G.cliqueComplex := by
    intro i f hf hc hn
    obtain ⟨F,_,he⟩ := haux i f hf hc hn
    rw [← he]
    exact ⟨originalTriangleTest_card _ F,originalTriangleTest_mem _ F⟩
  obtain ⟨M0,hM0,hM0orig,hroles,hdup,hbudget⟩ :=
    global_clean_marks_exists G.cliqueComplex S hS aux lab hhaux hOrig
  obtain ⟨M,hM,hMorig,hMdup,hprotect,hMbudget⟩ :=
    protect_sheet_labels S hS lab M0 (wordProtectedLabels w) hM0orig hdup
  have hAuxM := hM0.trans hM
  refine ⟨M,hAuxM,hMorig,?_,?_⟩
  · intro i r T hT
    have hroles' : CleanLeafRoles G.cliqueComplex (S i) (sheetMarks M i) (fun v => lab (i,v)) := by
      refine ⟨?_,?_⟩
      · intro v hv u hu hn he
        obtain ⟨f,hf,hrest⟩ := (hroles i).duplicate_mark v hv u hu hn he
        exact ⟨f,(mem_sheetMarks M i f).mpr (hM ((mem_sheetMarks M0 i f).mp hf)),hrest⟩
      · intro f hf hc hn
        exact (hroles i).unmarked_face f hf hc
          (fun hm => hn ((mem_sheetMarks M i f).mpr (hM ((mem_sheetMarks M0 i f).mp hm))))
    apply leaves_hit_of_no_clean_patch (hS i) hT hroles'
    intro b hb hclean hP
    obtain ⟨P⟩ := hP
    apply minimum_no_clean_leaf N S i (hS i) lab M hMdup hT hb hclean P hcover
    · intro j f hf hc hn
      exact haux j f hf hc (fun hh => hn (hAuxM hh))
    · intro v hv hvr d hd hvd
      exact clean_interior_avoids_protected S i (hS i) lab M (wordProtectedLabels w)
        hprotect hT hb hclean hv hvr (mem_wordProtectedLabels w hd hvd)
  · rw [sum_sheetMarks_card] at hbudget ⊢
    have hh := wordProtectedLabels_card w
    omega

#print axioms minimum_marked_sheet_family
end RandomThresholds.PlanarEnumeration
