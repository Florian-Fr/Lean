import RandomThresholds.PlanarEnumerationGenericMinimum
import RandomThresholds.PlanarEnumerationMod2Leaf
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open RandomThresholds.Pruning
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [LinearOrder V]
variable {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
noncomputable section
local instance mod2CatalogueTriangleFintype : Fintype (OriginalTriangle K) := Fintype.ofFinite _
local instance mod2CatalogueEdgeFintype : Fintype (OriginalEdge K) := Fintype.ofFinite _

def mod2FillSupport (x : OriginalTriangle K→ZMod 2) : Finset (OriginalTriangle K) :=
  univ.filter (fun f=>x f≠0)

theorem mod2_marked_sheet_familyK
    {z : OriginalEdge K→ZMod 2} {x : OriginalTriangle K→ZMod 2}
    (N : (originalTriComplex K).IsMinimumMod2Fill z x)
    (S : I→PC V) (hS : ∀ i, (S i).IsCombinatorialSphere 2)
    (lab : I×V→Fin n) (aux : Finset (I×Finset V))
    (hOrig : ∀ jf∈aux, jf.2∈S jf.1 ∧ jf.2.card=3)
    (haux : ∀ j f, f∈S j → f.card=3 → (j,f)∉aux →
      ∃ F∈mod2FillSupport x, originalTriangleTest K F=f.image (fun v => lab (j,v)))
    (hcap : ∀ i r T, Represents (S i) r T → ∀ b, LeafIn b T →
      (∀ f∈b.sphere, f.card=3 → (i,f)∉aux) →
      Set.InjOn (fun v => lab (i,v)) b.sphere.vertices →
      (∀ e∈b.sphere, e.card=2 → e.image (fun v => lab (i,v))∈K) →
      b.root.image (fun v => lab (i,v))∈K) :
    ∃ M : Finset (I×Finset V), aux⊆M ∧
      (∀ jf∈M, jf.2∈S jf.1 ∧ jf.2.card=3) ∧
      (∀ i r T, Represents (S i) r T → LeavesHit (sheetMarks M i) T) ∧
      (∑ i, (sheetMarks M i).card) ≤ aux.card + 2*((sheetVertices S).card -
        ((sheetVertices S).image lab).card) := by
  classical
  have hhaux : ∀ i f, f∈S i → f.card=3 → (i,f)∉aux →
      (f.image (fun v => lab (i,v))).card=3 ∧ f.image (fun v => lab (i,v))∈K := by
    intro i f hf hc hn
    obtain ⟨F,_,he⟩ := haux i f hf hc hn
    rw [← he]
    exact ⟨originalTriangleTest_card _ F,originalTriangleTest_mem _ F⟩
  obtain ⟨M,hM,hMorig,hroles,hdup,hbudget⟩ :=
    global_clean_marks_exists K S hS aux lab hhaux hOrig
  refine ⟨M,hM,hMorig,?_,hbudget⟩
  intro i r T hT
  apply leaves_hit_of_every_leaf (sheetMarks M i) T
  intro b hb
  by_contra hno
  have hclean : ∀ f∈b.sphere, f.card=3 → f∉sheetMarks M i := by
    intro f hf hc hm
    exact hno ⟨f,hm,hf,hc⟩
  have hh := clean_leaf_roles (hS i) hT hb (hroles i) hclean
  have hcap' := hcap i r T hT b hb
    (fun f hf hc ha => hclean f hf hc ((mem_sheetMarks M i f).mpr (hM ha))) hh.1 hh.2.1
  let P := recoveredCleanLabelledPatchK (hS i) hT hb (hroles i) hclean hcap'
  obtain ⟨e,p,q,hei,hpq,hp,hq,hadj⟩ := internal_adjacent_pair_exists b
  let cap : PatchF b.sphere := ⟨b.root,b.root_mem,b.root_card⟩
  have hpc : p≠cap := fun hh => hp (congrArg Subtype.val hh)
  let Z := P.labels.cappedPatch (originalTriComplex K) b.sphere b.sphere_isSphere cap p hpc.symm
  apply Z.minimum_mod2_no_leaf (originalTriComplex K) z x N P.face_inj
  · change 3≤Fintype.card (PatchF b.sphere)
    rw [←Nat.card_eq_fintype_card]
    change 3≤({f : Finset V | f∈b.sphere ∧ f.card=3} : Set (Finset V)).ncard
    have h := block_triangle_ncard b
    have ht := block_faceCount_two b
    have hv := block_vertices_ge_four b
    omega
  · intro f hfc
    have hfn : f.val≠b.root := fun he => hfc (Subtype.ext he)
    obtain ⟨F,hF,he⟩ := haux i f.val (represented_leaf_facet hT hb f.property.1 f.property.2 hfn)
      f.property.2 (fun hm => hclean f.val f.property.1 f.property.2 ((mem_sheetMarks M i f.val).mpr (hM hm)))
    have hEq := originalTriangleTest_injective K ((P.face_exact f).trans he.symm)
    change x (P.labels.face f)≠0
    exact hEq.symm ▸ (mem_filter.mp hF).2

#print axioms mod2_marked_sheet_familyK

theorem mod2_marked_sheet_catalogue_lostK
    {K : AbstractSimplicialComplex (Fin n)} {z : OriginalEdge K→ZMod 2} {x : OriginalTriangle K→ZMod 2}
    (N : (originalTriComplex K).IsMinimumMod2Fill z x)
    (R : I→RootedSphere V)
    (lab : I×V→Fin n) (aux : Finset (I×Finset V))
    (hOrig : ∀ jf∈aux, jf.2∈(R jf.1).sphere ∧ jf.2.card=3)
    (lost : Finset (OriginalTriangle K)) (hLost : lost⊆mod2FillSupport x)
    (hcover : ∀ f∈mod2FillSupport x \ lost, ∃ j g, g∈(R j).sphere ∧ g.card=3 ∧
        g.image (fun v => lab (j,v))=originalTriangleTest K f)
    (haux : ∀ j f, f∈(R j).sphere → f.card=3 → (j,f)∉aux →
      ∃ F∈mod2FillSupport x, originalTriangleTest K F=f.image (fun v => lab (j,v)))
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
        (∑ i, J i) ≤ aux.card + 2*((sheetVertices S).card - ((sheetVertices S).image lab).card) ∧
        (∀ i, (erasures i).card≤(sheetMarks aux i).card) ∧
        (∀ x : Fin n, x∈(sheetVertices S).image lab ↔ ∃ i v, labels i v=x) ∧
        ((mod2FillSupport x).image (originalTriangleTest K)) =
          lost.image (originalTriangleTest K) ∪
            Finset.univ.biUnion (fun i => (chartTriangles (C i) \ erasures i).image (fun f => f.image (labels i))) := by
  classical
  let S := fun i => (R i).sphere
  let q := fun i => (S i).vertices.ncard
  obtain ⟨M,hM,hMorig,hLeaves,hbudget⟩ :=
    mod2_marked_sheet_familyK N S (fun i => (R i).isSphere) lab aux hOrig haux hcap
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
  let support := (mod2FillSupport x).image (originalTriangleTest K)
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


#print axioms mod2_marked_sheet_catalogue_lostK

end
end RandomThresholds.PlanarEnumeration
