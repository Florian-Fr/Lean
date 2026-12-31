import RandomThresholds.PruningQuotientActualLeafDisk
import RandomThresholds.PlanarEnumerationDistinctLeaves
import RandomThresholds.PlanarEnumerationAlphabet

/-! The genuine labelled disks of different unmarked leaves are
disjoint even when two distinct boundary labels of the normalized
sheets are identified. The common original triangle would contain
an interior vertex of the first leaf, which has globally unique
label and lies in no other leaf disk. -/
namespace RandomThresholds.PlanarEnumeration.QuotientClean
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open RandomThresholds.Pruning TriComplex
noncomputable section
set_option linter.unusedSectionVars false
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [LinearOrder V]
variable {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
variable (S : I→PC V) (hS : ∀ i, (S i).IsCombinatorialSphere 2)
variable (lab : I×V→Fin n) (M : Finset (I×Finset V))
variable (hdup : ∀ iv∈duplicateVertices (sheetVertices S) lab,
        ∃ f∈sheetMarks M iv.1, f∈S iv.1 ∧ f.card=3 ∧ iv.2∈f)
variable (r : I→Finset V) (T : I→BlockTree V)
variable (h : ∀ i, Represents (S i) (r i) (T i))

include h hS hdup in
theorem leafletDiskFaces_disjoint
    (i j : I) (b c : IrredBlock V)
    (hb : LeafIn b (T i)) (hc : LeafIn c (T j))
    (hclean : ∀ f∈b.sphere, f.card=3 → f∉sheetMarks M i)
    (P : CleanLabelledPatchK K b.sphere (fun v => lab (i,v)))
    (Q : CleanLabelledPatchK K c.sphere (fun v => lab (j,v)))
    (hne : (i,b)≠(j,c)) :
    Disjoint (leafletDiskFaces i lab P) (leafletDiskFaces j lab Q) := by
  classical
  apply disjoint_left.mpr
  intro F hF hF'
  obtain ⟨u,hu,he⟩ := (leafletDiskFaces_mem i lab P F).mp hF
  obtain ⟨v,hv,he'⟩ := (leafletDiskFaces_mem j lab Q F).mp hF'
  have hun : u.val≠b.root := fun hh=>hu (Subtype.ext hh)
  have hvn : v.val≠c.root := fun hh=>hv (Subtype.ext hh)
  have hns : ¬u.val⊆b.root := fun hh=>hun (eq_of_subset_of_card_le hh (by rw [u.property.2,b.root_card]))
  obtain ⟨x,hxu,hxr⟩ := not_subset.mp hns
  have hx : x∈b.sphere.vertices := mem_vertices_of_mem u.property.1 hxu
  have hEq : u.val.image (fun v=>lab (i,v))=v.val.image (fun v=>lab (j,v)) := by
    rw [← P.face_exact u,← Q.face_exact v,he,he']
  obtain ⟨y,hyv,hl⟩ := mem_image.mp (hEq ▸ mem_image_of_mem (fun v=>lab (i,v)) hxu)
  have hvS := represented_leaf_facet (h j) hc v.property.1 v.property.2 hvn
  have hy : (j,y)∈sheetVertices S := (mem_sheetVertices S _).mpr (mem_vertices_of_mem hvS hyv)
  have hxy := clean_interior_global_unique S i (hS i) lab M hdup (h i) hb hclean hx hxr (j,y) hy hl.symm
  have hj : j=i := congrArg Prod.fst hxy
  subst j
  have hyx : y=x := congrArg Prod.snd hxy
  rw [hyx] at hyv
  have hbc : b≠c := fun hh=>hne (by rw [hh])
  have hleaf := leaf_interior_facet (hS i) (h i) hb hx hxr hvS v.property.2 hyv
  exact hvn (distinct_leaf_noncap_disjoint (h i) hbc hb hc v.property.2 hleaf.1 hleaf.2 v.property.1)

theorem leafletDiskFaces_card (i : I) (b : IrredBlock V)
    (P : CleanLabelledPatchK K b.sphere (fun v => lab (i,v))) :
    (leafletDiskFaces i lab P).card+1=2*b.sphere.vertices.ncard-4 := by
  classical
  have hcard : Fintype.card (PatchF b.sphere)=b.sphere.faceCount 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_coe_set_eq ({f : Finset V | f∈b.sphere ∧ f.card=3} : Set (Finset V))).trans (block_triangle_ncard b)
  have hh := card_erase_add_one (mem_univ (leafletCap b))
  rw [leafletDiskFaces,card_image_of_injective _ P.face_inj]
  rw [card_univ,hcard,block_faceCount_two] at hh
  exact hh

theorem leafletDiskFaces_three (i : I) (b : IrredBlock V)
    (P : CleanLabelledPatchK K b.sphere (fun v => lab (i,v))) :
    3≤(leafletDiskFaces i lab P).card := by
  have h := leafletDiskFaces_card lab i b P
  have hv := block_vertices_ge_four b
  omega

#print axioms leafletDiskFaces_disjoint
#print axioms leafletDiskFaces_three
end
end RandomThresholds.PlanarEnumeration.QuotientClean
