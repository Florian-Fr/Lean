import RandomThresholds.PlanarEnumerationMarks
import RandomThresholds.PlanarEnumerationRigid
import TopComb.TriangulatedSurfaces.Numbers
import TopComb.FaceNumbers.CohenMacaulay
import TopComb.AlgebraicShifting.BjornerKalai

/-! Exact local alphabet: each irreducible block has positive vertex excess
and precisely twice its excess plus one nonroot triangular exits. -/

namespace RandomThresholds.PlanarEnumeration

open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb TopComb.TriangulatedSurfaces TopComb.FaceNumbers RandomThresholds.Pruning

variable {V : Type} [LinearOrder V]

section
variable [Finite V]

noncomputable def IrredBlock.exits (b : IrredBlock V) : Set (Finset V) :=
  {f | f∈b.sphere ∧ f.card=3 ∧ f≠b.root}

/-- A sphere with one triangular face necessarily has at least four vertices. -/
theorem block_vertices_ge_four (b : IrredBlock V) : 4 ≤ b.sphere.vertices.ncard := by
  classical
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < b.root.card by rw [b.root_card]; decide)
  let r := b.root.erase v
  have hr : r.card=2 := by rw [show r = b.root.erase v from rfl,card_erase_of_mem hv,b.root_card]
  have hrsub : r ⊆ b.root := erase_subset _ _
  have hrmem : r ∈ b.sphere := (b.sphere.isRelLowerSet_faces b.root_mem).2 hrsub (card_pos.mp (by omega))
  obtain ⟨F,G,hne,hinc⟩ := all_sphere_edges b.sphere_isSphere hrmem hr
  have hrootinc : b.root ∈ b.sphere.incidentFacets 2 r :=
    mem_incidentFacets_iff.mpr ⟨b.root_mem,hrsub,b.root_card⟩
  have hchoice : ∃ Q ∈ b.sphere.incidentFacets 2 r, Q≠b.root := by
    rw [hinc] at hrootinc ⊢
    rcases Set.mem_insert_iff.mp hrootinc with he | he
    · exact ⟨G,by simp,fun hh => hne (he.symm.trans hh.symm)⟩
    · have he' := Set.mem_singleton_iff.mp he
      exact ⟨F,by simp,fun hh => hne (hh.trans he')⟩
  obtain ⟨Q,hQ,hQne⟩ := hchoice
  obtain ⟨hQm,_,hQc⟩ := mem_incidentFacets_iff.mp hQ
  have hnot : ¬ Q ⊆ b.root := fun hs => hQne (eq_of_subset_of_card_le hs (by rw [hQc,b.root_card]))
  obtain ⟨w,hwQ,hwn⟩ := Finset.not_subset.mp hnot
  have hsub : (↑(insert w b.root) : Set V) ⊆ b.sphere.vertices := by
    intro x hx
    rw [Finset.mem_coe,Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact mem_vertices_of_mem hQm hwQ
    · exact mem_vertices_of_mem b.root_mem hx
  have hl := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset,card_insert_of_notMem hwn,b.root_card] at hl
  exact hl

theorem block_weight_positive (b : IrredBlock V) : 1 ≤ b.weight := by
  unfold IrredBlock.weight
  have h := block_vertices_ge_four b
  omega

theorem block_faceCount_two (b : IrredBlock V) :
    b.sphere.faceCount 2 = 2*b.sphere.vertices.ncard - 4 := by
  have ht : IsTriangulatedSurface b.sphere := by
    apply isTriangulatedSurface_iff.mpr
    refine ⟨Set.toFinite _,b.sphere_isSphere.isClosedWeakPseudomanifold,?_⟩
    intro v hv
    have hl : (link b.sphere {v}).IsCombinatorialSphere 1 := by
      simpa using b.sphere_isSphere.link_isCombinatorialSphere hv (by simp)
    exact TopComb.Pseudomanifold.IsCombinatorialSphere.isConnectedComplex (by decide) hl
  have he : b.sphere.eulerChar = 2 := by
    rw [PaperLib.PreAbstractSimplicialComplex.IsCombinatorialSphere.eulerChar_eq b.sphere_isSphere]
    norm_num
  have hv : b.sphere.faceCount 0 = b.sphere.vertices.ncard := by
    rw [← card_vertices_eq_faceCount_zero]
    rfl
  have hF := ht.faceCount_two_eq
  rw [hv,he] at hF
  omega

omit [Finite V] in theorem block_triangle_ncard (b : IrredBlock V) :
    ({f : Finset V | f∈b.sphere ∧ f.card=3} : Set (Finset V)).ncard = b.sphere.faceCount 2 := by
  rw [AlgebraicShifting.faceCount_eq_ncard_faces]
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq,SetChain.faces,mem_augFaces]
  constructor
  · exact fun h => ⟨Or.inr h.1,h.2⟩
  · rintro ⟨he | hm,hc⟩
    · simp [he] at hc
    · exact ⟨hm,hc⟩

/-- Exactly 2k+1 valid exit slots for a block of vertex excess k. -/
theorem block_exit_card (b : IrredBlock V) :
    b.exits.ncard = 2*b.weight+1 := by
  classical
  let Fs : Set (Finset V) := {f | f∈b.sphere ∧ f.card=3}
  have hs : ({b.root} : Set (Finset V)) ⊆ Fs := by
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact ⟨b.root_mem,b.root_card⟩
  have he : b.exits = Fs \ {b.root} := by ext f; simp [IrredBlock.exits,Fs,and_assoc]
  rw [he,Set.ncard_sdiff hs,Set.ncard_singleton,show Fs.ncard = b.sphere.faceCount 2 from block_triangle_ncard b,
    block_faceCount_two,IrredBlock.weight]
  have h := block_vertices_ge_four b
  omega

#print axioms block_weight_positive
#print axioms block_exit_card



/-- Each block contributes its nonroot vertices, in a deterministic order. -/
noncomputable def IrredBlock.introduced (b : IrredBlock V) : List V := by
  classical
  exact ((Set.toFinite b.sphere.vertices).toFinset \ b.root).sort (· ≤ ·)

theorem mem_introduced_iff {b : IrredBlock V} {v : V} :
    v ∈ b.introduced ↔ v ∈ b.sphere.vertices ∧ v ∉ b.root := by
  classical
  simp [IrredBlock.introduced]

theorem introduced_length (b : IrredBlock V) : b.introduced.length = b.weight := by
  classical
  have hsub : b.root ⊆ (Set.toFinite b.sphere.vertices).toFinset := by
    intro v hv
    rw [Set.Finite.mem_toFinset]
    exact mem_vertices_of_mem b.root_mem hv
  unfold IrredBlock.introduced IrredBlock.weight
  rw [Finset.length_sort,Finset.card_sdiff_of_subset hsub,b.root_card,
    ← Set.ncard_eq_toFinset_card]

mutual

noncomputable def treeIntroduced : BlockTree V → List V
  | .node b _ ch => b.introduced ++ forestIntroduced ch
noncomputable def forestIntroduced : BlockForest V → List V
  | .nil => []
  | .cons _ T ch => treeIntroduced T ++ forestIntroduced ch

end

mutual

theorem treeIntroduced_length (T : BlockTree V) :
    (treeIntroduced T).length = T.totalSize IrredBlock.weight := by
  cases T with
  | node b m ch => simp [treeIntroduced,SepTree.totalSize,introduced_length,forestIntroduced_length]
theorem forestIntroduced_length (ch : BlockForest V) :
    (forestIntroduced ch).length = ch.totalSize IrredBlock.weight := by
  cases ch with
  | nil => rfl
  | cons x T ch => simp [forestIntroduced,SepForest.totalSize,treeIntroduced_length,forestIntroduced_length]

end

mutual

def treeHasVertex (v : V) : BlockTree V → Prop
  | .node b _ ch => v ∈ b.sphere.vertices ∨ forestHasVertex v ch
def forestHasVertex (v : V) : BlockForest V → Prop
  | .nil => False
  | .cons _ T ch => treeHasVertex v T ∨ forestHasVertex v ch

end

mutual

theorem treeHasVertex_iff (v : V) (T : BlockTree V) (hT : ValidTree T) :
    treeHasVertex v T ↔ v ∈ treeRoot T ∨ v ∈ treeIntroduced T := by
  cases T with
  | node b m ch =>
    have hf := forestHasVertex_split v b ch hT
    change (v∈b.sphere.vertices ∨ forestHasVertex v ch) ↔
      v∈b.root ∨ v∈b.introduced ++ forestIntroduced ch
    rw [List.mem_append,mem_introduced_iff]
    constructor
    · rintro (hb | hf')
      · by_cases hv : v ∈ b.root
        · exact Or.inl hv
        · exact Or.inr (Or.inl ⟨hb,hv⟩)
      · rcases hf.1 hf' with hb | hfc
        · by_cases hv : v∈ b.root
          · exact Or.inl hv
          · exact Or.inr (Or.inl ⟨hb,hv⟩)
        · exact Or.inr (Or.inr hfc)
    · rintro (hr | ⟨hv,_⟩ | hc)
      · exact Or.inl (mem_vertices_of_mem b.root_mem hr)
      · exact Or.inl hv
      · exact Or.inr (hf.2 hc)

theorem forestHasVertex_split (v : V) (b : IrredBlock V) (ch : BlockForest V)
    (h : ValidForest b ch) :
    (forestHasVertex v ch → (v ∈ b.sphere.vertices ∨ v ∈ forestIntroduced ch)) ∧
      (v ∈ forestIntroduced ch → forestHasVertex v ch) := by
  cases ch with
  | nil => simp [forestHasVertex,forestIntroduced]
  | cons x T ch =>
    change x∈b.sphere ∧ x.card=3 ∧ x≠b.root ∧ treeRoot T=x ∧
      ValidTree T ∧ ValidForest b ch at h
    obtain ⟨hx,_,_,hr,hvt,hvc⟩ := h
    have ht := treeHasVertex_iff v T hvt
    have hc := forestHasVertex_split v b ch hvc
    change ((treeHasVertex v T ∨ forestHasVertex v ch) →
      v∈b.sphere.vertices ∨ v∈treeIntroduced T ++ forestIntroduced ch) ∧
      ((v∈treeIntroduced T ++ forestIntroduced ch) →
        treeHasVertex v T ∨ forestHasVertex v ch)
    rw [List.mem_append]
    constructor
    · rintro (ht' | hc')
      · rcases ht.mp ht' with hroot | hnew
        · rw [hr] at hroot
          exact Or.inl (mem_vertices_of_mem hx hroot)
        · exact Or.inr (Or.inl hnew)
      · rcases hc.1 hc' with hv | hnew
        · exact Or.inl hv
        · exact Or.inr (Or.inr hnew)
    · rintro (ht' | hc')
      · exact Or.inl (ht.mpr (Or.inr ht'))
      · exact Or.inr (hc.2 hc')

end

end

mutual

theorem facetCount_pos_hasVertex (f : Finset V) (v : V) (hv : v∈f)
    (T : BlockTree V) (h : 0 < treeFacetCount f T) : treeHasVertex v T := by
  classical
  cases T with
  | node b m ch =>
    change 0 < faceIndicator b.sphere f + forestFacetCount f ch at h
    change v∈b.sphere.vertices ∨ forestHasVertex v ch
    by_cases hb : f∈b.sphere ∧ f.card=3
    · exact Or.inl (mem_vertices_of_mem hb.1 hv)
    · have hzero : faceIndicator b.sphere f=0 := by simp [faceIndicator,hb]
      exact Or.inr (forest_facetCount_pos_hasVertex f v hv ch (by omega))
theorem forest_facetCount_pos_hasVertex (f : Finset V) (v : V) (hv : v∈f)
    (ch : BlockForest V) (h : 0 < forestFacetCount f ch) : forestHasVertex v ch := by
  cases ch with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons x T ch =>
    change 0 < treeFacetCount f T + forestFacetCount f ch at h
    change treeHasVertex v T ∨ forestHasVertex v ch
    by_cases ht : 0 < treeFacetCount f T
    · exact Or.inl (facetCount_pos_hasVertex f v hv T ht)
    · exact Or.inr (forest_facetCount_pos_hasVertex f v hv ch (by omega))

end

mutual

theorem treeHasVertex_witness (v : V) (T : BlockTree V) (h : treeHasVertex v T) :
    ∃ f, f.card=3 ∧ v∈f ∧ 0 < treeFacetCount f T := by
  classical
  cases T with
  | node b m ch =>
    change v∈b.sphere.vertices ∨ forestHasVertex v ch at h
    rcases h with hv | hv
    · obtain ⟨f,hf,hsub,hc⟩ := b.sphere_isSphere.isPure.exists_coface hv
      refine ⟨f,hc,singleton_subset_iff.mp hsub,?_⟩
      have hi : faceIndicator b.sphere f=1 := by simp [faceIndicator,hf,hc]
      change 0 < faceIndicator b.sphere f + forestFacetCount f ch
      omega
    · obtain ⟨f,hc,hv,hp⟩ := forestHasVertex_witness v ch hv
      refine ⟨f,hc,hv,?_⟩
      change 0 < faceIndicator b.sphere f + forestFacetCount f ch
      omega

theorem forestHasVertex_witness (v : V) (ch : BlockForest V) (h : forestHasVertex v ch) :
    ∃ f, f.card=3 ∧ v∈f ∧ 0 < forestFacetCount f ch := by
  cases ch with
  | nil => exact False.elim h
  | cons x T ch =>
    change treeHasVertex v T ∨ forestHasVertex v ch at h
    rcases h with h | h
    · obtain ⟨f,hc,hv,hp⟩ := treeHasVertex_witness v T h
      exact ⟨f,hc,hv,by change 0 < treeFacetCount f T + forestFacetCount f ch; omega⟩
    · obtain ⟨f,hc,hv,hp⟩ := forestHasVertex_witness v ch h
      exact ⟨f,hc,hv,by change 0 < treeFacetCount f T + forestFacetCount f ch; omega⟩

end

/-- The union of all block vertex sets is exactly the original sphere's
vertex set. No unobserved vertex labels enter the decomposition. -/
theorem represented_vertices {S : PC V} (hS : S.IsCombinatorialSphere 2)
    {r : Finset V} {T : BlockTree V} (h : Represents S r T) (v : V) :
    treeHasVertex v T ↔ v∈S.vertices := by
  classical
  constructor
  · intro hv
    obtain ⟨f,hc,hvf,hp⟩ := treeHasVertex_witness v T hv
    rw [h.facets] at hp
    by_cases hf : f∈S
    · exact mem_vertices_of_mem hf hvf
    · have hmiss : MissingTriangle S f := by
        by_contra hn
        simp [faceIndicator,missingIndicator,hf,hn] at hp
      exact singleton_in_missing_boundary hmiss hvf
  · intro hv
    obtain ⟨f,hf,hsub,hc⟩ := hS.isPure.exists_coface hv
    apply facetCount_pos_hasVertex f v (singleton_subset_iff.mp hsub)
    rw [h.facets]
    simp [faceIndicator,hf,hc]

section
variable [Finite V]

/-- List of all vertices, with the root vertices first, and thereafter the
nonroot vertices introduced by each block. -/
noncomputable def introducedWithRoot (T : BlockTree V) : List V :=
  (treeRoot T).sort (· ≤ ·) ++ treeIntroduced T

theorem represented_introduction_cover {S : PC V} (hS : S.IsCombinatorialSphere 2)
    {r : Finset V} {T : BlockTree V} (h : Represents S r T) (v : V) :
    v ∈ introducedWithRoot T ↔ v∈S.vertices := by
  rw [introducedWithRoot,List.mem_append,Finset.mem_sort,
    ← treeHasVertex_iff v T h.valid,represented_vertices hS h]

/-- The introduced list is injective: no new vertex outside a block's
incoming root is shared with another block. This is the exact combinatorial
label ledger needed to unlabel rooted maps and reconstruct from shape. -/
theorem represented_introduction_nodup {S : PC V} (hS : S.IsCombinatorialSphere 2)
    {r : Finset V} (hr : r∈S) (hc : r.card=3) {T : BlockTree V}
    (h : Represents S r T) : (introducedWithRoot T).Nodup := by
  classical
  have he : (introducedWithRoot T).toFinset = (Set.toFinite S.vertices).toFinset := by
    ext v
    rw [List.mem_toFinset,Set.Finite.mem_toFinset,represented_introduction_cover hS h]
  have hsub : (↑r : Set V) ⊆ S.vertices := fun v hv => mem_vertices_of_mem hr hv
  have h3 := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset,hc] at h3
  have hlen : (introducedWithRoot T).length = S.vertices.ncard := by
    rw [introducedWithRoot,List.length_append,Finset.length_sort,h.root,hc,
      treeIntroduced_length,h.size]
    omega
  apply List.nodup_iff_length_dedup_eq.mpr
  rw [← List.card_toFinset,he,← Set.ncard_eq_toFinset_card,hlen]

#print axioms represented_introduction_cover
#print axioms represented_introduction_nodup

end

end RandomThresholds.PlanarEnumeration
