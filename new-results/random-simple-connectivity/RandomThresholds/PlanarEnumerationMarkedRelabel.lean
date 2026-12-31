import RandomThresholds.PlanarEnumerationProtectedMarks
import RandomThresholds.PlanarEnumerationFamilyRelabel
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex RandomThresholds.Pruning
open RandomThresholds.IrredAmbientStability
variable {V : Type} [LinearOrder V] [Finite V]

def mapBlock (e : Equiv.Perm V) (b : IrredBlock V) : IrredBlock V :=
  ⟨b.sphere.map e,b.root.map e.toEmbedding,b.sphere_isSphere.map e e.injective,
    mem_map_iff.mpr ⟨b.root,b.root_mem,by rw [Finset.map_eq_image]; rfl⟩,
    by rw [Finset.card_map,b.root_card],irreducible_map b e.toEmbedding⟩

mutual
def mapBlockTree (e : Equiv.Perm V) : BlockTree V→BlockTree V
  | .node b m ch => .node (mapBlock e b) m (mapBlockForest e ch)
def mapBlockForest (e : Equiv.Perm V) : BlockForest V→BlockForest V
  | .nil => .nil
  | .cons x T ch => .cons (x.map e.toEmbedding) (mapBlockTree e T) (mapBlockForest e ch)
end

theorem mapBlockTree_root (e : Equiv.Perm V) (T : BlockTree V) :
    treeRoot (mapBlockTree e T)=(treeRoot T).map e.toEmbedding := by cases T; rfl

mutual
theorem mapBlockTree_valid (e : Equiv.Perm V) (T : BlockTree V) (h : ValidTree T) :
    ValidTree (mapBlockTree e T) := by
  cases T with
  | node b m ch => exact mapBlockForest_valid e b ch h
theorem mapBlockForest_valid (e : Equiv.Perm V) (b : IrredBlock V) (ch : BlockForest V)
    (h : ValidForest b ch) : ValidForest (mapBlock e b) (mapBlockForest e ch) := by
  cases ch with
  | nil => trivial
  | cons x T ch =>
    exact ⟨mem_map_iff.mpr ⟨x,h.1,by rw [Finset.map_eq_image,Equiv.coe_toEmbedding]⟩,
      by rw [Finset.card_map]; exact h.2.1,
      fun he => h.2.2.1 (Finset.map_injective _ he),
      (mapBlockTree_root e T).trans (congrArg (Finset.map e.toEmbedding) h.2.2.2.1),
      mapBlockTree_valid e T h.2.2.2.2.1,mapBlockForest_valid e b ch h.2.2.2.2.2⟩
end

theorem mapBlock_weight (e : Equiv.Perm V) (b : IrredBlock V) : (mapBlock e b).weight=b.weight := by
  unfold IrredBlock.weight
  change ((b.sphere.map e).vertices.ncard-3)=_
  rw [mapped_vertices,Set.ncard_image_of_injective _ e.injective]

mutual
theorem mapBlockTree_counts (e : Equiv.Perm V) (T : BlockTree V) (f : Finset V) :
    (mapBlockTree e T).totalSize IrredBlock.weight=T.totalSize IrredBlock.weight ∧
      treeFacetCount (f.map e.toEmbedding) (mapBlockTree e T)=treeFacetCount f T ∧
      treeExitCount (f.map e.toEmbedding) (mapBlockTree e T)=treeExitCount f T := by
  cases T with
  | node b m ch =>
    obtain ⟨hs,hf,he⟩ := mapBlockForest_counts e ch f
    simp only [mapBlockTree,SepTree.totalSize,treeFacetCount,treeExitCount,mapBlock_weight,hs,hf,he]
    change _ ∧ faceIndicator (b.sphere.map e) (f.map e.toEmbedding) + _ = _ ∧ _
    rw [faceIndicator_map]
    simp
theorem mapBlockForest_counts (e : Equiv.Perm V) (ch : BlockForest V) (f : Finset V) :
    (mapBlockForest e ch).totalSize IrredBlock.weight=ch.totalSize IrredBlock.weight ∧
      forestFacetCount (f.map e.toEmbedding) (mapBlockForest e ch)=forestFacetCount f ch ∧
      forestExitCount (f.map e.toEmbedding) (mapBlockForest e ch)=forestExitCount f ch := by
  cases ch with
  | nil => simp [mapBlockForest,SepForest.totalSize,forestFacetCount,forestExitCount]
  | cons x T ch =>
    obtain ⟨hs,hf,he⟩ := mapBlockTree_counts e T f
    obtain ⟨hs',hf',he'⟩ := mapBlockForest_counts e ch f
    have hh : f.map e.toEmbedding=x.map e.toEmbedding ↔ f=x :=
      ⟨fun h => Finset.map_injective _ h,fun h => congrArg _ h⟩
    simp [mapBlockForest,SepForest.totalSize,forestFacetCount,forestExitCount,hs,hf,he,hs',hf',he',hh]
end

theorem mapBlockTree_represents (e : Equiv.Perm V) {S : PC V} {r : Finset V}
    {T : BlockTree V} (h : Represents S r T) :
    Represents (S.map e) (r.map e.toEmbedding) (mapBlockTree e T) := by
  classical
  refine ⟨(mapBlockTree_root e T).trans (congrArg _ h.root),mapBlockTree_valid e T h.valid,?_,?_,?_⟩
  · rw [(mapBlockTree_counts e T r).1,h.size,mapped_vertices,Set.ncard_image_of_injective _ e.injective]
  · intro f
    let g := f.map e.symm.toEmbedding
    have hg : g.map e.toEmbedding=f := by simp [g,Finset.map_map]
    rw [← hg,(mapBlockTree_counts e T g).2.1,faceIndicator_map,h.facets]
    unfold missingIndicator
    have hh : MissingTriangle (S.map e) (g.map e.toEmbedding) ↔ MissingTriangle S g := reflected_missing S e.toEmbedding g
    rw [hh]
  · intro f
    let g := f.map e.symm.toEmbedding
    have hg : g.map e.toEmbedding=f := by simp [g,Finset.map_map]
    rw [← hg,(mapBlockTree_counts e T g).2.2,h.exits]
    unfold missingIndicator
    have hh : MissingTriangle (S.map e) (g.map e.toEmbedding) ↔ MissingTriangle S g := reflected_missing S e.toEmbedding g
    rw [hh]

def mapMarks (e : Equiv.Perm V) (M : Finset (Finset V)) : Finset (Finset V) :=
  M.map ⟨Finset.map e.toEmbedding,Finset.map_injective _⟩

mutual
theorem mapBlockTree_leavesHit (e : Equiv.Perm V) (M : Finset (Finset V)) (T : BlockTree V)
    (h : LeavesHit M T) : LeavesHit (mapMarks e M) (mapBlockTree e T) := by
  cases T with
  | node b m ch =>
    cases ch with
    | nil =>
      obtain ⟨f,hf,hm,hc⟩ := h
      exact ⟨f.map e.toEmbedding,mem_map.mpr ⟨f,hf,rfl⟩,
        mem_map_iff.mpr ⟨f,hm,by rw [Finset.map_eq_image,Equiv.coe_toEmbedding]⟩,
        (Finset.card_map _).trans hc⟩
    | cons x T ch =>
      exact ⟨mapBlockTree_leavesHit e M T h.1,mapBlockForest_leavesHit e M ch h.2⟩
theorem mapBlockForest_leavesHit (e : Equiv.Perm V) (M : Finset (Finset V)) (ch : BlockForest V)
    (h : ForestLeavesHit M ch) : ForestLeavesHit (mapMarks e M) (mapBlockForest e ch) := by
  cases ch with
  | nil => trivial
  | cons x T ch => exact ⟨mapBlockTree_leavesHit e M T h.1,mapBlockForest_leavesHit e M ch h.2⟩
end

#print axioms mapBlockTree_represents
#print axioms mapBlockTree_leavesHit

/-- The actual marked representative condition is independent of the
choice of quotient representative. -/
noncomputable def markedClass_of_ordered (A : OrderedSphere V) (J : ℕ)
    (T : BlockTree V) (M : Finset (Finset V))
    (h : Represents A.rooted.sphere A.rooted.root T)
    (hOrig : ∀ f∈M, f∈A.rooted.sphere ∧ f.card=3)
    (hbudget : M.card≤J) (hmark : LeavesHit M T) : MarkedClass V J := by
  let C : RootedSphereClass V := ⟦A⟧
  have hEq : (⟦A⟧ : RootedSphereClass V)=⟦C.out⟧ := (Quotient.out_eq C).symm
  refine ⟨C,?_⟩
  obtain ⟨e,he,ho⟩ := Quotient.exact hEq
  have hr : A.rooted.root.map e.toEmbedding=C.out.rooted.root := by
    rw [← A.order_set,← C.out.order_set,← ho]
    ext x
    simp [List.mem_toFinset,List.mem_map]
    exact ⟨fun h => ⟨e.symm x,h,e.apply_symm_apply x⟩,fun ⟨a,ha,he⟩ => by rwa [← he,e.symm_apply_apply]⟩
  refine ⟨⟨mapBlockTree e T,mapMarks e M,?_,?_,?_,mapBlockTree_leavesHit e M T hmark⟩⟩
  · exact he ▸ hr ▸ mapBlockTree_represents e h
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := mem_map.mp hf
    obtain ⟨hm,hc⟩ := hOrig g hg
    refine ⟨?_,by simpa [mapMarks] using hc⟩
    rw [← he]
    exact mem_map_iff.mpr ⟨g,hm,by change g.image e=g.map e.toEmbedding; rw [Finset.map_eq_image]; rfl⟩
  · exact (Finset.card_map _).le.trans hbudget

#print axioms markedClass_of_ordered
end RandomThresholds.PlanarEnumeration
