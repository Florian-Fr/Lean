import RandomThresholds.PlanarEnumerationMarkedRelabel

namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex RandomThresholds.Pruning
open RandomThresholds.IrredAmbientStability
variable {U V : Type} [LinearOrder U] [LinearOrder V] [Finite U]

omit [LinearOrder U] [Finite U] in theorem faceIndicator_embedding (K : PC U) (e : U ↪ V) (f : Finset U) :
    faceIndicator (K.map e) (f.map e)=faceIndicator K f := by
  classical
  unfold faceIndicator
  rw [Finset.map_eq_image,Finset.card_image_of_injective _ e.injective,image_mem_map_iff e.injective]

def embedBlock (e : U ↪ V) (b : IrredBlock U) : IrredBlock V :=
  ⟨b.sphere.map e,b.root.map e,b.sphere_isSphere.map e e.injective,
    mem_map_iff.mpr ⟨b.root,b.root_mem,by rw [Finset.map_eq_image]⟩,
    by rw [Finset.card_map,b.root_card],irreducible_map b e⟩

mutual
def embedBlockTree (e : U ↪ V) : BlockTree U→BlockTree V
  | .node b m ch => .node (embedBlock e b) m (embedBlockForest e ch)
def embedBlockForest (e : U ↪ V) : BlockForest U→BlockForest V
  | .nil => .nil
  | .cons x T ch => .cons (x.map e) (embedBlockTree e T) (embedBlockForest e ch)
end

theorem embedBlockTree_root (e : U ↪ V) (T : BlockTree U) :
    treeRoot (embedBlockTree e T)=(treeRoot T).map e := by cases T; rfl

mutual
theorem embedBlockTree_valid (e : U ↪ V) (T : BlockTree U) (h : ValidTree T) :
    ValidTree (embedBlockTree e T) := by
  cases T with
  | node b m ch => exact embedBlockForest_valid e b ch h
theorem embedBlockForest_valid (e : U ↪ V) (b : IrredBlock U) (ch : BlockForest U)
    (h : ValidForest b ch) : ValidForest (embedBlock e b) (embedBlockForest e ch) := by
  cases ch with
  | nil => trivial
  | cons x T ch =>
    exact ⟨mem_map_iff.mpr ⟨x,h.1,by rw [Finset.map_eq_image]⟩,
      by rw [Finset.card_map]; exact h.2.1,
      fun he => h.2.2.1 (Finset.map_injective _ he),
      (embedBlockTree_root e T).trans (congrArg (Finset.map e) h.2.2.2.1),
      embedBlockTree_valid e T h.2.2.2.2.1,embedBlockForest_valid e b ch h.2.2.2.2.2⟩
end

theorem embedBlock_weight (e : U ↪ V) (b : IrredBlock U) : (embedBlock e b).weight=b.weight := by
  unfold IrredBlock.weight
  change ((b.sphere.map e).vertices.ncard-3)=_
  rw [mapped_vertices,Set.ncard_image_of_injective _ e.injective]

mutual
theorem embedBlockTree_counts (e : U ↪ V) (T : BlockTree U) (f : Finset U) :
    (embedBlockTree e T).totalSize IrredBlock.weight=T.totalSize IrredBlock.weight ∧
      treeFacetCount (f.map e) (embedBlockTree e T)=treeFacetCount f T ∧
      treeExitCount (f.map e) (embedBlockTree e T)=treeExitCount f T := by
  cases T with
  | node b m ch =>
    obtain ⟨hs,hf,he⟩ := embedBlockForest_counts e ch f
    simp only [embedBlockTree,SepTree.totalSize,treeFacetCount,treeExitCount,embedBlock_weight,hs,hf,he]
    change _ ∧ faceIndicator (b.sphere.map e) (f.map e) + _ = _ ∧ _
    rw [faceIndicator_embedding]
    simp
theorem embedBlockForest_counts (e : U ↪ V) (ch : BlockForest U) (f : Finset U) :
    (embedBlockForest e ch).totalSize IrredBlock.weight=ch.totalSize IrredBlock.weight ∧
      forestFacetCount (f.map e) (embedBlockForest e ch)=forestFacetCount f ch ∧
      forestExitCount (f.map e) (embedBlockForest e ch)=forestExitCount f ch := by
  cases ch with
  | nil => simp [embedBlockForest,SepForest.totalSize,forestFacetCount,forestExitCount]
  | cons x T ch =>
    obtain ⟨hs,hf,he⟩ := embedBlockTree_counts e T f
    obtain ⟨hs',hf',he'⟩ := embedBlockForest_counts e ch f
    have hh : f.map e=x.map e ↔ f=x :=
      ⟨fun h => Finset.map_injective _ h,fun h => congrArg _ h⟩
    simp [embedBlockForest,SepForest.totalSize,forestFacetCount,forestExitCount,hs,hf,he,hs',hf',he',hh]
end



mutual
theorem embedBlockTree_vertices (e : U ↪ V) (T : BlockTree U) (v : V)
    (h : treeHasVertex v (embedBlockTree e T)) : v∈Set.range e := by
  cases T with
  | node b m ch =>
    rcases h with h|h
    · change v∈(b.sphere.map e).vertices at h
      rw [mapped_vertices] at h
      obtain ⟨u,_,he⟩ := h
      exact ⟨u,he⟩
    · exact embedBlockForest_vertices e ch v h
theorem embedBlockForest_vertices (e : U ↪ V) (ch : BlockForest U) (v : V)
    (h : forestHasVertex v (embedBlockForest e ch)) : v∈Set.range e := by
  cases ch with
  | nil => contradiction
  | cons x t ch =>
    exact h.elim (embedBlockTree_vertices e t v) (embedBlockForest_vertices e ch v)
end


omit [LinearOrder U] [Finite U] in
/-- For a triangle outside the image of an embedded vertex set, no
sphere face or missing triangle can use that triangle. -/
theorem outside_image_indicators (e : U↪V) (K : PC U) (f : Finset V)
    (v : V) (hv : v∈f) (hn : v∉Set.range e) :
    faceIndicator (K.map e) f=0 ∧ missingIndicator (K.map e) f=0 := by
  classical
  have hF : f∉K.map e := by
    intro h
    have hm := mem_vertices_of_mem h hv
    rw [mapped_vertices] at hm
    obtain ⟨u,_,he⟩ := hm
    exact hn ⟨u,he⟩
  have hM : ¬MissingTriangle (K.map e) f := by
    intro h
    have hs : ({v}:Finset V) ∈ simplexBoundary f := by
      refine mem_simplexBoundary.mpr ⟨by simp,Finset.ssubset_iff_subset_ne.mpr
        ⟨singleton_subset_iff.mpr hv,fun he => by have hh := h.1; rw [← he] at hh; simp at hh⟩⟩
    have hm := h.2.1 hs
    obtain ⟨u,_,he⟩ := singleton_mem_map_iff.mp hm
    exact hn ⟨u,he⟩
  simp [faceIndicator,missingIndicator,hF,hM]

/-- Embedding a represented actual marked sphere in a larger ambient
finite label set preserves its entire actual separator representation. -/
theorem embedBlockTree_represents (e : U↪V) {S : PC U} {r : Finset U}
    {T : BlockTree U} (h : Represents S r T) :
    Represents (S.map e) (r.map e) (embedBlockTree e T) := by
  classical
  refine ⟨(embedBlockTree_root e T).trans (congrArg _ h.root),embedBlockTree_valid e T h.valid,?_,?_,?_⟩
  · rw [(embedBlockTree_counts e T r).1,h.size,mapped_vertices,Set.ncard_image_of_injective _ e.injective]
  · intro f
    let : Fintype U := Fintype.ofFinite U
    by_cases hs : f⊆univ.image e
    · obtain ⟨g,hg⟩ := subset_univ_image_iff.mp hs
      have hg' : g.map e=f := by rwa [Finset.map_eq_image]
      rw [← hg',(embedBlockTree_counts e T g).2.1,faceIndicator_embedding,h.facets]
      unfold missingIndicator
      rw [reflected_missing S e g]
    · obtain ⟨v,hv,hvn⟩ := not_subset.mp hs
      have hn : v∉Set.range e := by simpa using hvn
      have hzero : treeFacetCount f (embedBlockTree e T)=0 := by
        by_contra hne
        exact hn (embedBlockTree_vertices e T v (facetCount_pos_hasVertex f v hv _ (Nat.pos_of_ne_zero hne)))
      obtain ⟨hF,hM⟩ := outside_image_indicators e S f v hv hn
      simp [hzero,hF,hM]
  · intro f
    let : Fintype U := Fintype.ofFinite U
    by_cases hs : f⊆univ.image e
    · obtain ⟨g,hg⟩ := subset_univ_image_iff.mp hs
      have hg' : g.map e=f := by rwa [Finset.map_eq_image]
      rw [← hg',(embedBlockTree_counts e T g).2.2,h.exits]
      unfold missingIndicator
      rw [reflected_missing S e g]
    · obtain ⟨v,hv,hvn⟩ := not_subset.mp hs
      have hn : v∉Set.range e := by simpa using hvn
      have hzero : treeExitCount f (embedBlockTree e T)=0 := by
        by_contra hne
        exact hn (embedBlockTree_vertices e T v (exit_vertex_tree f _ (embedBlockTree_valid e T h.valid)
          (Nat.pos_of_ne_zero hne) v hv))
      rw [hzero,(outside_image_indicators e S f v hv hn).2]

#print axioms embedBlockTree_represents

noncomputable def pullbackMarks (e : U↪V) (M : Finset (Finset V)) : Finset (Finset U) := by
  classical
  let : Fintype U := Fintype.ofFinite U
  exact Finset.univ.filter (fun f => f.map e∈M)

omit [LinearOrder U] in theorem mem_pullbackMarks (e : U↪V) (M : Finset (Finset V)) (f : Finset U) :
    f∈pullbackMarks e M ↔ f.map e∈M := by
  classical
  simp [pullbackMarks]

omit [LinearOrder U] in theorem pullbackMarks_card (e : U↪V) (M : Finset (Finset V)) :
    (pullbackMarks e M).card≤M.card := by
  let emb : Finset U↪Finset V := ⟨Finset.map e,Finset.map_injective _⟩
  have hs : (pullbackMarks e M).map emb⊆M := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_map.mp hf
    exact (mem_pullbackMarks e M g).mp hg
  have hh := card_le_card hs
  rwa [card_map] at hh

mutual
theorem embedBlockTree_leavesHit_reflect (e : U↪V) (M : Finset (Finset V)) (T : BlockTree U)
    (h : LeavesHit M (embedBlockTree e T)) : LeavesHit (pullbackMarks e M) T := by
  cases T with
  | node b m ch =>
    cases ch with
    | nil =>
      obtain ⟨f,hf,hm,hc⟩ := h
      have hm' : f∈b.sphere.map e := hm
      obtain ⟨g,hg,he⟩ := mem_map_iff.mp hm'
      have he' : g.map e=f := by rwa [Finset.map_eq_image]
      refine ⟨g,(mem_pullbackMarks e M g).mpr (he'.symm ▸ hf),hg,?_⟩
      rw [← card_map e,he',hc]
    | cons x T ch =>
      exact ⟨embedBlockTree_leavesHit_reflect e M T h.1,embedBlockForest_leavesHit_reflect e M ch h.2⟩
theorem embedBlockForest_leavesHit_reflect (e : U↪V) (M : Finset (Finset V)) (ch : BlockForest U)
    (h : ForestLeavesHit M (embedBlockForest e ch)) : ForestLeavesHit (pullbackMarks e M) ch := by
  cases ch with
  | nil => trivial
  | cons x T ch => exact ⟨embedBlockTree_leavesHit_reflect e M T h.1,embedBlockForest_leavesHit_reflect e M ch h.2⟩
end

/-- Restrict the actual marked sheet to its full vertex support. The
quotient catalogue entry represents this sphere exactly under the
given embedding, and uses no more marks than the original chart. -/
theorem markedClass_restrict_support (e : U↪V) (S : RootedSphere V)
    (hRange : S.sphere.vertices=Set.range e)
    (M : Finset (Finset V)) (hOrig : ∀ f∈M, f∈S.sphere ∧ f.card=3)
    (hmarked : ∀ r T, Represents S.sphere r T → LeavesHit M T) :
    ∃ A : OrderedSphere U, A.rooted.sphere.map e=S.sphere ∧
      A.rooted.root.map e=S.root ∧
      ∃ C : MarkedClass U M.card, C.val=⟦A⟧ := by
  classical
  let : Fintype U := Fintype.ofFinite U
  let K := S.sphere.comap e
  have hK : K.map e=S.sphere := map_comap_supported _ e hRange.le
  have hKS : K.IsCombinatorialSphere 2 :=
    (isCombinatorialSphere_map_iff e.injective).mp (hK.symm ▸ S.isSphere)
  have hV : K.vertices=Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    have hmem : e u∈(K.map e).vertices := by rw [hK,hRange]; exact ⟨u,rfl⟩
    rw [mapped_vertices] at hmem
    obtain ⟨v,hv,he⟩ := hmem
    exact e.injective he ▸ hv
  have hroot : S.root⊆univ.image e := by
    intro v hv
    have h := mem_vertices_of_mem S.root_mem hv
    rw [hRange] at h
    obtain ⟨u,rfl⟩ := h
    exact mem_image_of_mem e (mem_univ u)
  obtain ⟨r,hr⟩ := subset_univ_image_iff.mp hroot
  have hr' : r.map e=S.root := by rwa [Finset.map_eq_image]
  have hrm : r∈K := by rw [mem_comap,hr]; exact S.root_mem
  have hrc : r.card=3 := by rw [← card_map e,hr',S.root_card]
  let R : RootedSphere U := ⟨K,r,hKS,hrm,hrc⟩
  let A : OrderedSphere U := ⟨R,r.sort (·≤·),by simp [hrc],by simp [R],hV⟩
  let T := decompose R
  have hT := decompose_represents R
  have hE := embedBlockTree_represents e hT
  change Represents (K.map e) (r.map e) (embedBlockTree e T) at hE
  rw [hK,hr'] at hE
  have hm := embedBlockTree_leavesHit_reflect e M T (hmarked S.root _ hE)
  have hMo : ∀ f∈pullbackMarks e M, f∈K ∧ f.card=3 := by
    intro f hf
    obtain ⟨hF,hC⟩ := hOrig _ ((mem_pullbackMarks e M f).mp hf)
    rw [card_map] at hC
    refine ⟨?_,hC⟩
    rw [mem_comap,← Finset.map_eq_image]
    exact hF
  let C := markedClass_of_ordered A M.card T (pullbackMarks e M) hT hMo (pullbackMarks_card e M) hm
  exact ⟨A,hK,hr',C,rfl⟩

#print axioms markedClass_restrict_support

/-- Every actual marked sheet is represented in the exact finite
unlabelled catalogue at its number of vertices, not at the full
ambient chart size. -/
theorem markedClass_restrict_fin [Finite V] (S : RootedSphere V)
    (M : Finset (Finset V)) (hOrig : ∀ f∈M, f∈S.sphere ∧ f.card=3)
    (hmarked : ∀ r T, Represents S.sphere r T → LeavesHit M T) :
    ∃ e : Fin S.sphere.vertices.ncard ↪ V,
      ∃ C : MarkedClass (Fin S.sphere.vertices.ncard) M.card,
        ∃ p : Equiv.Perm (Fin S.sphere.vertices.ncard),
          ((C.val.out.rooted.sphere.map p).map e)=S.sphere := by
  classical
  let E : Fin S.sphere.vertices.ncard ≃ S.sphere.vertices :=
    (Finite.equivFinOfCardEq (Nat.card_coe_set_eq S.sphere.vertices)).symm
  let e : Fin S.sphere.vertices.ncard ↪ V := E.toEmbedding.trans (Function.Embedding.subtype _)
  have he : S.sphere.vertices=Set.range e := by
    ext v
    constructor
    · intro hv
      obtain ⟨x,hx⟩ := E.surjective ⟨v,hv⟩
      exact ⟨x,congrArg Subtype.val hx⟩
    · rintro ⟨x,rfl⟩
      exact (E x).property
  obtain ⟨A,hA,_,C,hC⟩ := markedClass_restrict_support e S he M hOrig hmarked
  have hq : (⟦C.val.out⟧ : RootedSphereClass _) = ⟦A⟧ := (Quotient.out_eq C.val).trans hC
  obtain ⟨p,hp,_⟩ := Quotient.exact hq
  exact ⟨e,C,p,by rw [hp,hA]⟩

#print axioms markedClass_restrict_fin
end RandomThresholds.PlanarEnumeration
