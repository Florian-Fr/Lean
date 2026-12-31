import RandomThresholds.PlanarEnumerationMarkedActual
import RandomThresholds.PruningSimplicialPatch
import RandomThresholds.ActualLowerModels
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex RandomThresholds.Pruning
variable {n : ℕ} (X : AbstractSimplicialComplex (Fin n))

def originalEdgeSet (e : OriginalEdge X) : Finset (Fin n) := {e.val.1,e.val.2}

theorem originalEdgeSet_card (e : OriginalEdge X) : (originalEdgeSet X e).card=2 := card_pair e.property.1.ne

theorem originalEdgeSet_exists (t : Finset (Fin n)) (ht : t.card=2) (hm : t∈X) :
    ∃ e : OriginalEdge X, originalEdgeSet X e=t := by
  obtain ⟨a,b,hne,rfl⟩ := card_eq_two.mp ht
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨⟨(a,b),h,⟨{a,b},hm,by simp,by simp⟩⟩,rfl⟩
  · exact ⟨⟨(b,a),h,⟨{a,b},hm,by simp,by simp⟩⟩,pair_comm _ _⟩

theorem originalEdgeSet_inj : Function.Injective (originalEdgeSet X) := by
  intro a b h
  have h1 : a.val.1∈originalEdgeSet X b := h ▸ (by simp [originalEdgeSet])
  have h2 : b.val.1∈originalEdgeSet X a := h.symm ▸ (by simp [originalEdgeSet])
  have he : a.val.1=b.val.1 := by
    simp only [originalEdgeSet,mem_insert,mem_singleton] at h1 h2
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2
    all_goals first | assumption | have := a.property.1; have := b.property.1; omega
  have h3 : a.val.2∈originalEdgeSet X b := h ▸ (by simp [originalEdgeSet])
  have h4 : b.val.2∈originalEdgeSet X a := h.symm ▸ (by simp [originalEdgeSet])
  have he' : a.val.2=b.val.2 := by
    simp only [originalEdgeSet,mem_insert,mem_singleton] at h3 h4
    rcases h3 with h3|h3 <;> rcases h4 with h4|h4
    all_goals first | assumption | have := a.property.1; have := b.property.1; omega
  exact Subtype.ext (Prod.ext he he')

theorem originalTriangleSet_exists (t : Finset (Fin n)) (ht : t.card=3) (hm : t∈X) :
    ∃ f : OriginalTriangle X, originalTriangleTest X f=t := by
  obtain ⟨a,b,c,hL,hT,hab,hac,hbc⟩ := triple_sorted ht
  have hsort : [a,b,c].Pairwise (·≤·) := hL ▸ Finset.pairwise_sort _ _
  have hab' : a<b := lt_of_le_of_ne ((List.pairwise_cons.mp hsort).1 b (by simp)) hab
  have hbc' : b<c := lt_of_le_of_ne ((List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 c (by simp)) hbc
  refine ⟨⟨(a,b,c),hab',hbc',⟨t,hm,?_,?_,?_⟩⟩,hT.symm⟩ <;> simp [hT]

theorem originalBoundary_subset (f : OriginalTriangle X) (i : Fin 3) :
    originalEdgeSet X ((originalTriComplex X).boundary f i).1 ⊆ originalTriangleTest X f := by
  fin_cases i <;> simp [originalEdgeSet,originalTriangleTest,originalTriComplex,originalBoundary,insert_subset]

theorem originalBoundary_complete (f : OriginalTriangle X) (e : OriginalEdge X)
    (he : originalEdgeSet X e⊆originalTriangleTest X f) :
    ∃ i : Fin 3,((originalTriComplex X).boundary f i).1=e := by
  rcases triangle_pair_classification (originalEdgeSet_card X e) he with h|h|h
  · exact ⟨0,originalEdgeSet_inj X h.symm⟩
  · exact ⟨2,originalEdgeSet_inj X h.symm⟩
  · exact ⟨1,originalEdgeSet_inj X h.symm⟩

variable {L : Type} [LinearOrder L] [Fintype L] (K : PreAbstractSimplicialComplex L)
variable (lab : L→Fin n) (hinj : Set.InjOn lab K.vertices)
variable (hE : ∀ e∈K,e.card=2 → e.image lab∈X)
variable (hF : ∀ f∈K,f.card=3 → f.image lab∈X)

/-- A genuine labelled sphere's edges and triangles have unique
original simplex identities when their vertex labels are injective. -/
noncomputable def cleanEdge (e : PatchE K) : OriginalEdge X :=
  Classical.choose (originalEdgeSet_exists X (e.val.image lab)
    (by rw [Finset.card_image_of_injOn (fun v hv w hw h => hinj (mem_vertices_of_mem e.property.1 hv) (mem_vertices_of_mem e.property.1 hw) h)]; exact e.property.2)
    (hE e.val e.property.1 e.property.2))

omit [LinearOrder L] [Fintype L] in theorem cleanEdge_spec (e : PatchE K) :
    originalEdgeSet X (cleanEdge X K lab hinj hE e)=e.val.image lab := by
  unfold cleanEdge
  exact Classical.choose_spec (originalEdgeSet_exists X (e.val.image lab)
    (by rw [Finset.card_image_of_injOn (fun v hv w hw h => hinj (mem_vertices_of_mem e.property.1 hv) (mem_vertices_of_mem e.property.1 hw) h)]; exact e.property.2)
    (hE e.val e.property.1 e.property.2))

noncomputable def cleanFace (f : PatchF K) : OriginalTriangle X :=
  Classical.choose (originalTriangleSet_exists X (f.val.image lab)
    (by rw [Finset.card_image_of_injOn (fun v hv w hw h => hinj (mem_vertices_of_mem f.property.1 hv) (mem_vertices_of_mem f.property.1 hw) h)]; exact f.property.2)
    (hF f.val f.property.1 f.property.2))

omit [LinearOrder L] [Fintype L] in theorem cleanFace_spec (f : PatchF K) :
    originalTriangleTest X (cleanFace X K lab hinj hF f)=f.val.image lab := by
  unfold cleanFace
  exact Classical.choose_spec (originalTriangleSet_exists X (f.val.image lab)
    (by rw [Finset.card_image_of_injOn (fun v hv w hw h => hinj (mem_vertices_of_mem f.property.1 hv) (mem_vertices_of_mem f.property.1 hw) h)]; exact f.property.2)
    (hF f.val f.property.1 f.property.2))

omit [LinearOrder L] [Fintype L] in theorem cleanEndpoint_exists (e : PatchE K) (b : Bool) :
    ∃ v : PatchV K, v.val∈e.val ∧
      (originalTriComplex X).endpoint (cleanEdge X K lab hinj hE e) b=lab v.val := by
  let E := cleanEdge X K lab hinj hE e
  have hm : (originalTriComplex X).endpoint E b∈originalEdgeSet X E := by
    cases b <;> simp [originalTriComplex,originalEndpoint,originalEdgeSet]
  rw [cleanEdge_spec] at hm
  obtain ⟨v,hv,h⟩ := mem_image.mp hm
  exact ⟨⟨v,mem_vertices_of_mem e.property.1 hv⟩,hv,h.symm⟩

noncomputable def cleanEndpoint (e : PatchE K) (b : Bool) : PatchV K :=
  Classical.choose (cleanEndpoint_exists X K lab hinj hE e b)

omit [LinearOrder L] [Fintype L] in theorem cleanEndpoint_spec (e : PatchE K) (b : Bool) :
    (cleanEndpoint X K lab hinj hE e b).val∈e.val ∧
      (originalTriComplex X).endpoint (cleanEdge X K lab hinj hE e) b=
        lab (cleanEndpoint X K lab hinj hE e b).val := by
  unfold cleanEndpoint
  exact Classical.choose_spec (cleanEndpoint_exists X K lab hinj hE e b)

omit [LinearOrder L] [Fintype L] in theorem cleanSide_exists (f : PatchF K) (i : Fin 3) :
    ∃ e : PatchE K, e.val⊆f.val ∧
      ((originalTriComplex X).boundary (cleanFace X K lab hinj hF f) i).1=cleanEdge X K lab hinj hE e := by
  let E := ((originalTriComplex X).boundary (cleanFace X K lab hinj hF f) i).1
  have hsub := originalBoundary_subset X (cleanFace X K lab hinj hF f) i
  rw [cleanFace_spec] at hsub
  change originalEdgeSet X E⊆f.val.image lab at hsub
  let e := f.val.filter (fun x => lab x∈originalEdgeSet X E)
  have he : e.image lab=originalEdgeSet X E := by
    ext v
    constructor
    · intro hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hw).2
    · intro hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp (hsub hv)
      exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,hv⟩,rfl⟩
  have hesub : e⊆f.val := filter_subset _ _
  have hcard : e.card=2 := by
    rw [← Finset.card_image_of_injOn (f:=lab) (s:=e) (fun v hv w hw h => hinj (mem_vertices_of_mem f.property.1 (hesub hv)) (mem_vertices_of_mem f.property.1 (hesub hw)) h),he,originalEdgeSet_card]
  let e' : PatchE K := ⟨e,(K.isRelLowerSet_faces f.property.1).2 hesub (card_pos.mp (by omega)),hcard⟩
  refine ⟨e',hesub,?_⟩
  apply originalEdgeSet_inj X
  rw [cleanEdge_spec]
  exact he.symm

noncomputable def cleanSide (f : PatchF K) (i : Fin 3) : PatchE K :=
  Classical.choose (cleanSide_exists X K lab hinj hE hF f i)

omit [LinearOrder L] [Fintype L] in theorem cleanSide_spec (f : PatchF K) (i : Fin 3) :
    (cleanSide X K lab hinj hE hF f i).val⊆f.val ∧
      ((originalTriComplex X).boundary (cleanFace X K lab hinj hF f) i).1=
        cleanEdge X K lab hinj hE (cleanSide X K lab hinj hE hF f i) := by
    unfold cleanSide
    exact Classical.choose_spec (cleanSide_exists X K lab hinj hE hF f i)

omit [LinearOrder L] [Fintype L] in theorem cleanEdge_inj : Function.Injective (cleanEdge X K lab hinj hE) := by
  intro e f he
  apply Subtype.ext
  have hh := congrArg (originalEdgeSet X) he
  rw [cleanEdge_spec,cleanEdge_spec] at hh
  ext v
  constructor
  · intro hv
    obtain ⟨w,hw,hvw⟩ := mem_image.mp (hh ▸ mem_image_of_mem lab hv)
    have hEq := hinj (mem_vertices_of_mem e.property.1 hv) (mem_vertices_of_mem f.property.1 hw) hvw.symm
    exact hEq ▸ hw
  · intro hv
    obtain ⟨w,hw,hvw⟩ := mem_image.mp (hh.symm ▸ mem_image_of_mem lab hv)
    have hEq := hinj (mem_vertices_of_mem f.property.1 hv) (mem_vertices_of_mem e.property.1 hw) hvw.symm
    exact hEq ▸ hw

omit [LinearOrder L] [Fintype L] in theorem cleanFace_inj : Function.Injective (cleanFace X K lab hinj hF) := by
  intro e f he
  apply Subtype.ext
  have hh := congrArg (originalTriangleTest X) he
  rw [cleanFace_spec,cleanFace_spec] at hh
  ext v
  constructor
  · intro hv
    obtain ⟨w,hw,hvw⟩ := mem_image.mp (hh ▸ mem_image_of_mem lab hv)
    have hEq := hinj (mem_vertices_of_mem e.property.1 hv) (mem_vertices_of_mem f.property.1 hw) hvw.symm
    exact hEq ▸ hw
  · intro hv
    obtain ⟨w,hw,hvw⟩ := mem_image.mp (hh.symm ▸ mem_image_of_mem lab hv)
    have hEq := hinj (mem_vertices_of_mem f.property.1 hv) (mem_vertices_of_mem e.property.1 hw) hvw.symm
    exact hEq ▸ hw

/-- Actual injectively labelled simplicial patch, with its complete
canonical original face/edge/dart identities. -/
noncomputable def cleanPatchLabels : SimplicialPatchLabels (originalTriComplex X) K where
  vertex v := lab v.val
  edge := cleanEdge X K lab hinj hE
  face := cleanFace X K lab hinj hF
  endpoint := cleanEndpoint X K lab hinj hE
  endpoint_mem e b := (cleanEndpoint_spec X K lab hinj hE e b).1
  endpoint_label e b := (cleanEndpoint_spec X K lab hinj hE e b).2
  side := cleanSide X K lab hinj hE hF
  side_subset f i := (cleanSide_spec X K lab hinj hE hF f i).1
  side_label f i := (cleanSide_spec X K lab hinj hE hF f i).2
  local_injective _ a b _ _ h := Subtype.ext (hinj a.property b.property h)
  side_complete f e he := by
    have hsub : originalEdgeSet X (cleanEdge X K lab hinj hE e)⊆
        originalTriangleTest X (cleanFace X K lab hinj hF f) := by
      rw [cleanEdge_spec,cleanFace_spec]
      exact image_subset_image he
    obtain ⟨i,hi⟩ := originalBoundary_complete X _ _ hsub
    refine ⟨i,cleanEdge_inj X K lab hinj hE ?_⟩
    exact (cleanSide_spec X K lab hinj hE hF f i).2.symm.trans hi

#print axioms cleanPatchLabels
#print axioms cleanEdge_inj
#print axioms cleanFace_inj
end RandomThresholds.PlanarEnumeration
