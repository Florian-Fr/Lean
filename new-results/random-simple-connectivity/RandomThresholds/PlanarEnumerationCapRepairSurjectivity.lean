import RandomThresholds.PlanarEnumerationCapRepairLabels
namespace RandomThresholds
namespace TriComplex
open Finset Classical
noncomputable section
variable {V E F : Type} (X : TriComplex V E F) [Fintype F] (Q : Set E)

/-- Even when all incident triangles of an original vertex are repaired,
the actual old vertex role survives. Its normalized role is obtained
from a genuine face side carrying an incident edge. -/
theorem capRepairParentVertex_surj_some
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1=e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b=v) (v : V) :
    ∃ u, X.capRepairParentVertex Q u=some v := by
  obtain ⟨e,b,h⟩ := hv v
  obtain ⟨f,i,heq⟩ := he e
  let d := X.seamSide Q f i
  let u := (X.seamCut Q).normalEndpoint d b
  refine ⟨Sum.inl (Sum.inl u),?_⟩
  change some ((X.seamCut Q).normalProjection ((X.seamCut Q).normalEndpoint d b))=some v
  rw [project_normalEndpoint]
  change some (X.endpoint (X.seamProjection Q d) b)=some v
  rw [show X.seamProjection Q d=(X.boundary f i).1 from X.seamProjection_side Q f i,heq,h]

/-- Fill all new auxiliary roles with a single existing label, so the
image of the actual repair chart labels is exactly the old label
range, not a larger set. -/
noncomputable def capRepairLabels {B : Type} (lab : V→B) (v0 : V) :
    (X.seamCapped Q).FanVertex (X.capRepairEdges Q) (X.capRepairFaces Q)→B :=
  fun u => ((X.capRepairParentVertex Q u).map lab).getD (lab v0)

theorem capRepairLabels_range {B : Type} (lab : V→B) (v0 : V)
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1=e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b=v) :
    Set.range (X.capRepairLabels Q lab v0)=Set.range lab := by
  ext b
  constructor
  · rintro ⟨u,rfl⟩
    unfold capRepairLabels
    rcases h : X.capRepairParentVertex Q u with _|v
    · exact ⟨v0,by simp⟩
    · exact ⟨v,by simp⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨u,hu⟩ := X.capRepairParentVertex_surj_some Q he hv v
    exact ⟨u,by simp [capRepairLabels,hu]⟩

/-- The final repair's literal unaffected face labels are exactly the
original parent's labels, without requiring those labels to be globally
injective among different roles. -/
theorem capRepairLabels_old_face {B : Type} [DecidableEq B] (lab : V→B) (v0 : V)
    (f : {g : F // g∉X.capRepairLost Q}) :
    let Y := X.seamCapped Q
    let Z := Y.fanSubdivision (X.capRepairEdges Q) (X.capRepairFaces Q)
    (Z.faceVertexSet (.inl (X.oldCapRepairFace Q f))).image (X.capRepairLabels Q lab v0) =
      (X.faceVertexSet f.val).image lab := by
  classical
  dsimp only
  have H := X.cap_repair_old_face_labels Q f
  dsimp only at H
  ext b
  constructor
  · intro hb
    obtain ⟨u,hu,he⟩ := mem_image.mp hb
    have hm : X.capRepairParentVertex Q u∈(X.faceVertexSet f.val).image some := by
      rw [← H]
      exact mem_image_of_mem _ hu
    obtain ⟨v,hv,hve⟩ := mem_image.mp hm
    have hb' : lab v=b := by
      simpa [capRepairLabels,← hve] using he
    exact mem_image.mpr ⟨v,hv,hb'⟩
  · intro hb
    obtain ⟨v,hv,he⟩ := mem_image.mp hb
    have hm : some v∈(((X.seamCapped Q).fanSubdivision (X.capRepairEdges Q)
        (X.capRepairFaces Q)).faceVertexSet (.inl (X.oldCapRepairFace Q f))).image
        (X.capRepairParentVertex Q) := by
      rw [H]
      exact mem_image_of_mem _ hv
    obtain ⟨u,hu,hue⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨u,hu,by simp [capRepairLabels,hue,he]⟩

#print axioms capRepairParentVertex_surj_some
#print axioms capRepairLabels_range
#print axioms capRepairLabels_old_face
end
end TriComplex
end RandomThresholds
