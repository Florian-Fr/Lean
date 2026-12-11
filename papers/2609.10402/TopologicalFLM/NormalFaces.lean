module

public import TopologicalFLM.TapeDedup

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine
open TopComb

variable {A B : Type} [DecidableEq A] [DecidableEq B]
def Simple (s : Facets A) := (s.map List.toFinset).Nodup ∧
  ∃ vs : List A,vs.Nodup ∧ ∀ w ∈ s,w ≠ [] ∧ w.Nodup ∧ sortedFace vs w = w
@[simp] theorem mem_sortedFace (x : A) (vs s : List A) : x ∈ sortedFace vs s ↔ x ∈ vs ∧ x ∈ s := by
  simp [sortedFace]
theorem sorted_agree (vs s t : List A) (h : s.toFinset=t.toFinset) : sortedFace vs s = sortedFace vs t := by
  have ht : ∀ x,x ∈ s ↔ x ∈ t := by intro x;simpa using congrArg (fun a : Finset A => x ∈ a) h
  simp [sortedFace,ht]
theorem same_face (fs : Facets A) (s : List A) (h : s ∈ fs) :
    (sortedFace fs.flatten.dedup s).toFinset = s.toFinset := by
  ext x;simp only [List.mem_toFinset,mem_sortedFace,List.mem_dedup,List.mem_flatten]
  exact and_iff_right_of_imp (fun hx => ⟨s,h,hx⟩)
theorem mem_norm (fs : Facets A) (w : List A) :
    w ∈ normalize fs ↔ w ≠ [] ∧ ∃ s ∈ fs,sortedFace fs.flatten.dedup s = w := by simp [normalize,and_comm]
theorem simple_norm (fs : Facets A) : Simple (normalize fs) := by
  let vs := fs.flatten.dedup
  have hi : vs.Nodup := List.nodup_dedup _
  have all (w : List A) (h : w ∈ normalize fs) : w ≠ [] ∧ w.Nodup ∧ sortedFace vs w=w := by
    obtain ⟨hn,s,hs,rfl⟩ := (mem_norm ..).mp h
    exact ⟨hn,hi.filter _,sorted_agree vs _ s (same_face fs s hs)⟩
  refine ⟨List.Nodup.map_on ?_ (List.nodup_dedup _),vs,hi,all⟩
  intro u hu v hv he
  rw [←(all u hu).2.2,←(all v hv).2.2]
  exact sorted_agree _ _ _ he

theorem faces_norm (fs : Facets A) : faces (normalize fs) = faces fs := by
  ext x
  simp only [faces,Finset.mem_erase,List.mem_toFinset,List.mem_map,mem_norm]
  constructor
  · rintro ⟨hne,w,⟨_,s,hs,rfl⟩,he⟩
    exact ⟨hne,s,hs,(same_face fs s hs).symm.trans he⟩
  rintro ⟨hne,s,hs,rfl⟩
  have ht := same_face fs s hs
  refine ⟨hne,_,⟨fun he => ?_,s,hs,rfl⟩,ht⟩
  rw [he] at ht;exact hne ht.symm

theorem sort_map (e : A → B) (he : Function.Injective e) (vs s : List A) :
    sortedFace (vs.map e) (s.map e) = (sortedFace vs s).map e := by
  rw [sortedFace,List.filter_map]
  simp [sortedFace,Function.comp_def,he.eq_iff]

theorem norm_map (e : A → B) (he : Function.Injective e) (fs : Facets A) :
    normalize (labeled e fs) = labeled e (normalize fs) := by
  have h₁ : (labeled e fs).flatten.dedup = fs.flatten.dedup.map e := by
    rw [labeled,←List.map_flatten,List.dedup_map_of_injective he]
  have h₂ (rs : Facets A) : ((labeled e rs).filter (fun s => decide (s ≠ []))) =
      labeled e (rs.filter (fun s => decide (s ≠ []))) := by
    rw [labeled,List.filter_map]
    simp [labeled,Function.comp_def]
  have h₃ : (labeled e fs).map (sortedFace (labeled e fs).flatten.dedup) =
      labeled e (fs.map (sortedFace fs.flatten.dedup)) := by
    rw [h₁];simp [labeled,Function.comp_def,sort_map e he]
  unfold normalize
  dsimp only
  rw [h₃,h₂,labeled,List.dedup_map_of_injective (List.map_injective_iff.mpr he)];rfl
theorem Lists.normalize {K : AbstractSimplicialComplex A} {e : A → Label} (he : Function.Injective e)
    {ls : Raw} (h : Lists K e ls) : Lists K e (normalize ls) := by
  obtain ⟨ws,rfl,hw⟩ := h
  exact ⟨TapeMachine.normalize ws,(norm_map e he ws).symm,by rw [faces_norm];exact hw⟩
end TopologicalFLM.Algorithms.TapeMachine
