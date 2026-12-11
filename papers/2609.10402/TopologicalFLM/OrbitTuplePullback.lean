module

public import TopologicalFLM.TuplePowers
public import TopologicalFLM.OrbitSingularFaces

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.Sheets.Tuples
open TopComb

open Height
variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K)

theorem mapped_finset (l : List V) : (l.map t.s).toFinset = l.toFinset.image t.s := by
  ext v
  simp

theorem ordered_flip (a : Finset V) (ha : a ∈ K) :
    ordered t.s (a.image t.s) = (ordered t.s a).map t.s := by
  have h := Finset.card_image_of_injective a t.s.injective
  rw [← FaceOrder.list_vertex _ _ h,← FaceOrder.list_vertex _ a (rfl : a.card = a.card),List.map_ofFn]
  exact congrArg List.ofFn (FaceOrder.vertex_flip t ha rfl h).symm

/-- Sorting by orbit ranks commutes with the mod-two differential on a genuine face. -/
theorem faceDelta_ordered (f : List V → F) (a : Finset V) (ha : a ∈ K) {n : ℕ}
    (h : a.card = n+2) :
    faceDelta (fun u => f (ordered t.s u)) a = delta f (ordered t.s a) := by
  let v := FaceOrder.vertex t.s a h
  have inj : Function.Injective v := fun i j e =>
    (FaceOrder.strict t ha h).injective (congrArg (FaceOrder.rank t.s) e)
  calc
    _ = ∑ i : Fin (n+2), f (ordered t.s (a.erase (v i))) := by
      unfold faceDelta
      conv_lhs => congr; rw [← FaceOrder.image_univ t.s a h]
      exact Finset.sum_image (fun _ _ _ _ e => inj e)
    _ = ∑ i : Fin (n+2), f (List.ofFn (fun j => v (i.succAbove j))) := by
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg f
      have hc : (a.erase (v i)).card = n+1 := deleted_card t a h i
      rw [← FaceOrder.list_vertex t.s (a.erase (v i)) hc]
      exact congrArg List.ofFn (FaceOrder.vertex_delete t ha h i (deleted_card t a h i)).symm
    _ = _ := by rw [← delta_ofFn,FaceOrder.list_vertex]

/-- Pull an ordered tuple cochain back by sorting. Repeated vertices give value zero. -/
def sorted (f : List V → F) := extend (fun a => f (ordered t.s a))

theorem sorted_add (f g : List V → F) (l : List V) :
    sorted t (fun u => f u + g u) l = sorted t f l + sorted t g l := by
  by_cases hn : l.Nodup <;> simp [sorted,extend,hn]

theorem sorted_congr (f g : List V → F) (l : List V) (h : ∀ u, u.length = l.length → f u = g u) :
    sorted t f l = sorted t g l := by
  by_cases hn : l.Nodup
  · simpa only [sorted,extend,hn,ite_true] using
      h (ordered t.s l.toFinset) ((FaceOrder.length _ _).trans (List.toFinset_card_of_nodup hn))
  · simp [sorted,extend,hn]

theorem sorted_flip (f : List V → F) (l : List V) (ha : l.toFinset ∈ K) :
    sorted t f (l.map t.s) = sorted t (fun u => f (u.map t.s)) l := by
  simp only [sorted,extend,List.nodup_map_iff t.s.injective,mapped_finset,ordered_flip t _ ha]

theorem delta_sorted (f : List V → F) (l : List V) (ha : l.toFinset ∈ K) {n : ℕ} (hl : l.length = n+2) :
    delta (sorted t f) l = sorted t (delta f) l := by
  rw [sorted,delta_extend,sorted]
  by_cases hn : l.Nodup
  · simpa only [extend,hn,ite_true] using
      faceDelta_ordered t f _ ha ((List.toFinset_card_of_nodup hn).trans hl)
  · simp [extend,hn]

theorem erase_carried (l : List V) (ha : l.toFinset ∈ K) {n : ℕ} (hl : l.length = n+2)
    (i : Fin l.length) : (l.eraseIdx i.val).toFinset ∈ K := by
  apply K.isRelLowerSet_faces.mem_of_le ha
  · intro v hv
    exact List.mem_toFinset.mpr ((l.eraseIdx_sublist i.val).subset (List.mem_toFinset.mp hv))
  · have hp : 0 < (l.eraseIdx i.val).length := by rw [List.length_eraseIdx,ite_eq_left i.isLt,hl]; omega
    exact ⟨_,List.mem_toFinset.mpr (List.get_mem (l.eraseIdx i.val) ⟨0,hp⟩)⟩

end TopologicalFLM.Algorithms.Sheets.Tuples
