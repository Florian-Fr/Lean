module

public import TopologicalFLM.FaceCellWords

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb

variable {V F : Type} [LinearOrder V] [Field F] {K : AbstractSimplicialComplex V}

private def keep (vs w : List V) := w.filter (fun x => decide (x ∈ vs))

private theorem keep_cons_of_not_mem (v : V) (rs w : List V) (hv : v ∉ w) :
    keep (v::rs) w = keep rs w := by
  apply List.filter_congr
  intro x hx
  simp [List.mem_cons,show x ≠ v from fun e => hv (e ▸ hx)]

private def vertexPrimitive (v : V) (f : List V → F) (w : List V) : F :=
  if v ∈ w then f (v::w) else 0

/-- Subtract a coboundary that moves a chosen vertex to the front of a word.
After the step, only the relative order of the larger, untreated vertices matters. -/
private theorem eliminate_vertex (v : V) (rs : List V) (hv : ∀ a ∈ rs, v < a)
    (d : ℕ) (f : List V → F)
    (closed : ∀ w : List V, w.toFinset ∈ K → w.length = d+3 → delta f w = 0)
    (van : ∀ w : List V, w.toFinset ∈ K → w.length = d+2 →
      (keep (v::rs) w).Pairwise (· < ·) → f w = 0)
    (w : List V) (hw : w.toFinset ∈ K) (hlen : w.length = d+2)
    (hs : (keep rs w).Pairwise (· < ·)) : f w - delta (vertexPrimitive v f) w = 0 := by
  by_cases mem : v ∈ w
  · have hc : delta f (v::w) = 0 := closed _ (by simpa [List.toFinset_cons,mem] using hw) (by simp [hlen])
    rw [delta_cons] at hc
    convert hc using 2
    unfold delta
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (fun y : F => (-1:F)^i.val * y)
    by_cases hm : v ∈ w.eraseIdx i.val
    · simp [vertexPrimitive,hm]
    rw [vertexPrimitive,ite_eq_right hm]
    symm
    apply van
    · apply K.isRelLowerSet_faces.mem_of_le hw
      · intro a ha
        simp only [List.mem_toFinset,List.mem_cons] at ha ⊢
        exact ha.elim (fun e => e ▸ mem) ((List.eraseIdx_sublist w i.val).subset ·)
      · exact ⟨v,by simp⟩
    · have hi := i.isLt
      simp [List.length_eraseIdx,hlen]
      omega
    · change (List.filter _ (v :: w.eraseIdx i.val)).Pairwise _
      rw [List.filter_cons_of_pos (by simp)]
      rw [show (w.eraseIdx i.val).filter (fun x => decide (x ∈ v::rs)) = keep rs (w.eraseIdx i.val)
        from keep_cons_of_not_mem v rs _ hm]
      apply List.pairwise_cons.mpr
      exact ⟨fun a ha => hv a (of_decide_eq_true (List.mem_filter.mp ha).2),
        hs.sublist ((List.eraseIdx_sublist w i.val).filter _)⟩
  · rw [van w hw hlen (by rwa [keep_cons_of_not_mem v rs w mem])]
    have hz : delta (vertexPrimitive v f) w = 0 := Finset.sum_eq_zero fun i _ => by
      simp [vertexPrimitive,show v ∉ w.eraseIdx i.val from fun h => mem ((List.eraseIdx_sublist w i.val).subset h)]
    rw [hz,sub_zero]

private theorem tuple_primitive_aux (rs : List V) (hs : rs.Pairwise (· < ·)) (d : ℕ)
    (f : List V → F)
    (closed : ∀ w : List V, w.toFinset ∈ K → w.length = d+3 → delta f w = 0)
    (van : ∀ w : List V, w.toFinset ∈ K → w.length = d+2 →
      (keep rs w).Pairwise (· < ·) → f w = 0) :
    ∃ g : List V → F, ∀ w : List V, w.toFinset ∈ K → w.length = d+2 → delta g w = f w := by
  induction rs generalizing f with
  | nil =>
    refine ⟨fun _ => 0,fun w hw hl => ?_⟩
    rw [van w hw hl (by simp [keep])]
    simp [delta]
  | cons v rs ih =>
    obtain ⟨g,hg⟩ := ih hs.tail (fun w => f w - delta (vertexPrimitive v f) w)
      (fun w hw hl => by rw [delta_sub,delta_squared,closed w hw hl,sub_zero])
      (eliminate_vertex v rs (List.pairwise_cons.mp hs).1 d f closed van)
    refine ⟨fun w => g w + vertexPrimitive v f w,fun w hw hl => ?_⟩
    calc
      _ = delta g w + delta (vertexPrimitive v f) w := by simp [delta,mul_add,Finset.sum_add_distrib]
      _ = _ := by rw [hg w hw hl]; abel

/-- A primitive on increasing faces extends, up to coboundary, to all carried tuples.
Vertices may repeat and the field may have any characteristic. -/
theorem primitive_on_all_tuples [Fintype V] (d : ℕ) (f : List V → F)
    (closed : ∀ w : List V, w.toFinset ∈ K → w.length = d+3 → delta f w = 0)
    (g : List V → F)
    (ordered : ∀ w : List V, w.toFinset ∈ K → w.length = d+2 → w.Pairwise (· < ·) → delta g w = f w) :
    ∃ p : List V → F, ∀ w : List V, w.toFinset ∈ K → w.length = d+2 → delta p w = f w := by
  let vs := (Finset.univ : Finset V).sort (· ≤ ·)
  have sorted : vs.Pairwise (· < ·) := (Finset.sortedLT_sort (Finset.univ : Finset V)).pairwise
  have all (w : List V) : keep vs w = w := by simp [keep,vs]
  obtain ⟨p,hp⟩ := tuple_primitive_aux (K := K) vs sorted d (fun w => f w - delta g w)
    (fun w hw hl => by rw [delta_sub,delta_squared,closed w hw hl,sub_zero])
    (fun w hw hl h => by rw [ordered w hw hl (all w ▸ h),sub_self])
  refine ⟨fun w => p w + g w,fun w hw hl => ?_⟩
  calc
    _ = delta p w + delta g w := by simp [delta,mul_add,Finset.sum_add_distrib]
    _ = _ := by rw [hp w hw hl]; abel

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
