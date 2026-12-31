import RandomThresholds.TopologyCapSphere
import RandomThresholds.TopologyFanSurface

/-! Half-integer BFS levels. Counting preceding selected levels instead
of using division keeps every actual edge and face calculation integral. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F)
variable (hc : X.GraphConnected) (r : V)

def slabNumber (k : ℕ) (i : Fin k) (d : ℕ) : ℕ :=
  ((Finset.range d).filter (fun t => t % k = i.1)).card

theorem slabNumber_zero (k : ℕ) (i : Fin k) : slabNumber k i 0 = 0 := by
  simp [slabNumber]

theorem slabNumber_succ (k : ℕ) (i : Fin k) (d : ℕ) :
    slabNumber k i (d+1) = slabNumber k i d + if d % k = i.1 then 1 else 0 := by
  unfold slabNumber
  rw [Finset.range_add_one,Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

noncomputable def vertexSlab (k : ℕ) (i : Fin k) (v : V) : ℕ :=
  slabNumber k i (X.walkDistance r v)

include hc in
theorem edge_depth_close (e : E) :
    X.walkDistance r (X.endpoint e false) ≤ X.walkDistance r (X.endpoint e true)+1 ∧
    X.walkDistance r (X.endpoint e true) ≤ X.walkDistance r (X.endpoint e false)+1 := by
  exact ⟨X.walkDistance_step hc r (e,true),X.walkDistance_step hc r (e,false)⟩

include hc in
theorem edge_slab_close (k : ℕ) (i : Fin k) (e : E) :
    X.vertexSlab r k i (X.endpoint e false) ≤ X.vertexSlab r k i (X.endpoint e true)+1 ∧
    X.vertexSlab r k i (X.endpoint e true) ≤ X.vertexSlab r k i (X.endpoint e false)+1 := by
  have H := X.edge_depth_close hc r e
  unfold vertexSlab
  by_cases h : X.walkDistance r (X.endpoint e false) = X.walkDistance r (X.endpoint e true)
  · rw [h]; omega
  · by_cases h' : X.walkDistance r (X.endpoint e false)+1 = X.walkDistance r (X.endpoint e true)
    · rw [← h',slabNumber_succ]
      split <;> omega
    · have hh : X.walkDistance r (X.endpoint e true)+1 = X.walkDistance r (X.endpoint e false) := by omega
      rw [← hh,slabNumber_succ]
      split <;> omega

/-- Exactly those genuine edges crossing one selected half-integer
height are subdivided. -/
def halfSlabEdges (k : ℕ) (i : Fin k) : Set E :=
  {e | X.vertexSlab r k i (X.endpoint e false) ≠ X.vertexSlab r k i (X.endpoint e true)}

include hc in
theorem halfSlabEdges_mem (k : ℕ) (i : Fin k) (e : E) :
    e ∈ X.halfSlabEdges r k i ↔
      (X.walkDistance r (X.endpoint e false)+1 = X.walkDistance r (X.endpoint e true) ∧
        X.walkDistance r (X.endpoint e false) % k = i.1) ∨
      (X.walkDistance r (X.endpoint e true)+1 = X.walkDistance r (X.endpoint e false) ∧
        X.walkDistance r (X.endpoint e true) % k = i.1) := by
  unfold halfSlabEdges vertexSlab
  simp only [Set.mem_ofPred_eq]
  have H := X.edge_depth_close hc r e
  by_cases h : X.walkDistance r (X.endpoint e false)=X.walkDistance r (X.endpoint e true)
  · rw [h]; simp
  · by_cases h' : X.walkDistance r (X.endpoint e false)+1=X.walkDistance r (X.endpoint e true)
    · have hn : X.walkDistance r (X.endpoint e true)+1 ≠ X.walkDistance r (X.endpoint e false) := by omega
      rw [← h',slabNumber_succ]
      simp only [true_and,show X.walkDistance r (X.endpoint e false)+1+1 ≠
        X.walkDistance r (X.endpoint e false) by omega,false_and,or_false]
      split <;> simp_all
    · have hh : X.walkDistance r (X.endpoint e true)+1=X.walkDistance r (X.endpoint e false) := by omega
      rw [← hh,slabNumber_succ]
      simp only [show X.walkDistance r (X.endpoint e true)+1+1 ≠
        X.walkDistance r (X.endpoint e true) by omega,false_and,true_and,false_or]
      split <;> simp_all

include hc in
theorem halfSlabEdges_unique (k : ℕ) (i j : Fin k) (e : E)
    (hi : e ∈ X.halfSlabEdges r k i) (hj : e ∈ X.halfSlabEdges r k j) : i=j := by
  rw [X.halfSlabEdges_mem hc r] at hi hj
  apply Fin.ext
  rcases hi with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    rcases hj with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;> omega

theorem corner_finish_eq_next (f : F) (i : Fin 3) :
    X.finish (X.boundary f i) = X.corner f (i+1) := X.cyclic f i

include hc in
theorem corner_slab_close (k : ℕ) (i : Fin k) (f : F) (j : Fin 3) :
    X.vertexSlab r k i (X.corner f j) ≤ X.vertexSlab r k i (X.corner f (j+1))+1 ∧
    X.vertexSlab r k i (X.corner f (j+1)) ≤ X.vertexSlab r k i (X.corner f j)+1 := by
  have H := X.edge_slab_close hc r k i (X.boundary f j).1
  rw [← X.corner_finish_eq_next]
  change X.vertexSlab r k i (X.start (X.boundary f j)) ≤ X.vertexSlab r k i (X.finish (X.boundary f j))+1 ∧ X.vertexSlab r k i (X.finish (X.boundary f j)) ≤ X.vertexSlab r k i (X.start (X.boundary f j))+1
  rcases he : X.boundary f j with ⟨e,b⟩
  rw [he] at H
  cases b
  · exact H
  · exact ⟨H.2,H.1⟩

theorem corner_cross_iff (k : ℕ) (i : Fin k) (f : F) (j : Fin 3) :
    (X.boundary f j).1 ∈ X.halfSlabEdges r k i ↔
      X.vertexSlab r k i (X.corner f j) ≠ X.vertexSlab r k i (X.corner f (j+1)) := by
  rw [← X.corner_finish_eq_next]
  change _ ↔ X.vertexSlab r k i (X.start (X.boundary f j)) ≠ X.vertexSlab r k i (X.finish (X.boundary f j))
  rcases he : X.boundary f j with ⟨e,b⟩
  cases b
  · rfl
  · exact ne_comm

include hc in
/-- A crossed triangular face has exactly two crossed sides, and each
of its corners lies in one of its two consecutive slabs. -/
theorem crossed_face_two_sides (k : ℕ) (i : Fin k) (f : F)
    (h : ∃ j, (X.boundary f j).1 ∈ X.halfSlabEdges r k i) :
    ((Finset.univ.filter (fun j : Fin 3 => (X.boundary f j).1 ∈ X.halfSlabEdges r k i))).card = 2 := by
  classical
  let d (j : Fin 3) := X.vertexSlab r k i (X.corner f j)
  have h01 := X.corner_slab_close hc r k i f 0
  have h12 := X.corner_slab_close hc r k i f 1
  have h20 := X.corner_slab_close hc r k i f 2
  change d 0 ≤ d 1 + 1 ∧ d 1 ≤ d 0 + 1 at h01
  change d 1 ≤ d 2 + 1 ∧ d 2 ≤ d 1 + 1 at h12
  change d 2 ≤ d 0 + 1 ∧ d 0 ≤ d 2 + 1 at h20
  obtain ⟨j,hj⟩ := h
  have hne : d 0 ≠ d 1 ∨ d 1 ≠ d 2 ∨ d 2 ≠ d 0 := by
    have H := (X.corner_cross_iff r k i f j).mp hj
    fin_cases j
    · exact Or.inl H
    · exact Or.inr (Or.inl H)
    · exact Or.inr (Or.inr H)
  have H : ((Finset.univ.filter (fun j : Fin 3 => (X.boundary f j).1 ∈ X.halfSlabEdges r k i))).card =
      (if d 0 ≠ d 1 then 1 else 0)+(if d 1 ≠ d 2 then 1 else 0)+(if d 2 ≠ d 0 then 1 else 0) := by
    simp only [Finset.card_filter,Fin.sum_univ_three,X.corner_cross_iff]
    rfl
  rw [H]
  split <;> split <;> split <;> omega


variable [Fintype E]

include hc in
theorem halfSlabEdge_residue_sum (k : ℕ) :
    (∑ i : Fin k, (Finset.univ.filter (fun e : E => e ∈ X.halfSlabEdges r k i)).card) ≤
      Fintype.card E := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have H (e : E) : (∑ i : Fin k, if e ∈ X.halfSlabEdges r k i then 1 else 0) ≤ 1 := by
    by_cases h : ∃ i : Fin k, e ∈ X.halfSlabEdges r k i
    · obtain ⟨j,hj⟩ := h
      have heq : (fun i : Fin k => if e ∈ X.halfSlabEdges r k i then (1:ℕ) else 0) =
          fun i => if i=j then 1 else 0 := by
        funext i
        have H : e ∈ X.halfSlabEdges r k i ↔ i=j :=
          ⟨fun hi => X.halfSlabEdges_unique hc r k i j e hi hj,fun h => h.symm ▸ hj⟩
        simp only [H]
      rw [heq]
      simp
    · have heq : (fun i : Fin k => if e ∈ X.halfSlabEdges r k i then (1:ℕ) else 0) =
          fun _ => 0 := by
        funext i
        exact ite_eq_right (fun hi => h ⟨i,hi⟩)
      rw [heq]
      simp
  calc
    _ ≤ ∑ _ : E, 1 := Finset.sum_le_sum (fun e _ => H e)
    _ = _ := by simp

include hc in
theorem exists_small_halfSlabEdges (k : ℕ) (hk : 0 < k) :
    ∃ i : Fin k, k * (Finset.univ.filter (fun e : E => e ∈ X.halfSlabEdges r k i)).card ≤
      Fintype.card E := by
  classical
  by_contra hn
  push Not at hn
  let i : Fin k := ⟨0,hk⟩
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin k => (Finset.univ.filter (fun e : E => e ∈ X.halfSlabEdges r k i)).card)
    ⟨i,Finset.mem_univ _⟩
  have H : k * (Finset.univ.filter (fun e : E => e ∈ X.halfSlabEdges r k j)).card ≤
      ∑ i : Fin k, (Finset.univ.filter (fun e : E => e ∈ X.halfSlabEdges r k i)).card := by
    calc
      _ = ∑ _i : Fin k, (Finset.univ.filter (fun e : E => e ∈ X.halfSlabEdges r k j)).card := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i hi => hmin i hi)
  exact (not_lt_of_ge (H.trans (X.halfSlabEdge_residue_sum hc r k))) (hn j)

end TriComplex
end RandomThresholds
