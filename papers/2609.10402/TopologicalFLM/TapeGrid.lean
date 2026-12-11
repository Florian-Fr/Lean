module

public import TopologicalFLM.TapeLists
public import TopologicalFLM.ClosureProgram

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine
open TopComb
open TapeMachine.Bound Function
variable {A B C E : Type} [Wire A] [Wire B] [Wire C] [Wire E]

abbrev Rows (C : Type) := List (List (List C))
structure Board (C : Type) where
  d : ℕ
  grid : Grid C d
def fetch (b : Board C) (k d) := get b.grid k d
def matrix {C : Type} (D : ℕ) (f : ℕ → ℕ → C) :=
  (List.range (D+1)).map fun k => (List.range (D+1)).map (f k)
def view (b : Board C) := (b.d,matrix b.d (fetch b))
instance : Wire (Board C) := ⟨fun b => enc (view b)⟩
def board (D : ℕ) (g : ℕ → ℕ → List C) : Board C := ⟨D,tabulate D g⟩
omit [Wire C] in
theorem view_board (D : ℕ) (g : ℕ → ℕ → List C) : view (board D g) = (D,matrix D g) := by
  unfold view board fetch matrix
  congr 1
  apply List.map_congr_left
  intro k hk
  apply List.map_congr_left
  intro d hd
  exact get_tabulate g (by simpa using hk) (by simpa using hd)

omit [Wire A] in
theorem item_map (D i : ℕ) (f : ℕ → List A) :
    item ((List.range (D+1)).map f) i = if i ≤ D then f i else [] := by
  unfold item
  rw [List.headD_eq_getD,List.getD_eq_getElem?_getD,List.getElem?_drop]
  split_ifs with h
  · simp [h]
  simp [h]
omit [Wire C] in
theorem items (b : Board C) (k d : ℕ) : item (item (view b).2 k) d = fetch b k d := by
  rw [view,matrix,item_map]
  by_cases h : k ≤ b.d
  · rw [ite_eq_left h,item_map]
    by_cases e : d ≤ b.d
    · rw [ite_eq_left e]
    simp [e,fetch,get]
  rw [ite_eq_right h];simp [fetch,get,h,item]

theorem Poly.view {g : A → Board C} (h : Poly g) : Poly (fun x => view (g x)) := h.wire (fun _ => rfl)
theorem Poly.dim {g : A → Board C} (h : Poly g) : Poly (fun x => (g x).d) := h.view.fst
theorem Poly.fetch {b : A → Board C} {k d : A → ℕ} (h : Poly b) (j : Poly k) (v : Poly d) :
    Poly (fun x => fetch (b x) (k x) (d x)) :=
  ((h.view.snd.item j).item v).congr (fun _ => items ..)
theorem Poly.matrix {n : A → ℕ} {f : (A × ℕ) × ℕ → C} (h : Poly n) (j : Poly f) :
    Poly (fun x => matrix (n x) fun k d => f ((x,k),d)) :=
  h.inc.ranges.map ((h.comp left).inc.ranges.map j)
theorem Poly.board {n : A → ℕ} {f : (A × ℕ) × ℕ → List C} (h : Poly n) (j : Poly f) :
    Poly (fun x => board (n x) fun k d => f ((x,k),d)) :=
  (h.pair (h.matrix j)).wire (fun _ => (congrArg enc (view_board ..)).symm)

def frame (d k : Bound) := 2*d+1+(d+1)*(2*((d+1)*(2*k+1))+1)
theorem board_size {m D : ℕ} {g : ℕ → ℕ → List C} (h : ∀ k d,size (g k d) ≤ m) :
    size (board D g) ≤ 2*D+1+(D+1)*(2*((D+1)*(2*m+1))+1) := by
  change size (view (board D g)) ≤ _
  rw [view_board,size_pair,size_nat]
  apply Nat.add_le_add_left
  have H (k) : size ((List.range (D+1)).map (g k)) ≤ (D+1)*(2*m+1) := by
    have e := list_bound ((List.range (D+1)).map (g k)) (m := m) (by simp;intros;apply h)
    simpa using e
  have e := list_bound (matrix D g) (m := (D+1)*(2*m+1)) (by simp [matrix];intros;apply H)
  simpa [matrix] using e

def positive (b : Board C) (k : ℕ) :=
  (List.range (b.d+1)).flatMap fun d => if d=0 then [] else fetch b k d
omit [Wire C] in
theorem positive_iff (b : Board C) (k : ℕ) : positive b k ≠ [] ↔ Ops.Has b.grid k := by
  have ne (s : List C) : s ≠ [] ↔ ∃ x,x ∈ s := by cases s <;> simp
  rw [ne]
  simp only [positive,List.mem_flatMap,Ops.Has]
  constructor
  · rintro ⟨v,d,hd,hv⟩
    split_ifs at hv with e
    · simp at hv
    exact ⟨d,hd,by omega,List.length_pos_of_mem hv⟩
  rintro ⟨d,hd,h,hp⟩
  obtain ⟨v,hv⟩ := (ne _).mp (List.ne_nil_of_length_pos hp)
  exact ⟨v,d,hd,by simpa [Nat.ne_of_gt h,fetch]⟩
theorem length_poly : Poly (fun b : Board C => Ops.lengthOut b.grid) := by
  have hp : Poly (fun x : Board C × ℕ => positive x.1 x.2) :=
    left.dim.inc.ranges.flat (right.chooseZero (fixed []) (left.fst.fetch left.snd right))
  exact (ident.dim.greatest hp.nonempty).congr (by simp [Ops.lengthOut,positive_iff])
end TopologicalFLM.Algorithms.TapeMachine
