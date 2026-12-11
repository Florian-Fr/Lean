module

public import TopologicalFLM.SheetSigns
public import Mathlib.Data.List.OfFn

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.Sheets.Tuples
open TopComb

open Height
variable {V W : Type}

/-- The mod-two coboundary sums over deletions of individual occurrences. -/
def delta (f : List V → F) (a : List V) : F :=
  ∑ i : Fin a.length, f (a.eraseIdx i.val)

theorem delta_nil (f : List V → F) : delta f [] = 0 := by simp [delta]

theorem delta_cons (f : List V → F) (x : V) (a : List V) :
    delta f (x::a) = f a + delta (fun u => f (x::u)) a := by
  change (∑ i : Fin (a.length+1), f ((x::a).eraseIdx i.val)) = f a + _
  rw [Fin.sum_univ_succ]
  unfold delta
  simp only [Fin.val_zero,List.eraseIdx_zero,List.tail_cons,Fin.val_succ,List.eraseIdx_cons_succ]

theorem delta_add (f g : List V → F) (a : List V) :
    delta (fun u => f u + g u) a = delta f a + delta g a := by
  simp only [delta,Finset.sum_add_distrib]

theorem delta_mul (c : F) (f : List V → F) (a : List V) :
    delta (fun u => c * f u) a = c * delta f a := by
  simp only [delta,Finset.mul_sum]

theorem delta_squared (f : List V → F) (a : List V) : delta (delta f) a = 0 := by
  induction a generalizing f with
  | nil => exact delta_nil _
  | cons x a ih =>
    rw [delta_cons]
    simp only [delta_cons,delta_add,ih,add_zero,CharTwo.add_self_eq_zero]

theorem delta_map (f : List W → F) (g : V → W) (a : List V) :
    delta f (a.map g) = delta (fun u => f (u.map g)) a := by
  unfold delta
  apply Fintype.sum_equiv (finCongr (List.length_map (f := g)))
  intro i
  exact congrArg f (List.eraseIdx_map g a i.val)

theorem erase_ofFn {n : ℕ} (a : Fin (n+1) → V) (i : Fin (n+1)) :
    (List.ofFn a).eraseIdx i.val = List.ofFn (fun j => a (i.succAbove j)) := by
  apply List.ext_getElem
  · simp [List.length_eraseIdx,i.isLt]
  · intro j h₁ h₂
    simp only [List.getElem_eraseIdx,List.getElem_ofFn]
    split_ifs with h
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]
      rfl
    · have hj : j < n := by simpa using h₂
      rw [Fin.succAbove_of_le_castSucc i (⟨j,hj⟩ : Fin n) (show i.val ≤ j from Nat.le_of_not_lt h)]
      rfl

theorem delta_ofFn {n : ℕ} (f : List V → F) (a : Fin (n+1) → V) :
    delta f (List.ofFn a) = ∑ i : Fin (n+1), f (List.ofFn (fun j => a (i.succAbove j))) := by
  unfold delta
  apply Fintype.sum_equiv (finCongr List.length_ofFn)
  intro i
  exact congrArg f (erase_ofFn a (i.cast List.length_ofFn))

/-- Evaluate a face cochain on a tuple, assigning zero to tuples with repeated vertices. -/
def extend [DecidableEq V] (f : Finset V → F) (l : List V) : F := if l.Nodup then f l.toFinset else 0

def faceDelta [DecidableEq V] (f : Finset V → F) (a : Finset V) : F := ∑ v ∈ a, f (a.erase v)

variable [DecidableEq V]

private theorem extend_cons (f : Finset V → F) (x : V) (l : List V) :
    extend f (x::l) = extend (fun a => if x ∈ a then 0 else f (insert x a)) l := by
  by_cases hn : l.Nodup <;> by_cases hx : x ∈ l <;> simp [extend,hn,hx]

private theorem faceDelta_insert (f : Finset V → F) (x : V) (a : Finset V) :
    f a + faceDelta (fun b => if x ∈ b then 0 else f (insert x b)) a =
      if x ∈ a then 0 else faceDelta f (insert x a) := by
  by_cases hx : x ∈ a
  · rw [ite_eq_left hx,faceDelta,Finset.sum_eq_single x]
    · simp [Finset.insert_erase hx,CharTwo.add_self_eq_zero]
    · intro y _ hne
      simp [hx,hne.symm]
    · exact fun h => (h hx).elim
  · rw [ite_eq_right hx,faceDelta,faceDelta,Finset.sum_insert hx]
    congr 1
    · simp [hx]
    · apply Finset.sum_congr rfl
      intro y hy
      have ne : y ≠ x := fun h => hx (h ▸ hy)
      simp [hx,Finset.erase_insert_of_ne ne.symm]

/-- Over F₂, passage from a face cochain to tuples commutes with coboundary.
The two deletions of a repeated vertex cancel. -/
theorem delta_extend (f : Finset V → F) (l : List V) :
    delta (extend f) l = extend (faceDelta f) l := by
  induction l generalizing f with
  | nil => simp [delta_nil,extend,faceDelta]
  | cons x a ih =>
    rw [delta_cons,extend_cons]
    simp_rw [extend_cons]
    rw [ih]
    by_cases ha : a.Nodup
    · simpa only [extend,ha,ite_true] using faceDelta_insert f x a.toFinset
    · simp [extend,ha]

end TopologicalFLM.Algorithms.Sheets.Tuples
