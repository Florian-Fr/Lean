module

public import TopComb.TowerStorage.Sparse
public import TopComb.TowerScatter.Integrated

/-!
# Array representation of the edge dictionary

Each occurrence of a vertex in the compact input has an integer ID.
The number of IDs is bounded by the number of generator and event
records. The identity-default dictionary can use arbitrary previous
contents of its hint array or an explicitly initialized array.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerEvents
open scoped Classical

universe u v w

namespace TopComb.TowerStorage

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

namespace Dictionary

variable {α : Type v} {n : ℕ} (x y : P) (a : α → Fin n)

/-- Records written on one edge, in reverse execution order. -/
def writes : List (Events.Record P α) → List (Fin n × α)
  | [] => []
  | (p,q,i,j) :: L =>
    if p = x ∧ q = y then (a i,j) :: writes L else writes L

omit [PartialOrder P] in
theorem writes_le (L : List (Events.Record P α)) : (writes x y a L).length ≤ L.length := by
  induction L with
  | nil => exact le_rfl
  | cons e L ih =>
    rcases e with ⟨p,q,i,j⟩
    rw [writes,List.length_cons]
    split
    · rw [List.length_cons]
      exact Nat.add_le_add_right ih _
    exact ih.trans (Nat.le_succ _)

/-- All slots are reserved before the first write. -/
def build (h : Vector ℕ n) (L : List (Events.Record P α)) : Store n α :=
  Store.fill h L.length (writes x y a L)

omit [PartialOrder P] in
theorem read (h : Vector ℕ n) (L : List (Events.Record P α)) (z : α)
    (inj : ∀ r ∈ L, a z = a r.2.2.1 → z = r.2.2.1) :
    ((build x y a h L).get (a z)).getD z = (Events.fill x y L).1 z := by
  unfold build
  generalize L.length = m
  induction L with
  | nil => rw [writes,Store.fill,Store.start_get]; rfl
  | cons e L ih =>
    rcases e with ⟨p,q,i,j⟩
    specialize ih fun r hr => inj r (List.mem_cons_of_mem _ hr)
    rw [writes,Events.fill]
    split
    · rw [Store.fill,Store.put_get]
      dsimp only
      by_cases he : z = i
      · subst i; simp
      have hn : a z ≠ a i := fun hh => he (inj (p,q,i,j) List.mem_cons_self hh)
      rw [ite_eq_right hn,Function.update_of_ne he]
      exact ih
    exact ih

variable {V : P → Type u} [∀ x, LinearOrder (V x)] [∀ x, Finite (V x)]
    [Finite P] (T : Tower V) (lab : ∀ x, V x ↪ α)

/-- An ID layout for the active vertex labels, with one sentinel. -/
def index (z : α) : Fin ((encode T lab).size + 1) :=
  have := (finite_vertices lab).to_subtype
  if hz : z ∈ vertices lab then
    ⟨(Finite.equivFin (vertices lab) ⟨z,hz⟩).val,by
      have hh := (Finite.equivFin (vertices lab) ⟨z,hz⟩).isLt
      exact Nat.lt_succ_of_lt (hh.trans_le ((Nat.card_coe_set_eq _).trans_le
        (vertices_bound T lab)))⟩
  else Fin.last _

theorem index_inj : Set.InjOn (index T lab) (vertices lab) := by
  intro i hi j hj he
  have := (finite_vertices lab).to_subtype
  rw [index,index,dite_eq_left hi,dite_eq_left hj] at he
  have h : Finite.equivFin (vertices lab) ⟨i,hi⟩ = Finite.equivFin (vertices lab) ⟨j,hj⟩ := by
    apply Fin.ext
    exact congrArg (fun t : Fin ((encode T lab).size + 1) => t.val) he
  exact congrArg Subtype.val ((Finite.equivFin _).injective h)

/-- The dictionary used on the compact lists of a tower. -/
def table (h : Vector ℕ ((encode T lab).size + 1)) :=
  build x y (index T lab) h (encode T lab).C.toList

theorem lookup (h : Vector ℕ ((encode T lab).size + 1)) (e : x ⋖ y) (v : V x) :
    ((table x y T lab h).get (index T lab (lab x v))).getD (lab x v) =
      lab y (T.transition e.le v) := by
  rw [← Events.lookup_vertex T lab e]
  apply read
  rintro ⟨p,q,i,j⟩ hr
  obtain ⟨_,w,hw,_⟩ := (mem_events T lab).mp (Finset.mem_toList.mp hr)
  exact index_inj T lab (Set.mem_iUnion.mpr ⟨x,v,rfl⟩) (Set.mem_iUnion.mpr ⟨p,w,hw⟩)

end Dictionary

end TopComb.TowerStorage
