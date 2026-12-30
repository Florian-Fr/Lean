module

public import TopComb.TowerScatter.Width
public import TopComb.TowerEvents.Chains

/-!
# Building a dictionary from the compact event list

For a covering edge scan the event records and update a table with
identity default. A record costs two grade comparisons and at most
one write. The result is independent of the order of a valid list.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open scoped Classical

universe u

namespace TopComb.TowerScatter

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

universe v

open TopComb.TowerEvents

variable {α : Type v}

namespace Events

/-- Edge endpoint labels followed by the old and new vertex labels. -/
abbrev Record (P : Type u) (α : Type v) := P × P × α × α

variable (x y : P)

/-- A scan of all events, filtering on the ordered pair of grades.
The second result counts comparisons and table updates. -/
def fill : List (Record P α) → (α → α) × ℕ
  | [] => (id,0)
  | (p,q,a,b) :: L =>
    let r := fill L
    if p = x ∧ q = y then (Function.update r.1 a b,r.2 + 3)
    else (r.1,r.2 + 2)

omit [PartialOrder P] in
theorem fill_cost (L : List (Record P α)) : (fill x y L).2 ≤ 3 * L.length := by
  induction L with
  | nil => simp [fill]
  | cons rec L ih =>
    rcases rec with ⟨p,q,a,b⟩
    rw [fill,List.length_cons]
    split <;> omega

omit [PartialOrder P] in
theorem fill_value (L : List (Record P α)) (a : α) :
    (x,y,a,(fill x y L).1 a) ∈ L ∨
      (∀ b, (x,y,a,b) ∉ L) ∧ (fill x y L).1 a = a := by
  induction L with
  | nil => exact .inr ⟨fun _ => List.not_mem_nil,rfl⟩
  | cons rec L ih =>
    rcases rec with ⟨p,q,c,d⟩
    by_cases h : p = x ∧ q = y ∧ a = c
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact .inl (by simp [fill])
    have he : (fill x y ((p,q,c,d) :: L)).1 a = (fill x y L).1 a := by
      rw [fill]
      split
      · rename_i hh
        exact Function.update_of_ne (fun ha => h ⟨hh.1,hh.2,ha⟩) _ _
      rfl
    rw [he]
    rcases ih with hi | ⟨hn,hi⟩
    · exact .inl (List.mem_cons_of_mem _ hi)
    refine .inr ⟨fun b hb => ?_,hi⟩
    rcases List.mem_cons.mp hb with heq | hx
    · simp only [Prod.mk.injEq] at heq
      exact h ⟨heq.1.symm,heq.2.1.symm,heq.2.2.1⟩
    exact hn b hx

/-- The dictionary for the given edge. -/
def lookup (D : Code P α) := (fill x y D.C.toList).1

variable {x y} {V : P → Type u} [∀ s, LinearOrder (V s)] [∀ s, Finite (V s)]
    [Finite P] (T : Tower V) (lab : ∀ s, V s ↪ α)

theorem lookup_vertex (h : x ⋖ y) (v : V x) :
    lookup x y (encode T lab) (lab x v) = lab y (T.transition h.le v) := by
  rcases fill_value x y (encode T lab).C.toList (lab x v) with he | ⟨hn,hi⟩
  · obtain ⟨_,w,hw,hb,_⟩ := (mem_events T lab).mp (Finset.mem_toList.mp he)
    obtain rfl := (lab x).injective hw
    exact hb.symm
  unfold lookup
  rw [hi]
  exact by_contra fun hh => hn _ (Finset.mem_toList.mpr
    ((mem_events T lab).mpr ⟨h,v,rfl,rfl,hh⟩))

theorem lookup_face (h : x ⋖ y) (σ : Finset (V x)) :
    (σ.image (lab x)).image (lookup x y (encode T lab)) =
      (encode T lab).arrive y (x,σ.image (lab x)) := by
  rw [arrive_eq T lab h.le]
  simp [Finset.image_image,Function.comp_def,lookup_vertex T lab h]

end Events

end TopComb.TowerScatter
