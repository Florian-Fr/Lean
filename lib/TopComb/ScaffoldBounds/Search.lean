module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card

/-!
# Stack searches for initial scaffolds

A traversal removes a vertex from the unvisited set before pushing its neighbors.
The potential is the sum of the remaining adjacency list lengths. Each stack
entry costs one pop, including entries for vertices outside the search domain.
Choosing one seed per component uses a single unvisited set across all searches.
-/

@[expose] public section

open Finset

namespace TopComb.InitialScaffold.Search

variable {α β : Type*} [DecidableEq α] (A : α → List α)

/-- Potential of the unvisited set. -/
def weight (S : Finset α) : ℕ := ∑ x ∈ S, (A x).length

theorem weight_erase {S : Finset α} {x : α} (hx : x ∈ S) :
    weight A (S.erase x) + (A x).length = weight A S :=
  sum_erase_add _ (fun z => (A z).length) hx

/-- Visit the stack from the head, returning unvisited vertices and pop count.
Termination uses the initial stack length plus the potential. -/
def visit (S : Finset α) (L : List α) : Finset α × ℕ :=
  match L with
  | [] => (S, 0)
  | x :: L =>
    let r := if x ∈ S then visit (S.erase x) (A x ++ L) else visit S L
    (r.1, r.2 + 1)
termination_by L.length + weight A S
decreasing_by
  · have he := weight_erase A (S := S) (x := x) (by assumption)
    rw [List.length_append, List.length_cons]
    omega
  · rw [List.length_cons]
    omega

/-- Specification of the remaining vertices. Each visited vertex has all its
neighbors processed. No vertex is visited outside the closure of the stack. -/
structure Visited (S : Finset α) (L : List α) (r : Finset α × ℕ) : Prop where
  subset : r.1 ⊆ S
  seeds : ∀ x ∈ L, x ∉ r.1
  closed : ∀ x ∈ S, x ∉ r.1 → ∀ y ∈ A x, y ∉ r.1
  least : ∀ p : α → Prop, (∀ x ∈ L, x ∈ S → p x) →
    (∀ x ∈ S, p x → ∀ y ∈ A x, y ∈ S → p y) → ∀ x ∈ S, x ∉ r.1 → p x
  cost : r.2 + weight A r.1 ≤ L.length + weight A S

theorem visit_spec (n : ℕ) (S : Finset α) (L : List α)
    (hn : L.length + weight A S ≤ n) : Visited A S L (visit A S L) := by
  induction n generalizing S L with
  | zero =>
    have : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst L
    rw [visit]
    exact ⟨Subset.rfl, by simp, by grind, by grind, by simp⟩
  | succ n ih =>
    cases L with
    | nil =>
      rw [visit]
      exact ⟨Subset.rfl, by simp, by grind, by grind, by simp⟩
    | cons x L =>
      rw [visit]
      simp only [List.length_cons] at hn
      by_cases hx : x ∈ S
      · rw [ite_eq_left hx]
        have he := weight_erase A hx
        have T := ih (S.erase x) (A x ++ L) (by rw [List.length_append]; omega)
        have hsub := erase_subset x S
        refine ⟨T.subset.trans hsub, ?_, ?_, ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact fun h => notMem_erase _ _ (T.subset h)
          · exact T.seeds y (List.mem_append_right _ hy)
        · intro y hy hny
          by_cases h : y = x
          · subst y
            exact fun z hz => T.seeds z (List.mem_append_left _ hz)
          exact T.closed y (mem_erase.mpr ⟨h, hy⟩) hny
        · intro p hL hp y hy hny
          have hx' := hL x List.mem_cons_self hx
          by_cases h : y = x
          · exact h ▸ hx'
          refine T.least p ?_ ?_ y (mem_erase.mpr ⟨h, hy⟩) hny
          · intro z hz hs
            rcases List.mem_append.mp hz with hz | hz
            · exact hp x hx hx' z hz (hsub hs)
            · exact hL z (List.mem_cons_of_mem _ hz) (hsub hs)
          · exact fun a ha hpa b hb hs => hp a (hsub ha) hpa b hb (hsub hs)
        · have hc := T.cost
          rw [List.length_append] at hc
          simp only [List.length_cons]
          omega
      · rw [ite_eq_right hx]
        have T := ih S L (by omega)
        refine ⟨T.subset, ?_, T.closed, ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact fun h => hx (T.subset h)
          · exact T.seeds _ hy
        · exact fun p hp => T.least p (fun a ha => hp a (List.mem_cons_of_mem _ ha))
        · have hc := T.cost
          simp only [List.length_cons]
          omega

/-- Reach the unvisited vertices accessible from one seed. -/
def flood (S : Finset α) (x : α) := visit A S [x]

theorem flood_spec (S : Finset α) (x : α) : Visited A S [x] (flood A S x) :=
  visit_spec _ _ _ _ le_rfl

/-- Mark the vertices reached from each fresh seed. Return the selected seeds
and charge one test per seed in addition to the stack pops. -/
def scan : Finset α → List α → Finset α × ℕ
  | _, [] => (∅, 0)
  | S, x :: L =>
    if x ∈ S then
      let r := flood A S x
      let t := scan r.1 L
      (insert x t.1, 1 + r.2 + t.2)
    else
      let t := scan S L
      (t.1, t.2 + 1)

theorem scan_cost (S : Finset α) (L : List α) :
    (scan A S L).2 ≤ 2 * L.length + weight A S := by
  induction L generalizing S with
  | nil => simp [scan]
  | cons x L ih =>
    rw [scan]
    simp only [List.length_cons]
    split
    · have hc := (flood_spec A S x).cost
      simp only [List.length_cons, List.length_nil] at hc
      have := ih (flood A S x).1
      omega
    · have := ih S
      omega

/-- Labels distinguish the components of `V`. The second condition characterizes
reachability by the closed subsets of the directed graph. -/
structure Labels (V : Finset α) (f : α → β) : Prop where
  step : ∀ x ∈ V, ∀ y ∈ A x, y ∈ V → f x = f y
  propagate : ∀ p : α → Prop, (∀ x ∈ V, p x → ∀ y ∈ A x, y ∈ V → p y) →
    ∀ x ∈ V, ∀ y ∈ V, f x = f y → p x → p y

/-- One seed is selected for each label occurring in the unvisited part of the list. -/
structure Selected (f : α → β) (S : Finset α) (L : List α) (R : Finset α) : Prop where
  mem : ∀ x ∈ R, x ∈ S ∧ x ∈ L
  cover : ∀ x ∈ L, x ∈ S → ∃ y ∈ R, f y = f x
  unique : Set.InjOn f R

variable {A} {V : Finset α} {f : α → β}

theorem Labels.scan_aux (h : Labels A V f) (S : Finset α) (L : List α) (hS : S ⊆ V)
    (hs : ∀ x ∈ S, ∀ y ∈ V, f x = f y → y ∈ S) : Selected f S L (scan A S L).1 := by
  induction L generalizing S with
  | nil => rw [scan]; exact ⟨by simp, by simp, by simp⟩
  | cons x L ih =>
    rw [scan]
    split
    next hx =>
      let R := (flood A S x).1
      have H := flood_spec A S x
      have he (y : α) (hy : y ∈ S) : y ∉ R ↔ f x = f y := by
        constructor
        · apply H.least (fun z => f x = f z) _ _ y hy
          · intro z hz _
            obtain rfl := List.mem_singleton.mp hz
            rfl
          · exact fun a ha ha' b hb hb' => ha'.trans (h.step a (hS ha) b hb (hS hb'))
        · intro he
          have hc : ∀ a ∈ V, a ∉ R → ∀ b ∈ A a, b ∈ V → b ∉ R := by
            intro a ha hna b hb hb' hbr
            have has := hs b (H.subset hbr) a ha (h.step a ha b hb hb').symm
            exact H.closed a has hna b hb hbr
          exact h.propagate (· ∉ R) hc x (hS hx) y (hS hy) he (H.seeds x (by simp))
      have hr (y : α) (hy : y ∈ R) : f x ≠ f y := fun e => (he _ (H.subset hy)).mpr e hy
      have T := ih R (H.subset.trans hS) (by
        intro a ha b hb e
        have hbs := hs a (H.subset ha) b hb e
        by_contra hn
        exact hr a ha (((he b hbs).mp hn).trans e.symm))
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact ⟨hx, List.mem_cons_self⟩
        · have hyt := T.mem y hy
          exact ⟨H.subset hyt.1, List.mem_cons_of_mem _ hyt.2⟩
      · intro y hy hys
        by_cases e : f x = f y
        · exact ⟨x, mem_insert_self _ _, e⟩
        have hyl : y ∈ L := (List.mem_cons.mp hy).resolve_left fun ey => e (ey ▸ rfl)
        have hyr : y ∈ R := by
          by_contra hn
          exact e ((he _ hys).mp hn)
        obtain ⟨z, hz, ez⟩ := T.cover y hyl hyr
        exact ⟨z, mem_insert_of_mem hz, ez⟩
      · intro a ha b hb e
        rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
        · rfl
        · exact (hr b (T.mem _ hb).1 e).elim
        · exact (hr a (T.mem _ ha).1 e.symm).elim
        · exact T.unique ha hb e
    next hx =>
      have T := ih S hS hs
      refine ⟨fun y hy => ⟨(T.mem _ hy).1, List.mem_cons_of_mem _ (T.mem _ hy).2⟩,
        ?_, T.unique⟩
      intro y hy hys
      exact T.cover y ((List.mem_cons.mp hy).resolve_left fun ey => hx (ey ▸ hys)) hys

theorem Labels.selected (h : Labels A V f) (L : List α) :
    Selected f V L (scan A V L).1 :=
  h.scan_aux V L Subset.rfl fun _ _ _ hy _ => hy

end TopComb.InitialScaffold.Search
