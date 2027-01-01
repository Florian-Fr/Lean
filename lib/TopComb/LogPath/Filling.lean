module

public import TopComb.LogPath.Cycles

/-!
# Filling a cycle with a work list

Lemma 5 of arXiv:2512.08652v2. An edge names at most one triangle
in which it is a short side. The list starts with all edges of the cycle.
Each step consumes a name and schedules at most one further name,
the parent replacing two siblings. The number of remaining steps is
bounded by the sum of the list length and the current support size.
-/

@[expose] public section

noncomputable section

open TopComb.PathResolution TopComb.BigradedReduction
open scoped Classical

namespace TopComb.LogPath

variable {I : Type} {A : Staircase I}

/-- Find the parent by halving the block index. -/
def candidate (e : Edge A) : Option (Tri A) :=
  if h : (e.j/2+1)*2^(e.q+1) ≤ A.last e.cell then
    some ⟨e.cell,e.q,e.j/2,h⟩
  else none

theorem candidate_first (t : Tri A) : candidate t.first = some t := by
  have he : t.first.j/2 = t.j := by change (2*t.j)/2 = _; omega
  unfold candidate
  rw [dite_eq_left (by rw [he]; exact t.fits)]
  exact congrArg some (Tri.ext rfl rfl he)

theorem candidate_second (t : Tri A) : candidate t.second = some t := by
  have he : t.second.j/2 = t.j := by change (2*t.j+1)/2 = _; omega
  unfold candidate
  rw [dite_eq_left (by rw [he]; exact t.fits)]
  exact congrArg some (Tri.ext rfl rfl he)

/-- Both children are present in the current support. -/
def ready (x : Vec (Edge A)) (t : Tri A) : Prop :=
  t.first ∈ x.support ∧ t.second ∈ x.support

/-- Each available pair is named at least once on the list. -/
def pending (x : Vec (Edge A)) (q : List (Edge A)) : Prop :=
  ∀ t, ready x t → ∃ e ∈ q, candidate e = some t

theorem pending_empty {x : Vec (Edge A)} (hp : pending x []) (hx : p₁ A x = 0) : x = 0 := by
  by_contra hn
  obtain ⟨t,ht⟩ := siblings hx hn
  obtain ⟨e,he,_⟩ := hp t ht
  exact List.not_mem_nil he

/-- Inspect one adjacent pair in the support. -/
def check (x : Vec (Edge A)) (e : Edge A) :=
  (candidate e).filter fun t => decide (ready x t)

theorem check_some (x : Vec (Edge A)) (e : Edge A) (t : Tri A) :
    check x e = some t ↔ candidate e = some t ∧ ready x t := by
  simp [check]

theorem pending_step {x : Vec (Edge A)} {e : Edge A} {q : List (Edge A)}
    (hp : pending x (e :: q)) {t : Tri A} (h : check x e = some t) :
    pending (merge x t) (t.parent :: q) := by
  obtain ⟨he,ha,hb⟩ := (check_some x e t).mp h
  intro u hu
  have h' := merge_support ha hb
  rcases Finset.mem_insert.mp (h' hu.1) with h₁ | h₁
  · exact ⟨_,List.mem_cons_self, h₁ ▸ candidate_first u⟩
  rcases Finset.mem_insert.mp (h' hu.2) with h₂ | h₂
  · exact ⟨_,List.mem_cons_self, h₂ ▸ candidate_second u⟩
  have hu' : ready x u := ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h₁),
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h₂)⟩
  obtain ⟨f,hf,hc⟩ := hp u hu'
  refine ⟨f,List.mem_cons_of_mem _ ((List.mem_cons.mp hf).resolve_left ?_),hc⟩
  rintro rfl
  have heq : u = t := Option.some.inj (hc.symm.trans he)
  exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h₁)).1 (congrArg Tri.first heq)

theorem pending_skip {x : Vec (Edge A)} {e : Edge A} {q : List (Edge A)}
    (hp : pending x (e :: q)) (h : check x e = none) : pending x q := by
  intro t ht
  obtain ⟨f,hf,he⟩ := hp t ht
  refine ⟨f,(List.mem_cons.mp hf).resolve_left ?_,he⟩
  rintro rfl
  cases h.symm.trans ((check_some x _ _).mpr ⟨he,ht⟩)

/-- Sparse cycle filling. One step checks the two children, toggles at
most three edges and outputs at most one triangle. -/
def reduce : ℕ → Vec (Edge A) → List (Edge A) → Vec (Tri A)
  | 0, _, _ => 0
  | _+1, _, [] => 0
  | n+1, x, e :: q =>
    match check x e with
    | none => reduce n x q
    | some t => unit t + reduce n (merge x t) (t.parent :: q)

theorem size_boundary (t : Tri A) : size (p₂ A (unit t)) = 3 := by
  have h₁ : t.first ≠ t.parent := fun h => Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg Edge.q h)
  have h₂ : t.second ≠ t.parent := fun h => Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg Edge.q h)
  have h : p₂ A (unit t) = ∑ a ∈ ({t.first,t.second,t.parent} : Finset _), unit a := by
    simp [h₁,h₂,t.different,add_assoc]
  rw [size,h,sum_unit_support]
  simp [h₁,h₂,t.different]

theorem reduce_spec (n : ℕ) {x : Vec (Edge A)} {q : List (Edge A)}
    {i : ℤ} {s : Grade} (hm : x ∈ edges A i s) (hx : p₁ A x = 0) (hp : pending x q)
    (hc : size x + q.length ≤ n) :
    p₂ A (reduce n x q) = x ∧ reduce n x q ∈ triangles A i s ∧
      size (reduce n x q) ≤ size x - 2 := by
  induction n generalizing x q with
  | zero =>
    have hq : q = [] := List.length_eq_zero_iff.mp (by omega)
    subst q
    have := pending_empty hp hx
    simp [reduce,this,size]
  | succ n ih =>
    cases q with
    | nil =>
      have := pending_empty hp hx
      simp [reduce,this,size]
    | cons e q =>
      rw [List.length_cons] at hc
      rw [reduce]
      cases he : check x e with
      | none => exact ih hm hx (pending_skip hp he) (by omega)
      | some t =>
        obtain ⟨_,ha,hb⟩ := (check_some x e t).mp he
        have hgrade := merge_grade hm ha hb
        have hs := merge_size ha hb
        have hz : p₁ A (merge x t) = 0 := by rw [merge,map_add,hx,p₁_p₂,add_zero]
        have hg : merge x t ∈ edges A i s :=
          Submodule.add_mem _ hm (p₂_mem A hgrade)
        obtain ⟨h₁,h₂,h₃⟩ := ih hg hz (pending_step hp he) (by rw [List.length_cons]; omega)
        refine ⟨?_,Submodule.add_mem _ hgrade h₂,?_⟩
        · rw [map_add,h₁,merge,add_comm x,twice_left]
        · refine (size_add _ _).trans ?_
          rw [size_unit]
          have hmin : 3 ≤ size x := by
            by_cases hzero : merge x t = 0
            · rw [merge] at hzero
              have heq := add_right_cancel (hzero.trans (twice (p₂ A (unit t))).symm)
              rw [heq,size_boundary]
            obtain ⟨u,hua,hub⟩ := siblings hz hzero
            have hle : 2 ≤ size (merge x t) := by
              have ht : ({u.first,u.second} : Finset _) ⊆ (merge x t).support :=
                Finset.insert_subset hua (Finset.singleton_subset_iff.mpr hub)
              simpa [size,u.different] using Finset.card_le_card ht
            omega
          omega

/-- At most two steps per input edge. -/
def fill (x : Vec (Edge A)) := reduce (size x + size x) x x.support.toList

/-- **Lemma 5.** The unique filling uses at most `ℓ - 2` triangles.
Natural subtraction includes the empty cycle. -/
theorem fill_spec {x : Vec (Edge A)} {i : ℤ} {s : Grade}
    (hm : x ∈ edges A i s) (hx : p₁ A x = 0) :
    p₂ A (fill x) = x ∧ fill x ∈ triangles A i s ∧ size (fill x) ≤ size x - 2 :=
  reduce_spec _ hm hx (fun t ht => ⟨t.first,Finset.mem_toList.mpr ht.1,candidate_first t⟩)
    (by simp [size])

theorem fill_unique {x : Vec (Edge A)} {z : Vec (Tri A)} {i : ℤ} {s : Grade}
    (hm : x ∈ edges A i s) (hz : p₂ A z = x) : z = fill x := by
  apply p₂_injective A
  exact hz.trans (fill_spec hm (by rw [← hz,p₁_p₂])).1.symm

end TopComb.LogPath
