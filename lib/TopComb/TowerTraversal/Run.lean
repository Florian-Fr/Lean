module

public import TopComb.TowerTraversal.Invariant

/-!
# Traversal correctness and exact number of pops

The loop takes precisely the initial record budget. Each offered
incidence comes from an already visited endpoint. A vertex cannot
be expanded twice, and at termination none is still unseen.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerTraversal

open TopComb.TowerBases TopComb.ForestResolution

variable {V E : Type u} {B : Buckets V E}

namespace State

variable {q : State V E}

theorem Valid.step (h : Valid B q) (p : Paired B) : Valid B (q.step B) := by
  unfold State.step
  split
  · rename_i e x t he
    have hm (d y) (hy : (d,y) ∈ t) : (d,y) ∈ q.stack := by
      rw [he]
      exact List.mem_cons_of_mem _ hy
    have ht (d y) (hn : y ≠ x) (hy : (d,y) ∈ q.stack) : (d,y) ∈ t := by
      simpa [he,hn] using hy
    change Valid B (if x ∈ q.seen then q.rest q.seeds t else _)
    split
    · rename_i hx
      exact h.skip h.covered (fun d y hy =>
        ht d y (show y ≠ x by rintro rfl; contradiction)) hm
    · rename_i hx
      obtain ⟨y,hy,hl,he'⟩ := h.source e x (by simp [he])
      apply h.visit p hx _ (fun y hy _ => h.covered y hy)
        (fun d y _ hn => ht d y hn) hm (.inl rfl)
      rw [← hl]
      exact .child h.grew x y e hx hy he'
  rename_i he
  split
  · rename_i x s hs
    have hu (y) (hy : y ∉ q.seen) (hn : y ≠ x) : y ∈ s := by
      simpa [hs,hn] using h.covered y hy
    change Valid B (if x ∈ q.seen then q.rest s [] else _)
    split
    · rename_i hx
      exact h.skip (fun y hy => hu y hy (by rintro rfl; contradiction))
        (fun _ _ _ ht => he ▸ ht) (by simp)
    · rename_i hx
      exact h.visit p hx (.root h.grew x hx) hu
        (fun _ _ _ _ ht => he ▸ ht) (by simp) (.inr he)
  exact h

variable [Fintype V]

omit [Fintype V] in
theorem Valid.done (h : Valid B q) : q.stack = [] → q.seeds = [] → q.seen = Set.univ := by
  intro _ hs
  refine Set.eq_univ_of_forall fun x => by_contra fun hx => ?_
  have hy := h.covered x hx
  simp [hs] at hy

theorem Valid.fuel (h : Valid B q) :
    q.budget B = 0 ↔ q.stack = [] ∧ q.seeds = [] := by
  constructor
  · intro hh
    simp only [budget, Nat.add_eq_zero_iff, List.length_eq_zero_iff] at hh
    exact ⟨hh.1.2,hh.1.1⟩
  rintro ⟨ht,hs⟩
  simp [budget,ht,hs,latent,h.done ht hs]

/-- After the first `i` iterations, the counter is the exact number of
pops still to be performed. -/
theorem Valid.run (h : Valid B q) (p : Paired B) (i : ℕ) :
    Valid B (State.run B i q) ∧ (State.run B i q).budget B = q.budget B - i := by
  induction i generalizing q with
  | zero => exact ⟨h,by simp [State.run]⟩
  | succ i ih =>
    obtain ⟨hv,he⟩ := ih (h.step p)
    refine ⟨hv,?_⟩
    rw [State.run,he,budget_step]
    split
    · rename_i hz
      rw [h.fuel.mpr hz]
      simp
    omega

variable (V E)

/-- One seed per vertex, with no pending incidence records. -/
def start (v : V) : State V E := ⟨Finset.univ.toList,[],v,∅,id,∅⟩

variable {V E}

theorem valid_start (v : V) : Valid B (start V E v) := by
  refine ⟨?_,.empty,?_,?_,?_⟩ <;> simp [start]

theorem budget_start (v : V) : (start V E v).budget B = Fintype.card V + volume B := by
  simp [start,budget,latent,volume]

end State

variable [Fintype V] (a b : E → V) (l : List E) (v : V)

/-- The traversal on an edge list, including arbitrarily repeated labels. -/
def search : State V E :=
  State.run (buckets a b l) (Fintype.card V + 2*l.length) (State.start V E v)

/-- For the specified budget the loop has classified every vertex. -/
theorem search_done :
    let q := search a b l v
    State.Valid (buckets a b l) q ∧ q.stack = [] ∧ q.seeds = [] ∧ q.seen = Set.univ := by
  intro q
  obtain ⟨h,hb⟩ := (State.valid_start v).run (paired_buckets a b l)
    (Fintype.card V + 2*l.length)
  rw [State.budget_start,volume_buckets,Nat.sub_self] at hb
  obtain ⟨ht,hs⟩ := h.fuel.mp hb
  exact ⟨h,ht,hs,h.done ht hs⟩

/-- Every iteration of the search consumes a record. -/
theorem search_busy (i : ℕ) (hi : i < Fintype.card V + 2*l.length) :
    let q := State.run (buckets a b l) i (State.start V E v)
    q.stack ≠ [] ∨ q.seeds ≠ [] := by
  obtain ⟨h,hb⟩ := (State.valid_start v).run (paired_buckets a b l) i
  rw [State.budget_start,volume_buckets] at hb
  exact not_and_or.mp fun hn => (Nat.sub_pos_of_lt hi).ne' (hb.symm.trans (h.fuel.mpr hn))

end TopComb.TowerTraversal
