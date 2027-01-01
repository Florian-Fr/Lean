module

public import TopComb.VolumeTree.Forest

/-!
# Root queries, links and descendants in the descending scan
-/

@[expose] public section

namespace TopComb.VolumeTree

variable {B N : Type*} [LinearOrder N]

/-- The two sides of each ridge. The exterior counts as one node. -/
structure Ends (B N : Type*) where
  /-- First endpoint of each edge. -/
  left : B → N
  /-- Second endpoint of each edge. -/
  right : B → N

namespace Ends

variable (E : Ends B N) (S : Forest B N) (b : B)

/-- The root that would become a child in this step. -/
def lo : N := min (S.root (E.left b)) (S.root (E.right b))

/-- The root that survives. -/
def hi : N := max (S.root (E.left b)) (S.root (E.right b))

theorem sides :
    (E.lo S b = S.root (E.left b) ∧ E.hi S b = S.root (E.right b)) ∨
    (E.lo S b = S.root (E.right b) ∧ E.hi S b = S.root (E.left b)) := by
  rcases le_total (S.root (E.left b)) (S.root (E.right b)) with h | h
  · exact .inl ⟨min_eq_left h, max_eq_right h⟩
  · exact .inr ⟨min_eq_right h, max_eq_left h⟩

theorem roots (h : S.Valid) :
    S.root (E.lo S b) = E.lo S b ∧ S.root (E.hi S b) = E.hi S b := by
  rcases E.sides S b with ⟨hl, hh⟩ | ⟨hl, hh⟩ <;> rw [hl, hh] <;> exact ⟨h.fixed _, h.fixed _⟩

theorem le : E.lo S b ≤ E.hi S b := min_le_max

/-- Perform the single comparison and root update for a ridge. -/
def step : Forest B N :=
  if E.lo S b < E.hi S b then S.attach b (E.lo S b) (E.hi S b) else S

/-- Right fold in increasing order of ridge indices. -/
def run (L : List B) : Forest B N := L.foldr (fun c A => E.step A c) ⟨id, []⟩

theorem run_cons (L : List B) : E.run (b :: L) = E.step (E.run L) b := rfl

theorem valid (L : List B) : (E.run L).Valid := by
  induction L with
  | nil =>
    refine ⟨?_, ?_, fun _ => .refl, ?_⟩
    · rintro x y ⟨_, he⟩; cases he
    · rintro x y ⟨_, he⟩; cases he
    · intro _ _ _ _ _ he; cases he
  | cons c L ih =>
    rw [run_cons, step]
    split
    · exact ih.attach (E.roots _ _ ih).1 (E.roots _ _ ih).2 ‹_›
    · exact ih

theorem invariant {A : Type*} (g : N → A) (L : List B) :
    (∀ c ∈ L, g (E.left c) = g (E.right c)) ↔ ∀ x, g x = g ((E.run L).root x) := by
  induction L with
  | nil => simp [run]
  | cons c L ih =>
    have h := E.valid L
    rw [List.forall_mem_cons, ih, run_cons]
    have key (hr : ∀ x, g x = g ((E.run L).root x)) :
        g (E.left c) = g (E.right c) ↔ g (E.lo (E.run L) c) = g (E.hi (E.run L) c) := by
      rw [hr (E.left c), hr (E.right c)]
      rcases E.sides (E.run L) c with ⟨hl, hh⟩ | ⟨hl, hh⟩ <;> rw [hl, hh]
      exact eq_comm
    rw [step]
    split
    · constructor
      · rintro ⟨he, hr⟩ x
        change g x = g (if _ then _ else _)
        split
        · next hx => exact (hr _).trans ((congrArg g hx).trans ((key hr).mp he))
        · exact hr _
      · intro hp
        have hr (x : N) : g x = g ((E.run L).root x) := by
          have hh := hp ((E.run L).root x)
          simp only [Forest.attach, h.fixed] at hh
          exact (hp x).trans hh.symm
        refine ⟨(key hr).mpr ?_, hr⟩
        simpa only [Forest.attach, (E.roots _ c h).1, ↓reduceIte] using hp (E.lo (E.run L) c)
    · next hn =>
      exact ⟨And.right, fun hr =>
        ⟨(key hr).mpr (congrArg g ((E.le _ c).antisymm (not_lt.mp hn))), hr⟩⟩

theorem edge_label {L : List B} {x y : N} (he : (b, x, y) ∈ (E.run L).edges) : b ∈ L := by
  induction L with
  | nil => cases he
  | cons c L ih =>
    rw [run_cons, step] at he
    split at he
    · rcases List.mem_cons.mp he with h | h
      · cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons_of_mem _ (ih he)

theorem link_iff (P L : List B) (hp : b ∉ P) (hl : b ∉ L) (x y : N) :
    (b, x, y) ∈ (E.run (P ++ b :: L)).edges ↔
      E.lo (E.run L) b < E.hi (E.run L) b ∧ x = E.lo (E.run L) b ∧ y = E.hi (E.run L) b := by
  induction P with
  | nil =>
    rw [List.nil_append, run_cons, step]
    have hn : (b, x, y) ∉ (E.run L).edges := fun h => hl (E.edge_label _ h)
    split <;> simp [Forest.attach, *]
  | cons c P ih =>
    rw [List.mem_cons, not_or] at hp
    rw [List.cons_append, run_cons, step, ← ih hp.2]
    split <;> simp [Forest.attach, hp.1]

/-- The descendants of the losing root at termination are precisely its component
immediately before the merge. -/
theorem below_iff (P L : List B) (hlt : E.lo (E.run L) b < E.hi (E.run L) b) (x : N) :
    (E.run (P ++ b :: L)).Below x (E.lo (E.run L) b) ↔
      (E.run L).root x = E.lo (E.run L) b := by
  induction P with
  | nil =>
    have h := E.valid L
    obtain ⟨hu, hv⟩ := E.roots _ b h
    rw [List.nil_append, run_cons, step, ite_eq_left hlt]
    constructor
    · intro p
      have hle := h.attach (b := b) hu hv hlt
      have hpath : ∀ y, ((E.run L).attach b (E.lo (E.run L) b) (E.hi (E.run L) b)).Below x y →
          y ≤ E.lo (E.run L) b → (E.run L).Below x y := by
        intro y hy' hy
        induction hy' with
        | refl => exact .refl
        | @tail z w _ e ih =>
          have hzw := hle.mono (.single e)
          obtain ⟨c, hc⟩ := e
          rcases List.mem_cons.mp hc with he | he
          · cases he; exact (hlt.not_ge hy).elim
          · exact (ih (hzw.trans hy)).tail ⟨c, he⟩
      exact (h.eq (hpath _ p le_rfl)).trans hu
    · intro hx
      exact Forest.below_attach (show (E.run L).Below x (E.lo (E.run L) b) by
        rw [← hx]; exact h.reaches _)
  | cons c P ih =>
    rw [List.cons_append, run_cons, step]
    split
    · have h := E.valid (P ++ b :: L)
      have edge : (E.run (P ++ b :: L)).Link (E.lo (E.run L) b) (E.hi (E.run L) b) := by
        clear ih
        clear * - E b L P hlt
        induction P with
        | nil =>
          rw [List.nil_append, run_cons, step, ite_eq_left hlt]
          exact ⟨b, List.mem_cons_self⟩
        | cons d P hh =>
          rw [List.cons_append, run_cons, step]
          obtain ⟨j, hj⟩ := hh
          split
          · exact ⟨j, List.mem_cons_of_mem _ hj⟩
          · exact ⟨j, hj⟩
      exact (h.below_attach_iff (h.not_root edge) _ (E.roots _ _ h).2).trans ih
    · exact ih

end Ends
end TopComb.VolumeTree
