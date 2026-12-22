module

public import NeuralCodes.CounterMachine
import Mathlib.Data.Set.Finite.Basic

/-!
# Compiling counter programs to finite control

A control location is a list of commands to execute in order. The continuation of
a loop is shared by all its iterations. Consequently the subcommands of a program
generate only a finite set of locations, closed under all outgoing instructions.
-/

@[expose] public section

namespace NeuralCodes.Counter

open Function

namespace Control

private abbrev Location := List Cmd

private def code : Location → Instr Location
  | [] => .halt
  | .skip :: k => .jump k
  | .inc i :: k => .inc i k
  | .seq a b :: k => .jump (a :: b :: k)
  | .loop i b :: k => .branch i k (b :: .loop i b :: k)

private def Done : Location → Store → Prop
  | [], _ => True
  | c :: k, s => ∃ t, Exec c s t ∧ Done k t

private def frames : Cmd → Location → Set Location
  | .skip, k => {.skip :: k}
  | .inc i, k => {.inc i :: k}
  | .seq a b, k => insert (.seq a b :: k) (frames a (b :: k) ∪ frames b k)
  | .loop i b, k => insert (.loop i b :: k) (frames b (.loop i b :: k))

private theorem entry (c : Cmd) (k : Location) : c :: k ∈ frames c k := by
  cases c <;> simp [frames]

private theorem finite_frames (c : Cmd) (k : Location) : (frames c k).Finite := by
  induction c generalizing k with
  | skip | inc => rw [frames]; exact Set.finite_singleton _
  | seq _ b ha hb => rw [frames]; exact Set.Finite.insert _ ((ha (b :: k)).union (hb k))
  | loop _ _ h => rw [frames]; exact Set.Finite.insert _ (h _)

private def Inside (S : Set Location) : Instr Location → Prop
  | .halt => True
  | .jump q | .inc _ q => q ∈ S
  | .branch _ a b => a ∈ S ∧ b ∈ S

private theorem closure {S : Set Location} {c : Cmd} {k q : Location} (hk : k ∈ S)
    (h : frames c k ⊆ S) (hq : q ∈ frames c k) : Inside S (code q) := by
  induction c generalizing k q with
  | skip | inc =>
    simp only [frames, Set.mem_singleton_iff] at hq
    subst q
    exact hk
  | seq a b ha hb =>
    have hm : frames a (b :: k) ∪ frames b k ⊆ S :=
      (Set.subset_insert _ _).trans (by rwa [frames] at h)
    have ht : b :: k ∈ S := hm (Or.inr (entry b k))
    rw [frames, Set.mem_insert_iff, Set.mem_union] at hq
    rcases hq with rfl | hx | hx
    · exact hm (Or.inl (entry a (b :: k)))
    · exact ha ht (Set.union_subset_iff.mp hm).1 hx
    exact hb hk (Set.union_subset_iff.mp hm).2 hx
  | loop i b hb =>
    have ht : .loop i b :: k ∈ S := h (entry _ _)
    have hm : frames b (.loop i b :: k) ⊆ S :=
      (Set.subset_insert _ _).trans (by rwa [frames] at h)
    rw [frames, Set.mem_insert_iff] at hq
    rcases hq with rfl | hx
    · exact ⟨hk, hm (entry _ _)⟩
    exact hb ht hm hx

private theorem prev (q : Location) (s : Store)
    (h : Done (next code (q, s)).1 (next code (q, s)).2) : Done q s := by
  rcases q with _ | ⟨c, k⟩
  · trivial
  cases c with
  | skip => exact ⟨s, .skip _, h⟩
  | inc i => exact ⟨_, .inc i _, h⟩
  | seq a b =>
    change Done (a :: b :: k) s at h
    obtain ⟨t, ha, u, hb, hk⟩ := h
    exact ⟨u, .seq ha hb, hk⟩
  | loop i b =>
    by_cases he : s i = 0
    · simp only [next, code, he, ↓reduceIte] at h
      exact ⟨s, .zero he, h⟩
    simp only [next, code, he, ↓reduceIte] at h
    obtain ⟨t, ha, u, hb, hk⟩ := h
    exact ⟨u, .step (Nat.pos_of_ne_zero he) ha hb, hk⟩

private theorem done_of_stops {q : Location} {s : Store} (h : Stops code q s) : Done q s := by
  obtain ⟨n, h⟩ := h
  induction n generalizing q s with
  | zero =>
    change code q = .halt at h
    rcases q with _ | ⟨c, k⟩
    · trivial
    cases c <;> contradiction
  | succ n ih =>
    rw [iterate_succ_apply] at h
    exact prev q s (ih h)

private theorem stops_prev {q : Location} {s : Store}
    (h : Stops code (next code (q, s)).1 (next code (q, s)).2) : Stops code q s := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, by rw [iterate_succ_apply]; exact hn⟩

private theorem stops_cons {c : Cmd} {s t : Store} (h : Exec c s t)
    (k : Location) (hk : Stops code k t) : Stops code (c :: k) s := by
  induction h generalizing k with
  | skip | inc => exact stops_prev hk
  | seq _ _ ha hb => exact stops_prev (ha _ (hb _ hk))
  | zero he =>
    apply stops_prev
    simpa only [next, code, he, ↓reduceIte] using hk
  | step hp _ _ ha hb =>
    apply stops_prev
    simpa only [next, code, Nat.ne_of_gt hp, ↓reduceIte] using ha _ (hb _ hk)

private theorem stops_iff (c : Cmd) (s : Store) :
    Stops code [c] s ↔ ∃ t, Exec c s t := by
  constructor
  · intro h
    obtain ⟨t, ht, -⟩ := done_of_stops h
    exact ⟨t, ht⟩
  rintro ⟨t, ht⟩
  exact stops_cons ht [] ⟨0, rfl⟩

variable {S : Set (List Cmd)}

private def narrow : (l : Instr Location) → Inside S l → Instr S
  | .halt, _ => .halt
  | .jump q, h => .jump ⟨q, h⟩
  | .inc i q, h => .inc i ⟨q, h⟩
  | .branch i a b, h => .branch i ⟨a, h.1⟩ ⟨b, h.2⟩

private theorem narrow_halt (l : Instr Location) (h : Inside S l) :
    narrow l h = .halt ↔ l = .halt := by
  cases l <;> simp [narrow]

private def forget (x : S × Store) : Location × Store := (x.1.val, x.2)

private def program (h : ∀ q : S, Inside S (code q.val)) : S → Instr S :=
  fun q => narrow _ (h q)

private theorem commutes (h : ∀ q : S, Inside S (code q.val)) :
    Semiconj forget (next (program h)) (next code) := by
  rintro ⟨q, s⟩
  suffices ∀ (l : Instr Location) (he : Inside S l),
      forget (next (fun _ => narrow l he) (q, s)) = next (fun _ => l) (q.val, s) from
    this _ (h q)
  intro l he
  cases l with
  | halt | jump | inc => rfl
  | branch i a b =>
    by_cases hz : s i = 0 <;> simp [next, narrow, hz, forget]

private theorem restrict_stops (h : ∀ q : S, Inside S (code q.val)) (q : S) (s : Store) :
    Stops (program h) q s ↔ Stops code q.val s := by
  refine exists_congr fun n => ?_
  rw [program, narrow_halt]
  have e := (commutes h).iterate_right n (q, s)
  exact congrArg (fun a => code a.1 = .halt) e |>.to_iff

end Control

open Control

/-- Counter programs admit finite control independent of the initial register values. -/
theorem finite_control (c : Cmd) :
    ∃ (Q : Type) (_ : Fintype Q) (prog : Q → Instr Q) (start : Q),
      ∀ s, Stops prog start s ↔ ∃ t, Exec c s t := by
  let S := insert [] (frames c [])
  have hs : S.Finite := Set.Finite.insert _ (finite_frames c [])
  have hc : ∀ q : S, Inside S (code q.val) := by
    rintro ⟨q, hq⟩
    rcases Set.mem_insert_iff.mp hq with rfl | h
    · trivial
    exact closure (Set.mem_insert _ _) (Set.subset_insert _ _) h
  let q : S := ⟨[c], Set.mem_insert_of_mem _ (entry c [])⟩
  exact ⟨S, hs.fintype, program hc, q, fun s => (restrict_stops hc q s).trans (stops_iff c s)⟩

end NeuralCodes.Counter
