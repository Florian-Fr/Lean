module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Powerset
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic.Tauto

/-!
# Closed boundary walks for the disks

A triangle supplies the edges to be traversed exactly once. A return trip over each
other edge gives a walk with the prescribed support and multiplicities.
-/

@[expose] public section

namespace NeuralCodes.SAT

variable {V : Type*} [DecidableEq V]

/-- Consecutive unordered edges of a walk from `a` through a list of vertices. -/
def steps (a : V) : List V → List (Finset V)
  | [] => []
  | b :: l => {a, b} :: steps b l

/-- Last vertex of the walk, or its starting vertex if the list is empty. -/
def endAt (a : V) : List V → V
  | [] => a
  | b :: l => endAt b l

private theorem steps_length (a : V) (l : List V) : (steps a l).length = l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp [steps, ih]

/-- An endpoint of an edge occurs among the vertices of the walk. -/
theorem vertex_of_step {a : V} {l : List V} {e : Finset V} {v : V}
    (he : e ∈ steps a l) (hv : v ∈ e) : v ∈ a :: l := by
  induction l generalizing a with
  | nil => simp [steps] at he
  | cons b l ih =>
    rw [steps, List.mem_cons] at he
    rcases he with rfl | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [List.mem_cons]
      tauto
    · exact List.mem_cons_of_mem a (ih h)

private theorem excursion {a x : V} {l : List V} (hx : x ∈ a :: l) (y : V) :
    ∃ m : List V, endAt a m = endAt a l ∧ m.length = l.length + 2 ∧
      ∀ e, (steps a m).count e =
        (steps a l).count e + if {x, y} = e then 2 else 0 := by
  induction l generalizing a with
  | nil =>
    obtain rfl : x = a := by simpa using hx
    refine ⟨[y, x], rfl, rfl, fun e => ?_⟩
    simp only [steps, List.count_cons, beq_iff_eq, Finset.pair_comm y x]
    split <;> omega
  | cons b l ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · refine ⟨y :: x :: b :: l, rfl, rfl, fun e => ?_⟩
      simp only [steps, List.count_cons, beq_iff_eq, Finset.pair_comm y x]
      split_ifs <;> omega
    · obtain ⟨m, hend, hlen, hc⟩ := ih h
      refine ⟨b :: m, hend, by simp [hlen], fun e => ?_⟩
      simp only [steps, List.count_cons, hc]
      omega

private theorem steps_get (a : V) (l : List V) (i : ℕ) (hi : i < (steps a l).length) :
    (steps a l)[i] = {(a :: l)[i]'(by rw [steps_length] at hi; simp; omega),
      l[i]'(by rwa [steps_length] at hi)} := by
  induction l generalizing a i with
  | nil => simp [steps] at hi
  | cons b l ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [steps, List.getElem_cons_succ]
      exact ih b i (by simpa [steps] using hi)

omit [DecidableEq V] in
private theorem endAt_get (a : V) (l : List V) :
    (a :: l)[l.length]'(by simp) = endAt a l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => exact ih b

/-- Index a closed walk cyclically by omitting its repeated endpoint. -/
def cycleVertices (a : V) (l : List V) (i : Fin l.length) : V :=
  (a :: l)[i.val]'(by simp)

/-- The indexed steps of a closed walk include its return to the start. -/
theorem steps_eq_ofFn {a : V} {l : List V} [NeZero l.length]
    (h : endAt a l = a) (hlen : 3 ≤ l.length) :
    steps a l = List.ofFn fun i => {cycleVertices a l i, cycleVertices a l (i + 1)} := by
  refine List.ext_getElem (by simp [steps_length]) ?_
  intro i hi hi'
  rw [steps_get, List.getElem_ofFn]
  rw [steps_length] at hi
  simp only [cycleVertices, Fin.val_add, Fin.val_one',
    Nat.mod_eq_of_lt (show 1 < l.length by omega)]
  by_cases hlast : i + 1 = l.length
  · have he : (a :: l)[i + 1]'(by simp; omega) = a := by
      simpa only [hlast] using (endAt_get a l).trans h
    rw [List.getElem_cons_succ] at he
    simp [hlast, he]
  · simp only [Nat.mod_eq_of_lt (show i + 1 < l.length by omega), List.getElem_cons_succ]

/-- An element occurs once in the list exactly when its index is unique. -/
theorem count_ofFn_one {α : Type*} [DecidableEq α] {n : ℕ}
    (f : Fin n → α) (e : α) :
    (List.ofFn f).count e = 1 ↔ ∃! i, f i = e := by
  rw [List.count_ofFn, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have h : ∀ j, f j = e ↔ j = i := fun j => by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using
        (Finset.ext_iff.mp hi j)
    exact ⟨i, (h i).mpr rfl, fun j => (h j).mp⟩
  · rintro ⟨i, hi, hu⟩
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hu j, fun hj => hj.symm ▸ hi⟩

open scoped Classical

private def usable (r : V) (B R : Set (Finset V)) : Prop :=
  ∃ l : List V, endAt r l = r ∧ l.length = 3 + 2 * R.ncard ∧
    ∀ e, (steps r l).count e = (if e ∈ B then 1 else 0) + if e ∈ R then 2 else 0

private theorem usable_start {r s t : V} (hrs : r ≠ s) (hst : s ≠ t) (htr : t ≠ r) :
    usable r {{r, s}, {s, t}, {t, r}} ∅ := by
  refine ⟨[s, t, r], rfl, by simp, fun e => ?_⟩
  have h₁ : ({r, s} : Finset V) ≠ {s, t} := fun h => by
    have hv : r ∈ ({s, t} : Finset V) := h ▸ Finset.mem_insert_self _ _
    simp [hrs, htr.symm] at hv
  have h₂ : ({s, t} : Finset V) ≠ {t, r} := fun h => by
    have hv : s ∈ ({t, r} : Finset V) := h ▸ Finset.mem_insert_self _ _
    simp [hst, hrs.symm] at hv
  have h₃ : ({t, r} : Finset V) ≠ {r, s} := fun h => by
    have hv : t ∈ ({r, s} : Finset V) := h ▸ Finset.mem_insert_self _ _
    simp [htr, hst.symm] at hv
  simp [steps, List.count_cons]
  split_ifs <;> grind

private theorem usable_all {r s t : V} (hrs : r ≠ s) (hst : s ≠ t) (htr : t ≠ r)
    {E P : Set (Finset V)} (hE : E.Finite)
    (conn : ∀ S : Set V, r ∈ S → s ∈ S → t ∈ S →
      (∀ x ∈ S, ∀ y, {x, y} ∈ E → y ∈ S) →
      ∀ e ∈ E, ∃ x ∈ S, ∃ y, x ≠ y ∧ e = {x, y}) :
    usable r {{r, s}, {s, t}, {t, r}} (E ∪ ({{r, s}, {s, t}, {t, r}} \ P)) := by
  let B : Set (Finset V) := {{r, s}, {s, t}, {t, r}}
  let F := E ∪ (B \ P)
  have hF : F.Finite := hE.union (Set.Finite.sdiff (by simp [B]))
  let choices := {R | R ⊆ F ∧ usable r B R}
  have hchoices : choices.Finite :=
    hF.powerset.subset fun _ h => h.1
  obtain ⟨R, ⟨hrf, ⟨l, hend, hlen, hc⟩⟩, hmax⟩ := hchoices.exists_maximal
    ⟨∅, Set.empty_subset _, usable_start hrs hst htr⟩
  have hR := hF.subset hrf
  let S : Set V := {v | v ∈ r :: l}
  have extend : ∀ x ∈ S, ∀ y, {x, y} ∈ F → {x, y} ∈ R := by
    intro x hx y hxy
    by_contra hn
    obtain ⟨m, hm, hml, hmc⟩ := excursion (show x ∈ r :: l from hx) y
    have hchoice : insert {x, y} R ∈ choices := by
      refine ⟨Set.insert_subset_iff.mpr ⟨hxy, hrf⟩, m, hm.trans hend, ?_, fun e => ?_⟩
      · rw [hml, hlen, Set.ncard_insert_of_notMem hn hR]
        omega
      · rw [hmc, hc]
        simp only [Set.mem_insert_iff]
        split_ifs <;> grind
    exact hn (hmax hchoice (Set.subset_insert _ _) (Set.mem_insert _ _))
  have included : ∀ e ∈ B ∪ R, ∀ v ∈ e, v ∈ S := by
    intro e he v hv
    refine vertex_of_step (List.count_pos_iff.mp ?_) hv
    rw [hc]
    rcases he with h | h <;> simp [h]
  have hr : r ∈ S := List.mem_cons_self
  have hs : s ∈ S := included {s, t} (by simp [B]) _ (by simp)
  have ht : t ∈ S := included {t, r} (by simp [B]) _ (by simp)
  have closed : ∀ x ∈ S, ∀ y, {x, y} ∈ E → y ∈ S :=
    fun x hx y he => included {x, y} (.inr (extend x hx y (.inl he))) y (by simp)
  have heq : F = R := by
    refine Set.Subset.antisymm ?_ hrf
    intro e he
    rcases he with h | ⟨hb, hp⟩
    · obtain ⟨x, hx, y, _, rfl⟩ := conn S hr hs ht closed e h
      exact extend x hx y (.inl h)
    · simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl | rfl
      · exact extend r hr s (.inr ⟨by simp [B], hp⟩)
      · exact extend s hs t (.inr ⟨by simp [B], hp⟩)
      · exact extend t ht r (.inr ⟨by simp [B], hp⟩)
  change usable r B F
  rw [heq]
  exact ⟨l, hend, hlen, hc⟩

/-- A closed boundary walk for a disk with designated ports in a triangle. Each
edge outside the ports occurs at least twice. The protected edges in `E` are
accessible from the triangle if every set of vertices containing the triangle
and closed under those edges contains an endpoint of each of them. -/
theorem exists_gate_walk {r s t : V} {E P : Set (Finset V)}
    (hrs : r ≠ s) (hst : s ≠ t) (htr : t ≠ r) (hE : E.Finite)
    (hP : P ⊆ {{r, s}, {s, t}, {t, r}}) (disj : Disjoint E P)
    (conn : ∀ S : Set V, r ∈ S → s ∈ S → t ∈ S →
      (∀ x ∈ S, ∀ y, {x, y} ∈ E → y ∈ S) →
      ∀ e ∈ E, ∃ x ∈ S, ∃ y, x ≠ y ∧ e = {x, y}) :
    ∃ (n : ℕ) (_ : NeZero n) (w : Fin n → V), 3 ≤ n ∧
      (∀ i, w i ≠ w (i + 1)) ∧
      (∀ e, (∃ i, {w i, w (i + 1)} = e) ↔ e ∈ E ∪ {{r, s}, {s, t}, {t, r}}) ∧
      (∀ e, (∃! i, {w i, w (i + 1)} = e) ↔ e ∈ P) ∧
      n ≤ 9 + 2 * E.ncard := by
  let B : Set (Finset V) := {{r, s}, {s, t}, {t, r}}
  obtain ⟨l, hend, hlen, hc⟩ := usable_all (P := P) hrs hst htr hE conn
  have h3 : 3 ≤ l.length := by omega
  let : NeZero l.length := ⟨by omega⟩
  let w := cycleVertices r l
  let f : Fin l.length → Finset V := fun i => {w i, w (i + 1)}
  have hcount : ∀ e, (List.ofFn f).count e =
      (if e ∈ B then 1 else 0) + if e ∈ E ∪ (B \ P) then 2 else 0 := by
    intro e
    rw [← steps_eq_ofFn hend h3]
    rw [hc]
    unfold B
    split_ifs <;> rfl
  have hf : ∀ e, (∃ i, f i = e) ↔ e ∈ E ∪ B := by
    intro e
    rw [← List.mem_ofFn, ← List.count_pos_iff, hcount]
    simp only [Set.mem_union, Set.mem_sdiff]
    split_ifs <;> grind
  refine ⟨l.length, inferInstance, w, h3, ?_, hf, ?_, ?_⟩
  · have hcard : ∀ e ∈ E ∪ B, e.card = 2 := by
      intro e he
      rcases he with h | h
      · obtain ⟨x, _, y, hxy, rfl⟩ := conn Set.univ trivial trivial trivial
          (fun _ _ _ _ => trivial) e h
        exact Finset.card_pair hxy
      · simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with rfl | rfl | rfl
        · exact Finset.card_pair hrs
        · exact Finset.card_pair hst
        · exact Finset.card_pair htr
    intro i he
    have ht := hcard (f i) ((hf _).mp ⟨i, rfl⟩)
    simp [f, he] at ht
  · intro e
    change (∃! i, f i = e) ↔ _
    rw [← count_ofFn_one, hcount]
    have h₁ : e ∈ P → e ∈ B := fun h => hP h
    have h₂ : e ∈ E → e ∉ P := fun h => Set.disjoint_left.mp disj h
    simp only [Set.mem_union, Set.mem_sdiff]
    split_ifs <;> grind
  · have hB : B.ncard ≤ 3 := by
      unfold B
      refine (Set.ncard_insert_le _ _).trans ?_
      have h := Set.ncard_insert_le ({s, t} : Finset V) {({t, r} : Finset V)}
      rw [Set.ncard_singleton] at h
      omega
    have hdiff := Set.ncard_le_ncard (Set.sdiff_subset (s := B) (t := P)) (by simp [B])
    have hbound := Set.ncard_union_le E (B \ P)
    change l.length = 3 + 2 * (E ∪ (B \ P)).ncard at hlen
    omega

end NeuralCodes.SAT
