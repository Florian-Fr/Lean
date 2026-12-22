module

public import NeuralCodes.GateWalk

/-!
# Constructing the walks of the gates

Starting with the triangle containing the ports, insert a return trip along each
protected wire once its starting vertex occurs in the walk. Three scans suffice.
The first visits both poles via the axis. The second reaches the starting points
of the bases and stems. The third incorporates every remaining protected wire.
-/

@[expose] public section

namespace NeuralCodes.SAT

open Vertex

variable {m n : ℕ}

namespace Builder

/-- Insert a return trip to `y` at the first occurrence of `x`. -/
def extend {V : Type*} [DecidableEq V] (x y a : V) (l : List V) : List V :=
  if x = a then y :: a :: l else
    match l with
    | [] => []
    | b :: m => b :: extend x y b m

private theorem extend_spec {V : Type*} [DecidableEq V] {x a : V} {l : List V}
    (hx : x ∈ a :: l) (y : V) :
    let m := extend x y a l
    endAt a m = endAt a l ∧ m.length = l.length + 2 ∧ (a :: l ⊆ a :: m) ∧
      ∀ e, (steps a m).count e =
        (steps a l).count e + if {x, y} = e then 2 else 0 := by
  induction l generalizing a with
  | nil =>
    obtain rfl : x = a := by simpa using hx
    simp only [extend, ite_true]
    refine ⟨rfl, rfl, by simp, fun e => ?_⟩
    simp only [steps, List.count_cons, beq_iff_eq, Finset.pair_comm y x]
    split_ifs <;> omega
  | cons b l ih =>
    rw [extend]
    split
    · subst a
      refine ⟨rfl, rfl, ?_, fun e => ?_⟩
      · intro v hv
        simp only [List.mem_cons] at *
        tauto
      simp only [steps, List.count_cons, beq_iff_eq, Finset.pair_comm y x]
      split_ifs <;> omega
    · rename_i hne
      obtain ⟨hend, hlen, hs, hc⟩ := ih ((List.mem_cons.mp hx).resolve_left hne)
      refine ⟨hend, by simp [hlen], List.cons_subset_cons _ hs, fun e => ?_⟩
      simp only [steps, List.count_cons, hc]
      omega

/-- List the wires by kind and by variable or clause. -/
def wires (m n : ℕ) : List (Wire m n) :=
  [.axis, .stop, .tail] ++
  (List.finRange m).flatMap (fun i => [.leg i false, .leg i true, .base i,
    .sig i false, .sig i true, .path i false, .path i true, .stem i false, .stem i true]) ++
  (List.finRange n).flatMap (fun j => [.input j true false, .input j true true,
    .input j false false, .input j false true])

private theorem mem_wires (w : Wire m n) : w ∈ wires m n := by
  cases w <;> simp [wires] <;> grind

/-- Order the endpoints with the axis starting at the chosen pole. -/
def ends (b : Bool) : Wire m n → Vertex m n × Vertex m n
  | .axis => (pole b, pole (!b))
  | .leg i a => (pole a, foot i a)
  | .base i => (foot i true, foot i false)
  | .sig i a => (pole a, tip i a)
  | .path i a => (pole a, aux i a)
  | .stem i a => (aux i a, tip i a)
  | .input j f a => (pole a, node j f)
  | .stop => (pole true, last)
  | .tail => (pole false, last)

private theorem ends_eq (b : Bool) (w : Wire m n) :
    {(ends b w).1, (ends b w).2} = edge w := by
  cases w <;> try rfl
  cases b
  · exact Finset.pair_comm _ _
  · rfl

/-- Current walk after the starting pole and wires with a return trip in it. -/
structure State (m n : ℕ) where
  path : List (Vertex m n)
  done : Finset (Wire m n)

variable (φ : Formula m n) (g : Gate m n) (b : Bool)

/-- A wire of this gate that requires a return trip. -/
def eligible (w : Wire m n) : Prop := Uses φ g w ∧ ¬Port g w

instance (w : Wire m n) : Decidable (eligible φ g w) := by
  cases w <;> unfold eligible <;> simp only [Uses, Port] <;> infer_instance

/-- Insert a return trip along a reachable wire at most once. -/
def step (s : State m n) (w : Wire m n) : State m n :=
  if eligible φ g w ∧ w ∉ s.done ∧ (ends b w).1 ∈ pole b :: s.path then
    ⟨extend (ends b w).1 (ends b w).2 (pole b) s.path, insert w s.done⟩
  else s

/-- Scan the wires in enumeration order. -/
def pass (s : State m n) : State m n :=
  (wires m n).foldl (step φ g b) s

/-- A closed walk with multiplicities given by its triangle and recorded return trips. -/
def valid (T : Finset (Finset (Vertex m n))) (s : State m n) : Prop :=
  endAt (pole b) s.path = pole b ∧ s.path.length = 3 + 2 * s.done.card ∧
  (∀ w ∈ s.done, eligible φ g w) ∧
  ∀ e, (steps (pole b) s.path).count e =
    (if e ∈ T then 1 else 0) + if e ∈ s.done.image edge then 2 else 0

private theorem step_valid {T : Finset (Finset (Vertex m n))} {s : State m n}
    (hs : valid φ g b T s) (w : Wire m n) : valid φ g b T (step φ g b s w) := by
  rw [step]
  split
  · rename_i h
    obtain ⟨he, hn, hx⟩ := h
    obtain ⟨hend, hlen, _, hc⟩ := extend_spec hx (ends b w).2
    obtain ⟨her, hl, hel, hcount⟩ := hs
    refine ⟨hend.trans her, ?_, ?_, ?_⟩
    · simp only [hlen, hl, Finset.card_insert_of_notMem hn]
      omega
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hmem
      · exact he
      · exact hel u hmem
    · intro e
      have hnot : edge w ∉ s.done.image edge := by
        rintro hw
        obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hw
        exact hn (edge_injective heq ▸ hu)
      simp only [hc, hcount, ends_eq, Finset.image_insert, Finset.mem_insert]
      split_ifs <;> grind
  · exact hs

private theorem pass_valid {T : Finset (Finset (Vertex m n))} {s : State m n}
    (hs : valid φ g b T s) : valid φ g b T (pass φ g b s) := by
  unfold pass
  generalize wires m n = ws
  induction ws generalizing s with
  | nil => exact hs
  | cons w ws ih => exact ih (step_valid φ g b hs w)

private theorem pass_progress (s : State m n) :
    ∀ w, eligible φ g w → (ends b w).1 ∈ pole b :: s.path → w ∈ (pass φ g b s).done := by
  suffices ∀ ws : List (Wire m n), ∀ u : State m n, ∀ w, eligible φ g w →
      w ∈ u.done ∨ (w ∈ ws ∧ (ends b w).1 ∈ pole b :: u.path) →
      w ∈ (ws.foldl (step φ g b) u).done by
    exact fun w he hv => this _ s w he (.inr ⟨mem_wires w, hv⟩)
  intro ws
  induction ws with
  | nil => simp
  | cons a ws ih =>
    intro u w he hw
    rw [List.foldl_cons]
    refine ih _ w he ?_
    rw [step]
    split
    · rename_i h
      rcases hw with hw | ⟨hw, hx⟩
      · exact .inl (Finset.mem_insert_of_mem hw)
      rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl (Finset.mem_insert_self _ _)
      · exact .inr ⟨hw, (extend_spec h.2.2 _).2.2.1 hx⟩
    · rename_i h
      rcases hw with hw | ⟨hw, hx⟩
      · exact .inl hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl (by_contra fun hn => h ⟨he, hn, hx⟩)
      · exact .inr ⟨hw, hx⟩

private theorem visited {T : Finset (Finset (Vertex m n))} {s : State m n}
    (h : valid φ g b T s) {w : Wire m n} (hw : w ∈ s.done)
    {v : Vertex m n} (hv : v ∈ edge w) : v ∈ pole b :: s.path := by
  refine vertex_of_step (List.count_pos_iff.mp ?_) hv
  simp [h.2.2.2, Finset.mem_image_of_mem edge hw]

/-- Three scans starting from the triangle of a gate. -/
def build (s t : Vertex m n) : State m n :=
  let p := pass φ g b
  p (p (p ⟨[s, t, pole b], ∅⟩))

/-- The scans visit every eligible wire and preserve the multiplicity formula. -/
theorem build_spec {s t : Vertex m n}
    (hrs : pole b ≠ s) (hst : s ≠ t) (htr : t ≠ pole b) :
    valid φ g b {{pole b, s}, {s, t}, {t, pole b}} (build φ g b s t) ∧
      ∀ w, eligible φ g w → w ∈ (build φ g b s t).done := by
  let r : Vertex m n := pole b
  let T : Finset (Finset (Vertex m n)) := {{r, s}, {s, t}, {t, r}}
  let u₀ : State m n := ⟨[s, t, r], ∅⟩
  let u₁ := pass φ g b u₀
  let u₂ := pass φ g b u₁
  have h₀ : valid φ g b T u₀ := by
    refine ⟨rfl, by simp [u₀], by simp [u₀], fun e => ?_⟩
    have h₁ : ({r, s} : Finset _) ≠ {s, t} := fun h => by
      have hv : r ∈ ({s, t} : Finset _) := h ▸ Finset.mem_insert_self _ _
      simp [r, hrs, htr.symm] at hv
    have h₂ : ({s, t} : Finset _) ≠ {t, r} := fun h => by
      have hv : s ∈ ({t, r} : Finset _) := h ▸ Finset.mem_insert_self _ _
      simp [r, hst, hrs.symm] at hv
    have h₃ : ({t, r} : Finset _) ≠ {r, s} := fun h => by
      have hv : t ∈ ({r, s} : Finset _) := h ▸ Finset.mem_insert_self _ _
      simp [r, htr, hst.symm] at hv
    simp [steps, List.count_cons, u₀, T, ← show r = pole b from rfl]
    split_ifs <;> grind
  have h₁ : valid φ g b T u₁ := pass_valid φ g b h₀
  have h₂ : valid φ g b T u₂ := pass_valid φ g b h₁
  have poles (u : State m n) (hu : valid φ g b T (pass φ g b u)) (a : Bool) :
      pole a ∈ pole b :: (pass φ g b u).path := by
    have ha : Wire.axis ∈ (pass φ g b u).done :=
      pass_progress φ g b u .axis ⟨trivial, id⟩ List.mem_cons_self
    exact visited φ g b hu ha (by cases a <;> simp [edge])
  refine ⟨pass_valid φ g b h₂, fun w hw => pass_progress φ g b u₂ w hw ?_⟩
  cases w with
  | base i =>
    have hleg := pass_progress φ g b u₁ (.leg i true) ⟨hw.1, id⟩ (poles u₀ h₁ true)
    exact visited φ g b h₂ hleg (by simp [ends, edge])
  | stem i a =>
    have hpath := pass_progress φ g b u₁ (.path i a) ⟨hw.1, id⟩ (poles u₀ h₁ a)
    exact visited φ g b h₂ hpath (by simp [ends, edge])
  | _ => exact poles u₁ h₂ _

/-- Package the walk, its correctness, and the length bound for a chosen triangle. -/
def fromTriangle (s t : Vertex m n)
    (hrs : pole b ≠ s) (hst : s ≠ t) (htr : t ≠ pole b)
    (hP : ∀ w, Port g w → edge w ∈ ({{pole b, s}, {s, t}, {t, pole b}} :
      Finset (Finset (Vertex m n))))
    (h₁ : ∃ w, Uses φ g w ∧ edge w = {pole b, s})
    (h₂ : ∃ w, Uses φ g w ∧ edge w = {s, t})
    (h₃ : ∃ w, Uses φ g w ∧ edge w = {t, pole b}) :
    {q : Route φ g // q.len ≤ 3 + 2 * ({w | Uses φ g w} : Set (Wire m n)).ncard} := by
  let T : Finset (Finset (Vertex m n)) := {{pole b, s}, {s, t}, {t, pole b}}
  let u := build φ g b s t
  let l := u.path
  have h := build_spec φ g b hrs hst htr
  have hlen : l.length = 3 + 2 * u.done.card := h.1.2.1
  have hl : 3 ≤ l.length := by omega
  let : NeZero l.length := ⟨by omega⟩
  let f := cycleVertices (pole b) l
  let F := fun i => ({f i, f (i + 1)} : Finset (Vertex m n))
  have hcount : ∀ e, (List.ofFn F).count e =
      (if e ∈ T then 1 else 0) + if e ∈ u.done.image edge then 2 else 0 := by
    intro e
    rw [← steps_eq_ofFn h.1.1 hl]
    exact h.1.2.2.2 e
  have hf : ∀ e, (∃ i, F i = e) ↔ ∃ w, Uses φ g w ∧ e = edge w := by
    intro e
    rw [← List.mem_ofFn, ← List.count_pos_iff, hcount]
    constructor
    · intro hp
      by_cases ht : e ∈ T
      · simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact h₁.imp fun _ hw => ⟨hw.1, hw.2.symm⟩
        · exact h₂.imp fun _ hw => ⟨hw.1, hw.2.symm⟩
        · exact h₃.imp fun _ hw => ⟨hw.1, hw.2.symm⟩
      · have hu : e ∈ u.done.image edge := by split_ifs at hp <;> grind
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
        exact ⟨w, (h.1.2.2.1 w hw).1, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      by_cases hp : Port g w
      · have ht : edge w ∈ T := hP w hp
        simp [ht]
      · have hu : edge w ∈ u.done.image edge :=
          Finset.mem_image_of_mem edge (h.2 w ⟨hw, hp⟩)
        simp [hu]
  refine ⟨⟨l.length, f, hl, ?_, hf, ?_, ?_⟩, ?_⟩
  · intro i he
    obtain ⟨w, _, hw⟩ := (hf _).mp ⟨i, rfl⟩
    have hc : (F i).card = 2 := hw.symm ▸ edge_card w
    simp [F, he] at hc
  · intro e
    change (∃! i, F i = e) ↔ _
    rw [← count_ofFn_one, hcount]
    constructor
    · intro hone
      have hx : 0 < (List.ofFn F).count e := by rw [hcount, hone]; decide
      obtain ⟨w, hw, rfl⟩ := (hf e).mp (List.mem_ofFn.mp (List.count_pos_iff.mp hx))
      refine ⟨w, ?_, rfl⟩
      by_contra hp
      have hu : edge w ∈ u.done.image edge :=
        Finset.mem_image_of_mem edge (h.2 w ⟨hw, hp⟩)
      split_ifs at hone <;> grind
    · rintro ⟨w, hw, rfl⟩
      have ht : edge w ∈ T := hP w hw
      have hn : edge w ∉ u.done.image edge := by
        intro hmem
        obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hmem
        exact (h.1.2.2.1 a ha).2 (edge_injective he ▸ hw)
      simp [ht, hn]
  · have hbound : u.done.card ≤ Nat.card (Wire m n) := by
      rw [Nat.card_eq_fintype_card]
      exact Finset.card_le_univ _
    omega
  · change l.length ≤ _
    have hsub : (u.done : Set (Wire m n)) ⊆ {w | Uses φ g w} :=
      fun w hw => (h.1.2.2.1 w hw).1
    have hc := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset] at hc
    omega

/-- Choose the triangle corresponding to the kind of gate and compute the route. -/
def plan :
    {q : Route φ g // q.len ≤ 3 + 2 * ({w | Uses φ g w} : Set (Wire m n)).ncard} := by
  cases g with
  | lit i b =>
    refine fromTriangle φ _ b (aux i b) (tip i b) (by simp) (by simp) (by simp) ?_
      ⟨.path i b, rfl, rfl⟩ ⟨.stem i b, rfl, rfl⟩ ⟨.sig i b, rfl, Finset.pair_comm _ _⟩
    intro w hw
    cases w <;> simp [Port] at hw
    obtain ⟨rfl, rfl⟩ := hw
    simp [edge, Finset.pair_comm (tip _ _) (pole _)]
  | orGate j f =>
    refine fromTriangle φ _ true (pole false) (node j f) (by simp) (by simp) (by simp) ?_
      ⟨.axis, trivial, rfl⟩ ⟨.input j f false, .inl rfl, rfl⟩
      ⟨.input j f true, .inl rfl, Finset.pair_comm _ _⟩
    intro w hw
    cases w <;> simp [Port] at hw
    obtain ⟨rfl, rfl⟩ := hw
    rename_i b
    cases b <;> simp [edge, Finset.pair_comm (node _ _) (pole _)]
  | finish =>
    refine fromTriangle φ _ true (pole false) last (by simp) (by simp) (by simp) ?_
      ⟨.axis, trivial, rfl⟩ ⟨.tail, rfl, rfl⟩ ⟨.stop, .inl rfl, Finset.pair_comm _ _⟩
    intro w hw
    cases w <;> simp [Port] at hw
    simp [edge, Finset.pair_comm last (pole _)]

end Builder

/-- Construct the boundary walk of a gate by three scans of the wires. -/
def makeRoute (φ : Formula m n) (g : Gate m n) : Route φ g :=
  (Builder.plan φ g).val

/-- Each wire used by a gate contributes at most two steps beyond the initial triangle. -/
theorem makeRoute_bound (φ : Formula m n) (g : Gate m n) :
    (makeRoute φ g).len ≤ 3 + 2 * ({w | Uses φ g w} : Set (Wire m n)).ncard :=
  (Builder.plan φ g).property

end NeuralCodes.SAT
