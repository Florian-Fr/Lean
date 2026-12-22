module

public import NeuralCodes.UniformWalk
import Mathlib.Tactic.FinCases

/-!
# Multiplicities in the uniform boundary walk

The eight steps assigned to a clause or a variable come in pairs. The nine closing
steps use each port once. All their other edges are used at least twice. Labelling
the steps by wires separates the multiplicity argument from the vertex labels.
-/

@[expose] public section

namespace NeuralCodes.SAT

variable {s : ℕ}

private def literalWire (φ : Formula s s) (i : Fin s) (b : Bool)
    (j : Fin s) (k : Fin 3) (f a : Bool) : Wire s s :=
  if φ j k = (i, b) then .input j f a else .axis

private def blockWire (φ : Formula s s) (g : Gate s s) (j : Fin s) : Fin 8 → Wire s s :=
  match g with
  | .lit i b =>
    let u := literalWire φ i b j 0 true true
    let v := literalWire φ i b j 1 true false
    let w := literalWire φ i b j 2 false false
    ![u, u, .axis, v, v, w, w, .axis]
  | .orGate _ _ => fun _ => .axis
  | .finish => ![.leg j true, .base j, .base j, .leg j true,
      .axis, .leg j false, .leg j false, .axis]

private def endWire (g : Gate s s) : Fin 9 → Wire s s :=
  match g with
  | .lit i true => ![.axis, .axis, .path i true, .stem i true, .stem i true, .path i true,
      .path i true, .stem i true, .sig i true]
  | .lit i false => ![.axis, .path i false, .stem i false, .stem i false, .path i false,
      .path i false, .stem i false, .sig i false, .axis]
  | .orGate j f =>
    let out := if f then Wire.input j false true else Wire.stop
    ![.axis, .axis, out, out, .axis, .axis, .axis, .input j f false, .input j f true]
  | .finish => ![.axis, .axis, .axis, .tail, .tail, .axis, .axis, .tail, .stop]

private def wireAt (φ : Formula s s) (g : Gate s s) : Slot s → Wire s s
  | .inl (j, r) => blockWire φ g j r
  | .inr r => endWire g r

private theorem slotEdge_eq (φ : Formula s s) (g : Gate s s) (r : Slot s) :
    slotEdge φ g r = edge (wireAt φ g r) := by
  rcases r with ⟨j, r⟩ | r
  · cases g with
    | lit i b =>
      by_cases e₀ : φ j 0 = (i, b) <;> by_cases e₁ : φ j 1 = (i, b) <;>
        by_cases e₂ : φ j 2 = (i, b) <;>
        simp only [slotEdge, blockVertex, wireAt, blockWire, literalWire, e₀, e₁, e₂,
          ↓reduceIte] <;>
        fin_cases r <;> first | rfl | exact Finset.pair_comm _ _
    | orGate | finish => fin_cases r <;> first | rfl | exact Finset.pair_comm _ _
  cases g with
  | lit i b | orGate i b =>
    cases b <;> fin_cases r <;> first | rfl | exact Finset.pair_comm _ _
  | finish => fin_cases r <;> first | rfl | exact Finset.pair_comm _ _

private theorem wire_used (φ : Formula s s) (g : Gate s s) (r : Slot s) :
    Uses φ g (wireAt φ g r) := by
  rcases r with ⟨j, r⟩ | r
  · cases g with
    | lit i b =>
      fin_cases r <;> simp [wireAt, blockWire, literalWire]
      all_goals first | trivial | split <;> simp_all [Uses, source, reader]
    | orGate | finish => fin_cases r <;> trivial
  cases g with
  | lit i b | orGate i b =>
    cases b <;> fin_cases r <;> simp [wireAt, endWire, Uses, source]
  | finish => fin_cases r <;> simp [wireAt, endWire, Uses]

private theorem wire_covered {φ : Formula s s} {g : Gate s s} {w : Wire s s}
    (hw : Uses φ g w) : ∃ r, wireAt φ g r = w := by
  cases w with
  | axis =>
    refine ⟨.inr 0, ?_⟩
    cases g with
    | lit i b => cases b <;> rfl
    | _ => rfl
  | leg i b =>
    obtain rfl : g = .finish := hw
    cases b
    · exact ⟨.inl (i, 5), rfl⟩
    · exact ⟨.inl (i, 0), rfl⟩
  | base i =>
    obtain rfl : g = .finish := hw
    exact ⟨.inl (i, 1), rfl⟩
  | sig i b =>
    obtain rfl : g = .lit i b := hw
    cases b
    · exact ⟨.inr 7, rfl⟩
    · exact ⟨.inr 8, rfl⟩
  | path i b =>
    obtain rfl : g = .lit i b := hw
    cases b
    · exact ⟨.inr 1, rfl⟩
    · exact ⟨.inr 2, rfl⟩
  | stem i b =>
    obtain rfl : g = .lit i b := hw
    cases b
    · exact ⟨.inr 2, rfl⟩
    · exact ⟨.inr 3, rfl⟩
  | input j f b =>
    rcases hw with rfl | rfl
    · cases b
      · exact ⟨.inr 7, rfl⟩
      · exact ⟨.inr 8, rfl⟩
    cases f <;> cases b
    · exact ⟨.inl (j, 5), by simp [wireAt, source, reader, blockWire, literalWire]⟩
    · exact ⟨.inr 2, rfl⟩
    · exact ⟨.inl (j, 3), by simp [wireAt, source, reader, blockWire, literalWire]⟩
    · exact ⟨.inl (j, 0), by simp [wireAt, source, reader, blockWire, literalWire]⟩
  | stop =>
    rcases hw with rfl | ⟨j, rfl⟩
    · exact ⟨.inr 8, rfl⟩
    · exact ⟨.inr 2, rfl⟩
  | tail =>
    obtain rfl : g = .finish := hw
    exact ⟨.inr 3, rfl⟩

/-- The steps of the uniform walk cover exactly the wires incident to the gate. -/
theorem slot_edges (φ : Formula s s) (g : Gate s s) (e : Finset (Vertex s s)) :
    (∃ i, slotEdge φ g i = e) ↔ ∃ w, Uses φ g w ∧ e = edge w := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, wire_used φ g i, slotEdge_eq φ g i⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨r, rfl⟩ := wire_covered hw
    exact ⟨r, slotEdge_eq φ g r⟩

/-- A second visit to each repeated step. Only a port may be fixed. -/
private def partner (g : Gate s s) : Slot s → Slot s
  | .inl (j, r) =>
    let permutation : Fin 8 → Fin 8 :=
      match g with
      | .finish => ![3, 2, 1, 0, 7, 6, 5, 4]
      | _ => ![1, 0, 7, 4, 3, 6, 5, 2]
    .inl (j, permutation r)
  | .inr r =>
    let permutation : Fin 9 → Fin 9 :=
      match g with
      | .lit _ true => ![1, 0, 5, 4, 7, 6, 2, 3, 8]
      | .lit _ false => ![8, 4, 3, 6, 5, 1, 2, 7, 0]
      | .orGate _ _ => ![1, 4, 3, 2, 5, 6, 0, 7, 8]
      | .finish => ![1, 2, 5, 4, 7, 6, 0, 3, 8]
    .inr (permutation r)

private theorem partner_same (φ : Formula s s) (g : Gate s s) (r : Slot s) :
    wireAt φ g (partner g r) = wireAt φ g r := by
  rcases r with ⟨j, r⟩ | r
  · cases g <;> fin_cases r <;> rfl
  cases g with
  | lit _ b => cases b <;> fin_cases r <;> rfl
  | _ => fin_cases r <;> rfl

private theorem partner_fixed {g : Gate s s} {r : Slot s} (hr : partner g r = r)
    (φ : Formula s s) : Port g (wireAt φ g r) := by
  rcases r with ⟨j, r⟩ | r
  · cases g <;> fin_cases r <;> simp [partner] at hr
  cases g with
  | lit _ b => cases b <;> fin_cases r <;> first | rfl | simp [partner] at hr
  | _ => fin_cases r <;> first | rfl | simp [partner] at hr

private def portSlot (g : Gate s s) (w : Wire s s) : Slot s :=
  match g, w with
  | .lit _ false, _ | .orGate _ _, .input _ _ false => .inr 7
  | _, _ => .inr 8

private theorem port_only {φ : Formula s s} {g : Gate s s} {r : Slot s}
    (h : Port g (wireAt φ g r)) : r = portSlot g (wireAt φ g r) := by
  rcases r with ⟨j, r⟩ | r
  · cases g <;> fin_cases r <;> simp [wireAt, blockWire, Port, literalWire] at h
    all_goals split_ifs at h <;> simp at h
  cases g with
  | lit _ b | orGate _ b =>
    cases b <;> fin_cases r <;> first | rfl | simp [wireAt, endWire, Port] at h
  | finish => fin_cases r <;> first | rfl | simp [wireAt, endWire, Port] at h

/-- A wire is traversed once if and only if it is a port. -/
theorem slot_unique (φ : Formula s s) (g : Gate s s) (e : Finset (Vertex s s)) :
    (∃! i, slotEdge φ g i = e) ↔ ∃ w, Port g w ∧ e = edge w := by
  constructor
  · rintro ⟨i, rfl, hu⟩
    have h : partner g i = i := hu _ (by simp only [slotEdge_eq, partner_same])
    exact ⟨_, partner_fixed h φ, slotEdge_eq φ g i⟩
  · rintro ⟨w, hp, rfl⟩
    obtain ⟨i, rfl⟩ := wire_covered (hp.uses φ)
    refine ⟨i, slotEdge_eq φ g i, fun j hj => ?_⟩
    simp only [slotEdge_eq] at hj
    have he := edge_injective hj
    exact (port_only (he.symm ▸ hp)).trans ((congrArg (portSlot g) he).trans (port_only hp).symm)

end NeuralCodes.SAT
