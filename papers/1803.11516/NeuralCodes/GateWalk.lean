module

public import NeuralCodes.Walk
public import NeuralCodes.Wires

/-!
# Boundary walks of formula gates

Each gate has a triangle containing its ports. The other edges either touch
the triangle or can be reached from it along protected edges.
-/

@[expose] public section

namespace NeuralCodes.SAT

open Vertex

variable {m n : ℕ}

/-- The walk for a gate visits its ports once and each other incident wire
at least twice. Its length is bounded by the number of wires. -/
structure Route (φ : Formula m n) (g : Gate m n) where
  len : ℕ
  [nz : NeZero len]
  walk : Fin len → Vertex m n
  size : 3 ≤ len
  adj : ∀ i, walk i ≠ walk (i + 1)
  edges : ∀ e, (∃ i, {walk i, walk (i + 1)} = e) ↔ ∃ w, Uses φ g w ∧ e = edge w
  unique : ∀ e, (∃! i, {walk i, walk (i + 1)} = e) ↔ ∃ w, Port g w ∧ e = edge w
  bound : len ≤ 9 + 2 * Nat.card (Wire m n)

attribute [instance] Route.nz

private theorem connected {φ : Formula m n} {g : Gate m n} {b : Bool}
    {S : Set (Vertex m n)} (hb : pole b ∈ S)
    (closed : ∀ x ∈ S, ∀ y w, Uses φ g w → ¬Port g w → edge w = {x, y} → y ∈ S)
    (w : Wire m n) (hw : Uses φ g w) :
    ∃ x ∈ S, ∃ y, x ≠ y ∧ edge w = {x, y} := by
  have hpole : ∀ a, pole a ∈ S := by
    intro a
    cases b <;> cases a
    · exact hb
    · exact closed _ hb _ .axis trivial id (Finset.pair_comm _ _)
    · exact closed _ hb _ .axis trivial id rfl
    · exact hb
  cases w with
  | base i =>
    have hf : foot i true ∈ S := closed _ (hpole true) _ (.leg i true) hw id rfl
    exact ⟨_, hf, foot i false, by simp, rfl⟩
  | stem i a =>
    have hf : aux i a ∈ S := closed _ (hpole a) _ (.path i a) hw id rfl
    exact ⟨_, hf, tip i a, by simp, rfl⟩
  | _ =>
    simp only [edge]
    refine ⟨_, hpole _, _, ?_, rfl⟩
    simp

private theorem route_of_triangle {φ : Formula m n} {g : Gate m n} (b : Bool)
    (s t : Vertex m n) (hrs : pole b ≠ s) (hst : s ≠ t) (htr : t ≠ pole b)
    (hP : ∀ w, Port g w → edge w ∈ ({{pole b, s}, {s, t}, {t, pole b}} :
      Set (Finset (Vertex m n))))
    (h₁ : ∃ w, Uses φ g w ∧ edge w = {pole b, s})
    (h₂ : ∃ w, Uses φ g w ∧ edge w = {s, t})
    (h₃ : ∃ w, Uses φ g w ∧ edge w = {t, pole b}) :
    Nonempty (Route φ g) := by
  let I := {w | Uses φ g w ∧ ¬Port g w}
  let E := edge '' I
  let P := edge '' {w | Port g w}
  let T : Set (Finset (Vertex m n)) := {{pole b, s}, {s, t}, {t, pole b}}
  have hPT : P ⊆ T := by
    rintro _ ⟨w, hw, rfl⟩
    exact hP w hw
  have hdisj : Disjoint E P := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    exact hu.2 (edge_injective he ▸ hv)
  have hET : ∀ e, e ∈ E ∪ T ↔ ∃ w, Uses φ g w ∧ e = edge w := by
    intro e
    constructor
    · rintro (⟨w, hw, rfl⟩ | h)
      · exact ⟨w, hw.1, rfl⟩
      · simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with rfl | rfl | rfl
        · exact h₁.imp fun _ hw => ⟨hw.1, hw.2.symm⟩
        · exact h₂.imp fun _ hw => ⟨hw.1, hw.2.symm⟩
        · exact h₃.imp fun _ hw => ⟨hw.1, hw.2.symm⟩
    · rintro ⟨w, hw, rfl⟩
      by_cases hp : Port g w
      · exact .inr (hP w hp)
      · exact .inl ⟨w, ⟨hw, hp⟩, rfl⟩
  have hconn : ∀ S : Set (Vertex m n), pole b ∈ S → s ∈ S → t ∈ S →
      (∀ x ∈ S, ∀ y, {x, y} ∈ E → y ∈ S) →
      ∀ e ∈ E, ∃ x ∈ S, ∃ y, x ≠ y ∧ e = {x, y} := by
    rintro S hr _ _ hc _ ⟨w, hw, rfl⟩
    exact connected hr (fun x hx y u hu hn he => hc x hx y ⟨u, ⟨hu, hn⟩, he⟩) w hw.1
  obtain ⟨l, nz, f, h₃, ha, he, hu, hl⟩ :=
    exists_gate_walk hrs hst htr ((Set.toFinite I).image edge) hPT hdisj hconn
  refine ⟨⟨l, f, h₃, ha, fun e => (he e).trans (hET e), ?_, ?_⟩⟩
  · intro e
    rw [hu]
    exact ⟨fun ⟨w, hw, he⟩ => ⟨w, hw, he.symm⟩, fun ⟨w, hw, he⟩ => ⟨w, hw, he.symm⟩⟩
  · have hbound : E.ncard ≤ Nat.card (Wire m n) :=
      (Set.ncard_image_le (Set.toFinite I)).trans (Set.ncard_le_card I)
    change l ≤ 9 + 2 * E.ncard at hl
    omega

/-- Each formula gate admits a boundary walk of linear length in the number of wires. -/
theorem route_exists (φ : Formula m n) (g : Gate m n) : Nonempty (Route φ g) := by
  cases g with
  | lit i b =>
    refine route_of_triangle b (aux i b) (tip i b) (by simp) (by simp) (by simp) ?_
      ⟨.path i b, rfl, rfl⟩ ⟨.stem i b, rfl, rfl⟩ ⟨.sig i b, rfl, Finset.pair_comm _ _⟩
    intro w hw
    cases w <;> simp [Port] at hw
    obtain ⟨rfl, rfl⟩ := hw
    simp [edge, Finset.pair_comm (tip _ _) (pole _)]
  | orGate j f =>
    refine route_of_triangle true (pole false) (node j f) (by simp) (by simp) (by simp) ?_
      ⟨.axis, trivial, rfl⟩ ⟨.input j f false, .inl rfl, rfl⟩
      ⟨.input j f true, .inl rfl, Finset.pair_comm _ _⟩
    intro w hw
    cases w <;> simp [Port] at hw
    obtain ⟨rfl, rfl⟩ := hw
    rename_i b
    cases b <;> simp [edge, Finset.pair_comm (node _ _) (pole _)]
  | finish =>
    refine route_of_triangle true (pole false) last (by simp) (by simp) (by simp) ?_
      ⟨.axis, trivial, rfl⟩ ⟨.tail, rfl, rfl⟩ ⟨.stop, .inl rfl, Finset.pair_comm _ _⟩
    intro w hw
    cases w <;> simp [Port] at hw
    simp [edge, Finset.pair_comm last (pole _)]

end NeuralCodes.SAT
