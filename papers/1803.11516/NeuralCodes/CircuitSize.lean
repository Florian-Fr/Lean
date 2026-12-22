module

public import NeuralCodes.Circuit
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators

/-!
# Linear size bounds for the formula complex

The vertex list includes both endpoints of every wire and the interior of every gate.
There are two exceptional wires. All others are incident to at most two gates.
Every variable contributes at most the subsets of its six vertices. Each step of a gate's
boundary walk contributes at most three triangles and their subfaces.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes.SAT

open Vertex

variable {m n : ℕ}

theorem card_wires (m n : ℕ) : Fintype.card (Wire m n) = 9 * m + 4 * n + 3 := by
  rw [← Fintype.card_congr (Wire.proxyTypeEquiv m n)]
  simp [Fintype.card_sigma]
  omega

theorem card_gates (m n : ℕ) : Fintype.card (Gate m n) = 2 * m + 2 * n + 1 := by
  rw [← Fintype.card_congr (Gate.proxyTypeEquiv m n)]
  simp [Fintype.card_sigma]
  omega

open scoped Classical in
/-- Every wire other than the axis and the stop belongs to at most two gates.
Double counting bounds the total number of incidences. -/
theorem card_uses (φ : Formula m n) :
    ∑ g : Gate m n, ({w | Uses φ g w} : Set (Wire m n)).ncard ≤
      (9 * m + 4 * n + 3) * 2 + 2 * (2 * m + 2 * n + 1) := by
  let G := Fintype.card (Gate m n)
  have hcount (g : Gate m n) : ({w | Uses φ g w} : Set (Wire m n)).ncard =
      ∑ w : Wire m n, if Uses φ g w then 1 else 0 := by
    rw [show ({w | Uses φ g w} : Set (Wire m n)) =
      ↑(univ.filter (Uses φ g)) by ext; simp, Set.ncard_coe_finset, sum_boole, Nat.cast_id]
  have hwire (w : Wire m n) : (∑ g : Gate m n, if Uses φ g w then 1 else 0) ≤
      2 + (if w = .axis then G else 0) + (if w = .stop then G else 0) := by
    rw [sum_boole, Nat.cast_id]
    by_cases h : w = .axis ∨ w = .stop
    · have hG := card_le_univ (univ.filter fun g : Gate m n => Uses φ g w)
      rcases h with rfl | rfl <;> simp [G] <;> omega
    have small : ∃ a b : Gate m n, ∀ g, Uses φ g w → g = a ∨ g = b := by
      cases w with
      | input j f b => exact ⟨.orGate j f, source φ j f b, fun _ => id⟩
      | axis | stop => simp at h
      | sig i b | path i b | stem i b => exact ⟨.lit i b, .finish, fun _ => Or.inl⟩
      | _ => exact ⟨.finish, .finish, fun _ => Or.inl⟩
    obtain ⟨a, b, hsmall⟩ := small
    have hh : univ.filter (fun g => Uses φ g w) ⊆ ({a, b} : Finset (Gate m n)) := by
      intro g hg
      simpa using hsmall g (mem_filter.mp hg).2
    have hle := (card_le_card hh).trans (card_insert_le _ _)
    rw [card_singleton] at hle
    omega
  simp_rw [hcount]
  rw [sum_comm]
  refine (sum_le_sum fun w _ => hwire w).trans ?_
  simp [sum_add_distrib, G, card_wires, card_gates]
  omega

/-- The total length of all boundary walks is linear. -/
theorem total_length (φ : Formula m n) :
    ∑ g : Gate m n, (route φ g).len ≤ 50 * m + 30 * n + 19 := by
  refine (sum_le_sum fun g _ => makeRoute_bound φ g).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, card_gates, smul_eq_mul, ← mul_sum]
  have := card_uses φ
  omega

/-- Both endpoints of each wire together with the center and the ring of each gate. -/
def vertices (φ : Formula m n) : Finset (Vertex m n) :=
  univ.biUnion edge ∪
    univ.biUnion fun g => (range ((route φ g).len + 1)).image (inside g)

/-- A linear bound on the number of vertex labels. -/
def vertexBound (m n : ℕ) : ℕ := 70 * m + 40 * n + 26

/-- The number of labels is at most twice the number of wires plus the total length of
the walks plus the number of gates. -/
theorem vertices_bound (φ : Formula m n) : (vertices φ).card ≤ vertexBound m n := by
  unfold vertices
  refine (card_union_le _ _).trans ((Nat.add_le_add card_biUnion_le card_biUnion_le).trans ?_)
  refine (Nat.add_le_add (le_refl _) (sum_le_sum fun _ _ => card_image_le)).trans ?_
  simp only [edge_card, sum_const, card_univ, card_wires, smul_eq_mul, card_range,
    sum_add_distrib, card_gates, vertexBound]
  have := total_length φ
  omega

private theorem vertices_all (φ : Formula m n) {x : Vertex m n}
    (h : ∀ g k, x = inside g k → k ≤ (route φ g).len) : x ∈ vertices φ := by
  cases x with
  | inside g k =>
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨g, mem_univ _, mem_image.mpr
      ⟨k, mem_range.mpr (Nat.lt_succ_of_le (h g k rfl)), rfl⟩⟩))
  | pole b =>
    exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨.axis, mem_univ _, by cases b <;> simp [edge]⟩))
  | foot i b =>
    exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨.leg i b, mem_univ _, by simp [edge]⟩))
  | tip i b =>
    exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨.sig i b, mem_univ _, by simp [edge]⟩))
  | aux i b =>
    exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨.path i b, mem_univ _, by simp [edge]⟩))
  | node j f =>
    exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨.input j f true, mem_univ _, by simp [edge]⟩))
  | last =>
    exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨.stop, mem_univ _, by simp [edge]⟩))

/-- Every face of the network is supported on the specified labels. -/
theorem network_vertices (φ : Formula m n) {σ : Finset (Vertex m n)} (hs : σ ∈ network φ) :
    σ ⊆ vertices φ := by
  intro x hx
  apply vertices_all
  rintro g k rfl
  rcases (mem_network φ).mp hs with ⟨i, hi⟩ | ⟨g', hg⟩
  · exact (bBall_public hx hi).elim
  · obtain ⟨rfl, hk⟩ := gate_index hg hx
    exact hk

/-- The label list includes precisely the vertices in the complex. -/
theorem mem_vertices (φ : Formula m n) (x : Vertex m n) :
    x ∈ vertices φ ↔ {x} ∈ network φ := by
  constructor
  · intro hx
    suffices ∃ σ ∈ network φ, x ∈ σ by
      obtain ⟨σ, hσ, hxσ⟩ := this
      exact ((network φ).isRelLowerSet_faces hσ).2 (singleton_subset_iff.mpr hxσ)
        (singleton_nonempty _)
    rcases mem_union.mp hx with hw | hg
    · obtain ⟨w, -, hw⟩ := mem_biUnion.mp hw
      exact ⟨_, wire_mem_network φ w, hw⟩
    obtain ⟨g, -, hg⟩ := mem_biUnion.mp hg
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hg
    cases k with
    | zero =>
      exact ⟨_, disk_le_network φ g (dC_mem_disk 0), by simp [dC]⟩
    | succ k =>
      let i : Fin (route φ g).len := ⟨k, Nat.lt_of_succ_lt_succ (mem_range.mp hk)⟩
      exact ⟨_, disk_le_network φ g (dC_mem_disk i), mem_insert_self _ _⟩
  · exact fun hs => network_vertices φ hs (mem_singleton_self _)

/-- Finiteness of the complex on the ambient type with unbounded interior indices. -/
theorem network_finite (φ : Formula m n) : (network φ).faces.Finite :=
  (vertices φ).powerset.finite_toSet.subset fun _ h => mem_powerset.mpr (network_vertices φ h)

/-- The face count bound charges every subset of the six labels of each variable, and
every subset of the three vertices of each triangle of each gate. -/
def faceBound (m n : ℕ) : ℕ :=
  m * 64 + (50 * m + 30 * n + 19) * 24

private def ballBox (n : ℕ) (i : Fin m) : Finset (Finset (Vertex m n)) :=
  (univ.image (emb n i)).powerset

private theorem card_ballBox (n : ℕ) (i : Fin m) : (ballBox n i).card = 64 := by
  simp [ballBox, card_image_of_injective _ (emb n i).injective]

/-- The faces of a gate together with the empty set. -/
def gateBox (φ : Formula m n) (g : Gate m n) :
    Finset (Finset (Vertex m n)) :=
  univ.biUnion fun i : Fin (route φ g).len =>
    (dA (route φ g).walk (ring g) i).powerset ∪
      (dB (route φ g).walk (ring g) i).powerset ∪
      (dC (ring g) (inside g 0) i).powerset

theorem card_gateBox (φ : Formula m n) (g : Gate m n) :
    (gateBox φ g).card ≤ (route φ g).len * 24 := by
  have hd := gDisk_data φ g
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 24 ?_).trans ?_)
  · intro i _
    refine (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans ?_)
    rw [card_powerset, card_powerset, card_powerset, hd.card_dA, hd.card_dB, hd.card_dC]
    decide
  · simp

theorem mem_gateBox {φ : Formula m n} {g : Gate m n} {σ : Finset (Vertex m n)}
    (hs : σ ∈ gDisk φ g) : σ ∈ gateBox φ g := by
  obtain ⟨i, hi⟩ := mem_disk.mp hs
  refine mem_biUnion.mpr ⟨i, mem_univ _, ?_⟩
  simp only [mem_union, mem_powerset]
  simp only [mem_simplex] at hi
  tauto

/-- The number of faces is at most linear in the numbers of variables and clauses. -/
theorem network_faces_bound (φ : Formula m n) : (network φ).faces.ncard ≤ faceBound m n := by
  let boxes := univ.biUnion (ballBox (m := m) n) ∪ univ.biUnion (gateBox φ)
  have hs : (network φ).faces ⊆ (boxes : Set (Finset (Vertex m n))) := by
    intro σ hσ
    apply mem_union.mpr
    rcases (mem_network φ).mp hσ with ⟨i, hi⟩ | ⟨g, hg⟩
    · obtain ⟨τ, -, rfl⟩ := mem_map_iff.mp hi
      exact Or.inl (mem_biUnion.mpr ⟨i, mem_univ _,
        mem_powerset.mpr (image_subset_image (subset_univ _))⟩)
    · exact Or.inr (mem_biUnion.mpr ⟨g, mem_univ _, mem_gateBox hg⟩)
  refine (Set.ncard_le_ncard hs boxes.finite_toSet).trans ?_
  rw [Set.ncard_coe_finset]
  unfold faceBound
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact card_biUnion_le.trans (by simp [card_ballBox])
  · refine card_biUnion_le.trans ((sum_le_sum fun g _ => card_gateBox φ g).trans ?_)
    rw [← sum_mul]
    exact Nat.mul_le_mul_right _ (total_length φ)

end NeuralCodes.SAT
