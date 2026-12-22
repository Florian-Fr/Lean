module

public import NeuralCodes.RouteBuilder
public import NeuralCodes.Disk

/-!
# Disks for the gates of a formula

Each gate is a triangulated disk whose boundary walk covers precisely its incident wires.
Vertices in the interior carry the name of the gate and an index bounded by the walk length.
The lemmas of `Routed` apply to any walks satisfying the incidence and multiplicity conditions
of `Route`. The corresponding lemmas for `gDisk` use the walks computed by `makeRoute`.
-/

@[expose] public section

namespace NeuralCodes.SAT

open Vertex Finset PreAbstractSimplicialComplex

variable {m n : ℕ}

/-- A choice of the boundary walk for each gate. -/
def route (φ : Formula m n) (g : Gate m n) : Route φ g :=
  makeRoute φ g

/-- The ring around the vertex of index zero in the interior of a gate. -/
def ring (g : Gate m n) {d : ℕ} (i : Fin d) : Vertex m n := .inside g (i.val + 1)

/-- Choose a boundary walk for each gate of every formula of a fixed shape. -/
abbrev Routing (m n : ℕ) := ∀ (φ : Formula m n) (g : Gate m n), Route φ g

namespace Routed

variable (r : Routing m n)

/-- The disk of a gate, including the incident wires. -/
def gDisk (φ : Formula m n) (g : Gate m n) : PreAbstractSimplicialComplex
    (Vertex m n) :=
  disk (r φ g).walk (ring g) (.inside g 0)

theorem walk_public (φ : Formula m n) (g g' : Gate m n) (k : ℕ)
    (i : Fin (r φ g).len) : inside g' k ≠ (r φ g).walk i := by
  obtain ⟨w, -, hw⟩ := ((r φ g).edges _).mp ⟨i, rfl⟩
  intro he
  apply edge_public w g' k
  rw [← hw, he]
  exact mem_insert_self _ _

theorem gDisk_data (φ : Formula m n) (g : Gate m n) :
    DiskData (r φ g).walk (ring g) (.inside g 0) where
  size := (r φ g).size
  adj := (r φ g).adj
  inj := by
    intro i j hij
    exact Fin.ext (Nat.succ.inj (Vertex.inside.inj hij).2)
  sep _ := walk_public r φ g g _
  oz _ := by simp [ring]
  ow := walk_public r φ g g 0

variable {φ : Formula m n} {g g' : Gate m n} {σ : Finset (Vertex m n)} {k : ℕ}
  {w : Wire m n}

private theorem gate_face (hσ : σ ∈ gDisk r φ g) :
    ∃ (i : Fin (r φ g).len) (u : Wire m n), Uses φ g u ∧
      σ ⊆ edge u ∪ {ring g i, ring g (i + 1), inside g 0} := by
  obtain ⟨i, hi⟩ := mem_disk.mp hσ
  obtain ⟨u, hu, he⟩ := ((r φ g).edges _).mp ⟨i, rfl⟩
  refine ⟨i, u, hu, ?_⟩
  rw [← he]
  rcases hi with (ha | hb) | hc
  · exact (mem_simplex.mp ha).2.trans (by simp [dA, insert_subset_iff])
  · exact (mem_simplex.mp hb).2.trans (by simp [dB, insert_subset_iff])
  · exact (mem_simplex.mp hc).2.trans subset_union_right

theorem gate_index (hσ : σ ∈ gDisk r φ g) (hi : inside g' k ∈ σ) :
    g' = g ∧ k ≤ (r φ g).len := by
  obtain ⟨i, u, -, hs⟩ := gate_face r hσ
  have hm := (mem_union.mp (hs hi)).resolve_left (edge_public u g' k)
  simp only [ring, mem_insert, mem_singleton, Vertex.inside.injEq] at hm
  rcases hm with ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩
  · exact ⟨hg, i.isLt⟩
  · exact ⟨hg, (i + 1).isLt⟩
  · exact ⟨hg, Nat.zero_le _⟩

theorem gDisk_private (hσ : σ ∈ gDisk r φ g) (hi : inside g' k ∈ σ) : g' = g :=
  (gate_index r hσ hi).1

theorem gDisk_bound (hσ : σ ∈ gDisk r φ g) (hi : inside g' k ∈ σ) :
    k ≤ 9 + 2 * Nat.card (Wire m n) :=
  (gate_index r hσ hi).2.trans (r φ g).bound

theorem gDisk_public (hσ : σ ∈ gDisk r φ g) (hp : ∀ k, inside g k ∉ σ) :
    ∃ u, Uses φ g u ∧ σ ⊆ edge u := by
  obtain ⟨i, u, hu, hs⟩ := gate_face r hσ
  refine ⟨u, hu, ?_⟩
  intro v hv
  apply (mem_union.mp (hs hv)).resolve_right
  simp only [ring, mem_insert, mem_singleton]
  rintro (rfl | rfl | rfl) <;> exact hp _ hv

theorem gDisk_edges (φ : Formula m n) (g : Gate m n) (w : Wire m n) :
    edge w ∈ gDisk r φ g ↔ Uses φ g w := by
  constructor
  · intro he
    obtain ⟨u, hu, hs⟩ := gDisk_public r he (edge_public w g)
    have hwu := eq_of_subset_of_card_le hs (by rw [edge_card, edge_card])
    exact edge_injective hwu ▸ hu
  · intro hu
    obtain ⟨i, hi⟩ := ((r φ g).edges _).mpr ⟨w, hu, rfl⟩
    rw [← hi]
    exact dEdge_mem_disk i

theorem gDisk_card (hσ : σ ∈ gDisk r φ g) : σ.card ≤ 3 := by
  obtain ⟨t, -, htc, hs⟩ := (gDisk_data r φ g).triangle_of_mem hσ
  exact (card_le_card hs).trans_eq htc

theorem gDisk_triangle (he : edge w ∈ gDisk r φ g) :
    ∃ t ∈ gDisk r φ g, edge w ⊆ t ∧ t.card = 3 := by
  obtain ⟨t, ht, htc, hs⟩ := (gDisk_data r φ g).triangle_of_mem he
  exact ⟨t, ht, hs, htc⟩

private theorem gate_ports (φ : Formula m n) (g : Gate m n) (i : Fin (r φ g).len) :
    dEdge (r φ g).walk i ∈ {e | ∃ u, Port g u ∧ e = edge u} ∨
      ∃ j, i ≠ j ∧ dEdge (r φ g).walk i = dEdge (r φ g).walk j := by
  by_cases hp : ∃ u, Port g u ∧ dEdge (r φ g).walk i = edge u
  · exact Or.inl hp
  right
  by_contra h
  apply hp
  apply ((r φ g).unique _).mp
  exact ⟨i, rfl, fun j hj => by_contra fun hn => h ⟨j, Ne.symm hn, hj.symm⟩⟩

variable {K L : PreAbstractSimplicialComplex (Vertex m n)}

/-- A gate with a missing face must have lost a port. -/
theorem gDisk_lost_port
    (hmax : ∀ t ∈ gDisk r φ g, t.card = 3 → ∀ s ∈ K, t ⊆ s → s = t)
    (hK : gDisk r φ g ≤ K) (hc : CollapsesTo K L) (hL : ¬gDisk r φ g ≤ L) :
    ∃ u, Port g u ∧ edge u ∉ L := by
  obtain ⟨_, ⟨u, hu, rfl⟩, -, he⟩ :=
    (gDisk_data r φ g).lost_port_of_collapses (gate_ports r φ g) hmax hK hc hL
  exact ⟨u, hu, he⟩

/-- At the first loss of a gate face, some port has no coface outside this gate. -/
theorem gDisk_first_loss
    (hmax : ∀ t ∈ gDisk r φ g, t.card = 3 → ∀ s ∈ K, t ⊆ s → s = t)
    (hK : gDisk r φ g ≤ K) (hc : CollapsesTo K L) (hL : ¬gDisk r φ g ≤ L) :
    ∃ M, CollapsesTo K M ∧ gDisk r φ g ≤ M ∧
      ∃ u, Port g u ∧ ∀ s ∈ M, edge u ⊆ s → s ∈ gDisk r φ g := by
  obtain ⟨M, hm, hd, _, ⟨u, hu, rfl⟩, -, he⟩ :=
    (gDisk_data r φ g).first_loss (gate_ports r φ g) hmax hK hc hL
  exact ⟨M, hm, hd, u, hu, he⟩

end Routed

/-- The disk of a gate for the routes computed by the three scans. -/
def gDisk (φ : Formula m n) (g : Gate m n) : PreAbstractSimplicialComplex
    (Vertex m n) :=
  disk (route φ g).walk (ring g) (.inside g 0)

theorem walk_public (φ : Formula m n) (g g' : Gate m n) (k : ℕ)
    (i : Fin (route φ g).len) : inside g' k ≠ (route φ g).walk i :=
  Routed.walk_public route φ g g' k i

theorem gDisk_data (φ : Formula m n) (g : Gate m n) :
    DiskData (route φ g).walk (ring g) (.inside g 0) :=
  Routed.gDisk_data route φ g

variable {φ : Formula m n} {g g' : Gate m n} {σ : Finset (Vertex m n)} {k : ℕ}
  {w : Wire m n}

theorem gate_index (hσ : σ ∈ gDisk φ g) (hi : inside g' k ∈ σ) :
    g' = g ∧ k ≤ (route φ g).len :=
  Routed.gate_index route hσ hi

theorem gDisk_private (hσ : σ ∈ gDisk φ g) (hi : inside g' k ∈ σ) : g' = g :=
  Routed.gDisk_private route hσ hi

theorem gDisk_bound (hσ : σ ∈ gDisk φ g) (hi : inside g' k ∈ σ) :
    k ≤ 9 + 2 * Nat.card (Wire m n) :=
  Routed.gDisk_bound route hσ hi

theorem gDisk_public (hσ : σ ∈ gDisk φ g) (hp : ∀ k, inside g k ∉ σ) :
    ∃ u, Uses φ g u ∧ σ ⊆ edge u :=
  Routed.gDisk_public route hσ hp

theorem gDisk_edges (φ : Formula m n) (g : Gate m n) (w : Wire m n) :
    edge w ∈ gDisk φ g ↔ Uses φ g w :=
  Routed.gDisk_edges route φ g w

theorem gDisk_card (hσ : σ ∈ gDisk φ g) : σ.card ≤ 3 :=
  Routed.gDisk_card route hσ

theorem gDisk_triangle (he : edge w ∈ gDisk φ g) :
    ∃ t ∈ gDisk φ g, edge w ⊆ t ∧ t.card = 3 :=
  Routed.gDisk_triangle route he

variable {K L : PreAbstractSimplicialComplex (Vertex m n)}

theorem gDisk_lost_port
    (hmax : ∀ t ∈ gDisk φ g, t.card = 3 → ∀ s ∈ K, t ⊆ s → s = t)
    (hK : gDisk φ g ≤ K) (hc : CollapsesTo K L) (hL : ¬gDisk φ g ≤ L) :
    ∃ u, Port g u ∧ edge u ∉ L :=
  Routed.gDisk_lost_port route hmax hK hc hL

theorem gDisk_first_loss
    (hmax : ∀ t ∈ gDisk φ g, t.card = 3 → ∀ s ∈ K, t ⊆ s → s = t)
    (hK : gDisk φ g ≤ K) (hc : CollapsesTo K L) (hL : ¬gDisk φ g ≤ L) :
    ∃ M, CollapsesTo K M ∧ gDisk φ g ≤ M ∧
      ∃ u, Port g u ∧ ∀ s ∈ M, edge u ⊆ s → s ∈ gDisk φ g :=
  Routed.gDisk_first_loss route hmax hK hc hL

end NeuralCodes.SAT
