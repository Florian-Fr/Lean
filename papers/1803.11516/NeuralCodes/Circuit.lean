module

public import NeuralCodes.Assembly
public import NeuralCodes.Gates
public import NeuralCodes.SwitchMap

/-!
# The complex of a formula

The components meet along a graph. In particular the disks supply no additional cofaces of
triangles in the variable complexes, and all the disk triangles are maximal.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes.SAT

namespace Routed

variable {m n : ℕ} (r : Routing m n) (φ : Formula m n)

/-- Attach all the gates to the variable complexes. -/
def network : PreAbstractSimplicialComplex (Vertex m n) :=
  (⨆ i, bBall n i) ⊔ (⨆ g, gDisk r φ g)

theorem mem_network {σ : Finset (Vertex m n)} :
    σ ∈ network r φ ↔ (∃ i, σ ∈ bBall n i) ∨ ∃ g, σ ∈ gDisk r φ g :=
  or_congr mem_assembly mem_assembly

theorem ball_le_network (i : Fin m) : bBall n i ≤ network r φ :=
  fun _ h => (mem_network r φ).mpr (.inl ⟨i, h⟩)

theorem disk_le_network (g : Gate m n) : gDisk r φ g ≤ network r φ :=
  fun _ h => (mem_network r φ).mpr (.inr ⟨g, h⟩)

theorem wire_mem_network (w : Wire m n) : edge w ∈ network r φ := by
  have hd (g : Gate m n) (hu : Uses φ g w) : edge w ∈ network r φ :=
    disk_le_network r φ g ((gDisk_edges r φ g w).mpr hu)
  cases w with
  | sig i b | path i b | stem i b => exact hd (.lit i b) rfl
  | input j f _ => exact hd (.orGate j f) (Or.inl rfl)
  | stop => exact hd .finish (Or.inl rfl)
  | axis => exact hd .finish trivial
  | _ => exact hd .finish rfl

theorem network_ne_bot : network r φ ≠ ⊥ := by
  intro h
  have ha := wire_mem_network r φ .axis
  rw [h] at ha
  exact ha

private theorem wire_card {σ : Finset (Vertex m n)} {w : Wire m n} (h : σ ⊆ edge w) :
    σ.card ≤ 2 := (card_le_card h).trans (edge_card w).le

theorem disks_inter {g g' : Gate m n} (h : g ≠ g') {σ : Finset (Vertex m n)}
    (hs : σ ∈ gDisk r φ g) (hs' : σ ∈ gDisk r φ g') : σ.card ≤ 2 := by
  obtain ⟨_, -, hsub⟩ := gDisk_public r hs (fun _ hk => h (gDisk_private r hs' hk))
  exact wire_card hsub

theorem ball_disk_inter {i : Fin m} {g : Gate m n} {σ : Finset (Vertex m n)}
    (hb : σ ∈ bBall n i) (hs : σ ∈ gDisk r φ g) : σ.card ≤ 2 := by
  obtain ⟨_, -, hsub⟩ := gDisk_public r hs (fun _ hk => bBall_public hk hb)
  exact wire_card hsub

private theorem sub_triangle {V : Type} {K : PreAbstractSimplicialComplex V} {σ τ : Finset V}
    (h : σ.card = 3) (ht : τ ∈ K) (hs : σ ⊆ τ) : σ ∈ K :=
  (K.isRelLowerSet_faces ht).2 hs (card_pos.mp (by omega))

theorem network_max (g : Gate m n) :
    ∀ t ∈ gDisk r φ g, t.card = 3 → ∀ s ∈ network r φ, t ⊆ s → s = t := by
  intro t ht hc s hs hts
  rcases (mem_network r φ).mp hs with ⟨i, hi⟩ | ⟨g', hg'⟩
  · have := ball_disk_inter r φ (sub_triangle hc hi hts) ht
    omega
  by_cases he : g = g'
  · exact (eq_of_subset_of_card_le hts ((gDisk_card r hg').trans hc.ge)).symm
  have := disks_inter r φ he ht (sub_triangle hc hg' hts)
  omega

theorem network_closed (i : Fin m) :
    ∀ ⦃σ τ : Finset (Vertex m n)⦄, σ ∈ bBall n i → σ.card = 3 → τ ∈ network r φ →
      σ ⊆ τ → τ ∈ bBall n i := by
  intro σ τ hs hc ht hst
  rcases (mem_network r φ).mp ht with ⟨j, hj⟩ | ⟨g, hg⟩
  · by_cases he : i = j
    · exact he.symm ▸ hj
    have h := bBall_inter n he (mem_inf.mpr ⟨hs, sub_triangle hc hj hst⟩)
    have := wire_card (mem_simplex.mp h).2
    omega
  have := ball_disk_inter r φ hs (sub_triangle hc hg hst)
  omega

/-- Every face has at most four vertices, independently of the formula. -/
theorem network_dim {σ : Finset (Vertex m n)} (hs : σ ∈ network r φ) : σ.card ≤ 4 := by
  rcases (mem_network r φ).mp hs with ⟨i, hi⟩ | ⟨g, hg⟩
  · obtain ⟨τ, ht, rfl⟩ := mem_map_iff.mp hi
    apply card_image_le.trans
    rcases ht with ((h | h) | h) | h <;>
      exact (card_le_card (mem_simplex.mp h).2).trans (by decide)
  exact (gDisk_card r hg).trans (by decide)

end Routed

variable {m n : ℕ} (φ : Formula m n)

/-- Attach the disks of the three-scan routing to the variable complexes. -/
def network : PreAbstractSimplicialComplex (Vertex m n) :=
  (⨆ i, bBall n i) ⊔ (⨆ g, gDisk φ g)

theorem mem_network {σ : Finset (Vertex m n)} :
    σ ∈ network φ ↔ (∃ i, σ ∈ bBall n i) ∨ ∃ g, σ ∈ gDisk φ g :=
  Routed.mem_network route φ

theorem ball_le_network (i : Fin m) : bBall n i ≤ network φ :=
  Routed.ball_le_network route φ i

theorem disk_le_network (g : Gate m n) : gDisk φ g ≤ network φ :=
  Routed.disk_le_network route φ g

theorem wire_mem_network (w : Wire m n) : edge w ∈ network φ :=
  Routed.wire_mem_network route φ w

theorem network_ne_bot : network φ ≠ ⊥ :=
  Routed.network_ne_bot route φ

theorem disks_inter {g g' : Gate m n} (h : g ≠ g') {σ : Finset (Vertex m n)}
    (hs : σ ∈ gDisk φ g) (hs' : σ ∈ gDisk φ g') : σ.card ≤ 2 :=
  Routed.disks_inter route φ h hs hs'

theorem ball_disk_inter {i : Fin m} {g : Gate m n} {σ : Finset (Vertex m n)}
    (hb : σ ∈ bBall n i) (hs : σ ∈ gDisk φ g) : σ.card ≤ 2 :=
  Routed.ball_disk_inter route φ hb hs

theorem network_max (g : Gate m n) :
    ∀ t ∈ gDisk φ g, t.card = 3 → ∀ s ∈ network φ, t ⊆ s → s = t :=
  Routed.network_max route φ g

theorem network_closed (i : Fin m) :
    ∀ ⦃σ τ : Finset (Vertex m n)⦄, σ ∈ bBall n i → σ.card = 3 → τ ∈ network φ →
      σ ⊆ τ → τ ∈ bBall n i :=
  Routed.network_closed route φ i

theorem network_dim {σ : Finset (Vertex m n)} (hs : σ ∈ network φ) : σ.card ≤ 4 :=
  Routed.network_dim route φ hs

end NeuralCodes.SAT
