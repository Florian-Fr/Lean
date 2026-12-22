module

public import NeuralCodes.DiskCollapse
public import NeuralCodes.Gates

/-!
# Collapse of one formula gate

The route assigns a unique step of the boundary walk to each port. The edges of all
other steps span exactly the subcomplex on the other wires incident to the gate.
-/

@[expose] public section

namespace NeuralCodes.SAT

open PreAbstractSimplicialComplex

variable {m n : ℕ}

/-- The graph left on opening a gate at the wire `w`. -/
def remnant (φ : Formula m n) (g : Gate m n) (w : Wire m n) :=
  ⨆ v, ⨆ _ : Uses φ g v ∧ v ≠ w, simplex (edge v)

private theorem route_remnant {φ : Formula m n} {g : Gate m n} (r : Route φ g)
    {w : Wire m n} (h : Port g w) :
    ∃ k, dEdge r.walk k = edge w ∧
      (∀ i, dEdge r.walk i = dEdge r.walk k → i = k) ∧
      (⨆ i, ⨆ _ : i ≠ k, simplex (dEdge r.walk i)) = remnant φ g w := by
  obtain ⟨k, hk, hu⟩ := (r.unique _).mpr ⟨w, h, rfl⟩
  change dEdge r.walk k = edge w at hk
  refine ⟨k, hk, fun i hi => hu i (hi.trans hk), ?_⟩
  refine SetLike.ext fun σ => ?_
  simp only [remnant, mem_iSup']
  constructor
  · rintro ⟨i, hi, hm⟩
    obtain ⟨v, hv, he⟩ := (r.edges (dEdge r.walk i)).mp ⟨i, rfl⟩
    refine ⟨v, ⟨hv, ?_⟩, he ▸ hm⟩
    rintro rfl
    exact hi (hu _ he)
  · rintro ⟨v, ⟨hv, hne⟩, hm⟩
    obtain ⟨i, he⟩ := (r.edges _).mpr ⟨v, hv, rfl⟩
    change dEdge r.walk i = edge v at he
    refine ⟨i, ?_, he.symm ▸ hm⟩
    rintro rfl
    exact hne (edge_injective (he.symm.trans hk))

namespace Routed

variable (r : Routing m n)

/-- Any port of a gate permits a collapse onto the other incident wires. -/
theorem gDisk_collapse (φ : Formula m n) (g : Gate m n) {w : Wire m n} (h : Port g w) :
    CollapsesTo (gDisk r φ g) (remnant φ g w) := by
  obtain ⟨k, _, hu, he⟩ := route_remnant (r φ g) h
  rw [← he]
  exact (gDisk_data r φ g).collapse k hu

/-- All public faces of a gate other than the opening edge remain in its graph. -/
theorem gDisk_fixed {φ : Formula m n} {g : Gate m n} {w : Wire m n}
    {σ : Finset (Vertex m n)} (h : Port g w) (hs : σ ∈ gDisk r φ g)
    (hp : ∀ k, Vertex.inside g k ∉ σ) (hne : σ ≠ edge w) : σ ∈ remnant φ g w := by
  obtain ⟨k, hk, _, he⟩ := route_remnant (r φ g) h
  rw [← he]
  exact (gDisk_data r φ g).fixed k hs (fun i => hp (i.val + 1)) (hp 0) (hk.symm ▸ hne)

end Routed

theorem gDisk_collapse (φ : Formula m n) (g : Gate m n) {w : Wire m n} (h : Port g w) :
    CollapsesTo (gDisk φ g) (remnant φ g w) :=
  Routed.gDisk_collapse route φ g h

theorem gDisk_fixed {φ : Formula m n} {g : Gate m n} {w : Wire m n}
    {σ : Finset (Vertex m n)} (h : Port g w) (hs : σ ∈ gDisk φ g)
    (hp : ∀ k, Vertex.inside g k ∉ σ) (hne : σ ≠ edge w) : σ ∈ remnant φ g w :=
  Routed.gDisk_fixed route h hs hp hne

end NeuralCodes.SAT
