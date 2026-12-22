module

public import NeuralCodes.Circuit
public import NeuralCodes.SwitchInvariant

/-!
# Reading a satisfying assignment from a collapse

Just before removal of the final port, every clause has lost a face of its second
disjunction. Each incomplete disk has a missing port. Tracing these ports backwards
through a clause leads to a literal whose signal is missing. The squares in all the
variable complexes are present at this stage, so the missing signals are consistent.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes.SAT

variable {m n : ℕ} {φ : Formula m n}

private theorem trace_clause {O : Gate m n → Prop}
    (hor : ∀ j f, O (.orGate j f) → ∃ b, O (source φ j f b)) (j : Fin n)
    (hj : O (.orGate j false)) : ∃ k, O (reader (φ j k)) := by
  obtain ⟨b, hb⟩ := hor j false hj
  cases b
  · exact ⟨2, hb⟩
  · obtain ⟨b', hb'⟩ := hor j true hb
    exact ⟨if b' then 0 else 1, hb'⟩

private theorem read_assignment {O : Gate m n → Prop}
    (hlit : ∀ i, ∃ b, ¬O (.lit i b))
    (hor : ∀ j f, O (.orGate j f) → ∃ b, O (source φ j f b))
    (hfinish : ∀ j, O (.orGate j false)) : Satisfiable φ := by
  classical
  let x := fun i => decide (O (.lit i true))
  have value (i : Fin m) (b : Bool) (h : O (.lit i b)) : x i = b := by
    cases b
    · obtain ⟨b, hb⟩ := hlit i
      cases b
      · exact (hb h).elim
      · exact decide_eq_false hb
    · exact decide_eq_true h
  refine ⟨x, fun j => ?_⟩
  obtain ⟨k, hk⟩ := trace_clause hor j (hfinish j)
  exact ⟨k, value _ _ hk⟩

private theorem stop_port {w : Wire m n} (hp : Port .finish w) : w = .stop := by
  cases w <;> simp_all [Port]

private theorem lit_port {i : Fin m} {b : Bool} {w : Wire m n}
    (hp : Port (.lit i b) w) : w = .sig i b := by
  cases w <;> simp_all [Port]

private theorem or_port {j : Fin n} {f : Bool} {w : Wire m n}
    (hp : Port (.orGate j f) w) : ∃ b, w = .input j f b := by
  cases w <;> simp_all [Port]

namespace Routed

variable (r : Routing m n)

variable {K : PreAbstractSimplicialComplex (Vertex m n)}

private theorem missing_port (h : CollapsesTo (network r φ) K) (g : Gate m n)
    (hg : ¬gDisk r φ g ≤ K) : ∃ w, Port g w ∧ edge w ∉ K :=
  gDisk_lost_port r (network_max r φ g) (disk_le_network r φ g) h hg

private theorem square_survives (φ : Formula m n) (i : Fin m) :
    equator.map (emb n i) ≤ gDisk r φ .finish := by
  have keep (w : Wire m n) (hu : Uses φ .finish w) : simplex (edge w) ≤ gDisk r φ .finish :=
    simplex_le_iff.mpr fun _ => (gDisk_edges r φ .finish w).mpr hu
  rw [bEquator_eq, bTree_eq]
  exact sup_le (sup_le (sup_le (keep .axis trivial) (keep (.leg i true) rfl))
    (keep (.leg i false) rfl)) (keep (.base i) rfl)

private theorem satisfies_at_stop (h : CollapsesTo (network r φ) K)
    (hk : gDisk r φ .finish ≤ K)
    (hport : ∀ s ∈ K, edge .stop ⊆ s → s ∈ gDisk r φ .finish) : Satisfiable φ := by
  apply read_assignment (O := fun g => ¬gDisk r φ g ≤ K)
  · intro i
    obtain ⟨b, hb⟩ := switch_signal (emb n i) h (ball_le_network r φ i)
      (network_closed r φ i) ((square_survives r φ i).trans hk)
    rw [signal_eq] at hb
    refine ⟨b, fun hmiss => ?_⟩
    obtain ⟨w, hw, hnot⟩ := missing_port r h (.lit i b) hmiss
    exact hnot ((lit_port hw).symm ▸ hb)
  · intro j f hmiss
    obtain ⟨w, hw, hnot⟩ := missing_port r h (.orGate j f) hmiss
    obtain ⟨b, rfl⟩ := or_port hw
    exact ⟨b, fun hs => hnot (hs ((gDisk_edges r φ _ _).mpr (Or.inr rfl)))⟩
  · intro j hs
    have hw := (gDisk_edges r φ (.orGate j false) .stop).mpr (Or.inr ⟨j, rfl⟩)
    obtain ⟨s, hs', hsub, hcard⟩ := gDisk_triangle r hw
    have hi := disks_inter r φ (by simp) hs' (hport s (hs hs') hsub)
    omega

/-- Soundness of the formula construction for the collapse problem in Lemma 5.17 of
arXiv:1803.11516. A collapse determines a satisfying assignment at the step that removes
the port of the final disk. -/
theorem network_sound (h : Collapsible (network r φ)) : Satisfiable φ := by
  obtain ⟨v, hc⟩ := collapsible_iff.mp h
  have hl : ¬gDisk r φ .finish ≤ point v := by
    intro hle
    have hm := hle ((gDisk_edges r φ .finish .stop).mpr (Or.inl rfl))
    have hh := edge_card (Wire.stop (m := m) (n := n))
    rw [mem_point.mp hm, card_singleton] at hh
    exact absurd hh (by decide)
  obtain ⟨K, h, hk, w, hw, hp⟩ :=
    gDisk_first_loss r (network_max r φ .finish) (disk_le_network r φ .finish) hc hl
  rw [stop_port hw] at hp
  exact satisfies_at_stop r h hk hp

end Routed

theorem network_sound (h : Collapsible (network φ)) : Satisfiable φ :=
  Routed.network_sound route h

end NeuralCodes.SAT
