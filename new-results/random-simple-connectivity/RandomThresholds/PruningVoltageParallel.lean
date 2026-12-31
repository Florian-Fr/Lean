import RandomThresholds.PruningVoltageCollapse
import RandomThresholds.PruningRounds

/-! Actual simultaneous lifted free-edge rounds over a finite base state,
with arbitrary (possibly infinite) voltage group. Each removed lifted edge
has its actual opposite sides surviving the entire round. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex

variable {V E F G : Type*} [DecidableEq E] [DecidableEq F] [Group G]
variable (X : TriComplex V E F) (φ : E → G)
variable (hφ : ∀ f : F, wordValue φ (X.faceWord f) = 1)

/-- Simple 1-skeleton of the lifted retained-edge state on all lifted
vertices; only the base retained-state is finite, never assumed G finite. -/
def voltageEdgeGraph (S : Finset E) : SimpleGraph (G × V) where
  Adj u v := ∃ d : Dart (G × E), d.1.2 ∈ S ∧
    (X.voltageCover φ hφ).start d = u ∧ (X.voltageCover φ hφ).finish d = v
  symm := ⟨fun {_u _v} h => by
    obtain ⟨d,hd,hs,hf⟩ := h
    exact ⟨d.rev,hd,by rwa [(X.voltageCover φ hφ).start_rev],
      by rwa [(X.voltageCover φ hφ).finish_rev]⟩⟩
  loopless := ⟨fun _ h => by
    obtain ⟨d,hd,hs,hf⟩ := h
    exact (X.voltageCover φ hφ).start_ne_finish d (hs.trans hf.symm)⟩

theorem voltageEdgeGraph_mono {S T : Finset E} (h : S ⊆ T) :
    voltageEdgeGraph X φ hφ S ≤ voltageEdgeGraph X φ hφ T := by
  intro x y hxy
  obtain ⟨d,hd,hs,hf⟩ := hxy
  exact ⟨d,h hd,hs,hf⟩

theorem voltageEdgeGraph_dart (S : Finset E) (d : Dart (G × E)) (hd : d.1.2 ∈ S) :
    (voltageEdgeGraph X φ hφ S).Adj ((X.voltageCover φ hφ).start d)
      ((X.voltageCover φ hφ).finish d) := ⟨d,hd,rfl,rfl⟩

variable {S : FaceState X.incident} (P : FreeStep S)

/-- One parallel inverse round on the true (potentially infinite)
voltage cover. Its surviving two-edge routes are simultaneous. -/
theorem voltage_round_inverse {x y : G × V}
    (hxy : (voltageEdgeGraph X φ hφ S.edges).Adj x y) :
    (voltageEdgeGraph X φ hφ P.reduced.edges).Adj x y ∨
      ∃ z, (voltageEdgeGraph X φ hφ P.reduced.edges).Adj x z ∧
        (voltageEdgeGraph X φ hφ P.reduced.edges).Adj z y := by
  obtain ⟨d,hd,rfl,rfl⟩ := hxy
  by_cases hkeep : d.1.2 ∈ P.reduced.edges
  · exact Or.inl (voltageEdgeGraph_dart X φ hφ _ d hkeep)
  · right
    have hmem : d.1.2 ∈ P.remove.image P.pivot := by
      by_contra hn
      exact hkeep (Finset.mem_sdiff.mpr ⟨hd,hn⟩)
    obtain ⟨f,hf,hdf⟩ := Finset.mem_image.mp hmem
    obtain ⟨i,hi⟩ := P.incident f hf
    obtain ⟨g,hg,_⟩ := X.face_lift_unique_side φ hφ f i d.1.1
    let Y := X.voltageCover φ hφ
    let q := Y.boundary (g,f) i
    let e := Y.boundary (g,f) (i+1)
    let k := Y.boundary (g,f) ((i+1)+1)
    have h₁ : Y.finish q = Y.start e := Y.finish_boundary_cycle (g,f) i
    have h₂ : Y.finish e = Y.start k := Y.finish_boundary_cycle (g,f) (i+1)
    have h₃ : Y.finish k = Y.start q := by
      change Y.finish (Y.boundary (g,f) ((i+1)+1)) = _
      rw [Y.finish_boundary_cycle]
      have he : ∀ j : Fin 3, ((j+1)+1)+1 = j := by decide
      rw [he]
    have hne₁ : i+1 ≠ i := by
      have he : ∀ j : Fin 3, j+1 ≠ j := by decide
      exact he i
    have hne₂ : (i+1)+1 ≠ i := by
      have he : ∀ j : Fin 3, (j+1)+1 ≠ j := by decide
      exact he i
    have hke : e.1.2 ∈ P.reduced.edges := by
      change (X.boundary f (i+1)).1 ∈ _
      exact P.other_edge_retained hf ⟨i+1,rfl⟩
        (fun h => hne₁ (X.edge_inj f (h.trans hi.symm)))
    have hkk : k.1.2 ∈ P.reduced.edges := by
      change (X.boundary f ((i+1)+1)).1 ∈ _
      exact P.other_edge_retained hf ⟨(i+1)+1,rfl⟩
        (fun h => hne₂ (X.edge_inj f (h.trans hi.symm)))
    have hqe : d.1 = q.1 := by
      change _ = (Y.boundary (g,f) i).1
      rw [hg]
      exact Prod.ext rfl (hdf.symm.trans hi.symm)
    have H : ∃ z, (voltageEdgeGraph X φ hφ P.reduced.edges).Adj (Y.start q) z ∧
        (voltageEdgeGraph X φ hφ P.reduced.edges).Adj z (Y.finish q) :=
      ⟨Y.finish e,by rw [h₂,← h₃]; exact (voltageEdgeGraph_dart X φ hφ _ k hkk).symm,
        by rw [h₁]; exact (voltageEdgeGraph_dart X φ hφ _ e hke).symm⟩
    by_cases hb : d.2 = q.2
    · have hh : d = q := Prod.ext hqe hb
      rwa [hh]
    · have hb' : d.2 = !q.2 := by cases h₁ : d.2 <;> cases h₂ : q.2 <;> simp_all
      have hh : d = q.rev := Prod.ext hqe hb'
      rw [hh,Y.start_rev,Y.finish_rev]
      obtain ⟨z,hxz,hzy⟩ := H
      exact ⟨z,hzy.symm,hxz.symm⟩

/-- The actual forward scheduled lift retains group coordinates,
with the inverse shortcut guarantee for each entire depth layer. -/
theorem voltage_schedule_inverse {S : FaceState X.incident} (Q : PruningSchedule S) (n : ℕ)
    {x y : G × V} (hxy : (voltageEdgeGraph X φ hφ (Q.state n).edges).Adj x y) :
    (voltageEdgeGraph X φ hφ (Q.state (n+1)).edges).Adj x y ∨
      ∃ z, (voltageEdgeGraph X φ hφ (Q.state (n+1)).edges).Adj x z ∧
        (voltageEdgeGraph X φ hφ (Q.state (n+1)).edges).Adj z y := by
  have h := voltage_round_inverse X φ hφ (Q.round n) hxy
  rw [Q.round_reduced] at h
  exact h

#print axioms voltage_round_inverse
#print axioms voltage_schedule_inverse
end RandomThresholds.Pruning
