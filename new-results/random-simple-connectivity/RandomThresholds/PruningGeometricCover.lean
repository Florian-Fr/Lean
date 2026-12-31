import RandomThresholds.PruningInitialSpine

/-! The quantitative local-cover theorem, starting from a genuine
selective rational spine of the original chart, and requiring only
the precise remaining normalized-component geometric margin supply.
The resulting actual universal cover is on the full original chart. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex SimpleGraph
variable {V E F : Type} [DecidableEq E] [DecidableEq F] [Fintype V] [Fintype E] [Fintype F]
variable [LinearOrder V] [Nonempty V] [Nonempty E]
variable (X : TriComplex V E F) {M : ℕ}

theorem terminalConfig_certificate (A : ActiveConfig X M) (hz : A.active X = 0)
    (flag : Bool) (hd : X.SelectiveDensity flag) (hc : (stateComplex X A.state).GraphConnected) :
    Nonempty (ThinVoltageCertificate X A.state (2*max 2 (3*M))) := by
  classical
  let Y := stateComplex X A.state
  obtain ⟨B,hB,hTree⟩ := (Y.terminalIncidence_connected hc).exists_isTree_le
  have : Finite Y.NormalVertex := Finite.of_surjective (Quotient.mk Y.linkSetoid) Quotient.mk_surjective
  have : Finite Y.normalize.GraphComponent := Finite.of_surjective Y.normalize.componentVertex (by
    intro c
    obtain ⟨v⟩ := Y.normalize.component_nonempty c
    exact ⟨v.1,v.2⟩)
  let : Fintype Y.normalize.GraphComponent := Fintype.ofFinite _
  let : LinearOrder Y.normalize.GraphComponent := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let N := max 2 (3*M)
  have hv (c : Y.normalize.GraphComponent) (h : Nonempty (Y.normalize.ComponentF c)) :
      Nat.card (Y.normalize.ComponentV c) ≤ N :=
    (A.frozen.component_vertex_bound X c M A.small hz h).trans (le_max_right _ _)
  obtain ⟨U,hU,hle,hcov⟩ := Y.terminal_selective_cover_metric B hB hTree flag
    (state_selective_density X A.state flag hd) (state_rational_free X A.state A.independent)
    (A.frozen.state_no_degree_one X A.state hz) N (le_max_left _ _) hv
  exact ⟨{ G := Y.TerminalDeckGroup B hB
           voltage := terminalStateVoltage X B hB hTree
           tree := U
           isTree := hU
           tree_le := hle
           intervals := hcov }⟩

theorem initialConfig_active_le (P : Set F) [Fintype P]
    (hk : ((X.restrictFaces P).boundary2 (K := ℚ)).ker = ⊥) (M : ℕ) :
    (initialConfig X P hk M).active X ≤ Fintype.card F := by
  classical
  change ((fullEdgeState X P).faces \ ∅).card ≤ _
  exact (Finset.card_le_card (Finset.sdiff_subset.trans (Finset.subset_univ _))).trans_eq Finset.card_univ

/-- The finite chart's full actual covering space has tree intervals
bounded by 2 max(2,3M)+Ln, whenever every reachable genuine isolated
configuration has normalized-vertex margin r and n>36r log f.
The small constants reflect exact counted gain, not asymptotic big-O. -/
theorem full_chart_geometric_cover (L r : ℕ) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (flag : Bool) (hd : X.SelectiveDensity flag) (hc : X.GraphConnected)
    (geometry : ∀ A : ActiveConfig X M, 0 < A.active X →
      Nonempty (GeometricComponentMargin X A L r))
    (n : ℕ) (hn : (36*r : ℝ)*Real.log (Fintype.card F:ℝ) < (n:ℝ)) :
    ∃ m ≤ 2*max 2 (3*M)+L*n, Nonempty (ThinVoltageCertificate X (fullState X) m) := by
  classical
  obtain ⟨P,hP,hk⟩ := X.selective_rational_spine flag hd
  let : Fintype P := Fintype.ofFinite _
  let A := initialConfig X P hk M
  have hconn := fullEdgeState_connected X P hc
  by_cases h : A.active X = 0
  · obtain ⟨Q⟩ := terminalConfig_certificate X A h flag hd hconn
    exact ⟨_,Nat.le_add_right _ _,⟨Q.extendSwap X (fullEdgeState_definingSwap X P hP)⟩⟩
  · have hpos := Nat.pos_of_ne_zero h
    have hle := initialConfig_active_le X P hk M
    have hle' : (A.active X : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hle
    have hp : 0 < (A.active X : ℝ) := by exact_mod_cast hpos
    have hlog := Real.log_le_log hp hle'
    have hn' : ((36*r:ℕ):ℝ)*Real.log (A.active X:ℝ) < (n:ℝ) := by
      push_cast
      exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_lt hn
    have alt (B : ActiveConfig X M) (hb : 0 < B.active X) :
        Nonempty (PhaseAlternative X B L (36*r)) := by
      obtain ⟨G⟩ := geometry B hb
      exact G.select X B hr hb
    obtain ⟨m,hm,⟨Q⟩⟩ := phase_actual_cover X A L (36*r) (by omega) hL alt flag hd hconn n hpos hn'
    exact ⟨m,hm,⟨Q.extendSwap X (fullEdgeState_definingSwap X P hP)⟩⟩

/-- Exact full-state cell relabeling to the original chart, so its
ordered projected words use precisely the original dart labels. -/
noncomputable def fullState_relabel : (stateComplex X (fullState X)).CellRelabel X where
  vertex := Equiv.refl _
  edge := fullEdgeState_edgeEquiv X Set.univ
  face := Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,fun f => ⟨⟨f,by simp [fullState,fullEdgeState]⟩,rfl⟩⟩
  endpoints _ _ := rfl
  boundaries _ _ := rfl

#print axioms terminalConfig_certificate
#print axioms full_chart_geometric_cover
#print axioms fullState_relabel
end RandomThresholds.Pruning
