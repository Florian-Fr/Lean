import RandomThresholds.PruningNormComponentChain
import RandomThresholds.TopologyTerminalCore
import RandomThresholds.PruningTerminalMetric

/-! Actual classification of every normalized terminal component, including
graph-only components, from the original rational boundary kernel and degree
constraints. The density requirements are explicit counts of actual normalized
blocks, not hypotheses about their fundamental groups. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
open Pruning Monoid.CoprodI SimpleGraph
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq V]
variable (c : X.normalize.GraphComponent)
variable [Fintype (X.normalize.ComponentE c)] [Fintype (X.normalize.ComponentF c)]
variable [Fintype (X.normalize.ComponentV c)] [DecidableEq (X.normalize.ComponentV c)]

theorem normComponent_flag_classification
    (hfree : (X.boundary2 (K := ℚ)).ker = ⊥)
    (hclosed : ∀ e, X.degree e ≠ 1)
    (hdense : (Fintype.card (X.normalize.ComponentE c) : ℤ) ≤
      3 * ((Fintype.card (X.normalize.ComponentV c) : ℤ)-1))
    (hf : Nonempty (X.normalize.ComponentF c)) :
    ∀ b : X.normalize.ComponentV c, Nonempty ((X.NormComponent c).WordClass b b ≃*
      Multiplicative (ZMod 2)) := by
  classical
  let Y := X.NormComponent c
  let : Fintype Y.NormalVertex := Fintype.ofEquiv _ (X.normComponent_idem c).vertex.symm
  have he (e : X.normalize.ComponentE c) : ∃ f i, (Y.boundary f i).1 = e :=
    X.normalized_component_pure c (Classical.choice hf) e
  have hv (v : X.normalize.ComponentV c) : ∃ e b, Y.endpoint e b = v := by
    obtain ⟨d,hd⟩ := X.normComponent_every_vertex_incident c v
    exact ⟨d.1,d.2,hd⟩
  have hd (e : X.normalize.ComponentE c) : 2 ≤ Y.degree e := by
    have hn : 0 < Y.degree e := by
      obtain ⟨f,h⟩ := X.normalized_component_pure c (Classical.choice hf) e
      exact Finset.card_pos.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    have hh := hclosed e.1
    rw [← X.normComponent_degree c e] at hh
    change Y.degree e ≠ 1 at hh
    omega
  exact (Y.flag_terminal_closed_component he hv (X.normComponent_dualConnected c hf)
    (X.normComponent_connected_links c) hd (X.normComponent_boundary2_ker c hfree) hdense).2.2

theorem normComponent_lm_classification
    (hfree : (X.boundary2 (K := ℚ)).ker = ⊥)
    (hclosed : ∀ e, X.degree e ≠ 1)
    (hdense : (Fintype.card (X.normalize.ComponentF c) : ℤ) <
      2 * (Fintype.card (X.normalize.ComponentV c) : ℤ))
    (hf : Nonempty (X.normalize.ComponentF c)) :
    ∀ b : X.normalize.ComponentV c, Nonempty ((X.NormComponent c).WordClass b b ≃*
      Multiplicative (ZMod 2)) := by
  classical
  let Y := X.NormComponent c
  let : Fintype Y.NormalVertex := Fintype.ofEquiv _ (X.normComponent_idem c).vertex.symm
  have he (e : X.normalize.ComponentE c) : ∃ f i, (Y.boundary f i).1 = e :=
    X.normalized_component_pure c (Classical.choice hf) e
  have hv (v : X.normalize.ComponentV c) : ∃ e b, Y.endpoint e b = v := by
    obtain ⟨d,hd⟩ := X.normComponent_every_vertex_incident c v
    exact ⟨d.1,d.2,hd⟩
  have hd (e : X.normalize.ComponentE c) : 2 ≤ Y.degree e := by
    have hn : 0 < Y.degree e := by
      obtain ⟨f,h⟩ := X.normalized_component_pure c (Classical.choice hf) e
      exact Finset.card_pos.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    have hh := hclosed e.1
    rw [← X.normComponent_degree c e] at hh
    change Y.degree e ≠ 1 at hh
    omega
  exact (Y.lm_terminal_closed_component he hv (X.normComponent_dualConnected c hf)
    (X.normComponent_connected_links c) hd (X.normComponent_boundary2_ker c hfree) hdense).2.2

#print axioms normComponent_flag_classification
#print axioms normComponent_lm_classification
end RandomThresholds.TriComplex
