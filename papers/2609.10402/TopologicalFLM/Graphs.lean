module

public import TopologicalFLM.Rank
public import TopologicalFLM.Sphere
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TopComb.Index.BoxComplex

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Box
open TopComb.BoxComplex
variable {V : Type*} (G : SimpleGraph V)
open Signed

variable [Fintype V] [Nonempty V]

/-- Corollary 32, equation (40). -/
theorem index_bound : index (involution G) ≤ ↑(4 * (G.cliqueNum : ℝ) * Real.log (2*(Fintype.card V : ℝ))^2 : ℝ) := by
  obtain ⟨C,hpos,hr,hc⟩ := Signed.witness (graph G) rfl G.Adj
    (by rintro (a|a) (b|b) _ h h' <;> assumption)
  have hcl : G.IsClique (↑C : Set V) := fun _ ha _ hb h => hc _ ha _ hb h
  have hle := hcl.card_le_cliqueNum
  have h := Flag.realization_bound (graph G) (hpos.trans_le hle) (fun D hD => (hr D hD).trans hle)
  simpa [Fintype.card_sum,two_mul,involution] using h

/-- Corollary 32, equation (41), with coindex at least t-1. -/
theorem chromatic_bound {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r)
    (hc : G.cliqueNum ≤ r) (htop : CoindexGE (involution G) (t-1)) :
    Real.exp (Real.sqrt (((t : ℝ)-1)/r)/2)/2 ≤ (Fintype.card V : ℝ) := by
  have h := htop.le_index.trans (index_bound G)
  rw [WithTop.coe_le_coe, Nat.cast_sub ht, Nat.cast_one] at h
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (Fintype.card_pos (α := V))
  apply exponential_bound hn (by exact_mod_cast hr)
  exact h.trans (by gcongr)

end Box

end TopologicalFLM
