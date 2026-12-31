import RandomThresholds.PruningFiniteChartSupplier
import RandomThresholds.ActualChartDensity

/-! Pull the actual terminal merger selective-density condition
through the order-preserving finite chart relabeling. The support
equivalence preserves normalized vertices, actual edge incidence,
and χ, not just the ambient graph. -/
namespace RandomThresholds
open Finset TriComplex AbstractSimplicialComplex
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace TriComplex.CellRelabel
variable {V E F W D H : Type} {X : TriComplex V E F} {Y : TriComplex W D H}
variable [Fintype V] [Fintype E] [Fintype F] [Fintype W] [Fintype D] [Fintype H]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq W] [DecidableEq D] [DecidableEq H]

theorem selectiveDensity_pull (g : X.CellRelabel Y) (flag : Bool)
    (hd : Y.SelectiveDensity flag) : X.SelectiveDensity flag := by
  intro S hdual hclosed hchi
  let m := g.toCellMap
  let T := m.supportImage S
  letI : Fintype S := Fintype.ofFinite _
  letI : Fintype T := Fintype.ofFinite _
  letI : Fintype (m.supportImage S) := inferInstanceAs (Fintype T)
  letI : Fintype (X.SupportEdge S) := Fintype.ofFinite _
  letI : Fintype (Y.SupportEdge T) := Fintype.ofFinite _
  let e := m.supportImageEquiv S g.vertex.injective g.edge.injective g.face.injective
  have hclosed' (a : Y.SupportEdge T) : 2≤(Y.supportComplex T).degree a := by
    have h := e.degree_eq (e.edge.symm a)
    rw [Equiv.apply_symm_apply] at h
    rw [h]
    exact hclosed _
  have H := hd T (e.dualConnected hdual) hclosed' (normalizedChi_equiv e ▸ hchi)
  rw [← Nat.card_congr e.edge,← Nat.card_congr e.face,← Nat.card_congr e.normalEquiv] at H
  exact H

end TriComplex.CellRelabel

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (U : Finset (Fin n))

theorem chartFin_density (flag : Bool)
    (hd : letI : Fintype (ChartV U) := Fintype.ofFinite _
          letI : Fintype ((originalTriComplex K).ChartE U) := Fintype.ofFinite _
          letI : Fintype ((originalTriComplex K).ChartF U) := Fintype.ofFinite _
          ((originalTriComplex K).vertexChart U).SelectiveDensity flag) :
    letI : Fintype (OriginalEdge (chartFinComplex K U)) := Fintype.ofFinite _
    letI : Fintype (OriginalTriangle (chartFinComplex K U)) := Fintype.ofFinite _
    (originalTriComplex (chartFinComplex K U)).SelectiveDensity flag := by
  classical
  letI : Fintype (ChartV U) := Fintype.ofFinite _
  letI : Fintype ((originalTriComplex K).ChartE U) := Fintype.ofFinite _
  letI : Fintype ((originalTriComplex K).ChartF U) := Fintype.ofFinite _
  letI : Fintype (OriginalEdge (chartFinComplex K U)) := Fintype.ofFinite _
  letI : Fintype (OriginalTriangle (chartFinComplex K U)) := Fintype.ofFinite _
  exact (chartFinRelabel K U).selectiveDensity_pull flag hd

theorem chartFin_face_count :
    Nat.card (OriginalTriangle (chartFinComplex K U))≤U.card^3 :=
  (Nat.card_congr (chartFinFaceEquiv K U)).le.trans (chart_original_face_count K U)

theorem flag_terminal_chartFin_density {n : ℕ} (G : SimpleGraph (Fin n))
    (P : MergePartition (Fin n)) (M : ℕ) (ht : PartitionTerminal (flagMergerObstruction G M) P)
    (U : Finset (Fin n)) (hU : U.card≤M) :
    letI : Fintype (OriginalEdge (chartFinComplex (FlagQK G P) U)) := Fintype.ofFinite _
    letI : Fintype (OriginalTriangle (chartFinComplex (FlagQK G P) U)) := Fintype.ofFinite _
    (originalTriComplex (chartFinComplex (FlagQK G P) U)).SelectiveDensity true :=
  chartFin_density (FlagQK G P) U true (flag_terminal_chart_density G P M ht U hU)

#print axioms flag_terminal_chartFin_density
#print axioms chartFin_density
#print axioms chartFin_face_count
end
end RandomThresholds
