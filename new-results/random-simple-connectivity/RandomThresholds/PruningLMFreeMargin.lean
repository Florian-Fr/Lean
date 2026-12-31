import RandomThresholds.PruningComponentSparse

/-! LM uses no flag cap swaps. Its crude sparse chart bounds the
actual triangle count rather than edge count. The independent
near-surface exclusion supplies genuine free edges for every
non-small-closed active component, yielding the same phase bound. -/
namespace RandomThresholds.Pruning
open Finset TriComplex
noncomputable section
set_option linter.unusedSectionVars false
variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F] [Nonempty E]
variable (X : TriComplex V E F) {M : ℕ} (A : ActiveConfig X M) (L r : ℕ)
noncomputable local instance : Finite (ActiveY X A).NormalVertex :=
  Finite.of_surjective (Quotient.mk (ActiveY X A).linkSetoid) Quotient.mk_surjective
noncomputable local instance : Finite (ActiveComponent X A) :=
  Finite.of_surjective (ActiveY X A).normalize.componentVertex (by
    intro c
    obtain ⟨v⟩ := (ActiveY X A).normalize.component_nonempty c
    exact ⟨v.1,v.2⟩)
noncomputable local instance : Fintype (ActiveComponent X A) := Fintype.ofFinite _

def lmComponentSupply (hr : 1≤r)
    (hsp : ∀ c∈activeComponents X A,(terminalFaceLabels X c).card≤3*componentVertices X A c)
    (hm : ∀ c∈activeComponents X A,c∉smallClosedComponents X A →
      componentVertices X A c≤r*(componentFreeEdges X A c).card) :
    ComponentSupply (I:=ActiveComponent X A) X A L (4*r) := by
  classical
  let freeze : ActiveComponent X A → ℕ := fun c =>
    if c ∈ smallClosedComponents X A then (terminalFaceLabels X c).card else 0
  refine ⟨activeComponents X A,fun c => (terminalFaceLabels X c).card,
    freeze,fun c => (componentFreeEdges X A c).card,fun _=>0,
    (activeComponents_mass X A).le,?_,smallFreezeGroups X A,?_,
    componentFreeEdges X A,?_,?_,?_,none,?_⟩
  · intro c hc
    by_cases hs : c∈smallClosedComponents X A
    · have hfr : freeze c=(terminalFaceLabels X c).card := by simp [freeze,hs]
      rw [hfr]
      calc
        _ ≤ 1*((terminalFaceLabels X c).card+(componentFreeEdges X A c).card+0) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · have hq := hsp c hc
      calc
        _ ≤ 3*(r*(componentFreeEdges X A c).card) := hq.trans (Nat.mul_le_mul_left _ (hm c hc hs))
        _ ≤ 4*r*(componentFreeEdges X A c).card := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · change (∑ c ∈ activeComponents X A, freeze c) ≤
      ∑ c ∈ smallClosedComponents X A, (terminalFaceLabels X c).card
    have hsub : smallClosedComponents X A⊆activeComponents X A := filter_subset _ _
    rw [show (∑ c ∈ activeComponents X A, freeze c) =
      ∑ c ∈ smallClosedComponents X A, (terminalFaceLabels X c).card by
      rw [← sum_subset hsub]
      · apply sum_congr rfl
        intro c hc
        simp [freeze,hc]
      · intro c _ hc
        simp [freeze,hc]]
  · intro c _ d _ hn
    exact componentFreeEdges_disjoint X A c d hn
  · intro c _; exact inter_subset_right
  · intro c _; exact le_rfl
  · simp [GoodLeafFamily.count]

theorem lmPhaseAlternative (hr : 1≤r)
    (hsp : ∀ c∈activeComponents X A,(terminalFaceLabels X c).card≤3*componentVertices X A c)
    (hm : ∀ c∈activeComponents X A,c∉smallClosedComponents X A →
      componentVertices X A c≤r*(componentFreeEdges X A c).card)
    (hpos : 0<A.active X) : Nonempty (PhaseAlternative X A L (36*r)) := by
  have H := (lmComponentSupply X A L r hr hsp hm).select X A hpos
  rw [show 9*(4*r)=36*r by ring] at H
  exact H

variable [LinearOrder V] [Nonempty V]

theorem full_chart_lm_cover (hL : 1≤L) (hr : 1≤r)
    (hd : X.SelectiveDensity false) (hc : X.GraphConnected)
    (hgeom : ∀ A : ActiveConfig X M, 0<A.active X →
      Nonempty (PhaseAlternative X A L (36*r)))
    (steps : ℕ) (hn : (36*r : ℝ)*Real.log (Fintype.card F:ℝ)<(steps:ℝ)) :
    ∃ m≤2*max 2 (3*M)+L*steps,Nonempty (ThinVoltageCertificate X (fullState X) m) := by
  classical
  obtain ⟨P,hP,hk⟩ := X.selective_rational_spine false hd
  let : Fintype P := Fintype.ofFinite _
  let B := initialConfig X P hk M
  have hconn := fullEdgeState_connected X P hc
  by_cases h : B.active X=0
  · obtain ⟨Q⟩ := terminalConfig_certificate X B h false hd hconn
    exact ⟨_,Nat.le_add_right _ _,⟨Q.extendSwap X (fullEdgeState_definingSwap X P hP)⟩⟩
  · have hpos := Nat.pos_of_ne_zero h
    have hle := initialConfig_active_le X P hk M
    have hle' : (B.active X : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hle
    have hp : 0 < (B.active X : ℝ) := by exact_mod_cast hpos
    have hlog := Real.log_le_log hp hle'
    have hn' : ((36*r:ℕ):ℝ)*Real.log (B.active X:ℝ) < (steps:ℝ) := by
      push_cast
      exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_lt hn
    obtain ⟨m,hm,⟨Q⟩⟩ := phase_actual_cover X B L (36*r) (by omega) hL hgeom false hd hconn steps hpos hn'
    exact ⟨m,hm,⟨Q.extendSwap X (fullEdgeState_definingSwap X P hP)⟩⟩

#print axioms lmPhaseAlternative
#print axioms full_chart_lm_cover
end
end RandomThresholds.Pruning

namespace RandomThresholds.Pruning
open Finset TriComplex LocalGlobal
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F) (Mfreeze Mchart L R steps k : ℕ)

def UniformLMChartGeometry : Prop :=
  ∀ (U : Finset V), U.card≤Mchart → (X.vertexChart U).GraphConnected →
    Nonempty (ChartV U) → Nonempty (X.ChartE U) →
    letI : Fintype (ChartV U) := Fintype.ofFinite _
    letI : Fintype (X.ChartE U) := Fintype.ofFinite _
    letI : Fintype (X.ChartF U) := Fintype.ofFinite _
    (X.vertexChart U).SelectiveDensity false ∧
    (∀ W : Finset (ChartV U),Nat.card ((X.vertexChart U).ChartF W)≤3*W.card) ∧
    (∀ A : ActiveConfig (X.vertexChart U) Mfreeze, 0<A.active (X.vertexChart U) →
      ∀ c∈activeComponents (X.vertexChart U) A,c∉smallClosedComponents (X.vertexChart U) A →
      componentVertices (X.vertexChart U) A c≤R*(componentFreeEdges (X.vertexChart U) A c).card) ∧
    (36*R : ℝ)*Real.log (Fintype.card (X.ChartF U):ℝ)<(steps:ℝ)

theorem connectedChartMetricSupplier_of_lm_geometry (hL : 1≤L) (hR : 1≤R)
    (hk : capRadius (2*max 2 (3*Mfreeze)+L*steps)≤k)
    (H : UniformLMChartGeometry X Mfreeze Mchart R steps) :
    ConnectedChartMetricSupplier X k Mchart := by
  classical
  intro U hU hc hv he
  let Y := X.vertexChart U
  letI : Fintype (ChartV U) := Fintype.ofFinite _
  letI : Fintype (X.ChartE U) := Fintype.ofFinite _
  letI : Fintype (X.ChartF U) := Fintype.ofFinite _
  letI : Nonempty (ChartV U) := hv
  letI : Nonempty (X.ChartE U) := he
  letI : LinearOrder (ChartV U) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  obtain ⟨hd,hsp,hgeo,hn⟩ := H U hU hc hv he
  have hphase (A : ActiveConfig Y Mfreeze) (hpos : 0<A.active Y) :
      Nonempty (PhaseAlternative Y A L (36*R)) := by
    apply lmPhaseAlternative Y A L R hR _ (hgeo A hpos) hpos
    intro c hc
    exact componentSparsity_of_face_sparse Y A c
      (terminalFaceLabels_nonempty Y A c ((activeComponents_mem Y A c).mp hc).1) hsp
  obtain ⟨m,hm,⟨Q⟩⟩ := full_chart_lm_cover Y L R hL hR hd hc hphase steps hn
  refine ⟨m,?_,⟨Q⟩⟩
  unfold capRadius at hk ⊢
  omega

#print axioms connectedChartMetricSupplier_of_lm_geometry
end
end RandomThresholds.Pruning
