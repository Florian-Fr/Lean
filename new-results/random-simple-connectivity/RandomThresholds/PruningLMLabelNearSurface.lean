import RandomThresholds.TopologyHalfFan
import RandomThresholds.PruningAmbientComponent

/-! Distinct quotient label count versus normalized vertex count in
the actual LM near-surface exclusion. Under crude sparsity every
normalized vertex is a genuine triangle corner, so k≤3f≤9q.
This makes the ambient probability certificate depend on q, not k.
-/
namespace RandomThresholds.Pruning
open Finset TriComplex LocalGlobal
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F)

theorem support_normal_vertices_le_three_faces (S : Set F) :
    Nat.card (X.supportComplex S).NormalVertex≤3*Nat.card S := by
  let Z := X.supportComplex S
  let f : S×Fin 3→Z.NormalVertex := fun p=>Z.normalize.corner p.1 p.2
  have hs : Function.Surjective f := by
    intro v
    obtain ⟨d,rfl⟩ := Quotient.mk_surjective v
    obtain ⟨a,j,hj⟩ := X.support_every_edge S d.1
    obtain ⟨i,hi⟩ := Z.normalize.endpoint_incident_is_corner d.1 d.2 a ⟨j,hj⟩
    exact ⟨⟨a,i⟩,hi⟩
  have h := Nat.card_le_card_of_surjective f hs
  rwa [Nat.card_prod,Nat.card_fin,Nat.mul_comm] at h

def LMNearSurfaceLabelExcluded (M q0 R : ℕ) (ε : ℝ) : Prop :=
  ∀ P : Set F, (X.supportLabels P).card≤M →
    (X.supportComplex P).DualConnected →
    (X.supportComplex P).normalizedChi≤1 →
    q0<(X.supportLabels P).card →
    (2-ε)*((X.supportLabels P).card:ℝ)≤(Nat.card P:ℝ) →
    letI : Fintype P := Fintype.ofFinite _
    letI : Fintype (X.SupportEdge P) := Fintype.ofFinite _
    (X.supportComplex P).freeEdges.card≤9*(X.supportLabels P).card/R → False

theorem lm_normalized_exclusion_of_label_exclusion (M q0 R : ℕ) (ε : ℝ)
    (hR : 0<R) (hε : ε≤2)
    (hsp : ∀ U : Finset V,U.card≤M→Nat.card (X.ChartF U)≤3*U.card)
    (hex : LMNearSurfaceLabelExcluded X M q0 R ε) :
    LMNearSurfaceExcluded X M (9*q0) R ε := by
  intro S hlabel hdual hχ hq hnear
  letI : Fintype S := Fintype.ofFinite _
  letI : Fintype (X.SupportEdge S) := Fintype.ofFinite _
  intro hfree
  let q := (X.supportLabels S).card
  let k := Nat.card (X.supportComplex S).NormalVertex
  have hk : k≤3*Nat.card S := support_normal_vertices_le_three_faces X S
  have hf : Nat.card S≤3*q := (support_chart_faces_le X S).trans (hsp _ hlabel)
  have hqk : q≤k := X.supportLabels_le_normalized S
  have hkq : k≤9*q := by omega
  have hlarge : q0<q := by change 9*q0<k at hq; omega
  have hnear' : (2-ε)*(q:ℝ)≤(Nat.card S:ℝ) :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hqk) (by linarith)).trans hnear
  apply hex S hlabel hdual hχ hlarge hnear'
  apply (Nat.le_div_iff_mul_le hR).mpr
  rw [Nat.mul_comm]
  change R*(X.supportComplex S).freeEdges.card<k at hfree
  omega

theorem lmMetricSupplier_of_label_exclusion
    (Mfreeze Mchart q0 R L steps k : ℕ) (ε : ℝ)
    (hsp : ∀ U : Finset V,U.card≤Mchart→Nat.card (X.ChartF U)≤3*U.card)
    (hd : ∀ U : Finset V,U.card≤Mchart→
      letI : Fintype (ChartV U) := Fintype.ofFinite _
      letI : Fintype (X.ChartE U) := Fintype.ofFinite _
      letI : Fintype (X.ChartF U) := Fintype.ofFinite _
      (X.vertexChart U).SelectiveDensity false)
    (hex : LMNearSurfaceLabelExcluded X Mchart q0 R ε)
    (hq0 : 0<q0) (hR : 9*q0≤R) (hfreeze : 27*q0≤Mfreeze)
    (hε : 1/(R:ℝ)+3/(9*q0:ℝ)≤ε) (hε' : ε≤2) (hL : 1≤L)
    (hk : capRadius (2*max 2 (3*Mfreeze)+L*steps)≤k)
    (hsteps : (36*R : ℝ)*Real.log (3*(Mchart:ℝ)) < (steps:ℝ)) :
    ConnectedChartMetricSupplier X k Mchart :=
  lmMetricSupplier_of_actual_exclusion X Mfreeze Mchart (9*q0) R L steps k ε hsp hd
    (lm_normalized_exclusion_of_label_exclusion X Mchart q0 R ε (by omega) hε' hsp hex)
    (by omega) hR (by omega) (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hε) hL hk hsteps

#print axioms lmMetricSupplier_of_label_exclusion
#print axioms support_normal_vertices_le_three_faces
#print axioms lm_normalized_exclusion_of_label_exclusion
end
end RandomThresholds.Pruning
