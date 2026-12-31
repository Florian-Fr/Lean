import RandomThresholds.PruningFlagMarkedBudget
import RandomThresholds.PruningSparseCharts

/-! Ambient actual marked-atlas exclusion sufficient for flag metric
pruning. The normalization may have more vertices than the distinct
quotient labels; a sparse chart controls this factor, while every
extra normalization/mismatch role is paid by the actual test surplus.
-/
namespace RandomThresholds.Pruning
open Finset TriComplex AbstractSimplicialComplex
open RandomThresholds.PlanarEnumeration
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
variable {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
local instance : Fintype (OriginalEdge (FlagQK G P)) := Fintype.ofFinite _
local instance : Fintype (FlagQFace G P) := Fintype.ofFinite _

def flagSupportLabelCount (S : Finset (FlagQFace G P)) : ℕ :=
  ((FlagQX G P).supportLabels (↑S : Set (FlagQFace G P))).card

def flagSupportSurplus (S : Finset (FlagQFace G P)) : ℕ :=
  (flagActualTests G P S).card-3*flagSupportLabelCount G P S

def flagAtlasDefectBudget (S : Finset (FlagQFace G P)) (R : ℕ) : ℕ :=
  flagSupportSurplus G P S+2*(8*flagSupportLabelCount G P S/R)+9

def flagAtlasMarkLimit (S : Finset (FlagQFace G P)) (R L : ℕ) : ℕ :=
  126000*nearSurfaceRoleBound (flagSupportLabelCount G P S) (flagAtlasDefectBudget G P S R)+
    4*flagSupportLabelCount G P S/(L+1)+8*flagSupportLabelCount G P S/R

def FlagNearSurfaceMarkedExcluded (M q0 R L : ℕ) (ε : ℝ) : Prop :=
  ∀ S : Finset (FlagQFace G P), flagSupportLabelCount G P S≤M →
    q0<flagSupportLabelCount G P S →
    (3-ε)*(flagSupportLabelCount G P S:ℝ)≤((flagActualTests G P S).card:ℝ) →
    letI : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
    letI : Fintype (FlagSupportEdge G P S) := Fintype.ofFinite _
    (FlagSupport G P S).DualConnected → (FlagSupport G P S).normalizedChi≤1 →
    (FlagSupport G P S).freeEdges.card≤8*flagSupportLabelCount G P S/R →
    ∀ T : LiteralSphereAtlas (fun f : ↑S=>flagLiftFaceTest G P f.1),
      T.vertexCount _≤flagSupportLabelCount G P S+21200*nearSurfaceRoleBound
        (flagSupportLabelCount G P S) (flagAtlasDefectBudget G P S R) →
      T.faceCount _≤2*flagSupportLabelCount G P S+76000*nearSurfaceRoleBound
        (flagSupportLabelCount G P S) (flagAtlasDefectBudget G P S R) →
      Nat.card T.lost≤1800*nearSurfaceRoleBound
        (flagSupportLabelCount G P S) (flagAtlasDefectBudget G P S R) →
      T.auxCount _≤78000*nearSurfaceRoleBound
        (flagSupportLabelCount G P S) (flagAtlasDefectBudget G P S R) →
      T.labelRange _=↑(flagTestLabels G P S) →
      letI : Fintype T.Index := @Fintype.ofFinite _ T.finiteIndex
      letI : ∀ i,Fintype (T.Vertex i) := fun i=>@Fintype.ofFinite _ (T.finiteVertex i)
      letI : DecidableEq T.Index := Classical.decEq _
      letI : LinearOrder (Sigma T.Vertex) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
      ∃ (r : T.Index→Finset (Sigma T.Vertex)) (trees : T.Index→BlockTree (Sigma T.Vertex)),
        (∀ i,Represents (literalSheet _ T i) (r i) (trees i)) ∧
        ∀ marks : Finset (T.Index×Finset (Sigma T.Vertex)),literalAux _ T⊆marks →
          (∀ p∈marks,p.2∈literalSheet _ T p.1 ∧ p.2.card=3) →
          (∀ i,LeavesHit (sheetMarks marks i) (trees i)) →
          flagAtlasMarkLimit G P S R L < marks.card

variable (U : Finset (Fin n)) {Mfreeze : ℕ}
local instance : Fintype (OriginalEdge (FinFlagK G P U)) := Fintype.ofFinite _
local instance : Fintype (OriginalTriangle (FinFlagK G P U)) := Fintype.ofFinite _
variable (A : ActiveConfig (FinFlagX G P U) Mfreeze)
variable (c : ActiveComponent (FinFlagX G P U) A)
variable [Nonempty (Fin U.card)]

theorem finFlagComponent_normalized_le_twice_edges
    (hc : Nonempty ((ActiveY (FinFlagX G P U) A).normalize.ComponentF c)) :
    componentVertices (FinFlagX G P U) A c≤2*componentEdges (FinFlagX G P U) A c := by
  let S := finFlagComponentFaces G P U A c
  let Z := FlagSupport G P S
  have hcount := finFlagComponent_counts G P U A c hc
  have hcard := Nat.card_le_card_of_surjective (Quotient.mk Z.linkSetoid) Quotient.mk_surjective
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool] at hcard
  change Nat.card Z.NormalVertex≤Nat.card (FlagSupportEdge G P S)*2 at hcard
  have hcount' : Nat.card Z.NormalVertex=componentVertices (FinFlagX G P U) A c := hcount.1
  have hcount'' : Nat.card (FlagSupportEdge G P S)=componentEdges (FinFlagX G P U) A c := hcount.2.1
  rw [hcount',hcount''] at hcard
  omega

theorem finFlagComponent_edges_le_labels (hc : Nonempty ((ActiveY (FinFlagX G P U) A).normalize.ComponentF c))
    (M : ℕ) (hU : U.card≤M)
    (hsp : ∀ W : Finset (Fin n),W.card≤M→Nat.card ((FlagQX G P).ChartE W)≤4*W.card) :
    componentEdges (FinFlagX G P U) A c≤4*flagSupportLabelCount G P (finFlagComponentFaces G P U A c) := by
  let S := finFlagComponentFaces G P U A c
  have hcount := finFlagComponent_counts G P U A c hc
  have hlabels := (card_le_card (finFlagComponent_labels G P U A c)).trans hU
  rw [← hcount.2.1]
  exact (support_chart_edges_le (FlagQX G P) (↑S : Set (FlagQFace G P))).trans (hsp _ hlabels)
 
theorem finFlagComponent_of_marked_exclusion
    (M q0 R L : ℕ) (ε : ℝ) (hU : U.card≤M)
    (hq0 : 0<q0) (hR : 8*q0≤R) (hfreeze : 32*q0≤Mfreeze)
    (hε : 1/(R:ℝ)+3/(8*q0:ℝ)≤ε) (hε' : ε≤3)
    (hsp : ∀ W : Finset (Fin n),W.card≤M→Nat.card ((FlagQX G P).ChartE W)≤4*W.card)
    (hex : FlagNearSurfaceMarkedExcluded G P M q0 R L ε)
    (hc : c∈activeComponents (FinFlagX G P U) A)
    (hsmall : c∉smallClosedComponents (FinFlagX G P U) A)
    (hbad : ¬componentVertices (FinFlagX G P U) A c≤R*(componentFreeEdges (FinFlagX G P U) A c).card) :
    Nonempty (LocalComponentDisks (FinFlagX G P U) A L R c) := by
  classical
  let X := FinFlagX G P U
  let S := finFlagComponentFaces G P U A c
  let q := flagSupportLabelCount G P S
  let j := 8*q/R
  let H := flagSupportSurplus G P S
  let ℓ := flagAtlasDefectBudget G P S R
  have hnon := terminalFaceLabels_nonempty X A c ((activeComponents_mem X A c).mp hc).1
  have hE := finFlagComponent_edges_le_labels G P U A c hnon M hU hsp
  have hk := finFlagComponent_normalized_le_twice_edges G P U A c hnon
  change componentEdges X A c≤4*q at hE
  change componentVertices X A c≤2*componentEdges X A c at hk
  have hqk := finFlagComponent_distinct_le_normalized G P U A c hnon
  have hqk' : q≤componentVertices X A c := hqk
  have hkq : componentVertices X A c≤8*q := by omega
  have hf := component_face_le_edge X A c
  have hf' : (terminalFaceLabels X c).card≤4*q := hf.trans hE
  have hface : (terminalFaceLabels X c).card≤4*componentVertices X A c :=
    hf'.trans (Nat.mul_le_mul_left _ hqk')
  obtain ⟨hlarge,hnear,_⟩ := component_nearSurface_of_bad X A c hc hsmall (8*q0) R 4
    (by omega) hR (by omega) hface hbad ε (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hε)
  have hqLarge : q0<q := by omega
  have hd : R*(componentFreeEdges X A c).card<componentVertices X A c := Nat.lt_of_not_ge hbad
  have hj : (componentFreeEdges X A c).card≤j := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_comm]
    omega
  have ht : (flagActualTests G P S).card≤3*q+H := by unfold H flagSupportSurplus q; omega
  have hdef := finFlagComponent_defectBounds G P U A c hnon q H j rfl hj ht
  have htestge := flagActualTests_count_ge_edges G P S
  have hcounts := finFlagComponent_counts G P U A c hnon
  have htestge' : componentEdges X A c ≤ (flagActualTests G P S).card := hcounts.2.1.symm.le.trans htestge
  have htestDensity : (3-ε)*(q:ℝ)≤((flagActualTests G P S).card:ℝ) := by
    calc
      _ ≤ (3-ε)*(componentVertices X A c:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hqk') (by linarith)
      _ ≤ _ := hnear.trans (by exact_mod_cast htestge')
  have hqM : q≤M := (card_le_card (finFlagComponent_labels G P U A c)).trans hU
  apply flagLocalComponentDisks_of_atlas_exclusion G P U A c L R q ℓ hc (by omega)
  · exact hdef
  · intro T hV hF hLost hAux hRange
    letI : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
    letI : Fintype (FlagSupportEdge G P S) := Fintype.ofFinite _
    have hdc := finFlagComponent_dual_chi G P U A c hnon
    have hfc := finFlagComponent_free_count G P U A c hnon
    have hfree : (FlagSupport G P S).freeEdges.card≤j := hfc.trans_le hj
    obtain ⟨r,trees,htrees,hEx'⟩ := hex S hqM hqLarge htestDensity hdc.1 hdc.2 hfree T hV hF hLost hAux hRange
    refine ⟨r,trees,htrees,?_⟩
    intro marks hm hactual hhit
    have hmarked := finFlagLiteral_markBudget G P U A c T hRange ℓ q rfl hV hAux hLost
    have hexc := hEx' marks hm hactual hhit
    have hfb := Nat.div_le_div_right (c:=L+1) hf'
    have hkb := Nat.div_le_div_right (c:=R) hkq
    change 126000*nearSurfaceRoleBound q ℓ+4*q/(L+1)+8*q/R < marks.card at hexc
    change QuotientClean.literalMarkedBudget _ T (finFlagOriginalLabel P U)+(terminalFaceLabels X c).card/(L+1)+componentVertices X A c/R<marks.card
    omega

theorem flagChartWordDrawingSupplier_of_actual_exclusion
    (M Mfreeze q0 R L steps k : ℕ) (ε : ℝ)
    (hq0 : 0<q0) (hR : 8*q0≤R) (hfreeze : 32*q0≤Mfreeze)
    (hε : 1/(R:ℝ)+3/(8*q0:ℝ)≤ε) (hε' : ε≤3)
    (hL : 1≤L)
    (hsp : ∀ W : Finset (Fin n),W.card≤M→Nat.card ((FlagQX G P).ChartE W)≤4*W.card)
    (ht : PartitionTerminal (flagMergerObstruction G M) P)
    (hex : FlagNearSurfaceMarkedExcluded G P M q0 R L ε)
    (hk : LocalGlobal.capRadius (2*max 2 (3*Mfreeze)+L*steps)≤k)
    (hsteps : (36*R : ℝ)*Real.log ((M:ℝ)^3)<(steps:ℝ)) :
    LocalGlobal.ChartWordDrawingSupplier (FlagQX G P) k M := by
  classical
  apply chartWordDrawingSupplier_of_finite_metric (FlagQK G P) k M
  apply finiteChartMetricSupplier_of_geometry (FlagQK G P) k M Mfreeze L R steps true hL (by omega) hk
  intro U hU hc hv he
  let X := FinFlagX G P U
  letI : Fintype (OriginalEdge (FinFlagK G P U)) := Fintype.ofFinite _
  letI : Fintype (OriginalTriangle (FinFlagK G P U)) := Fintype.ofFinite _
  letI : Nonempty (Fin U.card) := ⟨(chartFinVertexEquiv U).symm (Classical.choice hv)⟩
  letI : Nonempty (OriginalEdge (FinFlagK G P U)) := ⟨(chartFinEdgeEquiv (FlagQK G P) U).symm (Classical.choice he)⟩
  refine ⟨flag_terminal_chartFin_density G P M ht U hU,?_,?_⟩
  · intro A hpos
    apply geometry_of_local_alternatives X A L R
    · intro c hc
      exact componentSparsity_of_edge_sparse X A c
        (terminalFaceLabels_nonempty X A c ((activeComponents_mem X A c).mp hc).1)
        (fun W=>finiteChart_edge_sparse M (FlagQK G P) U W hsp hU)
    · intro c hc hsmall hbad
      exact finFlagComponent_of_marked_exclusion G P U A c M q0 R L ε hU hq0 hR hfreeze hε hε' hsp hex hc hsmall hbad
  · have hn : Fintype.card (OriginalTriangle (FinFlagK G P U))≤M^3 := by
      rw [← Nat.card_eq_fintype_card]
      exact (chartFin_face_count (FlagQK G P) U).trans (Nat.pow_le_pow_left hU _)
    by_cases hn0 : Fintype.card (OriginalTriangle (FinFlagK G P U))=0
    · rw [hn0]
      simp only [Nat.cast_zero,Real.log_zero,mul_zero]
      have hp : 0<(steps:ℝ) := by
        have hU' : 0<U.card := card_pos.mpr (by obtain ⟨a⟩ := hv; exact ⟨a.1,a.2⟩)
        have hM' : 1≤M := hU'.trans_le hU
        have hh : (1:ℝ)≤M := by exact_mod_cast hM'
        exact lt_of_le_of_lt (mul_nonneg (by positivity) (Real.log_nonneg (one_le_pow₀ hh))) hsteps
      exact hp
    · have hp : (0:ℝ)<Fintype.card (OriginalTriangle (FinFlagK G P U)) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hn' : (Fintype.card (OriginalTriangle (FinFlagK G P U)):ℝ)≤(M:ℝ)^3 := by exact_mod_cast hn
      exact (mul_le_mul_of_nonneg_left (Real.log_le_log hp hn') (by positivity)).trans_lt hsteps

#print axioms flagChartWordDrawingSupplier_of_actual_exclusion
#print axioms finFlagComponent_of_marked_exclusion
end
end RandomThresholds.Pruning
