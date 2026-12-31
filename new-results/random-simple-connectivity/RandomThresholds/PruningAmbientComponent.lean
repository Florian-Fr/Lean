import RandomThresholds.PruningNearSurface

/-! A bad component in a small actual induced chart gives a literal
ambient pure support certificate with exactly the same normalized
counts, free edges, and Euler characteristic. This is the direct
link from deterministic pruning to random support exclusion. -/
namespace RandomThresholds.Pruning
open Finset TriComplex LocalGlobal
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {V E F W D H : Type} [Fintype V] [Fintype E] [Fintype F]
variable [Fintype W] [Fintype D] [Fintype H]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable [DecidableEq W] [DecidableEq D] [DecidableEq H]
variable {X : TriComplex V E F} {Y : TriComplex W D H}

theorem SupportCellEquiv.freeEdges_card (g : X.SupportCellEquiv Y) :
    X.freeEdges.card=Y.freeEdges.card := by
  classical
  have h : X.freeEdges.image g.edge=Y.freeEdges := by
    ext e
    constructor
    · intro he
      obtain ⟨d,hd,rfl⟩ := mem_image.mp he
      have hd' := (mem_filter.mp hd).2
      rw [← g.degree_eq d] at hd'
      exact mem_filter.mpr ⟨mem_univ _,hd'⟩
    · intro he
      let d := g.edge.symm e
      have hd : X.degree d=1 := by rw [← g.degree_eq d,Equiv.apply_symm_apply]; exact (mem_filter.mp he).2
      exact mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,hd⟩,g.edge.apply_symm_apply e⟩
  exact (card_image_of_injective _ g.edge.injective).symm.trans (congrArg Finset.card h)

variable (X) (U : Finset V)
variable {M : ℕ}
noncomputable local instance : Fintype (ChartV U) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.ChartE U) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.ChartF U) := Fintype.ofFinite _
variable (A : ActiveConfig (X.vertexChart U) M)
variable (c : ActiveComponent (X.vertexChart U) A)

def ambientComponentSupport : Set F :=
  (X.vertexChartMap U).supportImage (componentSupport (X.vertexChart U) A c)

noncomputable def ambientComponentEquiv :
    (componentSupportComplex (X.vertexChart U) A c).SupportCellEquiv
      (X.supportComplex (ambientComponentSupport X U A c)) := by
  let P := componentSupport (X.vertexChart U) A c
  let Q := ambientComponentSupport X U A c
  letI : Fintype P := Fintype.ofFinite _
  letI : Fintype Q := Fintype.ofFinite _
  exact (X.vertexChartMap U).supportImageEquiv P Subtype.val_injective Subtype.val_injective Subtype.val_injective

theorem ambientComponent_labels :
    X.supportLabels (ambientComponentSupport X U A c)⊆U := by
  intro v hv
  obtain ⟨e,b,rfl⟩ := (X.supportLabels_mem_iff _ _).mp hv
  obtain ⟨a,rfl⟩ := (X.vertexChartMap U).supportImageEdge_surj (componentSupport _ A c) e
  exact a.val.property b

theorem ambientComponent_counts
    (hc : Nonempty ((ActiveY (X.vertexChart U) A).normalize.ComponentF c)) :
    Nat.card (X.supportComplex (ambientComponentSupport X U A c)).NormalVertex=componentVertices (X.vertexChart U) A c ∧
    Nat.card (X.SupportEdge (ambientComponentSupport X U A c))=componentEdges (X.vertexChart U) A c ∧
    Nat.card (ambientComponentSupport X U A c)=(terminalFaceLabels (X.vertexChart U) c).card := by
  have h := componentSupport_counts (X.vertexChart U) A c hc
  let g := ambientComponentEquiv X U A c
  exact ⟨(Nat.card_congr g.normalEquiv).symm.trans h.1,
    (Nat.card_congr g.edge).symm.trans h.2.1,(Nat.card_congr g.face).symm.trans h.2.2⟩

theorem ambientComponent_free
    (hc : Nonempty ((ActiveY (X.vertexChart U) A).normalize.ComponentF c)) :
    letI : Fintype (ambientComponentSupport X U A c) := Fintype.ofFinite _
    letI : Fintype (X.SupportEdge (ambientComponentSupport X U A c)) := Fintype.ofFinite _
    (X.supportComplex (ambientComponentSupport X U A c)).freeEdges.card=
      (componentFreeEdges (X.vertexChart U) A c).card := by
  let P := componentSupport (X.vertexChart U) A c
  let Q := ambientComponentSupport X U A c
  letI : Fintype P := Fintype.ofFinite _
  letI : Fintype Q := Fintype.ofFinite _
  letI : Fintype ((X.vertexChart U).SupportEdge P) := Fintype.ofFinite _
  letI : Fintype ((X.vertexChart U).SupportVertex P) := Fintype.ofFinite _
  letI : Fintype (X.SupportEdge Q) := Fintype.ofFinite _
  letI : Fintype (X.SupportVertex Q) := Fintype.ofFinite _
  exact (SupportCellEquiv.freeEdges_card (ambientComponentEquiv X U A c)).symm.trans
    (componentSupport_free_count (X.vertexChart U) A c hc)

theorem ambientComponent_dual_chi
    (hc : Nonempty ((ActiveY (X.vertexChart U) A).normalize.ComponentF c)) :
    (X.supportComplex (ambientComponentSupport X U A c)).DualConnected ∧
      (X.supportComplex (ambientComponentSupport X U A c)).normalizedChi≤1 := by
  let g := ambientComponentEquiv X U A c
  exact ⟨g.dualConnected (componentSupport_dual _ A c hc),
    normalizedChi_equiv g ▸ componentSupport_chi_le_one _ A c hc⟩

#print axioms ambientComponent_counts
#print axioms ambientComponent_free
#print axioms ambientComponent_dual_chi
end
end RandomThresholds.Pruning

namespace RandomThresholds.Pruning
open Finset TriComplex LocalGlobal
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F)

def LMNearSurfaceExcluded (M q0 R : ℕ) (ε : ℝ) : Prop :=
  ∀ P : Set F, (X.supportLabels P).card≤M →
    (X.supportComplex P).DualConnected →
    (X.supportComplex P).normalizedChi≤1 →
    q0<Nat.card (X.supportComplex P).NormalVertex →
    (2-ε)*(Nat.card (X.supportComplex P).NormalVertex:ℝ)≤(Nat.card P:ℝ) →
    letI : Fintype P := Fintype.ofFinite _
    letI : Fintype (X.SupportEdge P) := Fintype.ofFinite _
    R*(X.supportComplex P).freeEdges.card<Nat.card (X.supportComplex P).NormalVertex → False

variable (Mfreeze Mchart q0 R L steps k : ℕ) (ε : ℝ)

theorem lmMetricSupplier_of_actual_exclusion
    (hsp : ∀ U : Finset V,U.card≤Mchart→Nat.card (X.ChartF U)≤3*U.card)
    (hd : ∀ U : Finset V,U.card≤Mchart→
      letI : Fintype (ChartV U) := Fintype.ofFinite _
      letI : Fintype (X.ChartE U) := Fintype.ofFinite _
      letI : Fintype (X.ChartF U) := Fintype.ofFinite _
      (X.vertexChart U).SelectiveDensity false)
    (hex : LMNearSurfaceExcluded X Mchart q0 R ε)
    (hq0 : 0<q0) (hR : q0≤R) (hfreeze : 3*q0≤Mfreeze)
    (hε : 1/(R:ℝ)+3/(q0:ℝ)≤ε) (hL : 1≤L)
    (hk : capRadius (2*max 2 (3*Mfreeze)+L*steps)≤k)
    (hsteps : (36*R : ℝ)*Real.log (3*(Mchart:ℝ)) < (steps:ℝ)) :
    ConnectedChartMetricSupplier X k Mchart := by
  apply connectedChartMetricSupplier_of_lm_geometry X Mfreeze Mchart L R steps k hL (by omega) hk
  intro U hU hc hv he
  let Y := X.vertexChart U
  letI : Fintype (ChartV U) := Fintype.ofFinite _
  letI : Fintype (X.ChartE U) := Fintype.ofFinite _
  letI : Fintype (X.ChartF U) := Fintype.ofFinite _
  have hsp' := nested_face_sparse X Mchart hsp U hU
  refine ⟨hd U hU,hsp',?_,?_⟩
  · intro A hpos c hc' hsmall
    by_contra hbad
    have hnon := terminalFaceLabels_nonempty Y A c ((activeComponents_mem Y A c).mp hc').1
    have hface := componentSparsity_of_face_sparse Y A c hnon hsp'
    obtain ⟨hlarge,hflag,hlm⟩ := component_nearSurface_of_bad Y A c hc' hsmall q0 R 3 hq0 hR hfreeze hface hbad ε hε
    let P := ambientComponentSupport X U A c
    letI : Fintype P := Fintype.ofFinite _
    letI : Fintype (X.SupportEdge P) := Fintype.ofFinite _
    have hlabels : (X.supportLabels P).card≤Mchart := (card_le_card (ambientComponent_labels X U A c)).trans hU
    have hcounts := ambientComponent_counts X U A c hnon
    have hfree := ambientComponent_free X U A c hnon
    obtain ⟨hdual,hchi⟩ := ambientComponent_dual_chi X U A c hnon
    apply hex P hlabels hdual hchi
    · rw [hcounts.1]; exact hlarge
    · rw [hcounts.1,hcounts.2.2]; exact hlm
    · rw [hcounts.1,hfree]
      exact Nat.lt_of_not_ge hbad
  · have hn : Fintype.card (X.ChartF U)≤3*Mchart := by
      rw [← Nat.card_eq_fintype_card]
      exact (hsp U hU).trans (Nat.mul_le_mul_left _ hU)
    by_cases hn0 : Fintype.card (X.ChartF U)=0
    · rw [hn0]
      simp only [Nat.cast_zero,Real.log_zero,mul_zero]
      have hp : 0<(steps:ℝ) := by
        have hm : 1≤(3*(Mchart:ℝ)) := by
          have hU' : 0<U.card := card_pos.mpr (by obtain ⟨a⟩ := hv; exact ⟨a.1,a.2⟩)
          have hM' : 1≤Mchart := hU'.trans_le hU
          have hh : (1:ℝ)≤Mchart := by exact_mod_cast hM'
          linarith
        exact lt_of_le_of_lt (mul_nonneg (by positivity) (Real.log_nonneg hm)) hsteps
      exact hp
    · have hp : (0:ℝ)<Fintype.card (X.ChartF U) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hn' : (Fintype.card (X.ChartF U):ℝ)≤3*(Mchart:ℝ) := by exact_mod_cast hn
      exact (mul_le_mul_of_nonneg_left (Real.log_le_log hp hn') (by positivity)).trans_lt hsteps

#print axioms lmMetricSupplier_of_actual_exclusion
end
end RandomThresholds.Pruning
