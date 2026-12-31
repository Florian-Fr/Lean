import RandomThresholds.ActualChartCounts
import RandomThresholds.ActualCandidateAccumulation
import RandomThresholds.TopologySupportEquiv
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open TriComplex

namespace TriComplex
variable {V E F W D H : Type} {X : TriComplex V E F} {Y : TriComplex W D H}
variable [Fintype V] [Fintype E] [Fintype F] [Fintype W] [Fintype D] [Fintype H]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq W] [DecidableEq D] [DecidableEq H]

namespace CellMap
variable (g : X.CellMap Y) (S : Set F)

def supportImage : Set H := g.face '' S

def supportImageFace (f : S) : g.supportImage S :=
  ⟨g.face f.val,⟨f.val,f.property,rfl⟩⟩

def supportImageEdge (e : X.SupportEdge S) : Y.SupportEdge (g.supportImage S) := by
  refine ⟨g.edge e.val,?_⟩
  obtain ⟨f,hf,i,hi⟩ := e.property
  refine ⟨g.face f,⟨f,hf,rfl⟩,i,?_⟩
  rw [g.boundary_comm,hi]

def supportImageVertex (v : X.SupportVertex S) : Y.SupportVertex (g.supportImage S) := by
  refine ⟨g.vertex v.val,?_⟩
  obtain ⟨e,b,hb⟩ := v.property
  exact ⟨g.supportImageEdge S e,b,(g.endpoint_comm e.val b).trans (congrArg g.vertex hb)⟩

theorem supportImageFace_surj : Function.Surjective (g.supportImageFace S) := by
  intro f
  obtain ⟨a,ha,he⟩ := f.property
  exact ⟨⟨a,ha⟩,Subtype.ext he⟩

theorem supportImageEdge_surj : Function.Surjective (g.supportImageEdge S) := by
  intro e
  obtain ⟨f,hf,i,hi⟩ := e.property
  obtain ⟨f',hf',rfl⟩ := hf
  refine ⟨⟨(X.boundary f' i).1,f',hf',i,rfl⟩,Subtype.ext ?_⟩
  change g.edge (X.boundary f' i).1=e.val
  rw [← hi,g.boundary_comm]

theorem supportImageVertex_surj : Function.Surjective (g.supportImageVertex S) := by
  intro v
  obtain ⟨e,b,hb⟩ := v.property
  obtain ⟨e',rfl⟩ := g.supportImageEdge_surj S e
  refine ⟨⟨X.endpoint e'.val b,e',b,rfl⟩,Subtype.ext ?_⟩
  exact (g.endpoint_comm e'.val b).symm.trans hb

/-- An actual injective cellular map identifies the pure support with the
image pure support, including actual normalized links and parallel edges. -/
def supportImageEquiv (hv : Function.Injective g.vertex) (he : Function.Injective g.edge)
    (hf : Function.Injective g.face) :
    (X.supportComplex S).SupportCellEquiv (Y.supportComplex (g.supportImage S)) where
  vertex := Equiv.ofBijective (g.supportImageVertex S)
    ⟨fun _ _ h => Subtype.ext (hv (congrArg Subtype.val h)),g.supportImageVertex_surj S⟩
  edge := Equiv.ofBijective (g.supportImageEdge S)
    ⟨fun _ _ h => Subtype.ext (he (congrArg Subtype.val h)),g.supportImageEdge_surj S⟩
  face := Equiv.ofBijective (g.supportImageFace S)
    ⟨fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)),g.supportImageFace_surj S⟩
  endpoint_comm e b := Subtype.ext (g.endpoint_comm e.val b)
  boundary_comm f i := by
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst (g.boundary_comm f.val i))
    · change (Y.boundary (g.face f.val) i).2=(X.boundary f.val i).2
      exact congrArg Prod.snd (g.boundary_comm f.val i)

end CellMap

end TriComplex

/-- Every actual pure support in an induced chart is a genuine support in
the original complex, with exactly the same normalized incidence. -/
theorem chart_support_density {V E F : Type} (X : TriComplex V E F)
    [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (U : Finset V) (M : ℕ) (hU : U.card≤M)
    (flag : Bool)
    (hd : ∀ S : Set F, (X.supportLabels S).card≤M →
      (X.supportComplex S).DualConnected →
      (∀ e : X.SupportEdge S, 2≤(X.supportComplex S).degree e) →
      (X.supportComplex S).normalizedChi≤2 →
      if flag then (Nat.card (X.SupportEdge S):ℤ)≤3*((Nat.card (X.supportComplex S).NormalVertex:ℤ)-1)
      else (Nat.card S:ℤ)<2*(Nat.card (X.supportComplex S).NormalVertex:ℤ)) :
    letI : Fintype (ChartV U) := Fintype.ofFinite _
    letI : Fintype (X.ChartE U) := Fintype.ofFinite _
    letI : Fintype (X.ChartF U) := Fintype.ofFinite _
    (X.vertexChart U).SelectiveDensity flag := by
  letI : Fintype (ChartV U) := Fintype.ofFinite _
  letI : Fintype (X.ChartE U) := Fintype.ofFinite _
  letI : Fintype (X.ChartF U) := Fintype.ofFinite _
  let Q := X.vertexChart U
  change Q.SelectiveDensity flag
  intro S hdual hclosed hchi
  let g := X.vertexChartMap U
  let T := g.supportImage S
  letI : Fintype S := Fintype.ofFinite _
  letI : Fintype (Q.SupportEdge S) := Fintype.ofFinite _
  letI : Fintype (X.SupportEdge T) := Fintype.ofFinite _
  let e := g.supportImageEquiv S Subtype.val_injective Subtype.val_injective Subtype.val_injective
  have hT : (X.supportLabels T).card≤M := by
    apply (card_le_card ?_).trans hU
    intro v hv
    obtain ⟨a,b,rfl⟩ := (X.supportLabels_mem_iff T v).mp hv
    obtain ⟨a',rfl⟩ := g.supportImageEdge_surj S a
    exact a'.val.property b
  have hclosed' (a : X.SupportEdge T) : 2 ≤ (X.supportComplex T).degree a := by
    have h := e.degree_eq (e.edge.symm a)
    rw [Equiv.apply_symm_apply] at h
    rw [h]
    exact hclosed _
  have H := hd T hT (e.dualConnected hdual) hclosed' (normalizedChi_equiv e ▸ hchi)
  rw [← Nat.card_congr e.edge,← Nat.card_congr e.face,← Nat.card_congr e.normalEquiv] at H
  exact H

/-- A terminal actual flag merger gives the selective closed-core
density condition in every actual small induced chart. -/
theorem flag_terminal_chart_density {n : ℕ} (G : SimpleGraph (Fin n)) (P : MergePartition (Fin n))
    (M : ℕ) (ht : PartitionTerminal (flagMergerObstruction G M) P)
    (U : Finset (Fin n)) (hU : U.card≤M) :
    let X := FlagQX G P
    letI : Fintype (ChartV U) := Fintype.ofFinite _
    letI : Fintype (X.ChartE U) := Fintype.ofFinite _
    letI : Fintype (X.ChartF U) := Fintype.ofFinite _
    (X.vertexChart U).SelectiveDensity true := by
  apply chart_support_density (FlagQX G P) U M hU true
  intro S hlabel hdual hclosed hchi
  simp only [ite_true]
  by_contra! H
  apply flag_terminal_no_dense_support G P M ht S
  refine ⟨hlabel,hdual,?_,hchi,H⟩
  intro e
  convert hclosed e using 1
  unfold TriComplex.degree
  apply congrArg Finset.card
  ext f
  simp [FlagQX]

/-- The same selective closed-core condition for the faithful actual LM
quotient. A closed support satisfies every nonnegative near-surface allowance. -/
theorem lm_terminal_chart_density {n : ℕ} (Y : Set (Finset (Fin n))) (P : MergePartition (Fin n))
    (M : ℕ) (allow : ℕ → ℕ) (ht : PartitionTerminal (lmMergerObstruction Y M allow) P)
    (U : Finset (Fin n)) (hU : U.card≤M) :
    let X := actualLMTriComplex Y
    letI : Finite (X.FoldedEdge P.classLabel) := by unfold TriComplex.FoldedEdge; infer_instance
    letI : Fintype (X.FoldedEdge P.classLabel) := Fintype.ofFinite _
    let Q := X.digonQuotient P.classLabel
    letI : Fintype (ChartV U) := Fintype.ofFinite _
    letI : Fintype (Q.ChartE U) := Fintype.ofFinite _
    letI : Fintype (Q.ChartF U) := Fintype.ofFinite _
    (Q.vertexChart U).SelectiveDensity false := by
  let X := actualLMTriComplex Y
  letI : Finite (X.FoldedEdge P.classLabel) := by unfold TriComplex.FoldedEdge; infer_instance
  letI : Fintype (X.FoldedEdge P.classLabel) := Fintype.ofFinite _
  letI : Fintype (X.Trigon P.classLabel) := Fintype.ofFinite _
  let Q := X.digonQuotient P.classLabel
  apply chart_support_density Q U M hU false
  intro S hlabel hdual hclosed hchi
  simp only [Bool.false_eq_true,ite_false]
  by_contra! H
  apply lm_terminal_no_dense_support Y P M allow ht S
  refine ⟨hlabel,hdual,?_,hchi,H⟩
  letI : Fintype S := Fintype.ofFinite _
  letI : Fintype (Q.SupportEdge S) := Fintype.ofFinite _
  change (Q.supportComplex S).freeEdges.card≤allow (Q.supportLabels S).card
  have heq : (Q.supportComplex S).freeEdges=∅ := by
    ext e
    simp only [freeEdges,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
    have h := hclosed e
    have h' : 2≤(Q.supportComplex S).degree e := by
      convert h using 1
      unfold TriComplex.degree
      apply congrArg Finset.card
      ext f
      simp
    omega
  rw [heq,card_empty]
  exact Nat.zero_le _

end RandomThresholds
