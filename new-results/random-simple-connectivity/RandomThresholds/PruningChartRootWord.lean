import RandomThresholds.PruningRestrictedDisk
import RandomThresholds.LocalGlobalProjectedDisk
import RandomThresholds.LocalGlobalBaryRestore

/-! Lift the actual root dart word into the chosen bounded vertex
chart with literal label equality. The restricted disk has exactly
this root's barycentric path as its boundary. -/
namespace RandomThresholds
open Finset TopComb AbstractSimplicialComplex TriComplex LocalGlobal
noncomputable section
set_option linter.unusedSectionVars false

namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (U : Finset V)

theorem chartWalk_lift {a b : V} {w : List (Dart E)} (hw : X.Walk a b w)
    (ha : a ∈ U) (hb : b ∈ U)
    (he : ∀ d ∈ w, ∀ k, X.endpoint d.1 k ∈ U) :
    ∃ q : List (Dart (X.ChartE U)),
      (X.vertexChart U).Walk ⟨a,ha⟩ ⟨b,hb⟩ q ∧
      q.map (X.vertexChartMap U).dart = w := by
  induction hw with
  | nil => exact ⟨[],.nil _,rfl⟩
  | @cons d b w hw ih =>
    let e : X.ChartE U := ⟨d.1,he d (by simp)⟩
    let D : Dart (X.ChartE U) := (e,d.2)
    have hf : X.finish d ∈ U := he d (by simp) (!d.2)
    obtain ⟨q,hq,hproj⟩ := ih hf hb (fun x hx => he x (by simp [hx]))
    refine ⟨D::q,?_,?_⟩
    · exact (Walk.cons D hq)
    · rw [List.map_cons,hproj]
      rfl

theorem chart_baryWord_label {w : List (Dart (X.ChartE U))} :
    (baryWord (X.vertexChart U) w).map (X.chartCellLabel U) =
      baryWord X (w.map (X.vertexChartMap U).dart) := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    change X.chartCellLabel U (.vertex ((X.vertexChart U).start d)) :: X.chartCellLabel U (.edge d.1) ::
      (baryWord (X.vertexChart U) w).map (X.chartCellLabel U) =
      .vertex (X.start ((X.vertexChartMap U).dart d)) :: .edge ((X.vertexChartMap U).dart d).1 ::
      baryWord X (w.map (X.vertexChartMap U).dart)
    rw [ih]
    rfl

#print axioms chartWalk_lift
#print axioms chart_baryWord_label
end TriComplex

namespace Pruning.CappedDiskChart
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable {X : TriComplex V E F} {r b : ℕ}
variable {γ : WeakDrawnCircle (multiCapComplex (shortNullCap (K:=X.barycentric) r)) b}
variable {d : WeakDrawnDisk γ} {C : ℕ} (B : CappedDiskChart X d C)

def restrictedCircle : WeakDrawnCircle (multiCapComplex B.localCapPred) b where
  vertex i := B.restrictedVertex (d.domain.boundaryVertex i)
  edge i := by
    obtain ⟨s,hs,h₁,h₂⟩ := d.domain.boundary_isEdge i
    obtain ⟨t,ht,hm⟩ := B.restrictedVertex_simplicial s hs
    exact ⟨t,ht,hm _ h₁,hm _ h₂⟩

def restrictedDisk : WeakDrawnDisk B.restrictedCircle where
  domain := d.domain
  vertexMap := B.restrictedVertex
  simplicial := B.restrictedVertex_simplicial
  boundary_agrees _ := rfl

theorem actual_boundary_base {i : Fin (b+3)} {x : Cell V E F}
    (h : γ.vertex i = Sum.inl x) :
    B.restrictedCircle.vertex i =
      Sum.inl (X.chartCell B.support x (B.base x (touchedBase_mem d (d.domain.boundaryVertex i) x
        ((d.boundary_agrees i).trans h)))) :=
  B.restrictedVertex_base _ _ ((d.boundary_agrees i).trans h)

theorem original_boundary_cell {x : Cell V E F} (h : Sum.inl x ∈ γ.word) :
    X.cellVertices x ⊆ B.support := by
  unfold WeakDrawnCircle.word at h
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
  exact B.base x (touchedBase_mem d (d.domain.boundaryVertex i) x ((d.boundary_agrees i).trans hi))

theorem root_edge_in_baryWord (w : List (Dart E)) {e : Dart E} (h : e ∈ w) :
    Cell.edge e.1 ∈ baryWord X w := by
  exact List.mem_flatMap.mpr ⟨e,h,by simp⟩

theorem root_support {a : V} {w : List (Dart E)} (hw : X.Walk a a w)
    (hn : 0 < w.length) (hγ : γ.word = capBaryWord X r w) :
    a ∈ B.support ∧ (∀ e ∈ w, ∀ k, X.endpoint e.1 k ∈ B.support) := by
  constructor
  · obtain ⟨l,hl⟩ := capBaryWord_head X r hw hn
    have hmem : (Sum.inl (Cell.vertex a) : MultiCapVertex (shortNullCap (K:=X.barycentric) r)) ∈ γ.word := by rw [hγ,hl]; simp
    exact B.original_boundary_cell hmem (by simp [cellVertices])
  · intro e he k
    have hmem : (Sum.inl (Cell.edge e.1) : MultiCapVertex (shortNullCap (K:=X.barycentric) r)) ∈ γ.word := by
      rw [hγ,capBaryWord]
      exact List.mem_map.mpr ⟨_,root_edge_in_baryWord w he,rfl⟩
    exact (X.chartEdge_iff B.support e.1).mpr (B.original_boundary_cell hmem) k

def forgetLocalBase : MultiCapVertex B.localCapPred → Option (Cell V E F)
  | .inl x => some (X.chartCellLabel B.support x)
  | .inr _ => none

theorem forgetLocalBase_boundary {i : Fin (b+3)} {x : Cell V E F}
    (h : γ.vertex i = Sum.inl x) : B.forgetLocalBase (B.restrictedCircle.vertex i) = some x := by
  rw [B.actual_boundary_base h]
  exact congrArg some (X.chartCell_label _ _ _)

theorem restricted_boundary_word {q : List (Dart (X.ChartE B.support))}
    (hγ : γ.word = capBaryWord X r (q.map (X.vertexChartMap B.support).dart)) :
    B.restrictedCircle.word = (baryWord (X.vertexChart B.support) q).map Sum.inl := by
  classical
  have hlen : b+3 = 2*q.length := by
    have h := congrArg List.length hγ
    simpa [γ.word_length] using h
  have hlen' : B.restrictedCircle.word.length = ((baryWord (X.vertexChart B.support) q).map
      (Sum.inl : X.ChartCell B.support → MultiCapVertex B.localCapPred)).length := by
    simp [WeakDrawnCircle.word_length,hlen]
  apply List.ext_getElem hlen'
  intro i hi hj
  let I : Fin (b+3) := ⟨i,by simpa [WeakDrawnCircle.word_length] using hi⟩
  have hx : ∃ x : X.ChartCell B.support,
      ((baryWord (X.vertexChart B.support) q).map (Sum.inl : X.ChartCell B.support → MultiCapVertex B.localCapPred))[i] = Sum.inl x := by
    refine ⟨(baryWord (X.vertexChart B.support) q)[i]'(by simpa using hj),?_⟩
    simp
  obtain ⟨x,hx⟩ := hx
  have hOrig : γ.vertex I = Sum.inl (X.chartCellLabel B.support x) := by
    have h := congrArg (fun l => l[i]?) hγ
    unfold capBaryWord at h
    rw [← X.chart_baryWord_label B.support] at h
    simp only [List.map_map,Function.comp_def] at h
    have hg := γ.word_get I
    have hxi : (baryWord (X.vertexChart B.support) q)[i]'(by simpa using hj) = x := by
      simpa using hx
    rw [List.getElem?_eq_getElem (by rw [γ.word_length]; exact I.isLt),hg,
      List.getElem?_eq_getElem (by simpa using hj),List.getElem_map,hxi] at h
    exact Option.some.inj h
  rw [B.restrictedCircle.word_get I,hx,B.actual_boundary_base hOrig]
  apply congrArg Sum.inl
  apply X.chartCellLabel_inj B.support
  exact X.chartCell_label _ _ _

#print axioms restricted_boundary_word
end Pruning.CappedDiskChart
end
end RandomThresholds
