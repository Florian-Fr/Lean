import RandomThresholds.PruningChartRootWord
import RandomThresholds.TopologyGraphComponents

/-! A null word in a possibly disconnected induced chart belongs to
one actual graph component. Restriction to that component preserves
the actual nullity and does not spend any extra vertex budget. -/
namespace RandomThresholds.TriComplex
open Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq F]

def componentSet (c : X.GraphClass) : Finset V := by
  classical
  exact univ.filter (fun v => X.graphClass v = c)

@[simp] theorem mem_componentSet (c : X.GraphClass) (v : V) :
    v ∈ X.componentSet c ↔ X.graphClass v=c := by simp [componentSet]

theorem componentSet_card (c : X.GraphClass) : (X.componentSet c).card ≤ Fintype.card V := by
  classical
  exact (card_le_card (Finset.subset_univ (X.componentSet c))).trans_eq card_univ

theorem endpoint_component (c : X.GraphClass) (d : Dart E)
    (h : X.start d ∈ X.componentSet c) (k : Bool) :
    X.endpoint d.1 k ∈ X.componentSet c := by
  rcases d with ⟨e,b⟩
  rw [mem_componentSet] at h ⊢
  cases b <;> cases k
  · exact h
  · exact (X.graphClass_edge e).symm.trans h
  · exact (X.graphClass_edge e).trans h
  · exact h

theorem walk_component_labels (c : X.GraphClass) {a b : V} {w : List (Dart E)}
    (hw : X.Walk a b w) (ha : a ∈ X.componentSet c) :
    b ∈ X.componentSet c ∧ ∀ d ∈ w, ∀ k, X.endpoint d.1 k ∈ X.componentSet c := by
  induction hw with
  | nil => exact ⟨ha,by simp⟩
  | cons d hw ih =>
    have h := X.endpoint_component c d ha
    obtain ⟨hb,he⟩ := ih (h (!d.2))
    refine ⟨hb,?_⟩
    intro d' hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact h
    · exact he d' hd

theorem componentChart_connected (c : X.GraphClass) :
    (X.vertexChart (X.componentSet c)).GraphConnected := by
  intro a b
  let a' : X.GraphVertex c := ⟨a.1,(X.mem_componentSet c _).mp a.2⟩
  let b' : X.GraphVertex c := ⟨b.1,(X.mem_componentSet c _).mp b.2⟩
  obtain ⟨w,hw⟩ := X.topologyGraphComponent_connected c a' b'
  have H {x y : X.GraphVertex c} {w : List (Dart (X.GraphEdge c))}
      (h : (X.graphComponent c).Walk x y w) : X.Walk x.1 y.1 (w.map fun d => (d.1.1,d.2)) := by
    induction h with
    | nil => exact .nil _
    | cons d h ih => exact .cons (d.1.1,d.2) ih
  have hp := H hw
  obtain ⟨q,hq,_⟩ := X.chartWalk_lift (X.componentSet c) hp a.2 b.2
    (X.walk_component_labels c hp a.2).2
  exact ⟨q,hq⟩

/-- Lift every derivation of actual triangular path homotopy into its
one graph component, including all intermediate relators and walks. -/
theorem component_pathRel_lift (c : X.GraphClass) {a b : V} {u v : List (Dart E)}
    (h : X.PathRel a b u v) (ha : a ∈ X.componentSet c) (hb : b ∈ X.componentSet c) :
    ∃ u' v' : List (Dart (X.ChartE (X.componentSet c))),
      (X.vertexChart (X.componentSet c)).PathRel ⟨a,ha⟩ ⟨b,hb⟩ u' v' ∧
      u'.map (X.vertexChartMap (X.componentSet c)).dart = u ∧
      v'.map (X.vertexChartMap (X.componentSet c)).dart = v := by
  let U := X.componentSet c
  let Y := X.vertexChart U
  let g := X.vertexChartMap U
  induction h with
  | refl hw =>
    obtain ⟨q,hq,hmap⟩ := X.chartWalk_lift U hw ha hb (X.walk_component_labels c hw ha).2
    exact ⟨q,q,.refl hq,hmap,hmap⟩
  | spur d =>
    let D : Dart (X.ChartE U) := (⟨d.1,X.endpoint_component c d ha⟩,d.2)
    exact ⟨[D,D.rev],[],.spur D,rfl,rfl⟩
  | triangle f =>
    have he := (X.walk_component_labels c (X.faceWord_walk f) ha).2
    have hf : ∀ i k, X.endpoint (X.boundary f i).1 k ∈ U := by
      intro i k
      apply he (X.boundary f i) _ k
      fin_cases i <;> simp [faceWord]
    let F : X.ChartF U := ⟨f,hf⟩
    exact ⟨Y.faceWord F,[],.triangle F,rfl,rfl⟩
  | symm h ih =>
    obtain ⟨q,p,hrel,hq,hp⟩ := ih ha hb
    exact ⟨p,q,.symm hrel,hp,hq⟩
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨p,q,hp,h1,h2⟩ := ih₁ ha hb
    obtain ⟨q',r,hr,h2',h3⟩ := ih₂ ha hb
    have he : q=q' := (List.map_injective_iff.mpr (Pruning.chart_dart_injective (X:=X) U)) (h2.trans h2'.symm)
    subst q'
    exact ⟨p,r,.trans hp hr,h1,h3⟩
  | @append a b z u u' v v' h₁ h₂ ih₁ ih₂ =>
    have hm := (X.walk_component_labels c h₁.valid.1 ha).1
    obtain ⟨p,p',hp,hp1,hp2⟩ := ih₁ ha hm
    obtain ⟨q,q',hq,hq1,hq2⟩ := ih₂ hm hb
    exact ⟨p++q,p'++q',.append hp hq,by simp [List.map_append,hp1,hq1],
      by simp [List.map_append,hp2,hq2]⟩

theorem component_null_lift {a : V} {w : List (Dart E)} (hw : X.PathRel a a w []) :
    ∃ q : List (Dart (X.ChartE (X.componentSet (X.graphClass a)))),
      (X.vertexChart (X.componentSet (X.graphClass a))).PathRel
        ⟨a,(X.mem_componentSet _ _).mpr rfl⟩ ⟨a,(X.mem_componentSet _ _).mpr rfl⟩ q [] ∧
      q.map (X.vertexChartMap _).dart = w := by
  have ha : a ∈ X.componentSet (X.graphClass a) := (X.mem_componentSet _ _).mpr rfl
  obtain ⟨q,p,h,hq,hp⟩ := X.component_pathRel_lift _ hw ha ha
  have he : p=[] := List.map_eq_nil_iff.mp hp
  subst p
  exact ⟨q,h,hq⟩

#print axioms componentChart_connected
#print axioms component_null_lift
end
end RandomThresholds.TriComplex
