import RandomThresholds.PruningVertexChart

/-! The induced actual chart's barycentric complex is the simplicial
restriction to the original cells present in the chart. In particular
the incidence flags are preserved even when edge labels are parallel. -/
namespace RandomThresholds.TriComplex
open Finset AbstractSimplicialComplex
noncomputable section
set_option linter.unusedSectionVars false
variable {V E F : Type} (X : TriComplex V E F)
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (U : Finset V)
abbrev ChartCell := Cell (ChartV U) (X.ChartE U) (X.ChartF U)

theorem chart_flag_singleton (s : Finset (X.ChartCell U))
    (hs : s.Nonempty) {c : Cell V E F}
    (h : ∀ x ∈ s, X.chartCellLabel U x = c) :
    s ∈ (X.vertexChart U).barycentric := by
  classical
  obtain ⟨a,ha⟩ := hs
  have he : s = {a} := by
    ext x
    constructor
    · intro hx
      exact mem_singleton.mpr (X.chartCellLabel_inj U ((h x hx).trans (h a ha).symm))
    · intro hx
      exact (mem_singleton.mp hx).symm ▸ ha
  rw [he]
  exact (X.vertexChart U).barycentric.singleton_mem _

theorem chart_flag_pair (s : Finset (X.ChartCell U)) (hs : s.Nonempty)
    (e : E) (b : Bool)
    (h : ∀ x ∈ s, X.chartCellLabel U x ∈
      ({Cell.vertex (X.endpoint e b),Cell.edge e} : Finset (Cell V E F))) :
    s ∈ (X.vertexChart U).barycentric := by
  classical
  by_cases H : ∃ a ∈ s, X.chartCellLabel U a = .edge e
  · obtain ⟨a,ha,hea⟩ := H
    have he : ∀ b, X.endpoint e b ∈ U := by
      cases a with
      | vertex v => cases hea
      | face f => cases hea
      | edge q =>
        change Cell.edge q.1 = Cell.edge e at hea
        have hq := Cell.edge.inj hea
        exact hq ▸ q.2
    let ee : X.ChartE U := ⟨e,he⟩
    let Y := X.vertexChart U
    let t : Finset (X.ChartCell U) := {Cell.vertex (Y.endpoint ee b),Cell.edge ee}
    have ht : Y.flagGenerator t := Or.inr (Or.inl ⟨ee,b,rfl⟩)
    apply (Y.barycentric.isRelLowerSet_faces (Y.flag_mem t ht (by simp [t]))).2 _ hs
    intro x hx
    have hx' := h x hx
    simp only [mem_insert,mem_singleton] at hx'
    rcases hx' with hx'|hx'
    · have heq : x = Cell.vertex (Y.endpoint ee b) :=
        X.chartCellLabel_inj U (by exact hx')
      simp [t,heq]
    · have heq : x = Cell.edge ee := X.chartCellLabel_inj U (by exact hx')
      simp [t,heq]
  · apply X.chart_flag_singleton U s hs
    intro x hx
    have hx' := h x hx
    simp only [mem_insert,mem_singleton] at hx'
    exact hx'.resolve_right (fun h => H ⟨x,hx,h⟩)

theorem chart_flag_triple (s : Finset (X.ChartCell U)) (hs : s.Nonempty)
    (f : F) (i : Fin 3) (b : Bool)
    (h : ∀ x ∈ s, X.chartCellLabel U x ∈
      ({Cell.vertex (X.endpoint (X.boundary f i).1 b),
          Cell.edge (X.boundary f i).1,Cell.face f} : Finset (Cell V E F))) :
    s ∈ (X.vertexChart U).barycentric := by
  classical
  by_cases H : ∃ a ∈ s, X.chartCellLabel U a = .face f
  · obtain ⟨a,ha,hfa⟩ := H
    have hf : ∀ i b, X.endpoint (X.boundary f i).1 b ∈ U := by
      cases a with
      | vertex v => cases hfa
      | edge e => cases hfa
      | face q =>
        change Cell.face q.1 = Cell.face f at hfa
        have hq := Cell.face.inj hfa
        exact hq ▸ q.2
    let ff : X.ChartF U := ⟨f,hf⟩
    let Y := X.vertexChart U
    let t : Finset (X.ChartCell U) :=
      {Cell.vertex (Y.endpoint (Y.boundary ff i).1 b),Cell.edge (Y.boundary ff i).1,Cell.face ff}
    have ht : Y.flagGenerator t := Or.inr (Or.inr ⟨ff,i,b,rfl⟩)
    apply (Y.barycentric.isRelLowerSet_faces (Y.flag_mem t ht (by simp [t]))).2 _ hs
    intro x hx
    have hx' := h x hx
    simp only [mem_insert,mem_singleton] at hx'
    rcases hx' with hx'|hx'|hx'
    · have heq : x = Cell.vertex (Y.endpoint (Y.boundary ff i).1 b) :=
        X.chartCellLabel_inj U (by exact hx')
      simp [t,heq]
    · have heq : x = Cell.edge (Y.boundary ff i).1 :=
        X.chartCellLabel_inj U (by exact hx')
      simp [t,heq]
    · have heq : x = Cell.face ff := X.chartCellLabel_inj U (by exact hx')
      simp [t,heq]
  · apply X.chart_flag_pair U s hs (X.boundary f i).1 b
    intro x hx
    have hx' := h x hx
    simp only [mem_insert,mem_singleton] at hx' ⊢
    rcases hx' with hx'|hx'|hx'
    · exact Or.inl hx'
    · exact Or.inr hx'
    · exact (H ⟨x,hx,hx'⟩).elim

theorem chartBary_face (s : Finset (X.ChartCell U))
    (h : s.image (X.chartCellLabel U) ∈ X.barycentric) :
    s ∈ (X.vertexChart U).barycentric := by
  classical
  obtain ⟨hn,t,ht,hst⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp h
  have hs := Finset.Nonempty.of_image hn
  have H (x) (hx : x ∈ s) : X.chartCellLabel U x ∈ t :=
    hst (mem_image_of_mem _ hx)
  rcases ht with ⟨c,rfl⟩|⟨e,b,rfl⟩|⟨f,i,b,rfl⟩
  · exact X.chart_flag_singleton U s hs (fun x hx => mem_singleton.mp (H x hx))
  · exact X.chart_flag_pair U s hs e b H
  · exact X.chart_flag_triple U s hs f i b H

theorem chartBary_edge {c d : X.ChartCell U}
    (h : X.barycentric.IsEdge (X.chartCellLabel U c) (X.chartCellLabel U d)) :
    (X.vertexChart U).barycentric.IsEdge c d := by
  classical
  obtain ⟨s,hs,hc,hd⟩ := h
  refine ⟨{c,d},X.chartBary_face U _ ?_,by simp,by simp⟩
  apply (X.barycentric.isRelLowerSet_faces hs).2 _ (by simp)
  intro x hx
  simp only [Finset.image_insert,Finset.image_singleton,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact hc
  · exact hd

#print axioms chartBary_face
#print axioms chartBary_edge
end
end RandomThresholds.TriComplex
