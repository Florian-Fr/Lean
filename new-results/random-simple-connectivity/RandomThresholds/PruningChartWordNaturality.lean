import RandomThresholds.PruningChartFlags
import RandomThresholds.PruningBaryShortWords

/-! Naturality of the anchored barycentric path-word map for an
actual induced chart. This compares actual labels, not only endpoints. -/
namespace RandomThresholds.TriComplex
open Finset AbstractSimplicialComplex
noncomputable section
set_option linter.unusedSectionVars false
variable {V E F : Type} (X : TriComplex V E F)
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (U : Finset V)

theorem chartLabel_anchor (c : X.ChartCell U) :
    ((X.vertexChart U).anchor c).1 = X.anchor (X.chartCellLabel U c) := by cases c <;> rfl

theorem chartLabel_flag (s : Finset (X.ChartCell U))
    (h : (X.vertexChart U).flagGenerator s) :
    X.flagGenerator (s.image (X.chartCellLabel U)) := by
  classical
  rcases h with ⟨c,rfl⟩|⟨e,b,rfl⟩|⟨f,i,b,rfl⟩
  · exact Or.inl ⟨X.chartCellLabel U c,by simp⟩
  · exact Or.inr (Or.inl ⟨e.1,b,by simp [vertexChart,chartCellLabel]⟩)
  · exact Or.inr (Or.inr ⟨f.1,i,b,by simp [vertexChart,chartCellLabel]⟩)

theorem chartLabel_face (s : Finset (X.ChartCell U)) (h : s ∈ (X.vertexChart U).barycentric) :
    s.image (X.chartCellLabel U) ∈ X.barycentric := by
  obtain ⟨hs,t,ht,hst⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp h
  exact (X.barycentric.isRelLowerSet_faces
    (X.flag_mem _ (X.chartLabel_flag U t ht) ((hs.mono hst).image _))).2
      (Finset.image_subset_image hst) (hs.image _)

theorem chartLabel_edge {c d : X.ChartCell U}
    (h : (X.vertexChart U).barycentric.IsEdge c d) :
    X.barycentric.IsEdge (X.chartCellLabel U c) (X.chartCellLabel U d) := by
  obtain ⟨s,hs,hc,hd⟩ := h
  exact ⟨_,X.chartLabel_face U s hs,mem_image_of_mem _ hc,mem_image_of_mem _ hd⟩

/-- A path in a support chart retains its exact original barycentric
cell sequence under inclusion. -/
def chartLabel_path {c d : X.ChartCell U} :
    (X.vertexChart U).barycentric.EdgePath c d →
      X.barycentric.EdgePath (X.chartCellLabel U c) (X.chartCellLabel U d)
  | .nil => .nil
  | .cons h p => .cons (X.chartLabel_edge U h) (chartLabel_path p)

@[simp] theorem chartLabel_path_cons {c d e : X.ChartCell U}
    (h : (X.vertexChart U).barycentric.IsEdge c d)
    (p : (X.vertexChart U).barycentric.EdgePath d e) :
    X.chartLabel_path U (.cons h p) = .cons (X.chartLabel_edge U h) (X.chartLabel_path U p) := rfl

theorem chartLabel_wordFits_image (t : Finset (X.ChartCell U))
    (ht : (X.vertexChart U).flagGenerator t)
    {w : List (Dart (X.ChartE U))}
    (hw : (X.vertexChart U).WordFits t w) :
    X.WordFits (t.image (X.chartCellLabel U)) (w.map (X.vertexChartMap U).dart) := by
  classical
  rcases ht with ⟨c,rfl⟩|⟨e,b,rfl⟩|⟨f,i,b,rfl⟩
  · rw [hw.1 c rfl,List.map_nil]
    exact WordFits.nil X _
  · have he : ∀ d ∈ w, d.1 = e := hw.2.1 e b rfl
    simp only [image_insert,image_singleton,chartCellLabel,vertexChart]
    have H : ∀ d ∈ w.map (X.vertexChartMap U).dart, d.1 = e.1 := by
      intro d hd
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
      exact congrArg Subtype.val (he u hu)
    exact X.universalFit_vertex_edge (X.endpoint e.1 b) e.1 H _ (Or.inr (Or.inl ⟨e.1,b,rfl⟩)) (by simp) (by simp)
  · have hf : ∀ d ∈ w, ∃ j : Fin 3, d.1 = ((X.vertexChart U).boundary f j).1 := hw.2.2 f i b rfl
    simp only [image_insert,image_singleton,chartCellLabel,vertexChart]
    have H : ∀ d ∈ w.map (X.vertexChartMap U).dart, ∃ j : Fin 3, d.1 = (X.boundary f.1 j).1 := by
      intro d hd
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
      obtain ⟨j,hj⟩ := hf u hu
      exact ⟨j,congrArg Subtype.val hj⟩
    exact X.universalFit_face f.1 (.vertex (X.endpoint (X.boundary f.1 i).1 b)) (by simp) H _
      (Or.inr (Or.inr ⟨f.1,i,b,rfl⟩)) (by simp) (by simp)

/-- Naturally identify actual anchor word classes on single barycentric
edges under inclusion. -/
theorem chartLabel_stepClass {c d : X.ChartCell U}
    (h : (X.vertexChart U).barycentric.IsEdge c d) :
    HEq ((X.vertexChartMap U).toVertexWordMorphism.mapClass ((X.vertexChart U).stepClass h))
      (X.stepClass (X.chartLabel_edge U h)) := by
  have hc := X.chartLabel_anchor U c
  have hd := X.chartLabel_anchor U d
  let Y := X.vertexChart U
  let g := X.vertexChartMap U
  have hsrc := Y.stepWord_walk h
  have hmap := g.mapWalk hsrc
  have hcopy := h
  obtain ⟨s,hs,hcs,hds⟩ := hcopy
  obtain ⟨_,t,ht,hst⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp hs
  let u := t.image (X.chartCellLabel U)
  have hu := X.chartLabel_flag U t ht
  have hcu : X.chartCellLabel U c ∈ u := mem_image_of_mem _ (hst hcs)
  have hdu : X.chartCellLabel U d ∈ u := mem_image_of_mem _ (hst hds)
  have hfit := X.chartLabel_wordFits_image U t ht (Y.stepWord_fit h t ht (hst hcs) (hst hds))
  have hw : X.Walk (X.anchor (X.chartCellLabel U c)) (X.anchor (X.chartCellLabel U d))
      ((Y.stepWord h).map g.dart) := by
    change X.Walk (g.vertex (Y.anchor c)) (g.vertex (Y.anchor d)) _ at hmap
    exact hc ▸ hd ▸ hmap
  have heq := X.fit_class_eq u hu _ _ hcu hdu hw
    (X.stepWord_walk (X.chartLabel_edge U h)) hfit
    (X.stepWord_fit (X.chartLabel_edge U h) u hu hcu hdu)
  change HEq (g.toVertexWordMorphism.mapClass (WordClass.mk hsrc)) _
  rw [VertexWordMorphism.mapClass_mk]
  change HEq (Y.evalMappedWord X g.vertex g.dartClass _ hsrc) _
  rw [g.evalMapped_eq]
  change WordClass.mk hw = X.stepClass (X.chartLabel_edge U h) at heq
  rw [← heq]
  have aux {a b a' b' : V} (ha : a = a') (hb : b = b') {w : List (Dart E)}
      (h₁ : X.Walk a b w) (h₂ : X.Walk a' b' w) : HEq (WordClass.mk h₁) (WordClass.mk h₂) := by
    subst a'; subst b'; rfl
  exact aux hc hd hmap hw


theorem wordClass_comp_heq {a b c a' b' c' : V}
    (ha : a = a') (hb : b = b') (hc : c = c')
    {u : X.WordClass a b} {v : X.WordClass b c}
    {u' : X.WordClass a' b'} {v' : X.WordClass b' c'}
    (hu : HEq u u') (hv : HEq v v') :
    HEq (u.comp v) (u'.comp v') := by
  subst a'; subst b'; subst c'
  exact heq_of_eq (congrArg₂ WordClass.comp (eq_of_heq hu) (eq_of_heq hv))

theorem chartLabel_liftClass {c d : X.ChartCell U}
    (p : (X.vertexChart U).barycentric.EdgePath c d) :
    HEq ((X.vertexChartMap U).toVertexWordMorphism.mapClass ((X.vertexChart U).liftClass p))
      (X.liftClass (X.chartLabel_path U p)) := by
  induction p with
  | @nil a =>
    simp only [liftClass_nil,chartLabel_path,VertexWordMorphism.mapClass_id]
    have ha := X.chartLabel_anchor U a
    have hh {x y : V} (h : x = y) : HEq (WordClass.id (X:=X) x) (WordClass.id (X:=X) y) := by subst y; rfl
    exact hh ha
  | @cons c a d h p ih =>
    rw [liftClass_cons,VertexWordMorphism.mapClass_comp,chartLabel_path_cons,liftClass_cons]
    exact X.wordClass_comp_heq (X.chartLabel_anchor U c) (X.chartLabel_anchor U a) (X.chartLabel_anchor U d)
      (X.chartLabel_stepClass U h) ih

#print axioms chartLabel_liftClass
#print axioms chartLabel_wordFits_image
#print axioms chartLabel_stepClass
end
end RandomThresholds.TriComplex
