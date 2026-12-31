import RandomThresholds.PruningChartWordNaturality

/-! The actual anchored lift is natural for any genuine cell map,
including inclusions between induced charts and between quotient
models of the same actual labels. -/
namespace RandomThresholds.TriComplex.CellMap
open Finset AbstractSimplicialComplex
noncomputable section
set_option linter.unusedSectionVars false
variable {V E F W D H : Type}
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable [DecidableEq W] [DecidableEq D] [DecidableEq H]
variable {X : TriComplex V E F} {Y : TriComplex W D H}
variable (g : X.CellMap Y)

def baryCell : Cell V E F → Cell W D H
  | .vertex v => .vertex (g.vertex v)
  | .edge e => .edge (g.edge e)
  | .face f => .face (g.face f)

theorem baryCell_anchor (c : Cell V E F) :
    g.vertex (X.anchor c) = Y.anchor (g.baryCell c) := by
  cases c with
  | vertex v => rfl
  | edge e => exact (g.endpoint_comm e false).symm
  | face f =>
    simp only [baryCell,anchor,start,g.boundary_comm]
    exact (g.endpoint_comm _ _).symm

theorem baryCell_flag (s : Finset (Cell V E F)) (h : X.flagGenerator s) :
    Y.flagGenerator (s.image g.baryCell) := by
  rcases h with ⟨c,rfl⟩|⟨e,b,rfl⟩|⟨f,i,b,rfl⟩
  · exact Or.inl ⟨g.baryCell c,by simp⟩
  · exact Or.inr (Or.inl ⟨g.edge e,b,by simp [baryCell,g.endpoint_comm]⟩)
  · exact Or.inr (Or.inr ⟨g.face f,i,b,by simp [baryCell,g.endpoint_comm,g.boundary_comm]⟩)

theorem baryCell_face (s : Finset (Cell V E F)) (h : s ∈ X.barycentric) :
    s.image g.baryCell ∈ Y.barycentric := by
  obtain ⟨hs,t,ht,hst⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp h
  exact (Y.barycentric.isRelLowerSet_faces
    (Y.flag_mem _ (g.baryCell_flag t ht) ((hs.mono hst).image _))).2
      (Finset.image_subset_image hst) (hs.image _)

theorem baryCell_edge {c d : Cell V E F} (h : X.barycentric.IsEdge c d) :
    Y.barycentric.IsEdge (g.baryCell c) (g.baryCell d) := by
  obtain ⟨s,hs,hc,hd⟩ := h
  exact ⟨_,g.baryCell_face s hs,mem_image_of_mem _ hc,mem_image_of_mem _ hd⟩

def baryCell_path {c d : Cell V E F} :
    X.barycentric.EdgePath c d → Y.barycentric.EdgePath (g.baryCell c) (g.baryCell d)
  | .nil => .nil
  | .cons h p => .cons (g.baryCell_edge h) (baryCell_path p)

@[simp] theorem baryCell_path_cons {c d e : Cell V E F}
    (h : X.barycentric.IsEdge c d) (p : X.barycentric.EdgePath d e) :
    g.baryCell_path (.cons h p) = .cons (g.baryCell_edge h) (g.baryCell_path p) := rfl

theorem baryCell_wordFits_image (t : Finset (Cell V E F)) (ht : X.flagGenerator t)
    {w : List (Dart E)} (hw : X.WordFits t w) :
    Y.WordFits (t.image g.baryCell) (w.map g.dart) := by
  rcases ht with ⟨c,rfl⟩|⟨e,b,rfl⟩|⟨f,i,b,rfl⟩
  · rw [hw.1 c rfl,List.map_nil]
    exact WordFits.nil Y _
  · have he : ∀ d ∈ w, d.1 = e := hw.2.1 e b rfl
    simp only [image_insert,image_singleton,baryCell,← g.endpoint_comm]
    have h : ∀ d ∈ w.map g.dart, d.1 = g.edge e := by
      intro d hd
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
      exact congrArg g.edge (he u hu)
    exact Y.universalFit_vertex_edge (Y.endpoint (g.edge e) b) (g.edge e) h _ (Or.inr (Or.inl ⟨g.edge e,b,rfl⟩)) (by simp) (by simp)
  · have hf : ∀ d ∈ w, ∃ j : Fin 3, d.1 = (X.boundary f j).1 := hw.2.2 f i b rfl
    simp only [image_insert,image_singleton,baryCell,← g.endpoint_comm]
    have h : ∀ d ∈ w.map g.dart, ∃ j : Fin 3, d.1 = (Y.boundary (g.face f) j).1 := by
      intro d hd
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
      obtain ⟨j,hj⟩ := hf u hu
      exact ⟨j,by rw [g.boundary_comm]; exact congrArg g.edge hj⟩
    rw [← show (Y.boundary (g.face f) i).1 = g.edge (X.boundary f i).1 from congrArg Prod.fst (g.boundary_comm f i)]
    exact Y.universalFit_face (g.face f) (.vertex (Y.endpoint (Y.boundary (g.face f) i).1 b))
      (by simp) h _ (Or.inr (Or.inr ⟨g.face f,i,b,rfl⟩)) (by simp) (by simp)

theorem baryCell_stepClass {c d : Cell V E F} (h : X.barycentric.IsEdge c d) :
    HEq (g.toVertexWordMorphism.mapClass (X.stepClass h)) (Y.stepClass (g.baryCell_edge h)) := by
  have hc := g.baryCell_anchor c
  have hd := g.baryCell_anchor d
  have hsrc := X.stepWord_walk h
  have hmap := g.mapWalk hsrc
  have hcopy := h
  obtain ⟨s,hs,hcs,hds⟩ := hcopy
  obtain ⟨_,t,ht,hst⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp hs
  let u := t.image g.baryCell
  have hu := g.baryCell_flag t ht
  have hcu : g.baryCell c ∈ u := mem_image_of_mem _ (hst hcs)
  have hdu : g.baryCell d ∈ u := mem_image_of_mem _ (hst hds)
  have hfit := g.baryCell_wordFits_image t ht (X.stepWord_fit h t ht (hst hcs) (hst hds))
  have hw : Y.Walk (Y.anchor (g.baryCell c)) (Y.anchor (g.baryCell d))
      ((X.stepWord h).map g.dart) := hc ▸ hd ▸ hmap
  have heq := Y.fit_class_eq u hu _ _ hcu hdu hw
    (Y.stepWord_walk (g.baryCell_edge h)) hfit
    (Y.stepWord_fit (g.baryCell_edge h) u hu hcu hdu)
  change HEq (g.toVertexWordMorphism.mapClass (WordClass.mk hsrc)) _
  rw [VertexWordMorphism.mapClass_mk]
  change HEq (X.evalMappedWord Y g.vertex g.dartClass _ hsrc) _
  rw [g.evalMapped_eq]
  change WordClass.mk hw = Y.stepClass (g.baryCell_edge h) at heq
  rw [← heq]
  have aux {a b a' b' : W} (ha : a = a') (hb : b = b') {w : List (Dart D)}
      (h₁ : Y.Walk a b w) (h₂ : Y.Walk a' b' w) : HEq (WordClass.mk h₁) (WordClass.mk h₂) := by
    subst a'; subst b'; rfl
  exact aux hc hd hmap hw

theorem baryCell_liftClass {c d : Cell V E F} (p : X.barycentric.EdgePath c d) :
    HEq (g.toVertexWordMorphism.mapClass (X.liftClass p)) (Y.liftClass (g.baryCell_path p)) := by
  induction p with
  | @nil a =>
    simp only [liftClass_nil,baryCell_path,VertexWordMorphism.mapClass_id]
    have hh {x y : W} (h : x = y) : HEq (WordClass.id (X:=Y) x) (WordClass.id (X:=Y) y) := by subst y; rfl
    exact hh (g.baryCell_anchor a)
  | @cons c a d h p ih =>
    rw [liftClass_cons,VertexWordMorphism.mapClass_comp,baryCell_path_cons,liftClass_cons]
    exact Y.wordClass_comp_heq (g.baryCell_anchor c) (g.baryCell_anchor a) (g.baryCell_anchor d)
      (g.baryCell_stepClass h) ih

#print axioms baryCell_liftClass
end
end RandomThresholds.TriComplex.CellMap
