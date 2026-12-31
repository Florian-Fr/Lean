import RandomThresholds.TopologyInverse
import RandomThresholds.LocalGlobalLoopCircle

/-! Quantitative actual anchored lift of an arbitrary barycentric
loop: at most one genuine original dart per subdivision edge. -/
namespace RandomThresholds.TriComplex
open TopComb AbstractSimplicialComplex LocalGlobal
set_option linter.unusedSectionVars false
variable {V E F : Type} (X : TriComplex V E F)
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
theorem short_corner_walk (f : F) (i j : Fin 3) :
    ∃ w : List (Dart E),
      X.Walk (X.start (X.boundary f i)) (X.start (X.boundary f j)) w ∧
      (∀ d ∈ w, ∃ k : Fin 3, d.1 = (X.boundary f k).1) ∧ w.length ≤ 1 := by
  by_cases h : i = j
  · subst j
    exact ⟨[], .nil _, by simp,by simp⟩
  by_cases hs : j = i + 1
  · refine ⟨[X.boundary f i], ?_, ?_, by simp⟩
    · rw [hs, ← X.finish_boundary_cycle f i]
      exact Walk.single _
    · intro d hd
      simp only [List.mem_singleton] at hd
      subst d
      exact ⟨i,rfl⟩
  · have ht : i = j + 1 := by
      have hcases : ∀ i j : Fin 3, i = j ∨ j = i+1 ∨ i = j+1 := by decide
      rcases hcases i j with hh | hh | hh
      · exact (h hh).elim
      · exact (hs hh).elim
      · exact hh
    refine ⟨[(X.boundary f j).rev], ?_, ?_, by simp⟩
    · have hw := Walk.single (X := X) ((X.boundary f j).rev)
      rw [X.start_rev, X.finish_rev, X.finish_boundary_cycle] at hw
      rwa [ht]
    · intro d hd
      simp only [List.mem_singleton] at hd
      subst d
      exact ⟨j,rfl⟩

theorem exists_short_universal_lift (c d : Cell V E F) (h : X.barycentric.IsEdge c d) :
    ∃ w : List (Dart E), X.Walk (X.anchor c) (X.anchor d) w ∧ X.universalFit c d w ∧ w.length ≤ 1 := by
  by_cases hcd : c = d
  · subst d
    exact ⟨[], .nil _, X.universalFit_nil _ _,by simp⟩
  obtain ⟨s, hs, hc, hd⟩ := h
  obtain ⟨_, t, ht, hst⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp hs
  have hc' := hst hc
  have hd' := hst hd
  rcases ht with ⟨u,rfl⟩ | ⟨e,b,rfl⟩ | ⟨f,i,b,rfl⟩
  · simp only [Finset.mem_singleton] at hc' hd'
    exact (hcd (hc'.trans hd'.symm)).elim
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hc' hd'
    rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl
    · contradiction
    · cases b
      · exact ⟨[], .nil _, X.universalFit_nil _ _,by simp⟩
      · exact ⟨[(e,true)], Walk.single (X := X) (e,true), X.universalFit_vertex_edge _ _ (by simp),by simp⟩
    · cases b
      · exact ⟨[], .nil _, X.universalFit_nil _ _,by simp⟩
      · exact ⟨[(e,false)], Walk.single (X := X) (e,false), X.universalFit_symm (X.universalFit_vertex_edge _ _ (by simp)),by simp⟩
    · contradiction
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hc' hd'
    rcases hc' with rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl
    · contradiction
    · cases b
      · exact ⟨[], .nil _, X.universalFit_nil _ _,by simp⟩
      · exact ⟨[((X.boundary f i).1,true)], Walk.single (X := X) ((X.boundary f i).1,true), X.universalFit_vertex_edge _ _ (by simp),by simp⟩
    · obtain ⟨j,hj⟩ := X.corner_of_side f i b
      obtain ⟨w,hw0,hside,hlen⟩ := X.short_corner_walk f j 0
      have hw : X.Walk (X.anchor (.vertex (X.endpoint (X.boundary f i).1 b)))
          (X.anchor (.face f)) w := by
        change X.Walk (X.endpoint (X.boundary f i).1 b) (X.start (X.boundary f 0)) w
        rwa [hj]
      exact ⟨w, hw, X.universalFit_face f _ hcd hside,hlen⟩
    · cases b
      · exact ⟨[], .nil _, X.universalFit_nil _ _,by simp⟩
      · exact ⟨[((X.boundary f i).1,false)], Walk.single (X := X) ((X.boundary f i).1,false),
          X.universalFit_symm (X.universalFit_vertex_edge _ _ (by simp)),by simp⟩
    · contradiction
    · obtain ⟨j,hj⟩ := X.corner_of_side f i false
      obtain ⟨w,hw0,hside,hlen⟩ := X.short_corner_walk f j 0
      have hw : X.Walk (X.anchor (.edge (X.boundary f i).1))
          (X.anchor (.face f)) w := by
        change X.Walk (X.endpoint (X.boundary f i).1 false) (X.start (X.boundary f 0)) w
        rwa [hj]
      exact ⟨w,hw,X.universalFit_face f _ hcd hside,hlen⟩
    · obtain ⟨j,hj⟩ := X.corner_of_side f i b
      obtain ⟨w,hw0,hside,hlen⟩ := X.short_corner_walk f 0 j
      have hw : X.Walk (X.anchor (.face f))
          (X.anchor (.vertex (X.endpoint (X.boundary f i).1 b))) w := by
        change X.Walk (X.start (X.boundary f 0)) (X.endpoint (X.boundary f i).1 b) w
        rwa [hj]
      exact ⟨w,hw,X.universalFit_symm (X.universalFit_face f _ (Ne.symm hcd) hside),hlen⟩
    · obtain ⟨j,hj⟩ := X.corner_of_side f i false
      obtain ⟨w,hw0,hside,hlen⟩ := X.short_corner_walk f 0 j
      have hw : X.Walk (X.anchor (.face f)) (X.anchor (.edge (X.boundary f i).1)) w := by
        change X.Walk (X.start (X.boundary f 0)) (X.endpoint (X.boundary f i).1 false) w
        rwa [hj]
      exact ⟨w,hw,X.universalFit_symm (X.universalFit_face f _ (Ne.symm hcd) hside),hlen⟩
    · contradiction




/-- The chosen short lift has the same word class as the existing
canonical anchored word, even with parallel actual edge labels. -/
theorem short_lift_class {c d : Cell V E F} (h : X.barycentric.IsEdge c d)
    {w : List (Dart E)} (hw : X.Walk (X.anchor c) (X.anchor d) w)
    (hf : X.universalFit c d w) :
    WordClass.mk hw = X.stepClass h := by
  have hcopy := h
  obtain ⟨s,hs,hc,hd⟩ := hcopy
  obtain ⟨_,t,ht,hst⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp hs
  exact X.fit_class_eq t ht c d (hst hc) (hst hd) hw (X.stepWord_walk h)
    (hf _ ht (hst hc) (hst hd)) (X.stepWord_fit h _ ht (hst hc) (hst hd))

theorem exists_short_lift_path {c d : Cell V E F} (p : X.barycentric.EdgePath c d) :
    ∃ w : List (Dart E), ∃ hw : X.Walk (X.anchor c) (X.anchor d) w,
      WordClass.mk hw = X.liftClass p ∧ w.length ≤ edgePathLength p := by
  induction p with
  | nil => exact ⟨[],.nil _,rfl,by simp [edgePathLength]⟩
  | @cons c a d h p ih =>
    obtain ⟨u,hu,hfu,hlu⟩ := X.exists_short_universal_lift c a h
    obtain ⟨v,hv,hcv,hlv⟩ := ih
    refine ⟨u++v,hu.append hv,?_,?_⟩
    · change (WordClass.mk hu).comp (WordClass.mk hv) = _
      rw [X.short_lift_class h hu hfu,hcv,X.liftClass_cons]
    · simp only [List.length_append,edgePathLength]
      omega

theorem exists_short_null_word {c : Cell V E F} (p : X.barycentric.EdgePath c c)
    (hn : EdgePathGroup.mk p = 1) :
    ∃ w : List (Dart E), ∃ hw : X.Walk (X.anchor c) (X.anchor c) w,
      X.PathRel (X.anchor c) (X.anchor c) w [] ∧
      WordClass.mk hw = X.liftClass p ∧ w.length ≤ edgePathLength p := by
  obtain ⟨w,hw,hclass,hlen⟩ := X.exists_short_lift_path p
  have hh : X.barycentric.EdgePathHomotopic p (.nil : X.barycentric.EdgePath c c) :=
    EdgePathClass.exact (by rw [← EdgePathGroup.mk_def,← EdgePathGroup.mk_def,EdgePathGroup.mk_nil,hn])
  have h := X.liftClass_homotopic hh
  rw [X.liftClass_nil] at h
  exact ⟨w,hw,WordClass.eq_of_mk hw (.nil _) (hclass.trans h),hclass,hlen⟩

#print axioms exists_short_universal_lift
#print axioms exists_short_null_word

end RandomThresholds.TriComplex
