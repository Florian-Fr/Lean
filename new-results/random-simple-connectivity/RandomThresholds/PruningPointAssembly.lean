import RandomThresholds.PruningVoltageScheduleMetric
import RandomThresholds.TopologyVertexMorphism
import RandomThresholds.TopologyLocal

/-! Actual point-gluing assembly of a normalized triangular complex.
Original vertices are distinct singleton pieces; the normalized complex
has its true split vertices, and each split vertex is joined to its
original vertex by a single connector. -/
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
namespace RandomThresholds.TriComplex

variable {V E F : Type*} (X : TriComplex V E F)

abbrev PointVertex := V ⊕ X.NormalVertex
abbrev PointEdge := E ⊕ X.NormalVertex

def pointProjection : X.PointVertex → V
  | .inl v => v
  | .inr v => X.normalProjection v

def pointEndpoint : X.PointEdge → Bool → X.PointVertex
  | .inl e,b => .inr (X.normalize.endpoint e b)
  | .inr v,false => .inl (X.normalProjection v)
  | .inr v,true => .inr v

def pointBoundary (f : F) (i : Fin 3) : Dart X.PointEdge :=
  (.inl (X.boundary f i).1,(X.boundary f i).2)

/-- Exact triangular multigraph of the point-gluing assembly. -/
def pointAssembly : TriComplex X.PointVertex X.PointEdge F where
  endpoint := X.pointEndpoint
  endpoint_ne e h := by
    cases e with
    | inl e => exact X.normalize.endpoint_ne e (Sum.inr.inj h)
    | inr v => cases h
  boundary := X.pointBoundary
  cyclic f i := congrArg Sum.inr (X.normalize.cyclic f i)
  edge_inj f _i _j h := X.edge_inj f (Sum.inl.inj h)
  corner_inj f _i _j h := X.normalize.corner_inj f (Sum.inr.inj h)

def pointLeg (v : X.PointVertex) :
    X.pointAssembly.WordClass (.inl (X.pointProjection v)) v :=
  match v with
  | .inl _a => WordClass.id _
  | .inr n => WordClass.ofDart (X := X.pointAssembly) (.inr n,false)

def pointProjectDart (d : Dart X.PointEdge) :
    X.WordClass (X.pointProjection (X.pointAssembly.start d))
      (X.pointProjection (X.pointAssembly.finish d)) :=
  match d with
  | (.inl e,b) => WordClass.ofDart (X := X) (e,b)
  | (.inr n,false) => WordClass.id (X.normalProjection n)
  | (.inr n,true) => WordClass.id (X.normalProjection n)

/-- Original darts have canonical connector--sheet--connector paths in
the actual assembly. -/
def pointLiftDart (d : Dart E) :
    X.pointAssembly.WordClass (.inl (X.start d)) (.inl (X.finish d)) :=
  (X.pointLeg (.inr (X.normalEndpoint d.1 d.2))).comp
    ((WordClass.ofDart (X := X.pointAssembly) (.inl d.1,d.2)).comp
      (X.pointLeg (.inr (X.normalEndpoint d.1 (!d.2)))).inv)

theorem pointProjectDart_rev (d : Dart X.PointEdge) :
    HEq (X.pointProjectDart d.rev) (X.pointProjectDart d).inv := by
  rcases d with ⟨e,b⟩
  cases e <;> cases b <;> rfl

theorem pointLiftDart_rev (d : Dart E) :
    HEq (X.pointLiftDart d.rev) (X.pointLiftDart d).inv := by
  rcases d with ⟨e,b⟩
  cases b
  · apply heq_of_eq
    change (X.pointLeg (.inr (X.normalEndpoint e true))).comp
      ((WordClass.ofDart (X := X.pointAssembly) (.inl e,true)).comp
        (X.pointLeg (.inr (X.normalEndpoint e false))).inv) =
      ((X.pointLeg (.inr (X.normalEndpoint e false))).comp
        ((WordClass.ofDart (X := X.pointAssembly) (.inl e,false)).comp
        (X.pointLeg (.inr (X.normalEndpoint e true))).inv)).inv
    rw [WordClass.inv_comp_distrib,WordClass.inv_comp_distrib,WordClass.inv_inv,WordClass.comp_assoc]
    rfl
  · apply heq_of_eq
    change (X.pointLeg (.inr (X.normalEndpoint e false))).comp
      ((WordClass.ofDart (X := X.pointAssembly) (.inl e,false)).comp
        (X.pointLeg (.inr (X.normalEndpoint e true))).inv) =
      ((X.pointLeg (.inr (X.normalEndpoint e true))).comp
        ((WordClass.ofDart (X := X.pointAssembly) (.inl e,true)).comp
        (X.pointLeg (.inr (X.normalEndpoint e false))).inv)).inv
    rw [WordClass.inv_comp_distrib,WordClass.inv_comp_distrib,WordClass.inv_inv,WordClass.comp_assoc]
    rfl

theorem pointProject_spur (d : Dart X.PointEdge) :
    X.pointAssembly.evalMappedWord X X.pointProjection X.pointProjectDart [d,d.rev] (.spur d) =
      WordClass.id (X.pointProjection (X.pointAssembly.start d)) := by
  rcases d with ⟨e,b⟩
  cases e <;> cases b
  all_goals
    change (X.pointProjectDart _).comp ((X.pointProjectDart _).comp (WordClass.id _)) = _
    rw [WordClass.comp_id]
    first | rfl | exact WordClass.comp_inv _

theorem pointLift_spur (d : Dart E) :
    X.evalMappedWord X.pointAssembly Sum.inl X.pointLiftDart [d,d.rev] (.spur d) =
      WordClass.id (X := X.pointAssembly) (.inl (X.start d)) := by
  have haux (d : Dart E) : HEq (X.pointLiftDart d.rev) (X.pointLiftDart d).inv :=
    X.pointLiftDart_rev d
  rcases d with ⟨e,b⟩
  cases b
  · change (X.pointLiftDart (e,false)).comp ((X.pointLiftDart (e,true)).comp (WordClass.id _)) = _
    have hh : X.pointLiftDart (e,true) = (X.pointLiftDart (e,false)).inv := heq_iff_eq.mp (haux (e,false))
    rw [WordClass.comp_id,hh]
    exact WordClass.comp_inv _
  · change (X.pointLiftDart (e,true)).comp ((X.pointLiftDart (e,false)).comp (WordClass.id _)) = _
    have hh : X.pointLiftDart (e,false) = (X.pointLiftDart (e,true)).inv := heq_iff_eq.mp (haux (e,true))
    rw [WordClass.comp_id,hh]
    exact WordClass.comp_inv _

theorem point_side_heq (f : F) (i : Fin 3) :
    HEq (X.sideClass f i) (WordClass.ofDart (X := X) (X.boundary f i)) := by
  have haux (a b c : V) (h : b = c) (w : List (Dart E)) (hw : X.Walk a b w) :
    HEq (WordClass.mk (h ▸ hw)) (WordClass.mk hw) := by subst c; rfl
  exact haux _ _ _ (X.corner_finish f i) _ (Walk.single _)

/-- Projection respects the actual triangular relators. -/
theorem pointProject_triangle (f : F) :
    X.pointAssembly.evalMappedWord X X.pointProjection X.pointProjectDart
      (X.pointAssembly.faceWord f) (X.pointAssembly.faceWord_walk f) =
        WordClass.id (X.pointProjection (X.pointAssembly.start (X.pointAssembly.boundary f 0))) := by
  have hs (i : Fin 3) :
      HEq (X.pointAssembly.evalMappedSide X X.pointProjection X.pointProjectDart f i)
        (X.sideClass f i) := by
    exact (X.pointAssembly.evalMappedSide_heq X X.pointProjection X.pointProjectDart f i).trans
      (X.point_side_heq f i).symm
  have h0 := heq_iff_eq.mp (hs 0)
  have h1 := heq_iff_eq.mp (hs 1)
  have h2 := heq_iff_eq.mp (hs 2)
  rw [X.pointAssembly.evalMappedFace_eq,h0,h1,h2]
  exact X.sideClass_cycle f

/-- Projection is an actual typed edge-word morphism. -/
def pointProjectMorphism : X.pointAssembly.VertexWordMorphism X X.pointProjection where
  dart := X.pointProjectDart
  spur := X.pointProject_spur
  triangle := X.pointProject_triangle

/-- The connector legs of neighboring sheet sides cancel, even though
different original germs give definitionally distinct normalized labels. -/
theorem pointLift_side (f : F) (i : Fin 3) :
    X.evalMappedSide X.pointAssembly Sum.inl X.pointLiftDart f i =
      (X.pointLeg (X.pointAssembly.corner f i)).comp
        ((X.pointAssembly.sideClass f i).comp (X.pointLeg (X.pointAssembly.corner f (i+1))).inv) := by
  have hl := X.evalMappedSide_heq X.pointAssembly Sum.inl X.pointLiftDart f i
  let d := X.pointAssembly.boundary f i
  have he : X.pointAssembly.finish d = X.pointAssembly.corner f (i+1) :=
    X.pointAssembly.corner_finish f i
  have haux (u v w : X.PointVertex) (h : v = w)
      (z : X.pointAssembly.WordClass u v) :
      HEq ((X.pointLeg u).comp (z.comp (X.pointLeg v).inv))
        ((X.pointLeg u).comp ((h ▸ z).comp (X.pointLeg w).inv)) := by subst w; rfl
  have ha := haux (X.pointAssembly.start d) (X.pointAssembly.finish d)
      (X.pointAssembly.corner f (i+1)) he (WordClass.ofDart d)
  have hc : (he ▸ WordClass.ofDart (X := X.pointAssembly) d) = X.pointAssembly.sideClass f i := by
    have transport (a b c : X.PointVertex) (h : b = c) (u : List (Dart X.PointEdge))
      (hu : X.pointAssembly.Walk a b u) : (h ▸ WordClass.mk hu) = WordClass.mk (h ▸ hu) := by
        subst c; rfl
    exact transport _ _ _ he _ (Walk.single _)
  rw [hc] at ha
  exact heq_iff_eq.mp (hl.trans ha)

theorem pointLift_triangle (f : F) :
    X.evalMappedWord X.pointAssembly Sum.inl X.pointLiftDart
      (X.faceWord f) (X.faceWord_walk f) =
        WordClass.id (X := X.pointAssembly) (.inl (X.start (X.boundary f 0))) := by
  rw [X.evalMappedFace_eq, X.pointLift_side, X.pointLift_side, X.pointLift_side]
  have haux {u v w x y z : X.PointVertex}
      (l : X.pointAssembly.WordClass x u) (m : X.pointAssembly.WordClass y v)
      (n : X.pointAssembly.WordClass z w)
      (r : X.pointAssembly.WordClass u v) (s : X.pointAssembly.WordClass v w)
      (t : X.pointAssembly.WordClass w u)
      (h : (r.comp s).comp t = WordClass.id u) :
      ((l.comp (r.comp m.inv)).comp (m.comp (s.comp n.inv))).comp (n.comp (t.comp l.inv)) =
        WordClass.id x := by
    simp only [WordClass.comp_assoc]
    rw [← WordClass.comp_assoc m.inv, WordClass.inv_comp, WordClass.id_comp,
      ← WordClass.comp_assoc n.inv, WordClass.inv_comp, WordClass.id_comp]
    rw [← WordClass.comp_assoc s, ← WordClass.comp_assoc r, ← WordClass.comp_assoc r,
      h, WordClass.id_comp,WordClass.comp_inv]
  exact haux (X.pointLeg (X.pointAssembly.corner f 0))
    (X.pointLeg (X.pointAssembly.corner f 1)) (X.pointLeg (X.pointAssembly.corner f 2))
    (X.pointAssembly.sideClass f 0) (X.pointAssembly.sideClass f 1)
    (X.pointAssembly.sideClass f 2) (X.pointAssembly.sideClass_cycle f)

def pointLiftMorphism : X.VertexWordMorphism X.pointAssembly Sum.inl where
  dart := X.pointLiftDart
  spur := X.pointLift_spur
  triangle := X.pointLift_triangle

theorem pointProject_leg (v : X.PointVertex) :
    X.pointProjectMorphism.mapClass (X.pointLeg v) = WordClass.id (X.pointProjection v) := by
  cases v
  · rfl
  · rw [pointLeg,VertexWordMorphism.mapClass_ofDart]
    rfl

theorem pointProject_liftDart (d : Dart E) :
    X.pointProjectMorphism.mapClass (X.pointLiftDart d) = WordClass.ofDart (X := X) d := by
  rcases d with ⟨e,b⟩
  cases b
  all_goals
    unfold pointLiftDart
    simp only [VertexWordMorphism.mapClass_comp,VertexWordMorphism.mapClass_inv,
      X.pointProject_leg,VertexWordMorphism.mapClass_ofDart]
  case false =>
    change (WordClass.id (X.start (e,false))).comp
      ((WordClass.ofDart (X := X) (e,false)).comp (WordClass.id (X.finish (e,false))).inv) = _
    simp
  case true =>
    change (WordClass.id (X.start (e,true))).comp
      ((WordClass.ofDart (X := X) (e,true)).comp (WordClass.id (X.finish (e,true))).inv) = _
    simp

theorem pointProject_lift {u v : V} (q : X.WordClass u v) :
    X.pointProjectMorphism.mapClass (X.pointLiftMorphism.mapClass q) = q := by
  induction q using Quotient.inductionOn with
  | _ q =>
    obtain ⟨w,hw⟩ := q
    change X.pointProjectMorphism.mapClass (X.pointLiftMorphism.mapClass (WordClass.mk hw)) = _
    induction hw with
    | nil => rfl
    | cons d hw ih =>
      change X.pointProjectMorphism.mapClass (X.pointLiftMorphism.mapClass
        ((WordClass.ofDart d).comp (WordClass.mk hw))) = _
      rw [VertexWordMorphism.mapClass_comp,VertexWordMorphism.mapClass_comp,
        VertexWordMorphism.mapClass_ofDart]
      change (X.pointProjectMorphism.mapClass (X.pointLiftDart d)).comp _ = _
      rw [X.pointProject_liftDart,ih]
      rfl

theorem pointLift_projectDart (d : Dart X.PointEdge) :
    X.pointLiftMorphism.mapClass (X.pointProjectDart d) =
      (X.pointLeg (X.pointAssembly.start d)).comp
        ((WordClass.ofDart (X := X.pointAssembly) d).comp
          (X.pointLeg (X.pointAssembly.finish d)).inv) := by
  rcases d with ⟨e,b⟩
  cases e with
  | inl e => cases b <;> rw [pointProjectDart,VertexWordMorphism.mapClass_ofDart] <;> rfl
  | inr n =>
    cases b
    · change WordClass.id _ = (WordClass.id _).comp
        ((WordClass.ofDart (X := X.pointAssembly) (.inr n,false)).comp
          (WordClass.ofDart (X := X.pointAssembly) (.inr n,false)).inv)
      rw [WordClass.comp_inv,WordClass.comp_id]
    · change WordClass.id _ = (WordClass.ofDart (X := X.pointAssembly) (.inr n,false)).comp
        ((WordClass.ofDart (X := X.pointAssembly) (.inr n,true)).comp (WordClass.id _).inv)
      rw [WordClass.inv_id,WordClass.comp_id]
      exact (WordClass.comp_inv _).symm

/-- Natural equivalence after returning from the original complex:
the actual connector legs supply the necessary basepoint changes. -/
theorem pointLift_project {u v : X.PointVertex} (q : X.pointAssembly.WordClass u v) :
    X.pointLiftMorphism.mapClass (X.pointProjectMorphism.mapClass q) =
      (X.pointLeg u).comp (q.comp (X.pointLeg v).inv) := by
  induction q using Quotient.inductionOn with
  | _ q =>
    obtain ⟨w,hw⟩ := q
    change X.pointLiftMorphism.mapClass (X.pointProjectMorphism.mapClass (WordClass.mk hw)) = _
    induction hw with
    | nil v =>
      change WordClass.id _ = (X.pointLeg v).comp ((WordClass.id v).comp (X.pointLeg v).inv)
      simp
    | cons d hw ih =>
      change X.pointLiftMorphism.mapClass (X.pointProjectMorphism.mapClass
        ((WordClass.ofDart d).comp (WordClass.mk hw))) =
          (X.pointLeg (X.pointAssembly.start d)).comp
          (((WordClass.ofDart d).comp (WordClass.mk hw)).comp (X.pointLeg _).inv)
      rw [VertexWordMorphism.mapClass_comp,VertexWordMorphism.mapClass_comp,
        VertexWordMorphism.mapClass_ofDart]
      change (X.pointLiftMorphism.mapClass (X.pointProjectDart d)).comp _ = _
      rw [X.pointLift_projectDart,ih]
      simp only [WordClass.comp_assoc]
      rw [← WordClass.comp_assoc (X.pointLeg (X.pointAssembly.finish d)).inv,
        WordClass.inv_comp,WordClass.id_comp]
      rfl

/-- Exact based loop-group equivalence at every original vertex,
induced by genuine typed projection/lifting, not an abstract splitting. -/
def pointAssemblyWordEquiv (a : V) :
    X.WordClass a a ≃* X.pointAssembly.WordClass (.inl a) (.inl a) where
  toFun := X.pointLiftMorphism.mapClass
  invFun := X.pointProjectMorphism.mapClass
  left_inv := X.pointProject_lift
  right_inv q := by
    have h := X.pointLift_project q
    change _ = (WordClass.id _).comp (q.comp (WordClass.id _).inv) at h
    simpa only [WordClass.inv_id,WordClass.comp_id,WordClass.id_comp] using h
  map_mul' := X.pointLiftMorphism.mapClass_comp

#print axioms pointAssemblyWordEquiv

#print axioms pointLiftMorphism

#print axioms pointAssembly
#print axioms pointProjectMorphism
end RandomThresholds.TriComplex
