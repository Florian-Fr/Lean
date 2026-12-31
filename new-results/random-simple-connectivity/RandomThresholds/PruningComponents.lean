import RandomThresholds.PruningPointAssembly

/-! Actual connected-component restriction for any triangular multigraph.
No isolated original cell is dropped: edges and triangles are
partitioned according to actual graph connectivity. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
open SimpleGraph

variable {V E F : Type*} (X : TriComplex V E F)

theorem reachable_dartWalk {u v : V} (h : X.dartGraph.Reachable u v) :
    ∃ w, X.Walk u v w := by
  obtain ⟨q⟩ := h
  induction q with
  | nil => exact ⟨[],.nil _⟩
  | cons h q ih =>
    obtain ⟨d,rfl,rfl⟩ := h
    obtain ⟨w,hw⟩ := ih
    exact ⟨d::w,.cons d hw⟩

abbrev GraphComponent := X.dartGraph.ConnectedComponent

def componentVertex (v : V) : X.GraphComponent := X.dartGraph.connectedComponentMk v

def componentEdge (e : E) : X.GraphComponent := X.componentVertex (X.endpoint e false)

def componentFace (f : F) : X.GraphComponent := X.componentVertex (X.start (X.boundary f 0))

theorem component_endpoint (e : E) (b : Bool) :
    X.componentVertex (X.endpoint e b) = X.componentEdge e := by
  cases b
  · rfl
  · exact ConnectedComponent.sound (X.dart_adj (e,true)).reachable

theorem component_side (f : F) (j : Fin 3) :
    X.componentEdge (X.boundary f j).1 = X.componentFace f := by
  classical
  rw [← X.component_endpoint (X.boundary f j).1 (X.boundary f j).2]
  obtain ⟨w,hw,_⟩ := X.corner_walk f j 0
  exact ConnectedComponent.sound (X.walk_reachable hw)

abbrev ComponentV (c : X.GraphComponent) := {v : V // X.componentVertex v = c}
abbrev ComponentE (c : X.GraphComponent) := {e : E // X.componentEdge e = c}
abbrev ComponentF (c : X.GraphComponent) := {f : F // X.componentFace f = c}

def componentEndpoint (c : X.GraphComponent) (e : X.ComponentE c) (b : Bool) :
    X.ComponentV c := ⟨X.endpoint e.1 b,(X.component_endpoint e.1 b).trans e.2⟩

def componentBoundary (c : X.GraphComponent) (f : X.ComponentF c) (j : Fin 3) :
    Dart (X.ComponentE c) :=
  (⟨(X.boundary f.1 j).1,(X.component_side f.1 j).trans f.2⟩,(X.boundary f.1 j).2)

/-- Actual triangular component with all actual edge and face labels. -/
def componentComplex (c : X.GraphComponent) : TriComplex
    (X.ComponentV c) (X.ComponentE c) (X.ComponentF c) where
  endpoint := X.componentEndpoint c
  endpoint_ne e h := X.endpoint_ne e.1 (congrArg Subtype.val h)
  boundary := X.componentBoundary c
  cyclic f j := Subtype.ext (X.cyclic f.1 j)
  edge_inj f _i _j h := X.edge_inj f.1 (congrArg Subtype.val h)
  corner_inj f _i _j h := X.corner_inj f.1 (congrArg Subtype.val h)

theorem component_nonempty (c : X.GraphComponent) : Nonempty (X.ComponentV c) := by
  induction c using ConnectedComponent.ind with
  | _ v => exact ⟨⟨v,rfl⟩⟩

/-- Internal walks between given vertices of the actual connected
component, retaining their actual edge identities. -/
theorem component_walk {u v : V} {w : List (Dart E)} (hw : X.Walk u v w)
    (c : X.GraphComponent) (hu : X.componentVertex u = c) (hv : X.componentVertex v = c) :
    ∃ w', (X.componentComplex c).Walk ⟨u,hu⟩ ⟨v,hv⟩ w' := by
  induction hw with
  | nil => exact ⟨[],.nil _⟩
  | cons d h ih =>
    have hd : X.componentEdge d.1 = c := (X.component_endpoint d.1 d.2).symm.trans hu
    have he : X.componentVertex (X.finish d) = c :=
      (X.component_endpoint d.1 (!d.2)).trans hd
    obtain ⟨w',hw'⟩ := ih he hv
    let d' : Dart (X.ComponentE c) := (⟨d.1,hd⟩,d.2)
    refine ⟨d'::w',?_⟩
    change (X.componentComplex c).Walk ((X.componentComplex c).start d') _ _
    exact .cons d' hw'

theorem component_connected (c : X.GraphComponent) (u v : X.ComponentV c) :
    ∃ w, (X.componentComplex c).Walk u v w := by
  obtain ⟨w,hw⟩ := X.reachable_dartWalk (ConnectedComponent.exact (u.2.trans v.2.symm))
  exact X.component_walk hw c u.2 v.2

/-- Exact decomposition of original cell label types by components. -/
def componentVertexEquiv : V ≃ Σ c : X.GraphComponent, X.ComponentV c where
  toFun v := ⟨X.componentVertex v,⟨v,rfl⟩⟩
  invFun v := v.2.1
  left_inv _ := rfl
  right_inv v := by rcases v with ⟨c,v,hv⟩; subst c; rfl

def componentEdgeEquiv : E ≃ Σ c : X.GraphComponent, X.ComponentE c where
  toFun e := ⟨X.componentEdge e,⟨e,rfl⟩⟩
  invFun e := e.2.1
  left_inv _ := rfl
  right_inv e := by rcases e with ⟨c,e,he⟩; subst c; rfl

def componentFaceEquiv : F ≃ Σ c : X.GraphComponent, X.ComponentF c where
  toFun f := ⟨X.componentFace f,⟨f,rfl⟩⟩
  invFun f := f.2.1
  left_inv _ := rfl
  right_inv f := by rcases f with ⟨c,f,hf⟩; subst c; rfl

#print axioms componentComplex
#print axioms component_connected
#print axioms componentFaceEquiv
end RandomThresholds.TriComplex
