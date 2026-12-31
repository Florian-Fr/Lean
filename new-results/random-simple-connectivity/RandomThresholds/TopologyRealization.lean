import RandomThresholds.TopologyReduction
import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Realization

/-! The order-of-cells subdivision of the triangular multigraph, retaining
all actual edge and triangle identities. -/

set_option linter.unusedSectionVars false

namespace AbstractSimplicialComplex

variable {A : Type*} {K : AbstractSimplicialComplex A}

/-- The complete vertex word, including the final vertex. -/
def EdgePath.vertexWord {u v : A} : K.EdgePath u v → List A
  | .nil => [u]
  | @EdgePath.cons _ _ a _ _ _ p => a :: p.vertexWord

theorem EdgePath.vertexWord_head {u v : A} (p : K.EdgePath u v) :
    p.vertexWord.head? = some u := by cases p <;> rfl

theorem EdgePath.vertexWord_ne_nil {u v : A} (p : K.EdgePath u v) :
    p.vertexWord ≠ [] := by cases p <;> simp [vertexWord]

theorem EdgePath.eq_of_vertexWord {u v : A} (p q : K.EdgePath u v)
    (h : p.vertexWord = q.vertexWord) : p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons hq q =>
      have hn := vertexWord_ne_nil q
      simp [vertexWord] at h
      contradiction
  | @cons u a v hp p ih =>
    cases q with
    | nil =>
      have hn := vertexWord_ne_nil p
      simp [vertexWord] at h
      contradiction
    | @cons _ b _ hq q =>
      have ht : p.vertexWord = q.vertexWord := (List.cons.inj h).2
      have hheads := congrArg List.head? ht
      simp only [vertexWord_head, Option.some.injEq] at hheads
      subst b
      congr 1
      exact ih q ht

end AbstractSimplicialComplex

namespace RandomThresholds
namespace TriComplex

variable {V E F : Type*} (X : TriComplex V E F)

inductive Cell (V E F : Type*) where
  | vertex : V → Cell V E F
  | edge : E → Cell V E F
  | face : F → Cell V E F
  deriving DecidableEq

variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

/-- The actual cell flags. Pair generators include isolated edges and
singleton generators include isolated vertices. -/
def flagGenerator (s : Finset (Cell V E F)) : Prop :=
  (∃ c, s = {c}) ∨
  (∃ e b, s = {Cell.vertex (X.endpoint e b), Cell.edge e}) ∨
  (∃ f i b,
    s = {Cell.vertex (X.endpoint (X.boundary f i).1 b),
      Cell.edge (X.boundary f i).1, Cell.face f})

def barycentric : AbstractSimplicialComplex (Cell V E F) :=
  TauCeti.AbstractSimplicialComplex.ofGenerators {s | X.flagGenerator s}
    (fun c => ⟨{c}, Or.inl ⟨c,rfl⟩, Finset.mem_singleton_self c⟩)

theorem flag_mem (s : Finset (Cell V E F)) (hs : X.flagGenerator s)
    (hn : s.Nonempty) : s ∈ X.barycentric :=
  TauCeti.AbstractSimplicialComplex.mem_ofGenerators_of_mem hs hn

theorem flag_triangle (f : F) (i : Fin 3) (b : Bool) :
    X.barycentric.IsTriangle
      (Cell.vertex (X.endpoint (X.boundary f i).1 b))
      (Cell.edge (X.boundary f i).1) (Cell.face f) := by
  refine ⟨_, X.flag_mem _ (Or.inr (Or.inr ⟨f,i,b,rfl⟩)) ?_, ?_, ?_, ?_⟩
  all_goals simp

theorem flag_edge (e : E) (b : Bool) :
    X.barycentric.IsEdge (Cell.vertex (X.endpoint e b)) (Cell.edge e) := by
  refine ⟨_, X.flag_mem _ (Or.inr (Or.inl ⟨e,b,rfl⟩)) ?_, ?_, ?_⟩
  all_goals simp

/-- A single actual dart subdivides into vertex--edge--vertex. -/
def dartPath (d : Dart E) :
    X.barycentric.EdgePath (Cell.vertex (X.start d)) (Cell.vertex (X.finish d)) :=
  .cons (X.flag_edge d.1 d.2) (.cons (X.flag_edge d.1 (!d.2)).symm .nil)

theorem dartPath_rev_heq (d : Dart E) :
    HEq (X.dartPath d.rev) (X.dartPath d).reverse := by
  rcases d with ⟨e,b⟩
  cases b <;> rfl

/-- Image relation between actual words and subdivided edge paths. -/
inductive BaryImage : {a b : V} → List (Dart E) →
    X.barycentric.EdgePath (Cell.vertex a) (Cell.vertex b) → Prop
  | nil (a : V) : BaryImage [] (.nil : X.barycentric.EdgePath (Cell.vertex a) (Cell.vertex a))
  | cons (d : Dart E) {b : V} {w : List (Dart E)}
      {p : X.barycentric.EdgePath (Cell.vertex (X.finish d)) (Cell.vertex b)} :
      BaryImage w p → BaryImage (d :: w) ((X.dartPath d).append p)

theorem BaryImage.exists_of_walk {a b : V} {w : List (Dart E)} (h : X.Walk a b w) :
    ∃ p : X.barycentric.EdgePath (Cell.vertex a) (Cell.vertex b), X.BaryImage w p := by
  induction h with
  | nil => exact ⟨.nil, .nil _⟩
  | cons d _ ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨_, .cons d hp⟩

theorem BaryImage.walk {a b : V} {w : List (Dart E)}
    {p : X.barycentric.EdgePath (Cell.vertex a) (Cell.vertex b)}
    (h : X.BaryImage w p) : X.Walk a b w := by
  induction h with
  | nil => exact .nil _
  | cons d _ ih => exact .cons d ih

theorem BaryImage.append {a b c : V} {u v : List (Dart E)}
    {p : X.barycentric.EdgePath (Cell.vertex a) (Cell.vertex b)}
    {q : X.barycentric.EdgePath (Cell.vertex b) (Cell.vertex c)}
    (hp : X.BaryImage u p) (hq : X.BaryImage v q) :
    X.BaryImage (u ++ v) (p.append q) := by
  induction hp with
  | nil => exact hq
  | cons d hp ih =>
    rw [List.cons_append, AbstractSimplicialComplex.EdgePath.append_assoc]
    exact .cons d (ih hq)

theorem BaryImage.vertexWord {a b : V} {w : List (Dart E)}
    {p : X.barycentric.EdgePath (Cell.vertex a) (Cell.vertex b)} (hp : X.BaryImage w p) :
    p.vertexWord =
      w.flatMap (fun d => [Cell.vertex (X.start d), Cell.edge d.1]) ++ [Cell.vertex b] := by
  induction hp with
  | nil => rfl
  | @cons d b w p hp ih =>
    change Cell.vertex (X.start d) :: Cell.edge d.1 :: p.vertexWord =
      Cell.vertex (X.start d) :: Cell.edge d.1 :: (w.flatMap (fun e => [Cell.vertex (X.start e), Cell.edge e.1]) ++ [Cell.vertex b])
    rw [ih]

theorem BaryImage.unique {a b : V} {w : List (Dart E)}
    {p q : X.barycentric.EdgePath (Cell.vertex a) (Cell.vertex b)}
    (hp : X.BaryImage w p) (hq : X.BaryImage w q) : p = q :=
  AbstractSimplicialComplex.EdgePath.eq_of_vertexWord p q
    ((BaryImage.vertexWord X hp).trans (BaryImage.vertexWord X hq).symm)

open AbstractSimplicialComplex

/-- Canonical subdivided path of an actual edge walk (the image relation
proves uniqueness of the choice). -/
noncomputable def baryPath {a b : V} {w : List (Dart E)} (h : X.Walk a b w) :
    X.barycentric.EdgePath (Cell.vertex a) (Cell.vertex b) :=
  Classical.choose (BaryImage.exists_of_walk X h)

theorem baryPath_image {a b : V} {w : List (Dart E)} (h : X.Walk a b w) :
    X.BaryImage w (X.baryPath h) :=
  Classical.choose_spec (BaryImage.exists_of_walk X h)

theorem baryPath_eq {a b : V} {w : List (Dart E)} (h : X.Walk a b w)
    {p : X.barycentric.EdgePath (Cell.vertex a) (Cell.vertex b)} (hp : X.BaryImage w p) :
    X.baryPath h = p :=
  BaryImage.unique X (X.baryPath_image h) hp

theorem baryPath_nil (a : V) :
    X.baryPath (Walk.nil (X := X) a) = .nil := X.baryPath_eq _ (.nil _)

theorem baryPath_single (d : Dart E) :
    X.baryPath (Walk.single (X := X) d) = X.dartPath d := by
  apply X.baryPath_eq
  simpa only [EdgePath.append_nil] using BaryImage.cons (X := X) d (.nil _)

theorem baryPath_append {a b c : V} {u v : List (Dart E)}
    (hu : X.Walk a b u) (hv : X.Walk b c v) :
    X.baryPath (hu.append hv) = (X.baryPath hu).append (X.baryPath hv) :=
  X.baryPath_eq _ (BaryImage.append X (X.baryPath_image hu) (X.baryPath_image hv))

noncomputable def baryClass {a b : V} {w : List (Dart E)} (h : X.Walk a b w) :
    X.barycentric.EdgePathClass (Cell.vertex a) (Cell.vertex b) :=
  EdgePathClass.mk (X.baryPath h)

@[simp] theorem baryClass_nil (a : V) :
    X.baryClass (Walk.nil (X := X) a) = EdgePathClass.id (K := X.barycentric) (Cell.vertex a) := by
  simp [baryClass, X.baryPath_nil, EdgePathClass.id_def]

theorem baryClass_single (d : Dart E) :
    X.baryClass (Walk.single (X := X) d) = EdgePathClass.mk (X.dartPath d) := by
  rw [baryClass, X.baryPath_single]

theorem baryClass_append {a b c : V} {u v : List (Dart E)}
    (hu : X.Walk a b u) (hv : X.Walk b c v) :
    X.baryClass (hu.append hv) = (X.baryClass hu).comp (X.baryClass hv) := by
  unfold baryClass
  rw [EdgePathClass.comp_mk, X.baryPath_append]

/-- In an actual triangular face, each subdivided side is homotopic to
the two-edge path via the face center. -/
theorem dartPath_via_face (f : F) (i : Fin 3) (b : Bool) :
    EdgePathClass.mk (X.dartPath ((X.boundary f i).1, b)) =
    (EdgePathClass.ofEdge (X.flag_triangle f i b).isEdge₁₃).comp
      (EdgePathClass.ofEdge (X.flag_triangle f i (!b)).isEdge₁₃.symm) := by
  let a := X.flag_triangle f i b
  let z := X.flag_triangle f i (!b)
  have h₁ := EdgePathClass.ofEdge_comp_ofEdge a.isEdge₁₂ a.isEdge₂₃ a.isEdge₁₃ a
  have h₂ := EdgePathClass.ofEdge_comp_ofEdge z.isEdge₂₃ z.isEdge₁₃.symm z.isEdge₁₂.symm
    (z.perm₂₃₁)
  change (EdgePathClass.ofEdge a.isEdge₁₂).comp (EdgePathClass.ofEdge z.isEdge₁₂.symm) =
    (EdgePathClass.ofEdge a.isEdge₁₃).comp (EdgePathClass.ofEdge z.isEdge₁₃.symm)
  rw [← h₂, ← EdgePathClass.comp_assoc, ← h₁]

/-- The image of a word entirely in one face contracts through its center.
The proof works with arbitrary orientation, including repeated sides. -/
theorem baryClass_face_word (f : F) {a b : V} {w : List (Dart E)}
    (h : X.Walk a b w)
    (hc : ∀ d ∈ w, ∃ i, d.1 = (X.boundary f i).1)
    (ha : X.barycentric.IsEdge (.vertex a) (.face f))
    (hb : X.barycentric.IsEdge (.vertex b) (.face f)) :
    X.baryClass h = (EdgePathClass.ofEdge ha).comp (EdgePathClass.ofEdge hb.symm) := by
  induction h with
  | nil =>
    rw [X.baryClass_nil]
    exact (EdgePathClass.ofEdge_comp_symm ha).symm
  | @cons d b w hp ih =>
    obtain ⟨i, hi⟩ := hc d (by simp)
    have hrest : ∀ e : Dart E, e ∈ w → ∃ j : Fin 3, e.1 = (X.boundary f j).1 := fun e he =>
      hc e (List.mem_cons_of_mem _ he)
    have hf : X.barycentric.IsEdge (.vertex (X.finish d)) (.face f) := by
      rcases d with ⟨e, b⟩
      change e = (X.boundary f i).1 at hi
      subst e
      exact (X.flag_triangle f i (!b)).isEdge₁₃
    have hd : X.baryClass (Walk.single (X := X) d) =
        (EdgePathClass.ofEdge ha).comp (EdgePathClass.ofEdge hf.symm) := by
      rw [X.baryClass_single]
      rcases d with ⟨e,b⟩
      change e = (X.boundary f i).1 at hi
      subst e
      exact X.dartPath_via_face f i b
    have hcons : X.baryClass (.cons d hp) =
        (X.baryClass (Walk.single (X := X) d)).comp (X.baryClass hp) :=
      X.baryClass_append (Walk.single d) hp
    rw [hcons, hd, ih hrest hf hb, EdgePathClass.comp_assoc, ← EdgePathClass.comp_assoc
        (EdgePathClass.ofEdge hf.symm), EdgePathClass.ofEdge_comp_symm, EdgePathClass.id_comp]


set_option backward.isDefEq.respectTransparency false in
theorem baryClass_spur (d : Dart E) :
    X.baryClass (Walk.spur (X := X) d) = EdgePathClass.id (Cell.vertex (X.start d)) := by
  rcases d with ⟨e,b⟩
  cases b
  · have h := X.baryClass_append (Walk.single (X := X) (e,false))
        (Walk.single (X := X) (e,true))
    rw [X.baryClass_single, X.baryClass_single] at h
    exact h.trans (EdgePathClass.comp_inv (EdgePathClass.mk (X.dartPath (e,false))))
  · have h := X.baryClass_append (Walk.single (X := X) (e,true))
        (Walk.single (X := X) (e,false))
    rw [X.baryClass_single, X.baryClass_single] at h
    exact h.trans (EdgePathClass.comp_inv (EdgePathClass.mk (X.dartPath (e,true))))

theorem baryClass_triangle (f : F) :
    X.baryClass (X.faceWord_walk f) = EdgePathClass.id (Cell.vertex (X.start (X.boundary f 0))) := by
  have h : X.barycentric.IsEdge (Cell.vertex (X.start (X.boundary f 0))) (Cell.face f) :=
    (X.flag_triangle f 0 (X.boundary f 0).2).isEdge₁₃
  rw [X.baryClass_face_word f (X.faceWord_walk f) _ h h, EdgePathClass.ofEdge_comp_symm]
  intro d hd
  simp [faceWord] at hd
  rcases hd with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

/-- Every generating actual edge homotopy respects the topological
subdivision edge-path class. -/
theorem baryClass_pathRel {a b : V} {u v : List (Dart E)}
    (h : X.PathRel a b u v) :
    X.baryClass h.valid.1 = X.baryClass h.valid.2 := by
  induction h with
  | refl _ => rfl
  | spur d =>
    rw [X.baryClass_spur d, X.baryClass_nil]
  | triangle f =>
    rw [X.baryClass_triangle f, X.baryClass_nil]
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | append h₁ h₂ ih₁ ih₂ =>
    change X.baryClass (h₁.valid.1.append h₂.valid.1) =
      X.baryClass (h₁.valid.2.append h₂.valid.2)
    rw [X.baryClass_append h₁.valid.1 h₂.valid.1, X.baryClass_append h₁.valid.2 h₂.valid.2, ih₁, ih₂]

noncomputable def baryLoopHom (a : V) :
    X.EdgeLoopClass a →* X.barycentric.EdgePathGroup (.vertex a) where
  toFun := Quotient.lift (fun p => X.baryClass p.2)
    (fun _ _ h => X.baryClass_pathRel h)
  map_one' := X.baryClass_nil a
  map_mul' u v := by
    induction u using Quotient.inductionOn with
    | _ u =>
      induction v using Quotient.inductionOn with
      | _ v =>
        exact X.baryClass_append u.2 v.2

/-- The actual edge-word group maps into the fundamental group of the
geometric realization of the triangular-cell subdivision. -/
noncomputable def realizationLoopHom (a : V) :
    X.EdgeLoopClass a →* FundamentalGroup
      (AbstractSimplicialComplex.Realization X.barycentric)
      (AbstractSimplicialComplex.vertex X.barycentric (Cell.vertex a)) :=
  (X.barycentric.edgePathGroupMulEquivFundamentalGroup (.vertex a)).toMonoidHom.comp
    (X.baryLoopHom a)


/-- Anchor every barycentric vertex at an actual original vertex. -/
def anchor : Cell V E F → V
  | .vertex v => v
  | .edge e => X.endpoint e false
  | .face f => X.start (X.boundary f 0)

theorem anchorEdge (c : Cell V E F) :
    X.barycentric.IsEdge (.vertex (X.anchor c)) c := by
  cases c with
  | vertex v => exact X.barycentric.isEdge_self _
  | edge e => exact X.flag_edge e false
  | face f => exact (X.flag_triangle f 0 (X.boundary f 0).2).isEdge₁₃

/-- Each endpoint of a side of a triangle is a corner of that triangle. -/
theorem corner_of_side (f : F) (i : Fin 3) (b : Bool) :
    ∃ j : Fin 3, X.endpoint (X.boundary f i).1 b = X.start (X.boundary f j) := by
  by_cases h : b = (X.boundary f i).2
  · exact ⟨i, by simp [start,h]⟩
  · have h' : b = !(X.boundary f i).2 := by
      cases b <;> cases hbi : (X.boundary f i).2 <;> simp_all
    exact ⟨i+1, by rw [h']; exact X.finish_boundary_cycle f i⟩

/-- The actual corner circuit connects any two of its vertices. -/
theorem corner_walk (f : F) (i j : Fin 3) :
    ∃ w : List (Dart E),
      X.Walk (X.start (X.boundary f i)) (X.start (X.boundary f j)) w ∧
      ∀ d ∈ w, ∃ k : Fin 3, d.1 = (X.boundary f k).1 := by
  by_cases h : i = j
  · subst j
    exact ⟨[], .nil _, by simp⟩
  by_cases hs : j = i + 1
  · refine ⟨[X.boundary f i], ?_, ?_⟩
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
    refine ⟨[(X.boundary f j).rev], ?_, ?_⟩
    · have hw := Walk.single (X := X) ((X.boundary f j).rev)
      rw [X.start_rev, X.finish_rev, X.finish_boundary_cycle] at hw
      rwa [ht]
    · intro d hd
      simp only [List.mem_singleton] at hd
      subst d
      exact ⟨j,rfl⟩

/-- Membership of a genuine triangular flag guarantees an anchored corner
and a triangular 2-simplex connecting the anchor to the flag face. -/
theorem anchor_face_flag (f : F) (i : Fin 3) (b : Bool) (c : Cell V E F)
    (hc : c ∈ ({Cell.vertex (X.endpoint (X.boundary f i).1 b),
      Cell.edge (X.boundary f i).1, Cell.face f} : Finset (Cell V E F))) :
    (∃ j : Fin 3, X.anchor c = X.start (X.boundary f j)) ∧
      X.barycentric.IsTriangle (.vertex (X.anchor c)) c (.face f) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨X.corner_of_side f i b, (X.flag_triangle f i b).isEdge₁₃.isTriangle_left⟩
  · exact ⟨X.corner_of_side f i false, X.flag_triangle f i false⟩
  · exact ⟨⟨0,rfl⟩, (X.flag_triangle f 0 (X.boundary f 0).2).isEdge₁₃.isTriangle_right⟩

set_option backward.isDefEq.respectTransparency false in
/-- In a flag of one original edge, its anchored vertices can be joined
by that edge or a constant path. -/
theorem anchor_edge_flag (e : E) (b : Bool) (c d : Cell V E F)
    (hc : c ∈ ({Cell.vertex (X.endpoint e b), Cell.edge e} : Finset (Cell V E F)))
    (hd : d ∈ ({Cell.vertex (X.endpoint e b), Cell.edge e} : Finset (Cell V E F))) :
    ∃ w : List (Dart E), ∃ h : X.Walk (X.anchor c) (X.anchor d) w,
      X.baryClass h =
        ((EdgePathClass.ofEdge (X.anchorEdge c)).comp
          (EdgePathClass.ofEdge (show X.barycentric.IsEdge c d from
            ⟨_, X.flag_mem _ (Or.inr (Or.inl ⟨e,b,rfl⟩)) (by simp), hc, hd⟩))).comp
        (EdgePathClass.ofEdge (X.anchorEdge d).symm) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · refine ⟨[], .nil _, ?_⟩
    rw [X.baryClass_nil]
    simp
  · cases b
    · refine ⟨[], .nil _, ?_⟩
      rw [X.baryClass_nil]
      simp [anchor]
    · refine ⟨[(e,true)], Walk.single (X := X) (e,true), ?_⟩
      change X.baryClass (Walk.single (X := X) (e,true)) = _
      rw [X.baryClass_single]
      change EdgePathClass.mk (X.dartPath (e,true)) =
        ((EdgePathClass.ofEdge (X.barycentric.isEdge_self _)).comp _).comp _
      rw [EdgePathClass.ofEdge_self, EdgePathClass.id_comp]
      rfl
  · cases b
    · refine ⟨[], .nil _, ?_⟩
      rw [X.baryClass_nil]
      simp [anchor]
    · refine ⟨[(e,false)], Walk.single (X := X) (e,false), ?_⟩
      change X.baryClass (Walk.single (X := X) (e,false)) = _
      rw [X.baryClass_single]
      change EdgePathClass.mk (X.dartPath (e,false)) =
        ((EdgePathClass.ofEdge (X.anchorEdge (.edge e))).comp _).comp
          (EdgePathClass.ofEdge (X.barycentric.isEdge_self _))
      rw [EdgePathClass.ofEdge_self, EdgePathClass.comp_id]
      rfl
  · refine ⟨[], .nil _, ?_⟩
    rw [X.baryClass_nil]
    change EdgePathClass.id _ = ((EdgePathClass.ofEdge (X.anchorEdge (.edge e))).comp
      (EdgePathClass.ofEdge (X.barycentric.isEdge_self _))).comp
      (EdgePathClass.ofEdge (X.anchorEdge (.edge e)).symm)
    rw [EdgePathClass.ofEdge_self, EdgePathClass.comp_id, EdgePathClass.ofEdge_comp_symm]


/-- Every edge of the barycentric subdivision has an actual anchored
lift up to triangular edge homotopy. -/
theorem anchor_step (c d : Cell V E F) (h : X.barycentric.IsEdge c d) :
    ∃ w : List (Dart E), ∃ hw : X.Walk (X.anchor c) (X.anchor d) w,
      X.baryClass hw =
        ((EdgePathClass.ofEdge (X.anchorEdge c)).comp (EdgePathClass.ofEdge h)).comp
          (EdgePathClass.ofEdge (X.anchorEdge d).symm) := by
  obtain ⟨s, hs, hc, hd⟩ := h
  obtain ⟨_, t, ht, hst⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp hs
  have hc' := hst hc
  have hd' := hst hd
  rcases ht with ⟨u,rfl⟩ | ⟨e,b,rfl⟩ | ⟨f,i,b,rfl⟩
  · simp only [Finset.mem_singleton] at hc' hd'
    subst c
    subst d
    refine ⟨[], .nil _, ?_⟩
    rw [X.baryClass_nil]
    change EdgePathClass.id _ = ((EdgePathClass.ofEdge (X.anchorEdge u)).comp
      (EdgePathClass.ofEdge (X.barycentric.isEdge_self _))).comp
      (EdgePathClass.ofEdge (X.anchorEdge u).symm)
    rw [EdgePathClass.ofEdge_self, EdgePathClass.comp_id, EdgePathClass.ofEdge_comp_symm]
  · exact X.anchor_edge_flag e b c d hc' hd'
  · obtain ⟨⟨j,hj⟩, hjtri⟩ := X.anchor_face_flag f i b c hc'
    obtain ⟨⟨k,hk⟩, hktri⟩ := X.anchor_face_flag f i b d hd'
    obtain ⟨w,hw0,hside⟩ := X.corner_walk f j k
    have hw : X.Walk (X.anchor c) (X.anchor d) w := by rwa [hj,hk]
    refine ⟨w, hw, ?_⟩
    rw [X.baryClass_face_word f hw hside hjtri.isEdge₁₃ hktri.isEdge₁₃]
    have htri : X.barycentric.IsTriangle c d (.face f) := by
      refine ⟨_, X.flag_mem _ (Or.inr (Or.inr ⟨f,i,b,rfl⟩)) (by simp),hc',hd',by simp⟩
    have hcd := EdgePathClass.ofEdge_comp_ofEdge htri.isEdge₁₂ htri.isEdge₂₃
      htri.isEdge₁₃ htri
    have hca := EdgePathClass.ofEdge_comp_ofEdge hjtri.isEdge₁₂ hjtri.isEdge₂₃
      hjtri.isEdge₁₃ hjtri
    have hcd' : EdgePathClass.ofEdge htri.isEdge₁₂ =
        (EdgePathClass.ofEdge htri.isEdge₁₃).comp (EdgePathClass.ofEdge htri.isEdge₂₃.symm) := by
      rw [← hcd, EdgePathClass.comp_assoc, EdgePathClass.ofEdge_comp_symm, EdgePathClass.comp_id]
    have hda' := EdgePathClass.ofEdge_comp_ofEdge hktri.isEdge₂₃.symm
      hktri.isEdge₁₂.symm hktri.isEdge₁₃.symm (hktri.perm₂₁₃.perm₂₃₁.perm₂₃₁)
    change (EdgePathClass.ofEdge hjtri.isEdge₁₃).comp
        (EdgePathClass.ofEdge hktri.isEdge₁₃.symm) =
      ((EdgePathClass.ofEdge hjtri.isEdge₁₂).comp
        (EdgePathClass.ofEdge htri.isEdge₁₂)).comp (EdgePathClass.ofEdge hktri.isEdge₁₂.symm)
    rw [hcd', ← EdgePathClass.comp_assoc, hca, EdgePathClass.comp_assoc, hda']

/-- Concatenating anchored single-step lifts produces a lift of every
barycentric path. The intermediate anchor legs cancel. -/
theorem anchor_path {c d : Cell V E F} (p : X.barycentric.EdgePath c d) :
    ∃ w : List (Dart E), ∃ hw : X.Walk (X.anchor c) (X.anchor d) w,
      X.baryClass hw = ((EdgePathClass.ofEdge (X.anchorEdge c)).comp
        (EdgePathClass.mk p)).comp (EdgePathClass.ofEdge (X.anchorEdge d).symm) := by
  induction p with
  | nil =>
    refine ⟨[], .nil _, ?_⟩
    rw [X.baryClass_nil, ← EdgePathClass.id_def, EdgePathClass.comp_id, EdgePathClass.ofEdge_comp_symm]
  | @cons c a d h p ih =>
    obtain ⟨u,hu,huclass⟩ := X.anchor_step c a h
    obtain ⟨v,hv,hvclass⟩ := ih
    refine ⟨u ++ v, hu.append hv, ?_⟩
    rw [X.baryClass_append hu hv, huclass, hvclass, EdgePathClass.mk_cons]
    rw [EdgePathClass.comp_assoc, EdgePathClass.comp_assoc,
      ← EdgePathClass.comp_assoc (EdgePathClass.ofEdge (X.anchorEdge a).symm),
      ← EdgePathClass.comp_assoc (EdgePathClass.ofEdge (X.anchorEdge a).symm),
      EdgePathClass.ofEdge_comp_symm, EdgePathClass.id_comp]
    simp only [EdgePathClass.comp_assoc]

/-- Surjectivity into the edge-path group of the actual subdivision. -/
theorem baryLoopHom_surjective (a : V) : Function.Surjective (X.baryLoopHom a) := by
  intro q
  induction q using EdgePathClass.ind with
  | hmk p =>
    obtain ⟨w,hw,hc⟩ := X.anchor_path p
    have hw' : X.Walk a a w := hw
    refine ⟨Quotient.mk _ ⟨w,hw'⟩, ?_⟩
    change X.baryClass hw' = EdgePathClass.mk p
    have hc' : X.baryClass hw' =
      ((EdgePathClass.ofEdge (X.barycentric.isEdge_self (.vertex a))).comp
        (EdgePathClass.mk p)).comp
      (EdgePathClass.ofEdge (X.barycentric.isEdge_self (.vertex a))) := hc
    simpa only [EdgePathClass.ofEdge_self, EdgePathClass.id_comp, EdgePathClass.comp_id] using hc'

theorem realizationLoopHom_surjective (a : V) :
    Function.Surjective (X.realizationLoopHom a) :=
  (X.barycentric.edgePathGroupMulEquivFundamentalGroup (.vertex a)).surjective.comp
    (X.baryLoopHom_surjective a)

end TriComplex
end RandomThresholds
