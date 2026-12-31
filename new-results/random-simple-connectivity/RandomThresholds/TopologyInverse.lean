import RandomThresholds.TopologyRealization
import RandomThresholds.TopologyLocal

/-! Inverse to the barycentric edge-word comparison. The key point is
that actual cell flags, including parallel edges, determine the correct
local carrier. -/

set_option linter.unusedSectionVars false

namespace RandomThresholds
namespace TriComplex

variable {V E F : Type*} (X : TriComplex V E F)
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

/-- A word fits a flag if it is empty for a singleton, uses the actual
edge for an edge flag, and uses actual sides of the face for a triangle
flag. The quantified formulation also handles every possible witness of
the same generator. -/
def WordFits (t : Finset (Cell V E F)) (w : List (Dart E)) : Prop :=
  (∀ c, t = {c} → w = []) ∧
  (∀ e b, t = {Cell.vertex (X.endpoint e b), Cell.edge e} → ∀ d ∈ w, d.1 = e) ∧
  (∀ f i b, t = {Cell.vertex (X.endpoint (X.boundary f i).1 b),
    Cell.edge (X.boundary f i).1, Cell.face f} →
    ∀ d ∈ w, ∃ j : Fin 3, d.1 = (X.boundary f j).1)

theorem WordFits.nil (t : Finset (Cell V E F)) : X.WordFits t [] := by
  refine ⟨?_,?_,?_⟩
  · simp
  · simp
  · simp

theorem WordFits.append {t : Finset (Cell V E F)} {u v : List (Dart E)}
    (hu : X.WordFits t u) (hv : X.WordFits t v) : X.WordFits t (u++v) := by
  refine ⟨?_,?_,?_⟩
  · intro c h
    rw [hu.1 c h, hv.1 c h]
    rfl
  · intro e b h d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hu.2.1 e b h d hd
    · exact hv.2.1 e b h d hd
  · intro f i b h d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hu.2.2 f i b h d hd
    · exact hv.2.2 f i b h d hd

/-- A lifted word fits every flag containing the given two cells. -/
def universalFit (c d : Cell V E F) (w : List (Dart E)) : Prop :=
  ∀ t, X.flagGenerator t → c ∈ t → d ∈ t → X.WordFits t w

theorem universalFit_nil (c d : Cell V E F) : X.universalFit c d [] :=
  fun t _ _ _ => WordFits.nil X t

theorem universalFit_symm {c d : Cell V E F} {w : List (Dart E)}
    (h : X.universalFit c d w) : X.universalFit d c w :=
  fun t ht hd hc => h t ht hc hd

/-- A word using only the actual edge e fits every flag containing its
vertex and edge cells. -/
theorem universalFit_vertex_edge (v : V) (e : E) {w : List (Dart E)}
    (h : ∀ d ∈ w, d.1 = e) : X.universalFit (.vertex v) (.edge e) w := by
  intro t _ hv he
  refine ⟨?_,?_,?_⟩
  · intro c hc
    rw [hc, Finset.mem_singleton] at hv he
    have hh := hv.trans he.symm
    cases hh
  · intro k b hk d hd
    rw [hk] at he
    simp only [Finset.mem_insert, Finset.mem_singleton, Cell.edge.injEq] at he
    rcases he with he | he
    · cases he
    · exact (h d hd).trans he
  · intro f i b hf d hd
    rw [hf] at he
    simp only [Finset.mem_insert, Finset.mem_singleton, Cell.edge.injEq] at he
    rcases he with he | he | he
    · cases he
    · exact ⟨i,(h d hd).trans he⟩
    · cases he

/-- A word using actual sides of f fits every flag containing its face
and a distinct lower-dimensional cell. -/
theorem universalFit_face (f : F) (c : Cell V E F) (hc : c ≠ .face f)
    {w : List (Dart E)} (h : ∀ d ∈ w, ∃ j : Fin 3, d.1 = (X.boundary f j).1) :
    X.universalFit c (.face f) w := by
  intro t _ hv hf
  refine ⟨?_,?_,?_⟩
  · intro d hd
    rw [hd, Finset.mem_singleton] at hv hf
    exact (hc (hv.trans hf.symm)).elim
  · intro e b he d hd
    rw [he] at hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with hf | hf <;> cases hf
  · intro g i b hg d hd
    rw [hg] at hf
    simp only [Finset.mem_insert, Finset.mem_singleton, Cell.face.injEq] at hf
    rcases hf with hf | hf | hf
    · cases hf
    · cases hf
    · subst g
      exact h d hd

/-- Every barycentric edge admits a universally supported actual walk
between its anchors. -/
theorem exists_universal_lift (c d : Cell V E F) (h : X.barycentric.IsEdge c d) :
    ∃ w : List (Dart E), X.Walk (X.anchor c) (X.anchor d) w ∧ X.universalFit c d w := by
  by_cases hcd : c = d
  · subst d
    exact ⟨[], .nil _, X.universalFit_nil _ _⟩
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
      · exact ⟨[], .nil _, X.universalFit_nil _ _⟩
      · exact ⟨[(e,true)], Walk.single (X := X) (e,true), X.universalFit_vertex_edge _ _ (by simp)⟩
    · cases b
      · exact ⟨[], .nil _, X.universalFit_nil _ _⟩
      · exact ⟨[(e,false)], Walk.single (X := X) (e,false), X.universalFit_symm (X.universalFit_vertex_edge _ _ (by simp))⟩
    · contradiction
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hc' hd'
    rcases hc' with rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl
    · contradiction
    · cases b
      · exact ⟨[], .nil _, X.universalFit_nil _ _⟩
      · exact ⟨[((X.boundary f i).1,true)], Walk.single (X := X) ((X.boundary f i).1,true), X.universalFit_vertex_edge _ _ (by simp)⟩
    · obtain ⟨j,hj⟩ := X.corner_of_side f i b
      obtain ⟨w,hw0,hside⟩ := X.corner_walk f j 0
      have hw : X.Walk (X.anchor (.vertex (X.endpoint (X.boundary f i).1 b)))
          (X.anchor (.face f)) w := by
        change X.Walk (X.endpoint (X.boundary f i).1 b) (X.start (X.boundary f 0)) w
        rwa [hj]
      exact ⟨w, hw, X.universalFit_face f _ hcd hside⟩
    · cases b
      · exact ⟨[], .nil _, X.universalFit_nil _ _⟩
      · exact ⟨[((X.boundary f i).1,false)], Walk.single (X := X) ((X.boundary f i).1,false),
          X.universalFit_symm (X.universalFit_vertex_edge _ _ (by simp))⟩
    · contradiction
    · obtain ⟨j,hj⟩ := X.corner_of_side f i false
      obtain ⟨w,hw0,hside⟩ := X.corner_walk f j 0
      have hw : X.Walk (X.anchor (.edge (X.boundary f i).1))
          (X.anchor (.face f)) w := by
        change X.Walk (X.endpoint (X.boundary f i).1 false) (X.start (X.boundary f 0)) w
        rwa [hj]
      exact ⟨w,hw,X.universalFit_face f _ hcd hside⟩
    · obtain ⟨j,hj⟩ := X.corner_of_side f i b
      obtain ⟨w,hw0,hside⟩ := X.corner_walk f 0 j
      have hw : X.Walk (X.anchor (.face f))
          (X.anchor (.vertex (X.endpoint (X.boundary f i).1 b))) w := by
        change X.Walk (X.start (X.boundary f 0)) (X.endpoint (X.boundary f i).1 b) w
        rwa [hj]
      exact ⟨w,hw,X.universalFit_symm (X.universalFit_face f _ (Ne.symm hcd) hside)⟩
    · obtain ⟨j,hj⟩ := X.corner_of_side f i false
      obtain ⟨w,hw0,hside⟩ := X.corner_walk f 0 j
      have hw : X.Walk (X.anchor (.face f)) (X.anchor (.edge (X.boundary f i).1)) w := by
        change X.Walk (X.start (X.boundary f 0)) (X.endpoint (X.boundary f i).1 false) w
        rwa [hj]
      exact ⟨w,hw,X.universalFit_symm (X.universalFit_face f _ (Ne.symm hcd) hside)⟩
    · contradiction


/-- Any two supported walks in one genuine flag, with the same actual
anchored endpoints, represent the same word class. -/
theorem fit_class_eq (t : Finset (Cell V E F)) (ht : X.flagGenerator t)
    (c d : Cell V E F) (hc : c ∈ t) (hd : d ∈ t)
    {u v : List (Dart E)} (hu : X.Walk (X.anchor c) (X.anchor d) u)
    (hv : X.Walk (X.anchor c) (X.anchor d) v)
    (hfu : X.WordFits t u) (hfv : X.WordFits t v) :
    WordClass.mk hu = WordClass.mk hv := by
  rcases ht with ⟨a,rfl⟩ | ⟨e,b,rfl⟩ | ⟨f,i,b,rfl⟩
  · have hu0 := hfu.1 a rfl
    have hv0 := hfv.1 a rfl
    subst u
    subst v
    rfl
  · have hce : X.IsEndpoint e (X.anchor c) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact ⟨b,rfl⟩
      · exact ⟨false,rfl⟩
    have hde : X.IsEndpoint e (X.anchor d) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact ⟨b,rfl⟩
      · exact ⟨false,rfl⟩
    exact (X.edge_walk_class e hu (hfu.2.1 e b rfl) hce hde).trans
      (X.edge_walk_class e hv (hfv.2.1 e b rfl) hce hde).symm
  · obtain ⟨hce,_⟩ := X.anchor_face_flag f i b c hc
    obtain ⟨hde,_⟩ := X.anchor_face_flag f i b d hd
    exact (X.face_walk_class f hu (hfu.2.2 f i b rfl) hce hde).trans
      (X.face_walk_class f hv (hfv.2.2 f i b rfl) hce hde).symm

open AbstractSimplicialComplex

noncomputable def stepWord {c d : Cell V E F} (h : X.barycentric.IsEdge c d) :
    List (Dart E) := Classical.choose (X.exists_universal_lift c d h)

theorem stepWord_walk {c d : Cell V E F} (h : X.barycentric.IsEdge c d) :
    X.Walk (X.anchor c) (X.anchor d) (X.stepWord h) :=
  (Classical.choose_spec (X.exists_universal_lift c d h)).1

theorem stepWord_fit {c d : Cell V E F} (h : X.barycentric.IsEdge c d) :
    X.universalFit c d (X.stepWord h) :=
  (Classical.choose_spec (X.exists_universal_lift c d h)).2

noncomputable def stepClass {c d : Cell V E F} (h : X.barycentric.IsEdge c d) :
    X.WordClass (X.anchor c) (X.anchor d) :=
  WordClass.mk (X.stepWord_walk h)

/-- Degenerate single steps lift to identity. -/
theorem stepClass_loop (a : Cell V E F) (h : X.barycentric.IsEdge a a) :
    X.stepClass h = WordClass.id (X.anchor a) := by
  have ht : X.flagGenerator {a} := Or.inl ⟨a,rfl⟩
  exact X.fit_class_eq {a} ht a a (by simp) (by simp) (X.stepWord_walk h)
    (.nil _) (X.stepWord_fit h _ ht (by simp) (by simp)) (WordFits.nil X _)

/-- Triangular moves of the barycentric complex lift to the actual
word-class relation. -/
theorem stepClass_triangle {a b c : Cell V E F}
    (hab : X.barycentric.IsEdge a b) (hbc : X.barycentric.IsEdge b c)
    (hac : X.barycentric.IsEdge a c) (htr : X.barycentric.IsTriangle a b c) :
    (X.stepClass hab).comp (X.stepClass hbc) = X.stepClass hac := by
  obtain ⟨s,hs,ha,hb,hc⟩ := htr
  obtain ⟨_,t,ht,hst⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp hs
  have ha' := hst ha
  have hb' := hst hb
  have hc' := hst hc
  exact X.fit_class_eq t ht a c ha' hc'
    ((X.stepWord_walk hab).append (X.stepWord_walk hbc)) (X.stepWord_walk hac)
    (WordFits.append X (X.stepWord_fit hab t ht ha' hb') (X.stepWord_fit hbc t ht hb' hc'))
    (X.stepWord_fit hac t ht ha' hc')

/-- The inverse map on barycentric paths. -/
noncomputable def liftClass {c d : Cell V E F} :
    X.barycentric.EdgePath c d → X.WordClass (X.anchor c) (X.anchor d)
  | .nil => WordClass.id _
  | .cons h p => (X.stepClass h).comp (liftClass p)

@[simp] theorem liftClass_nil (c : Cell V E F) :
    X.liftClass (.nil : X.barycentric.EdgePath c c) = WordClass.id (X.anchor c) := rfl

@[simp] theorem liftClass_cons {a b c : Cell V E F} (h : X.barycentric.IsEdge a b)
    (p : X.barycentric.EdgePath b c) :
    X.liftClass (.cons h p) = (X.stepClass h).comp (X.liftClass p) := rfl

theorem liftClass_append {a b c : Cell V E F} (p : X.barycentric.EdgePath a b)
    (q : X.barycentric.EdgePath b c) :
    X.liftClass (p.append q) = (X.liftClass p).comp (X.liftClass q) := by
  induction p with
  | nil => exact (WordClass.id_comp _).symm
  | cons h p ih =>
    rw [EdgePath.cons_append, X.liftClass_cons, ih, X.liftClass_cons, WordClass.comp_assoc]

theorem liftClass_step {a b : Cell V E F} {p q : X.barycentric.EdgePath a b}
    (h : X.barycentric.EdgePathStep p q) : X.liftClass p = X.liftClass q := by
  cases h with
  | loop_del p ha q =>
    rw [X.liftClass_append, X.liftClass_cons, X.stepClass_loop, WordClass.id_comp, X.liftClass_append]
  | loop_ins p ha q =>
    rw [X.liftClass_append, X.liftClass_append, X.liftClass_cons, X.stepClass_loop, WordClass.id_comp]
  | triangle_contract p hab hbc hac ht q =>
    rw [X.liftClass_append, X.liftClass_append, X.liftClass_cons, X.liftClass_cons, X.liftClass_cons,
      ← WordClass.comp_assoc (X.stepClass hab), X.stepClass_triangle hab hbc hac ht]
  | triangle_expand p hab hbc hac ht q =>
    rw [X.liftClass_append, X.liftClass_append, X.liftClass_cons, X.liftClass_cons, X.liftClass_cons,
      ← WordClass.comp_assoc (X.stepClass hab), X.stepClass_triangle hab hbc hac ht]

theorem liftClass_homotopic {a b : Cell V E F} {p q : X.barycentric.EdgePath a b}
    (h : X.barycentric.EdgePathHomotopic p q) : X.liftClass p = X.liftClass q := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (X.liftClass_step hstep)

noncomputable def liftBaryClass {a b : Cell V E F} :
    X.barycentric.EdgePathClass a b → X.WordClass (X.anchor a) (X.anchor b) :=
  Quotient.lift X.liftClass (fun _ _ h => X.liftClass_homotopic h)


/-- Subdivision and lifting cancel on every actual dart. The two half
edges have the same actual edge identity, even for parallel edges. -/
theorem liftClass_dartPath (d : Dart E) :
    X.liftClass (X.dartPath d) = WordClass.ofDart (X := X) d := by
  let h₁ := X.flag_edge d.1 d.2
  let h₂ := (X.flag_edge d.1 (!d.2)).symm
  have ht₁ : X.flagGenerator {Cell.vertex (X.start d), Cell.edge d.1} :=
    Or.inr (Or.inl ⟨d.1,d.2,rfl⟩)
  have ht₂ : X.flagGenerator {Cell.vertex (X.finish d), Cell.edge d.1} :=
    Or.inr (Or.inl ⟨d.1,!d.2,rfl⟩)
  have hw₁ := (X.stepWord_fit h₁ _ ht₁ (by simp [start]) (by simp)).2.1 d.1 d.2 rfl
  have hw₂ := (X.stepWord_fit h₂ _ ht₂ (by simp) (by simp [finish,start,Dart.rev])).2.1 d.1 (!d.2) rfl
  have hu : X.Walk (X.start d) (X.anchor (.edge d.1)) (X.stepWord h₁) := X.stepWord_walk h₁
  have hv : X.Walk (X.anchor (.edge d.1)) (X.finish d) (X.stepWord h₂) := X.stepWord_walk h₂
  have hside : ∀ k ∈ X.stepWord h₁ ++ X.stepWord h₂, k.1 = d.1 := by
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact hw₁ k hk
    · exact hw₂ k hk
  have ha : X.IsEndpoint d.1 (X.start d) := ⟨d.2,rfl⟩
  have hb : X.IsEndpoint d.1 (X.finish d) := ⟨!d.2,rfl⟩
  have heq := (X.edge_walk_class d.1 (hu.append hv) hside ha hb).trans
    (X.edge_walk_class d.1 (Walk.single d) (by simp) ha hb).symm
  change (X.stepClass h₁).comp ((X.stepClass h₂).comp (WordClass.id _)) = _
  rw [WordClass.comp_id]
  exact heq

theorem liftClass_baryPath {a b : V} {w : List (Dart E)} (hw : X.Walk a b w) :
    X.liftClass (X.baryPath hw) = WordClass.mk hw := by
  induction hw with
  | nil =>
    rw [X.baryPath_nil, X.liftClass_nil]
    rfl
  | cons d hp ih =>
    change X.liftClass (X.baryPath ((Walk.single d).append hp)) =
      WordClass.mk ((Walk.single d).append hp)
    rw [X.baryPath_append (Walk.single d) hp, X.baryPath_single, X.liftClass_append, X.liftClass_dartPath, ih]
    rfl

/-- The actual triangular edge-loop group embeds in the barycentric
edge-path group, with the inverse induced by the carrier-respecting lift. -/
theorem baryLoopHom_injective (a : V) : Function.Injective (X.baryLoopHom a) := by
  intro u v huv
  induction u using Quotient.inductionOn with
  | _ u =>
    induction v using Quotient.inductionOn with
    | _ v =>
      change EdgePathClass.mk (X.baryPath u.2) = EdgePathClass.mk (X.baryPath v.2) at huv
      have h := congrArg X.liftBaryClass huv
      change X.liftClass (X.baryPath u.2) = X.liftClass (X.baryPath v.2) at h
      rw [X.liftClass_baryPath, X.liftClass_baryPath] at h
      exact Quotient.sound (WordClass.eq_of_mk u.2 v.2 h)

/-- The combinatorial edge-loop group of the regular triangular multigraph
is isomorphic to the topological fundamental group of its barycentric
realization. Both injectivity and surjectivity are established. -/
noncomputable def realizationLoopEquiv (a : V) :
    X.EdgeLoopClass a ≃* FundamentalGroup
      (AbstractSimplicialComplex.Realization X.barycentric)
      (AbstractSimplicialComplex.vertex X.barycentric (.vertex a)) :=
  MulEquiv.ofBijective (X.realizationLoopHom a)
    ⟨(X.barycentric.edgePathGroupMulEquivFundamentalGroup (.vertex a)).injective.comp
      (X.baryLoopHom_injective a), X.realizationLoopHom_surjective a⟩

/-- The faithful digon quotient induces a surjection between the actual
topological fundamental groups of the barycentrically realized cell
complexes, whenever the original vertex fibers are internally connected. -/
noncomputable def realizationQuotientHom {C : Type*} (cls : V → C) [LinearOrder C]
    [DecidableEq (X.FoldedEdge cls)] [DecidableEq (X.Trigon cls)] (a : V) :
    FundamentalGroup (AbstractSimplicialComplex.Realization X.barycentric)
      (AbstractSimplicialComplex.vertex X.barycentric (.vertex a)) →*
    FundamentalGroup (AbstractSimplicialComplex.Realization (X.digonQuotient cls).barycentric)
      (AbstractSimplicialComplex.vertex (X.digonQuotient cls).barycentric (.vertex (cls a))) :=
  ((X.digonQuotient cls).realizationLoopEquiv (cls a)).toMonoidHom.comp
    ((X.projectLoopHom cls a).comp (X.realizationLoopEquiv a).symm.toMonoidHom)

theorem realizationQuotientHom_surjective {C : Type*} (cls : V → C) [LinearOrder C]
    [DecidableEq (X.FoldedEdge cls)] [DecidableEq (X.Trigon cls)]
    (hc : X.ConnectedFibers cls) (a : V) :
    Function.Surjective (X.realizationQuotientHom cls a) :=
  ((X.digonQuotient cls).realizationLoopEquiv (cls a)).surjective.comp
    ((X.projectLoopHom_surjective cls hc a).comp (X.realizationLoopEquiv a).symm.surjective)

end TriComplex
end RandomThresholds
