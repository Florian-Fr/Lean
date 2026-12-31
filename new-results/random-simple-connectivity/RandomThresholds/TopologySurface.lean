import RandomThresholds.TopologyInverse
import TopComb.TriangulatedSurfaces.Classification

/-! Closed triangular multigraphs with normalized links give genuine
triangulated surfaces after barycentric subdivision. -/

set_option linter.unusedSectionVars false

namespace RandomThresholds
namespace TriComplex

open PreAbstractSimplicialComplex TopComb.Pseudomanifold TopComb.TriangulatedSurfaces

variable {V E F : Type*} (X : TriComplex V E F)
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

def fullFlag (f : F) (i : Fin 3) (b : Bool) : Finset (Cell V E F) :=
  {.vertex (X.endpoint (X.boundary f i).1 b), .edge (X.boundary f i).1, .face f}

def edgeFlag (e : E) (b : Bool) : Finset (Cell V E F) :=
  {.vertex (X.endpoint e b), .edge e}

@[simp] theorem fullFlag_card (f : F) (i : Fin 3) (b : Bool) :
    (X.fullFlag f i b).card = 3 := by simp [fullFlag]

@[simp] theorem edgeFlag_card (e : E) (b : Bool) :
    (X.edgeFlag e b).card = 2 := by simp [edgeFlag]

theorem fullFlag_face (f : F) (i : Fin 3) (b : Bool) :
    X.fullFlag f i b ∈ X.barycentric :=
  X.flag_mem _ (Or.inr (Or.inr ⟨f,i,b,rfl⟩)) (by simp [fullFlag])

theorem fullFlag_injective : Function.Injective (fun x : F × Fin 3 × Bool =>
    X.fullFlag x.1 x.2.1 x.2.2) := by
  rintro ⟨f,i,b⟩ ⟨g,j,c⟩ h
  change X.fullFlag f i b = X.fullFlag g j c at h
  have hf : Cell.face f ∈ X.fullFlag g j c := h ▸ by simp [fullFlag]
  simp [fullFlag] at hf
  subst g
  have hi : Cell.edge (X.boundary f i).1 ∈ X.fullFlag f j c := h ▸ by simp [fullFlag]
  simp [fullFlag] at hi
  have hij := X.edge_inj f hi
  subst j
  have hb : Cell.vertex (X.endpoint (X.boundary f i).1 b) ∈ X.fullFlag f i c :=
    h ▸ by simp [fullFlag]
  simp [fullFlag] at hb
  have hbc := X.endpoint_injective _ hb
  subst c
  rfl

/-- If every edge and every vertex lies in a triangular face, then every
barycentric simplex is contained in a full cell flag. -/
theorem face_subset_fullFlag
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (s : Finset (Cell V E F)) (hs : s ∈ X.barycentric) :
    ∃ f i b, s ⊆ X.fullFlag f i b := by
  obtain ⟨_, t, ht, hst⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp hs
  rcases ht with ⟨c,rfl⟩ | ⟨e,b,rfl⟩ | ⟨f,i,b,rfl⟩
  · cases c with
    | vertex v =>
      obtain ⟨e,b,rfl⟩ := hv v
      obtain ⟨f,i,h⟩ := he e
      subst e
      exact ⟨f,i,b,hst.trans (by simp [fullFlag])⟩
    | edge e =>
      obtain ⟨f,i,h⟩ := he e
      subst e
      exact ⟨f,i,false,hst.trans (by simp [fullFlag])⟩
    | face f =>
      exact ⟨f,0,false,hst.trans (by simp [fullFlag])⟩
  · obtain ⟨f,i,h⟩ := he e
    subst e
    exact ⟨f,i,b,hst.trans (by simp [fullFlag])⟩
  · exact ⟨f,i,b,hst⟩

theorem barycentric_pure
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v) :
    X.barycentric.toPreAbstractSimplicialComplex.IsPure 2 := by
  apply isPure_iff.mpr
  intro s hs
  obtain ⟨f,i,b,hsub⟩ := X.face_subset_fullFlag he hv s hs
  exact ⟨_,X.fullFlag_face f i b,hsub,X.fullFlag_card f i b⟩

theorem fullFlag_of_card_three
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (s : Finset (Cell V E F)) (hs : s ∈ X.barycentric) (hc : s.card = 3) :
    ∃ f i b, s = X.fullFlag f i b := by
  obtain ⟨f,i,b,hsub⟩ := X.face_subset_fullFlag he hv s hs
  exact ⟨f,i,b,Finset.eq_of_subset_of_card_le hsub (by simp [hc])⟩

/-- The three possible types of genuine barycentric edges. -/
theorem edge_types
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (s : Finset (Cell V E F)) (hs : s ∈ X.barycentric) (hc : s.card = 2) :
    (∃ e b, s = X.edgeFlag e b) ∨
    (∃ f i, s = {.edge (X.boundary f i).1,.face f}) ∨
    (∃ f i, s = {.vertex (X.corner f i),.face f}) := by
  obtain ⟨f,i,b,hsub⟩ := X.face_subset_fullFlag he hv s hs
  have hne : s ≠ X.fullFlag f i b := by
    intro h
    rw [h, X.fullFlag_card] at hc
    omega
  obtain ⟨c,hc1,hc2⟩ : ∃ c ∈ X.fullFlag f i b, c ∉ s := by
    by_contra! hn
    exact hne (Finset.Subset.antisymm hsub hn)
  have hs' : s = (X.fullFlag f i b).erase c := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun a ha => Finset.mem_erase.mpr ⟨fun h => hc2 (h ▸ ha), hsub ha⟩
    · rw [Finset.card_erase_of_mem hc1, X.fullFlag_card, hc]
  simp only [fullFlag, Finset.mem_insert, Finset.mem_singleton] at hc1
  rcases hc1 with rfl | rfl | rfl
  · exact Or.inr (Or.inl ⟨f,i, by rw [hs']; simp [fullFlag]⟩)
  · obtain ⟨j,hj⟩ := X.corner_of_side f i b
    exact Or.inr (Or.inr ⟨f,j, by rw [hs']; ext a; cases a <;> simp [fullFlag,corner,hj]⟩)
  · exact Or.inl ⟨(X.boundary f i).1,b, by rw [hs']; ext a; cases a <;> simp [fullFlag,edgeFlag]⟩


variable (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
variable (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)

/-- Characterization of a genuine ridge lying in a full flag. -/
theorem edgeFlag_sub_fullFlag_iff (e : E) (b : Bool) (f : F) (i : Fin 3) (c : Bool) :
    X.edgeFlag e b ⊆ X.fullFlag f i c ↔ e = (X.boundary f i).1 ∧ b = c := by
  constructor
  · intro h
    have h1 := h (show Cell.edge e ∈ X.edgeFlag e b by simp [edgeFlag])
    have h2 := h (show Cell.vertex (X.endpoint e b) ∈ X.edgeFlag e b by simp [edgeFlag])
    simp [fullFlag] at h1 h2
    subst e
    exact ⟨rfl,X.endpoint_injective _ h2⟩
  · rintro ⟨rfl,rfl⟩
    simp [edgeFlag,fullFlag]

theorem edgeFace_sub_fullFlag_iff (f : F) (i : Fin 3) (g : F) (j : Fin 3) (b : Bool) :
    ({Cell.edge (X.boundary f i).1, Cell.face f} : Finset (Cell V E F)) ⊆ X.fullFlag g j b ↔
      f = g ∧ (X.boundary f i).1 = (X.boundary g j).1 := by
  constructor
  · intro h
    have h1 := h (show Cell.face f ∈ ({Cell.edge (X.boundary f i).1, Cell.face f} : Finset (Cell V E F)) by simp)
    have h2 := h (show Cell.edge (X.boundary f i).1 ∈ ({Cell.edge (X.boundary f i).1, Cell.face f} : Finset (Cell V E F)) by simp)
    simpa [fullFlag] using And.intro h1 h2
  · rintro ⟨rfl,h⟩
    rw [h]
    simp [fullFlag]

theorem vertexFace_sub_fullFlag_iff (f : F) (v : V) (g : F) (j : Fin 3) (b : Bool) :
    ({Cell.vertex v, Cell.face f} : Finset (Cell V E F)) ⊆ X.fullFlag g j b ↔
      f = g ∧ v = X.endpoint (X.boundary g j).1 b := by
  constructor
  · intro h
    have h1 := h (show Cell.face f ∈ ({Cell.vertex v, Cell.face f} : Finset (Cell V E F)) by simp)
    have h2 := h (show Cell.vertex v ∈ ({Cell.vertex v, Cell.face f} : Finset (Cell V E F)) by simp)
    simpa [fullFlag] using And.intro h1 h2
  · rintro ⟨rfl,rfl⟩
    simp [fullFlag]

include he hv in
/-- Ridges of the original-edge/vertex type are incident to one full flag
for each actual original face incident to the edge. -/
theorem encard_vertexEdge_ridge [Fintype F]
    (hdeg : ∀ e : E, X.degree e = 2) (e : E) (b : Bool) :
    (X.barycentric.toPreAbstractSimplicialComplex.incidentFacets 2 (X.edgeFlag e b)).encard = 2 := by
  classical
  obtain ⟨f,g,hfg,hset⟩ := Finset.card_eq_two.mp (hdeg e)
  have hfi : X.incident e f := by
    have hh : f ∈ Finset.univ.filter (fun a => X.incident e a) := by rw [hset]; simp
    exact (Finset.mem_filter.mp hh).2
  have hgi : X.incident e g := by
    have hh : g ∈ Finset.univ.filter (fun a => X.incident e a) := by rw [hset]; simp
    exact (Finset.mem_filter.mp hh).2
  obtain ⟨i,hi⟩ := hfi
  obtain ⟨j,hj⟩ := hgi
  have heq : X.barycentric.toPreAbstractSimplicialComplex.incidentFacets 2 (X.edgeFlag e b) =
      {X.fullFlag f i b, X.fullFlag g j b} := by
    ext s
    rw [mem_incidentFacets_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs,hsub,hc⟩
      obtain ⟨a,k,c,rfl⟩ := X.fullFlag_of_card_three he hv s hs hc
      obtain ⟨heq,hbc⟩ := (X.edgeFlag_sub_fullFlag_iff e b a k c).mp hsub
      subst c
      have hh : a ∈ Finset.univ.filter (fun a => X.incident e a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a,⟨k,heq.symm⟩⟩
      rw [hset] at hh
      simp at hh
      rcases hh with hfa | hga
      · subst a
        left
        have hk := X.edge_inj f (heq.symm.trans hi.symm)
        subst k
        rfl
      · subst a
        right
        have hk := X.edge_inj g (heq.symm.trans hj.symm)
        subst k
        rfl
    · rintro (rfl | rfl)
      · exact ⟨X.fullFlag_face _ _ _, (X.edgeFlag_sub_fullFlag_iff e b f i b).mpr ⟨hi.symm,rfl⟩, X.fullFlag_card _ _ _⟩
      · exact ⟨X.fullFlag_face _ _ _, (X.edgeFlag_sub_fullFlag_iff e b g j b).mpr ⟨hj.symm,rfl⟩, X.fullFlag_card _ _ _⟩
  rw [heq, Set.encard_pair]
  intro h
  have h' := X.fullFlag_injective (a₁ := (f,i,b)) (a₂ := (g,j,b)) h
  exact hfg (congrArg Prod.fst h')

include he hv in
theorem encard_edgeFace_ridge (f : F) (i : Fin 3) :
    (X.barycentric.toPreAbstractSimplicialComplex.incidentFacets 2
      {Cell.edge (X.boundary f i).1, Cell.face f}).encard = 2 := by
  classical
  have heq : X.barycentric.toPreAbstractSimplicialComplex.incidentFacets 2
      {Cell.edge (X.boundary f i).1, Cell.face f} =
      {X.fullFlag f i false,X.fullFlag f i true} := by
    ext s
    rw [mem_incidentFacets_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs,hsub,hc⟩
      obtain ⟨g,j,b,rfl⟩ := X.fullFlag_of_card_three he hv s hs hc
      obtain ⟨rfl,hij⟩ := (X.edgeFace_sub_fullFlag_iff f i g j b).mp hsub
      have h := X.edge_inj f hij
      subst j
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨X.fullFlag_face _ _ _,(X.edgeFace_sub_fullFlag_iff f i f i false).mpr ⟨rfl,rfl⟩,X.fullFlag_card _ _ _⟩
      · exact ⟨X.fullFlag_face _ _ _,(X.edgeFace_sub_fullFlag_iff f i f i true).mpr ⟨rfl,rfl⟩,X.fullFlag_card _ _ _⟩
  rw [heq,Set.encard_pair]
  intro h
  have h' := X.fullFlag_injective (a₁ := (f,i,false)) (a₂ := (f,i,true)) h
  have h'' := congrArg (fun x : F × Fin 3 × Bool => x.2.2) h'
  cases h''


include he hv in
/-- Corner/face ridges are incident to exactly the two actual sides that
meet at that corner (regardless of global orientation). -/
theorem encard_vertexFace_ridge (f : F) (i : Fin 3) :
    (X.barycentric.toPreAbstractSimplicialComplex.incidentFacets 2
      {Cell.vertex (X.corner f i),Cell.face f}).encard = 2 := by
  classical
  have hprev : X.endpoint (X.boundary f (i-1)).1 (!(X.boundary f (i-1)).2) = X.corner f i := by
    have h := X.corner_finish f (i-1)
    rw [sub_add_cancel] at h
    exact h
  have heq : X.barycentric.toPreAbstractSimplicialComplex.incidentFacets 2
      {Cell.vertex (X.corner f i),Cell.face f} =
      {X.fullFlag f i (X.boundary f i).2,
        X.fullFlag f (i-1) (!(X.boundary f (i-1)).2)} := by
    ext s
    rw [mem_incidentFacets_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs,hsub,hc⟩
      obtain ⟨g,j,b,rfl⟩ := X.fullFlag_of_card_three he hv s hs hc
      obtain ⟨rfl,hv⟩ := (X.vertexFace_sub_fullFlag_iff f (X.corner f i) g j b).mp hsub
      by_cases hb : b = (X.boundary f j).2
      · subst b
        have hij := X.corner_injective f hv
        subst j
        exact Or.inl rfl
      · have hb' : b = !(X.boundary f j).2 := by
          cases b <;> cases hx : (X.boundary f j).2 <;> simp_all
        subst b
        have hij : i = j + 1 := X.corner_injective f (hv.trans (X.corner_finish f j))
        have hj : j = i - 1 := by rw [hij,add_sub_cancel_right]
        subst j
        exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨X.fullFlag_face _ _ _,
          (X.vertexFace_sub_fullFlag_iff f (X.corner f i) f i _).mpr ⟨rfl,rfl⟩, X.fullFlag_card _ _ _⟩
      · exact ⟨X.fullFlag_face _ _ _,
          (X.vertexFace_sub_fullFlag_iff f (X.corner f i) f (i-1) _).mpr ⟨rfl,hprev.symm⟩, X.fullFlag_card _ _ _⟩
  rw [heq, Set.encard_pair]
  intro h
  have h' := X.fullFlag_injective (a₁ := (f,i,(X.boundary f i).2))
    (a₂ := (f,i-1,!(X.boundary f (i-1)).2)) h
  have hi := congrArg (fun x : F×Fin 3×Bool => x.2.1) h'
  have hne : ∀ i : Fin 3, i ≠ i-1 := by decide
  exact hne i hi

include he hv in
/-- The actual barycentric subdivision of a pure degree-two triangular
multigraph is a closed weak two-dimensional pseudomanifold. -/
theorem barycentric_closedWeak [Fintype F] (hd : ∀ e : E, X.degree e = 2) :
    X.barycentric.toPreAbstractSimplicialComplex.IsClosedWeakPseudomanifold 2 := by
  apply isClosedWeakPseudomanifold_iff_encard.mpr
  refine ⟨X.barycentric_pure he hv,?_⟩
  intro s hs
  obtain ⟨hmem,hcard⟩ := isRidge_iff.mp hs
  rcases X.edge_types he hv s hmem hcard with ⟨e,b,rfl⟩ | ⟨f,i,rfl⟩ | ⟨f,i,rfl⟩
  · exact X.encard_vertexEdge_ridge he hv hd e b
  · exact X.encard_edgeFace_ridge he hv f i
  · exact X.encard_vertexFace_ridge he hv f i


abbrev baryLink (c : Cell V E F) :=
  link X.barycentric.toPreAbstractSimplicialComplex {c}

abbrev LinkReach (c a b : Cell V E F) :=
  Relation.ReflTransGen (fun x y => ({x,y} : Finset (Cell V E F)) ∈ X.baryLink c) a b

theorem LinkReach.symm {a b c : Cell V E F} (h : X.LinkReach c a b) :
    X.LinkReach c b a := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih =>
    exact (Relation.ReflTransGen.single (by rwa [Finset.pair_comm])).trans ih

theorem link_pair_singleton {c a b : Cell V E F}
    (h : ({a,b} : Finset (Cell V E F)) ∈ X.baryLink c) :
    ({a} : Finset (Cell V E F)) ∈ X.baryLink c :=
  (X.baryLink c).isRelLowerSet_faces h |>.2 (by simp) (by simp)

theorem link_vertex_at_edgeFace (f : F) (i : Fin 3) (b : Bool) :
    ({Cell.edge (X.boundary f i).1, Cell.face f} : Finset (Cell V E F)) ∈
      X.baryLink (.vertex (X.endpoint (X.boundary f i).1 b)) := by
  apply (mem_link_singleton (by simp)).mpr
  exact ⟨by simp,X.fullFlag_face f i b⟩

theorem link_edge_at_vertexFace (f : F) (i : Fin 3) (b : Bool) :
    ({Cell.vertex (X.endpoint (X.boundary f i).1 b), Cell.face f} : Finset (Cell V E F)) ∈
      X.baryLink (.edge (X.boundary f i).1) := by
  apply (mem_link_singleton (by simp)).mpr
  refine ⟨by simp, ?_⟩
  have h : X.fullFlag f i b ∈ X.barycentric.toPreAbstractSimplicialComplex := X.fullFlag_face f i b
  exact (by convert h using 1 ; ext a ; simp [fullFlag,or_comm,or_left_comm,or_assoc])

theorem link_face_at_vertexEdge (f : F) (i : Fin 3) (b : Bool) :
    ({Cell.vertex (X.endpoint (X.boundary f i).1 b), Cell.edge (X.boundary f i).1} : Finset (Cell V E F)) ∈
      X.baryLink (.face f) := by
  apply (mem_link_singleton (by simp)).mpr
  refine ⟨by simp, ?_⟩
  have h : X.fullFlag f i b ∈ X.barycentric.toPreAbstractSimplicialComplex := X.fullFlag_face f i b
  exact (by convert h using 1 ; ext a ; simp [fullFlag,or_comm,or_assoc])

include he hv in
/-- Each simplex-link vertex is found in an actual full flag with the
specified central cell. -/
theorem link_vertex_fullFlag (c d : Cell V E F)
    (h : ({d} : Finset (Cell V E F)) ∈ X.baryLink c) :
    d ≠ c ∧ ∃ f i b, c ∈ X.fullFlag f i b ∧ d ∈ X.fullFlag f i b := by
  obtain ⟨hne,hmem⟩ := (mem_link_singleton (by simp)).mp h
  obtain ⟨f,i,b,hs⟩ := X.face_subset_fullFlag he hv {c,d} hmem
  exact ⟨by simpa [ne_comm] using hne, f,i,b,hs (by simp), hs (by simp)⟩

/-- In the link of a face center, traversing an actual side can be
subdivided into two edges of that link. -/
theorem link_face_dart (f : F) (d : Dart E) (hd : ∃ i, d.1 = (X.boundary f i).1) :
    X.LinkReach (.face f) (.vertex (X.start d)) (.vertex (X.finish d)) := by
  obtain ⟨i,hi⟩ := hd
  rcases d with ⟨e,b⟩
  change e = (X.boundary f i).1 at hi
  subst e
  have h1 : X.LinkReach (.face f) (.vertex (X.endpoint (X.boundary f i).1 b))
      (.edge (X.boundary f i).1) := Relation.ReflTransGen.single (X.link_face_at_vertexEdge f i b)
  have h2 : X.LinkReach (.face f) (.edge (X.boundary f i).1)
      (.vertex (X.endpoint (X.boundary f i).1 (!b))) :=
    Relation.ReflTransGen.single (by rw [Finset.pair_comm]; exact X.link_face_at_vertexEdge f i (!b))
  exact h1.trans h2

theorem link_face_walk (f : F) {a b : V} {w : List (Dart E)} (hw : X.Walk a b w)
    (hs : ∀ d ∈ w, ∃ i, d.1 = (X.boundary f i).1) :
    X.LinkReach (.face f) (.vertex a) (.vertex b) := by
  induction hw with
  | nil => exact .refl
  | cons d hp ih =>
    exact (X.link_face_dart f d (hs d (by simp))).trans
      (ih (fun a ha => hs a (List.mem_cons_of_mem _ ha)))

include he hv in
/-- The face-center link is connected using the actual corner circuit. -/
theorem faceCenter_link_connected (f : F) :
    IsConnectedComplex (X.baryLink (.face f)) := by
  let a : Cell V E F := .vertex (X.corner f 0)
  have ha : ({a} : Finset (Cell V E F)) ∈ X.baryLink (.face f) :=
    X.link_pair_singleton (X.link_face_at_vertexEdge f 0 (X.boundary f 0).2)
  have hreach (d : Cell V E F) (hd : ({d} : Finset (Cell V E F)) ∈ X.baryLink (.face f)) :
      X.LinkReach (.face f) a d := by
    obtain ⟨hne,g,i,b,hf,hdf⟩ := X.link_vertex_fullFlag he hv (.face f) d hd
    simp [fullFlag] at hf
    subst g
    simp only [fullFlag, Finset.mem_insert, Finset.mem_singleton] at hdf
    rcases hdf with rfl | rfl | rfl
    · obtain ⟨j,hj⟩ := X.corner_of_side f i b
      obtain ⟨w,hw,hs⟩ := X.corner_walk f 0 j
      rw [hj]
      exact X.link_face_walk f hw hs
    · obtain ⟨w,hw,hs⟩ := X.corner_walk f 0 i
      exact (X.link_face_walk f hw hs).trans
        (Relation.ReflTransGen.single (X.link_face_at_vertexEdge f i (X.boundary f i).2))
    · exact (hne rfl).elim
  exact ⟨⟨a,ha⟩,fun x y hx hy => (LinkReach.symm X (hreach x hx)).trans (hreach y hy)⟩

include he hv in
/-- The edge-center link is connected: any incident face center joins
both endpoint vertices, and at least one such face exists. -/
theorem edgeCenter_link_connected (e : E) :
    IsConnectedComplex (X.baryLink (.edge e)) := by
  obtain ⟨f,i,hi⟩ := he e
  let a : Cell V E F := .vertex (X.endpoint e false)
  have hpair (b : Bool) :
      ({Cell.vertex (X.endpoint e b),Cell.face f} : Finset (Cell V E F)) ∈ X.baryLink (.edge e) := by
    rw [← hi]
    exact X.link_edge_at_vertexFace f i b
  have ha : ({a} : Finset (Cell V E F)) ∈ X.baryLink (.edge e) := X.link_pair_singleton (hpair false)
  have hreach (d : Cell V E F) (hd : ({d} : Finset (Cell V E F)) ∈ X.baryLink (.edge e)) :
      X.LinkReach (.edge e) a d := by
    obtain ⟨hne,g,j,b,he',hd'⟩ := X.link_vertex_fullFlag he hv (.edge e) d hd
    simp [fullFlag] at he'
    simp only [fullFlag, Finset.mem_insert, Finset.mem_singleton] at hd'
    rcases hd' with rfl | rfl | rfl
    · rw [← he']
      cases b
      · exact .refl
      · have h1 : X.LinkReach (.edge e) (.vertex (X.endpoint e false)) (.face f) :=
          Relation.ReflTransGen.single (hpair false)
        have h2 : X.LinkReach (.edge e) (.face f) (.vertex (X.endpoint e true)) :=
          Relation.ReflTransGen.single (by rw [Finset.pair_comm]; exact hpair true)
        exact h1.trans h2
    · exact (hne (congrArg Cell.edge he'.symm)).elim
    · apply Relation.ReflTransGen.single
      change ({Cell.vertex (X.endpoint e false),Cell.face g} : Finset (Cell V E F)) ∈ X.baryLink (.edge e)
      rw [he']
      exact X.link_edge_at_vertexFace g j false
  exact ⟨⟨a,ha⟩,fun x y hx hy => (LinkReach.symm X (hreach x hx)).trans (hreach y hy)⟩


section Normalize
variable [DecidableEq X.NormalVertex]

theorem normalize_start_eq_iff (d e : Dart E) :
    X.normalize.start d = X.normalize.start e ↔ X.linkSetoid.r d e := by
  rcases d with ⟨d,b⟩
  rcases e with ⟨e,c⟩
  exact ⟨Quotient.exact,Quotient.sound⟩

/-- A link adjacency between two original edge germs gives a two-step
path in the link of their normalized barycentric vertex. -/
theorem normalized_linkAdj_reach {d e : Dart E} (h : X.linkAdj d e) :
    X.normalize.LinkReach (.vertex (X.normalize.start d)) (.edge d.1) (.edge e.1) := by
  obtain ⟨f,i,rfl,rfl⟩ := h
  have h1 : X.normalize.LinkReach
      (.vertex (X.normalize.start ((X.boundary f i).rev)))
      (.edge (X.boundary f i).1) (.face f) :=
    Relation.ReflTransGen.single (X.normalize.link_vertex_at_edgeFace f i (!(X.boundary f i).2))
  have h2 : X.normalize.LinkReach
      (.vertex (X.normalize.start (X.boundary f (i+1))))
      (.face f) (.edge (X.boundary f (i+1)).1) :=
    Relation.ReflTransGen.single (by
      rw [Finset.pair_comm]
      exact X.normalize.link_vertex_at_edgeFace f (i+1) (X.boundary f (i+1)).2)
  have he : X.normalize.start ((X.boundary f i).rev) =
      X.normalize.start (X.boundary f (i+1)) := X.normalize.cyclic f i
  rw [← he] at h2
  exact h1.trans h2

/-- Vertex normalization was defined by precisely the equivalence
generated by these link adjacencies. -/
theorem normalized_linkEqv_reach {d e : Dart E} (h : X.linkSetoid.r d e) :
    X.normalize.LinkReach (.vertex (X.normalize.start d)) (.edge d.1) (.edge e.1) := by
  induction h with
  | rel d e h => exact X.normalized_linkAdj_reach h
  | refl d => exact .refl
  | symm d e h ih =>
    have he := (X.normalize_start_eq_iff d e).mpr h
    rw [he] at ih
    exact LinkReach.symm X.normalize ih
  | trans d e k h₁ h₂ ih₁ ih₂ =>
    have he := (X.normalize_start_eq_iff d e).mpr h₁
    rw [← he] at ih₂
    exact ih₁.trans ih₂

theorem normalize_every_vertex_has_edge (v : X.NormalVertex) :
    ∃ e b, X.normalize.endpoint e b = v := by
  obtain ⟨⟨e,b⟩,rfl⟩ := Quotient.exists_rep v
  exact ⟨e,b,rfl⟩

include he in
/-- Genuine link normalization makes the link of every original-vertex
barycentric node connected. No arbitrary splitting or identification
of parallel edge germs is used. -/
theorem normalized_vertex_link_connected (v : X.NormalVertex) :
    IsConnectedComplex (X.normalize.baryLink (.vertex v)) := by
  obtain ⟨d,hd⟩ := Quotient.exists_rep v
  have hd' : X.normalize.start d = v := hd
  let a : Cell X.NormalVertex E F := .edge d.1
  have ha : ({a} : Finset (Cell X.NormalVertex E F)) ∈ X.normalize.baryLink (.vertex v) := by
    apply (mem_link_singleton (by simp)).mpr
    have hh := X.normalize.flag_edge d.1 d.2
    obtain ⟨s,hs,hv',he'⟩ := hh
    refine ⟨by simp [a],?_⟩
    apply (X.normalize.barycentric.toPreAbstractSimplicialComplex.isRelLowerSet_faces hs).2
    · change insert (.vertex v) {a} ⊆ s
      rw [← hd']
      exact Finset.insert_subset_iff.mpr ⟨hv',Finset.singleton_subset_iff.mpr he'⟩
    · simp
  have hreach (u : Cell X.NormalVertex E F)
      (hu : ({u} : Finset (Cell X.NormalVertex E F)) ∈ X.normalize.baryLink (.vertex v)) :
      X.normalize.LinkReach (.vertex v) a u := by
    obtain ⟨hne,f,i,b,hv',hu'⟩ := X.normalize.link_vertex_fullFlag
      (fun e => he e) X.normalize_every_vertex_has_edge (.vertex v) u hu
    simp [fullFlag] at hv'
    have hq : X.normalize.start ((X.boundary f i).1,b) = v := hv'.symm
    have hde : X.linkSetoid.r d ((X.boundary f i).1,b) :=
      (X.normalize_start_eq_iff _ _).mp (hd'.trans hq.symm)
    have hh := X.normalized_linkEqv_reach hde
    rw [hd'] at hh
    simp only [fullFlag,Finset.mem_insert,Finset.mem_singleton] at hu'
    rcases hu' with rfl | rfl | rfl
    · exact (hne (congrArg Cell.vertex hv'.symm)).elim
    · exact hh
    · have hh' : X.normalize.LinkReach (.vertex v) (.edge (X.boundary f i).1) (.face f) := by
        rw [← hq]
        exact Relation.ReflTransGen.single (X.normalize.link_vertex_at_edgeFace f i b)
      exact hh.trans hh'
  exact ⟨⟨a,ha⟩,fun x y hx hy => (LinkReach.symm X.normalize (hreach x hx)).trans (hreach y hy)⟩

/-- A finite closed degree-two triangular multigraph, after genuine
vertex-link normalization, has a triangulated closed surface as its
barycentric subdivision. -/
theorem normalized_isTriangulatedSurface [Fintype E] [Fintype F] [Finite X.NormalVertex]
    (hd : ∀ e : E, X.degree e = 2) :
    IsTriangulatedSurface X.normalize.barycentric.toPreAbstractSimplicialComplex := by
  classical
  have he' (e : E) : ∃ f i, (X.boundary f i).1 = e := by
    by_contra hh
    have hzero : X.degree e = 0 := by
      unfold degree
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hf).2
      exact hh ⟨f,i,hi⟩
    have hh' := hd e
    omega
  have hfin : Finite (Cell X.NormalVertex E F) := by
    have hinj : Function.Injective (fun c : Cell X.NormalVertex E F =>
        match c with
        | .vertex v => (Sum.inl v : X.NormalVertex ⊕ E ⊕ F)
        | .edge e => Sum.inr (Sum.inl e)
        | .face f => Sum.inr (Sum.inr f)) := by
      intro a b h
      cases a <;> cases b <;> simp_all
    exact Finite.of_injective _ hinj
  refine isTriangulatedSurface_iff.mpr ⟨Set.toFinite _, ?_, ?_⟩
  · exact X.normalize.barycentric_closedWeak (fun e => he' e)
      X.normalize_every_vertex_has_edge (fun e => by
        change X.degree e = 2
        exact hd e)
  · intro v _
    cases v with
    | vertex v => exact X.normalized_vertex_link_connected he' v
    | edge e => exact X.normalize.edgeCenter_link_connected (fun e => he' e) X.normalize_every_vertex_has_edge e
    | face f => exact X.normalize.faceCenter_link_connected (fun e => he' e) X.normalize_every_vertex_has_edge f

end Normalize
end TriComplex
end RandomThresholds
