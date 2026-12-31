import RandomThresholds.TopologySimpleCells
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
import TopComb.Nerve.Polyhedron
import TopComb.PolyhedralSpheres.LowDimensions

/-! Actual barycentric order-of-cells flags coincide with chains of
genuine simplicial faces after repairing edge and face simplicity. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical
open PreAbstractSimplicialComplex
open TauCeti.SetLike
variable {V E F : Type} (X : TriComplex V E F)

noncomputable def CellChain (s : Finset (Cell V E F)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, X.cellVertices a ⊆ X.cellVertices b ∨ X.cellVertices b ⊆ X.cellVertices a

theorem chain_subset_by_card {s : Finset (Cell V E F)} (h : X.CellChain s)
    {a b : Cell V E F} (ha : a ∈ s) (hb : b ∈ s)
    (hc : (X.cellVertices a).card ≤ (X.cellVertices b).card) :
    X.cellVertices a ⊆ X.cellVertices b := by
  rcases h a ha b hb with H|H
  · exact H
  · exact (Finset.eq_of_subset_of_card_le H hc).symm.subset

theorem chain_cells_eq_card (he : X.SimpleEdges) (hf : X.SimpleFaces)
    {s : Finset (Cell V E F)} (h : X.CellChain s)
    {a b : Cell V E F} (ha : a ∈ s) (hb : b ∈ s)
    (hc : (X.cellVertices a).card = (X.cellVertices b).card) :
    a = b :=
  X.cellVertices_injective he hf (Finset.Subset.antisymm
    (X.chain_subset_by_card h ha hb hc.le) (X.chain_subset_by_card h hb ha hc.ge))

theorem chain_vertex_edge_endpoint {s : Finset (Cell V E F)} (h : X.CellChain s)
    (v : V) (e : E) (hv : Cell.vertex v ∈ s) (he : Cell.edge e ∈ s) :
    ∃ b : Bool, X.endpoint e b = v := by
  have hs := X.chain_subset_by_card h hv he (by rw [X.cellVertices_card_vertex,X.cellVertices_card_edge]; decide)
  have H : v ∈ X.cellVertices (.edge e) := hs (by simp [cellVertices])
  simp only [cellVertices,Finset.mem_insert,Finset.mem_singleton] at H
  rcases H with H|H
  · exact ⟨false,H.symm⟩
  · exact ⟨true,H.symm⟩

theorem chain_edge_face_incidence (he : X.SimpleEdges) {s : Finset (Cell V E F)}
    (h : X.CellChain s) (e : E) (f : F) (hed : Cell.edge e ∈ s) (hf : Cell.face f ∈ s) :
    X.incident e f :=
  (X.cell_edge_subset_face_iff he e f).mp
    (X.chain_subset_by_card h hed hf (by rw [X.cellVertices_card_edge,X.cellVertices_card_face]; decide))

theorem chain_vertex_face_corner {s : Finset (Cell V E F)} (h : X.CellChain s)
    (v : V) (f : F) (hv : Cell.vertex v ∈ s) (hf : Cell.face f ∈ s) :
    ∃ i : Fin 3, X.corner f i = v := by
  have hs := X.chain_subset_by_card h hv hf (by rw [X.cellVertices_card_vertex,X.cellVertices_card_face]; decide)
  have H : v ∈ X.faceVertexSet f := hs (by simp [cellVertices])
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp H
  exact ⟨i,hi⟩

/-- Flag generators are actual chains of corresponding simplicial
faces. -/
theorem generator_chain {s : Finset (Cell V E F)} (hs : X.flagGenerator s) :
    X.CellChain s := by
  classical
  rcases hs with ⟨c,rfl⟩ | ⟨e,b,rfl⟩ | ⟨f,i,b,rfl⟩
  · intro a ha b hb
    have ha' := Finset.mem_singleton.mp ha
    have hb' := Finset.mem_singleton.mp hb
    subst a; subst b
    exact Or.inl (Finset.Subset.refl _)
  · have hve : X.cellVertices (.vertex (X.endpoint e b)) ⊆ X.cellVertices (.edge e) := by
      cases b <;> simp [cellVertices]
    intro a ha d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hd
    rcases ha with rfl|rfl <;> rcases hd with rfl|rfl
    · exact Or.inl (Finset.Subset.refl _)
    · exact Or.inl hve
    · exact Or.inr hve
    · exact Or.inl (Finset.Subset.refl _)
  · let e := (X.boundary f i).1
    let v := X.endpoint e b
    have hve : X.cellVertices (.vertex v) ⊆ X.cellVertices (.edge e) := by
      cases b <;> simp [cellVertices,v]
    have hef : X.cellVertices (.edge e) ⊆ X.cellVertices (.face f) := by
      change X.cellVertices (.edge (X.boundary f i).1) ⊆ X.faceVertexSet f
      rw [X.sideVertexSet]
      intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl <;> exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    have hvf := hve.trans hef
    intro a ha d hd
    change a ∈ ({Cell.vertex v,Cell.edge e,Cell.face f} : Finset (Cell V E F)) at ha
    change d ∈ ({Cell.vertex v,Cell.edge e,Cell.face f} : Finset (Cell V E F)) at hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hd
    rcases ha with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl
    all_goals first | exact Or.inl (Finset.Subset.refl _) | exact Or.inl hve | exact Or.inr hve |
      exact Or.inl hef | exact Or.inr hef | exact Or.inl hvf | exact Or.inr hvf

/-- Every nonempty chain of genuine simplicial cell vertex sets extends
to a literal vertex-edge-triangle flag (or a maximal isolated cell).
No arbitrary extra order labels are introduced. -/
theorem chain_extends_generator (he : X.SimpleEdges) (hf : X.SimpleFaces)
    (s : Finset (Cell V E F)) (hn : s.Nonempty) (h : X.CellChain s) :
    ∃ t, X.flagGenerator t ∧ s ⊆ t := by
  classical
  have hvuniq (v w : V) (hv : Cell.vertex v ∈ s) (hw : Cell.vertex w ∈ s) :
      v = w := Cell.vertex.inj (X.chain_cells_eq_card he hf h hv hw (by rw [X.cellVertices_card_vertex,X.cellVertices_card_vertex]))
  have heuniq (e d : E) (he' : Cell.edge e ∈ s) (hd : Cell.edge d ∈ s) :
      e = d := Cell.edge.inj (X.chain_cells_eq_card he hf h he' hd (by rw [X.cellVertices_card_edge,X.cellVertices_card_edge]))
  have hfuniq (f g : F) (hf' : Cell.face f ∈ s) (hg : Cell.face g ∈ s) :
      f = g := Cell.face.inj (X.chain_cells_eq_card he hf h hf' hg (by rw [X.cellVertices_card_face,X.cellVertices_card_face]))
  by_cases Hf : ∃ f : F, Cell.face f ∈ s
  · obtain ⟨f,hf'⟩ := Hf
    by_cases Hed : ∃ e : E, Cell.edge e ∈ s
    · obtain ⟨e,hed⟩ := Hed
      obtain ⟨i,hi⟩ := X.chain_edge_face_incidence he h e f hed hf'
      by_cases Hv : ∃ v : V, Cell.vertex v ∈ s
      · obtain ⟨v,hv⟩ := Hv
        obtain ⟨b,hb⟩ := X.chain_vertex_edge_endpoint h v e hv hed
        refine ⟨_,Or.inr (Or.inr ⟨f,i,b,rfl⟩),?_⟩
        intro c hc
        cases c with
        | vertex w => have H := hvuniq w v hc hv; subst w; rw [hi,hb]; simp
        | edge d => rw [heuniq d e hc hed,hi]; simp
        | face g => rw [hfuniq g f hc hf']; simp
      · refine ⟨_,Or.inr (Or.inr ⟨f,i,false,rfl⟩),?_⟩
        intro c hc
        cases c with
        | vertex v => exact (Hv ⟨v,hc⟩).elim
        | edge d => rw [heuniq d e hc hed,hi]; simp
        | face g => rw [hfuniq g f hc hf']; simp
    · by_cases Hv : ∃ v : V, Cell.vertex v ∈ s
      · obtain ⟨v,hv⟩ := Hv
        obtain ⟨i,hi⟩ := X.chain_vertex_face_corner h v f hv hf'
        let b := (X.boundary f i).2
        refine ⟨_,Or.inr (Or.inr ⟨f,i,b,rfl⟩),?_⟩
        intro c hc
        cases c with
        | vertex w => rw [hvuniq w v hc hv,← hi]; simp [b,corner,start]
        | edge d => exact (Hed ⟨d,hc⟩).elim
        | face g => rw [hfuniq g f hc hf']; simp
      · refine ⟨_,Or.inr (Or.inr ⟨f,0,false,rfl⟩),?_⟩
        intro c hc
        cases c with
        | vertex v => exact (Hv ⟨v,hc⟩).elim
        | edge d => exact (Hed ⟨d,hc⟩).elim
        | face g => rw [hfuniq g f hc hf']; simp
  · by_cases Hed : ∃ e : E, Cell.edge e ∈ s
    · obtain ⟨e,hed⟩ := Hed
      by_cases Hv : ∃ v : V, Cell.vertex v ∈ s
      · obtain ⟨v,hv⟩ := Hv
        obtain ⟨b,hb⟩ := X.chain_vertex_edge_endpoint h v e hv hed
        refine ⟨_,Or.inr (Or.inl ⟨e,b,rfl⟩),?_⟩
        intro c hc
        cases c with
        | vertex w => rw [hvuniq w v hc hv,hb]; simp
        | edge d => rw [heuniq d e hc hed]; simp
        | face g => exact (Hf ⟨g,hc⟩).elim
      · refine ⟨_,Or.inr (Or.inl ⟨e,false,rfl⟩),?_⟩
        intro c hc
        cases c with
        | vertex v => exact (Hv ⟨v,hc⟩).elim
        | edge d => rw [heuniq d e hc hed]; simp
        | face g => exact (Hf ⟨g,hc⟩).elim
    · obtain ⟨c,hc⟩ := hn
      cases c with
      | vertex v =>
        refine ⟨_,Or.inl ⟨.vertex v,rfl⟩,?_⟩
        intro c h'
        cases c with
        | vertex w => rw [hvuniq w v h' hc]; simp
        | edge d => exact (Hed ⟨d,h'⟩).elim
        | face g => exact (Hf ⟨g,h'⟩).elim
      | edge e => exact (Hed ⟨e,hc⟩).elim
      | face f => exact (Hf ⟨f,hc⟩).elim

/-- The actual cell flag complex is literally the barycentric
subdivision after the canonical cell-to-face relabeling. -/
theorem simple_barycentric_relabel (he : X.SimpleEdges) (hf : X.SimpleFaces) :
    (X.barycentric.toPreAbstractSimplicialComplex).map (X.simpleCellEquiv he hf) =
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision X.simplePrecomplex).toPreAbstractSimplicialComplex := by
  classical
  let e := X.simpleCellEquiv he hf
  ext u
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩ := mem_map_iff.mp h
    have hs' : s ∈ X.barycentric := hs
    obtain ⟨hn,t,ht,hsub⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp hs'
    change Finset.image e s ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision X.simplePrecomplex
    apply TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mpr
    refine ⟨hn.image _,?_⟩
    intro a ha b hb
    obtain ⟨a,hsa,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b,hsb,rfl⟩ := Finset.mem_image.mp hb
    exact X.generator_chain ht a (hsub hsa) b (hsub hsb)
  · intro h
    have h' : u ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision X.simplePrecomplex := h
    obtain ⟨hn,hchain⟩ := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp h'
    let s : Finset (Cell V E F) := u.image e.symm
    have H : s.image e = u := by
      ext a
      constructor
      · intro ha
        obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
        simpa using hc
      · intro ha
        exact Finset.mem_image.mpr ⟨e.symm a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,e.apply_symm_apply a⟩
    have hs : s.Nonempty := hn.image _
    have hc : X.CellChain s := by
      intro a ha b hb
      have ha' : e a ∈ u := H ▸ Finset.mem_image.mpr ⟨a,ha,rfl⟩
      have hb' : e b ∈ u := H ▸ Finset.mem_image.mpr ⟨b,hb,rfl⟩
      exact hchain _ ha' _ hb'
    obtain ⟨t,ht,hst⟩ := X.chain_extends_generator he hf s hs hc
    exact mem_map_iff.mpr ⟨s,TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mpr ⟨hs,t,ht,hst⟩,H⟩

/-- The actual unexpanded simple surface polyhedron is homeomorphic
to the actual barycentric cell complex; no extra vertices count toward
the rooted planar catalogue. -/
noncomputable def simple_polyhedron_homeomorph (he : X.SimpleEdges) (hf : X.SimpleFaces) :
    TopComb.Nerve.Poly X.barycentric.toPreAbstractSimplicialComplex ≃ₜ
      TopComb.Nerve.Poly X.simplePrecomplex :=
  let e := TopComb.Nerve.relabelHomeomorph X.barycentric.toPreAbstractSimplicialComplex
    (X.simpleCellEquiv he hf).toEmbedding
  e.trans ((TopComb.Nerve.congrHomeomorph (X.simple_barycentric_relabel he hf)).trans
    ((TopComb.Nerve.realizationHomeomorph (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      X.simplePrecomplex)).symm.trans ((AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph
      X.simpleComplex).trans (TopComb.Nerve.realizationHomeomorph X.simpleComplex))))

/-- Simplicity survives genuine vertex-link normalization. -/
theorem normalize_simple_edges (h : X.SimpleEdges) : X.normalize.SimpleEdges := by
  intro e d H
  apply h
  rcases H with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Or.inl ⟨congrArg X.normalProjection h1,congrArg X.normalProjection h2⟩
  · exact Or.inr ⟨congrArg X.normalProjection h1,congrArg X.normalProjection h2⟩

theorem normalize_faceVertexSet_projection (f : F) :
    (X.normalize.faceVertexSet f).image X.normalProjection = X.faceVertexSet f := by
  classical
  unfold faceVertexSet
  rw [Finset.image_image]
  rfl

theorem normalize_simple_faces (h : X.SimpleFaces) : X.normalize.SimpleFaces := by
  intro f g H
  apply h
  rw [← X.normalize_faceVertexSet_projection f,← X.normalize_faceVertexSet_projection g,H]

/-- A normalized simple closed surface of Euler characteristic two is
a genuine combinatorial sphere on its actual normalized vertices,
not on the much larger barycentric cell subdivision. -/
theorem normalized_simple_sphere [Fintype V] [Fintype E] [Fintype F]
    [Fintype X.NormalVertex] [DecidableEq X.NormalVertex]
    (hed : X.SimpleEdges) (hface : X.SimpleFaces)
    (hd : ∀ e : E, X.degree e = 2) (hc : X.DualConnected)
    (hχ : X.normalize.chi = 2) :
    X.normalize.simplePrecomplex.IsCombinatorialSphere 2 := by
  classical
  obtain ⟨s⟩ := X.normalized_sphere hd hc hχ
  obtain ⟨t⟩ := TopComb.TriangulatedSurfaces.nonempty_homeomorph_sphere
  let e := (X.normalize.simple_polyhedron_homeomorph
    (X.normalize_simple_edges hed) (X.normalize_simple_faces hface)).symm
  exact TopComb.isCombinatorialSphere_of_homeomorph_sphere_of_le_two (e.trans (s.trans t)) (by decide)

/-- The actual normalized vertex labels are a bijective relabeling
of the original vertices if every original link is already connected. -/
theorem simple_sphere_of_closed_normalized [Fintype V] [Fintype E] [Fintype F]
    [Fintype X.NormalVertex] [DecidableEq X.NormalVertex]
    (hed : X.SimpleEdges) (hface : X.SimpleFaces)
    (hd : ∀ e : E, X.degree e = 2) (hc : X.DualConnected)
    (hχ : X.chi = 2)
    (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v) :
    X.simplePrecomplex.IsCombinatorialSphere 2 := by
  classical
  let e := X.normalVertexEquiv hconn hv
  have H : Fintype.card X.NormalVertex = Fintype.card V := Fintype.card_congr e
  have hχ' : X.normalize.chi = 2 := by
    change (Fintype.card X.NormalVertex : ℤ) - Fintype.card E + Fintype.card F = 2
    rw [H]
    exact hχ
  have hs := X.normalized_simple_sphere hed hface hd hc hχ'
  have hmap : X.normalize.simplePrecomplex.map e = X.simplePrecomplex := by
    ext s
    constructor
    · rintro ⟨t,⟨c,rfl⟩,rfl⟩
      cases c with
      | vertex v => exact ⟨.vertex (e v),by simp [cellVertices]⟩
      | edge d =>
        exact ⟨.edge d,by simp only [cellVertices,Finset.image_insert,Finset.image_singleton]; rfl⟩
      | face f =>
        exact ⟨.face f,(X.normalize_faceVertexSet_projection f).symm⟩
    · rintro ⟨c,rfl⟩
      cases c with
      | vertex v => exact ⟨{e.symm v},⟨.vertex (e.symm v),rfl⟩,by simp [cellVertices]⟩
      | edge d =>
        exact ⟨X.normalize.cellVertices (.edge d),⟨.edge d,rfl⟩,by simp only [cellVertices,Finset.image_insert,Finset.image_singleton]; rfl⟩
      | face f => exact ⟨X.normalize.faceVertexSet f,⟨.face f,rfl⟩,X.normalize_faceVertexSet_projection f⟩
  rw [← hmap]
  exact hs.map e e.injective

end TriComplex
end RandomThresholds
