import RandomThresholds.LocalGlobalCapPath
import RandomThresholds.TopologyInverse

/-! Naturality of genuine disk boundary projection and the standard
actual barycentric-to-triangular-cell word-groupoid projection. -/
namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex RandomThresholds.TriComplex
noncomputable section

theorem edgeWord_map {ι κ : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    {f : ι → κ} (hf : IsSimplicialVertexMap K L f) {a b : ι} (p : K.EdgePath a b) :
    edgeWord (hf.edgePath p)=(edgeWord p).map f := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [IsSimplicialVertexMap.edgePath,ih]

namespace WeakDrawnDisk
variable {ι : Type*} {K : AbstractSimplicialComplex ι} {b : ℕ} {γ : WeakDrawnCircle K b}
  (d : WeakDrawnDisk γ)

theorem mapped_boundaryWord : (d.domain.boundaryCircle.word.map d.vertexMap)=γ.word := by
  unfold WeakDrawnCircle.word
  rw [List.map_ofFn]
  congr 1
  funext i
  exact d.boundary_agrees i

theorem mapped_boundaryLoop :
    cast (congrArg (fun v => K.EdgePath v v) (d.boundary_agrees 0))
      (d.simplicial.edgePath d.domain.boundaryCircle.edgeLoop)=γ.edgeLoop := by
  apply edgePath_eq_of_fullEdgeWord
  have hcast : ∀ (a b : ι) (h : a=b) (p : K.EdgePath a a),
      edgeWord (cast (congrArg (fun v => K.EdgePath v v) h) p)=edgeWord p := by
    intro a b h p
    subst b
    rfl
  rw [fullEdgeWord,hcast _ _ (d.boundary_agrees 0)]
  have hw := edgeWord_map d.simplicial d.domain.boundaryCircle.edgeLoop
  rw [d.domain.boundaryCircle.edgeLoop_word,d.mapped_boundaryWord] at hw
  change edgeWord (d.simplicial.edgePath d.domain.boundaryCircle.edgeLoop)++[γ.vertex 0]=edgeWord γ.edgeLoop++[γ.vertex 0]
  exact congrArg (fun l => l++[γ.vertex 0]) (hw.trans γ.edgeLoop_word.symm)

include d in
/-- Every genuine weak drawn disk has genuinely null target boundary,
including degenerate image paths. -/
theorem boundary_null : EdgePathGroup.mk γ.edgeLoop=1 := by
  have h := DiskDomain.edgeLoop_null d.domain d.domain.boundaryCircle
  have h' := congrArg d.simplicial.edgePathClass h
  change EdgePathGroup.mk (d.simplicial.edgePath d.domain.boundaryCircle.edgeLoop)=1 at h'
  have hc : ∀ (a b : ι) (h : a=b) (p : K.EdgePath a a),
      EdgePathGroup.mk (cast (congrArg (fun v => K.EdgePath v v) h) p)=1 ↔ EdgePathGroup.mk p=1 := by
    intro a b h p
    subst b
    rfl
  exact (hc _ _ (d.boundary_agrees 0) _).mpr h' |> (d.mapped_boundaryLoop ▸ ·)

include d in
theorem boundary_projection_null {V E F : Type*} {X : TriComplex V E F} (P : WordProjection K X) :
    P.path γ.edgeLoop=WordClass.id (P.vertex (γ.vertex 0)) := P.path_null _ d.boundary_null

end WeakDrawnDisk

/-- The existing actual barycentric inverse class map viewed as an
instance of the generic path projection used for cap extension. -/
def baryWordProjection {V E F : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (X : TriComplex V E F) : WordProjection X.barycentric X where
  vertex := X.anchor
  edge := X.stepClass
  loop := X.stepClass_loop
  triangle := X.stepClass_triangle

theorem baryWordProjection_path {V E F : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (X : TriComplex V E F) {a b : Cell V E F} (p : X.barycentric.EdgePath a b) :
    (baryWordProjection X).path p=X.liftClass p := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rw [WordProjection.path_cons,X.liftClass_cons,ih]
    rfl

/-- Actual groupoid projection of all bounded null-loop attachments
over an actual triangular-cell model. -/
def actualCapProjection {V E F : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (X : TriComplex V E F) (r : ℕ) :
    WordProjection (multiCapComplex (shortNullCap (K:=X.barycentric) r)) X :=
  extendWordProjection _ (baryWordProjection X)
    (fun c => (baryWordProjection X).path_null _ c.property.2)

theorem actualCapProjection_path {V E F : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (X : TriComplex V E F) (r : ℕ) {a b : MultiCapVertex (shortNullCap (K:=X.barycentric) r)}
    (p : (multiCapComplex (shortNullCap (K:=X.barycentric) r)).EdgePath a b) :
    (actualCapProjection X r).path p=X.liftClass (capPath _ p) := by
  rw [← baryWordProjection_path]
  exact (capPath_class _ (baryWordProjection X) _ p).symm

theorem capPath_base {ι : Type*} {K : AbstractSimplicialComplex ι} (S : CapIndex K → Prop)
    {a b : ι} (p : K.EdgePath a b) :
    capPath S ((multiCap_base_simplicial S).edgePath p)=p := by
  induction p with
  | nil => rfl
  | @cons a b c h p ih =>
    change (capEdgePath S ((multiCap_base_simplicial S).isEdge h)).append
      (capPath S ((multiCap_base_simplicial S).edgePath p))=.cons h p
    rw [ih]
    rfl


theorem WordDrawing.null_loop {ι : Type*} {K : AbstractSimplicialComplex ι} {a : ι}
    (p : K.EdgePath a a) {A : ℕ} (h : WordDrawing K (edgeWord p) A) :
    EdgePathGroup.mk p=1 := by
  have hl := h.length_ge
  rw [edgeWord_length] at hl
  let γ := circleOfLoop p hl
  have h' : WordDrawing K γ.word A := by rwa [circleOfLoop_word]
  obtain ⟨d,_⟩ := (γ.wordDrawing_iff A).mp h'
  have hn := d.boundary_null
  have hz : γ.vertex 0=a := circleOfLoop_vertex_zero p hl
  have he : cast (congrArg (fun a => K.EdgePath a a) hz) γ.edgeLoop=p := by
    apply edgePath_eq_of_fullEdgeWord
    have hword : ∀ (u v : ι) (h : u=v) (q : K.EdgePath u u),
        edgeWord (cast (congrArg (fun a => K.EdgePath a a) h) q)=edgeWord q := by
      intro u v h q
      subst v
      rfl
    rw [fullEdgeWord,hword _ _ hz,γ.edgeLoop_word,circleOfLoop_word]
    rfl
  have hc : ∀ (u v : ι) (h : u=v) (q : K.EdgePath u u),
      EdgePathGroup.mk (cast (congrArg (fun a => K.EdgePath a a) h) q)=1 ↔ EdgePathGroup.mk q=1 := by
    intro u v h q
    subst v
    rfl
  have hh := (hc _ _ hz γ.edgeLoop).mpr hn
  rwa [he] at hh

end
end RandomThresholds.LocalGlobal
