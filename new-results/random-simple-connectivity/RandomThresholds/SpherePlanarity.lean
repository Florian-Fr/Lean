import RandomThresholds.ActualSphereGraph
import RandomThresholds.TopologyQuadrangleSoundness
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.SphereComplement

open Finset Set Function TopComb PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open scoped BigOperators Classical ContinuousMap
noncomputable section

namespace RandomThresholds.SpherePlanarity

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) (P : PreAbstractSimplicialComplex V)

omit [Fintype V] in theorem disk_edge_support_full {u v : V} (hu : ({u}:Finset V)∈P) (hv : ({v}:Finset V)∈P)
    (h : G.Adj u v) (hm : ({u,v}:Finset V)∈P)
    (t : unitInterval) (ht : t∈Set.Ioo (0:unitInterval) 1) :
    ((diskEdgePath G P hu hv h hm t).val : V→₀ ℝ).support = {u,v} := by
  ext x
  change x∈(edgeSegmentPath ((clique_isEdge_iff G).mpr (Or.inr h)) t).val.support ↔ _
  rw [Finsupp.mem_support_iff,edgeSegmentPath_val]
  have ht0 : (0:ℝ)<t := ht.1
  have ht1 : (t:ℝ)<1 := ht.2
  by_cases hx : x=u
  · subst x
    simp [h.ne.symm,ne_of_gt (sub_pos.mpr ht1)]
  · by_cases hy : x=v
    · subst x
      simp [h.ne,ne_of_gt ht0]
    · simp [hx,hy]

omit [Fintype V] in theorem disk_edge_parameter {u v : V} (hu : ({u}:Finset V)∈P) (hv : ({v}:Finset V)∈P)
    (h : G.Adj u v) (hm : ({u,v}:Finset V)∈P) (t : unitInterval) :
    ((diskEdgePath G P hu hv h hm t).val : V→₀ ℝ) v = (t:ℝ) := by
  change (edgeSegmentPath ((clique_isEdge_iff G).mpr (Or.inr h)) t : V→₀ ℝ) v = _
  simp [edgeSegmentPath_val,h.ne]

omit [Fintype V] [DecidableEq V] in theorem disk_vertex_support (u : V) (hu : ({u}:Finset V)∈P) :
    ((diskVertex G P u hu).val : V→₀ ℝ).support = {u} := by
  exact support_vertex _ _

/-- Draw an actual graph as the edges of an actual combinatorial ball.
    Barycentric supports distinguish edge interiors and vertices. -/
def ballDrawing (hv : ∀ v : V, ({v}:Finset V)∈P)
    (he : ∀ u v, G.Adj u v → ({u,v}:Finset V)∈P) :
    GraphDrawing (Subtype.val : G.edgeSet → Sym2 V) (DiskPolyhedron G P) where
  point v := diskVertex G P v (hv v)
  arc e := by
    let u := (Quot.out e.val).1
    let v := (Quot.out e.val).2
    have ha : G.Adj u v := (congrArg (·∈G.edgeSet) (Quot.out_eq e.val)).mpr e.property
    exact ⟨diskEdgePath G P (hv u) (hv v) ha (he u v ha), (diskEdgePath G P (hv u) (hv v) ha (he u v ha)).continuous⟩
  point_injective := by
    intro u v h
    have hh := congrArg (fun p : DiskPolyhedron G P => (p.val : V→₀ ℝ).support) h
    rw [disk_vertex_support,disk_vertex_support] at hh
    exact Finset.singleton_inj.mp hh
  arc_ends := by
    intro e
    let u := (Quot.out e.val).1
    let v := (Quot.out e.val).2
    have ha : G.Adj u v := (congrArg (·∈G.edgeSet) (Quot.out_eq e.val)).mpr e.property
    change s(diskEdgePath G P (hv u) (hv v) ha (he u v ha) 0,
      diskEdgePath G P (hv u) (hv v) ha (he u v ha) 1) = _
    rw [Path.source,Path.target]
    exact congrArg (Sym2.map (fun v => diskVertex G P v (hv v))) (Quot.out_eq e.val)
  arc_injOn := by
    intro e s _ t _ h
    let u := (Quot.out e.val).1
    let v := (Quot.out e.val).2
    have ha : G.Adj u v := (congrArg (·∈G.edgeSet) (Quot.out_eq e.val)).mpr e.property
    have hh := congrArg (fun p : DiskPolyhedron G P => (p.val : V→₀ ℝ) v) h
    change ((diskEdgePath G P (hv u) (hv v) ha (he u v ha) s).val : V→₀ ℝ) v =
      ((diskEdgePath G P (hv u) (hv v) ha (he u v ha) t).val : V→₀ ℝ) v at hh
    rw [disk_edge_parameter,disk_edge_parameter] at hh
    exact Subtype.ext hh
  arc_ne_point := by
    intro e t ht w h
    let u := (Quot.out e.val).1
    let v := (Quot.out e.val).2
    have ha : G.Adj u v := (congrArg (·∈G.edgeSet) (Quot.out_eq e.val)).mpr e.property
    have hh := congrArg (fun p : DiskPolyhedron G P => (p.val : V→₀ ℝ).support) h
    change ((diskEdgePath G P (hv u) (hv v) ha (he u v ha) t).val : V→₀ ℝ).support =
      ((diskVertex G P w (hv w)).val : V→₀ ℝ).support at hh
    rw [disk_edge_support_full G P _ _ _ _ _ ht,disk_vertex_support] at hh
    have hc := congrArg Finset.card hh
    rw [Finset.card_pair ha.ne,Finset.card_singleton] at hc
    omega
  arc_ne_arc := by
    intro e e' hne t ht t' ht' h
    let u := (Quot.out e.val).1
    let v := (Quot.out e.val).2
    let u' := (Quot.out e'.val).1
    let v' := (Quot.out e'.val).2
    have ha : G.Adj u v := (congrArg (·∈G.edgeSet) (Quot.out_eq e.val)).mpr e.property
    have ha' : G.Adj u' v' := (congrArg (·∈G.edgeSet) (Quot.out_eq e'.val)).mpr e'.property
    have hh := congrArg (fun p : DiskPolyhedron G P => (p.val : V→₀ ℝ).support) h
    change ((diskEdgePath G P (hv u) (hv v) ha (he u v ha) t).val : V→₀ ℝ).support =
      ((diskEdgePath G P (hv u') (hv v') ha' (he u' v' ha') t').val : V→₀ ℝ).support at hh
    rw [disk_edge_support_full G P _ _ _ _ _ ht,disk_edge_support_full G P _ _ _ _ _ ht'] at hh
    have hmult : s(u,v)=s(u',v') := by
      have hu : u∈({u',v'}:Finset V) := hh ▸ (by simp)
      have hv' : v∈({u',v'}:Finset V) := hh ▸ (by simp)
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv'
      rcases hu with h|h <;> rcases hv' with h'|h'
      · exact (ha.ne (h.trans h'.symm)).elim
      · exact Sym2.eq_iff.mpr (Or.inl ⟨h,h'⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨h,h'⟩)
      · exact (ha.ne (h.trans h'.symm)).elim
    exact hne (Subtype.ext ((Quot.out_eq e.val).symm.trans (hmult.trans (Quot.out_eq e'.val))))

omit [Fintype V] in theorem planar_of_ball (hP : P.IsCombinatorialBall 2)
    (hp : P≤G.cliqueComplex.toPreAbstractSimplicialComplex)
    (hv : ∀ v : V, ({v}:Finset V)∈P)
    (he : ∀ u v, G.Adj u v → ({u,v}:Finset V)∈P) : IsPlanarGraph G := by
  obtain ⟨e⟩ := hP.nonempty_homeomorph_closedBall hp
  let f : C(DiskPolyhedron G P,EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun x => (e x).val,continuous_subtype_val.comp e.continuous⟩
  exact ⟨(ballDrawing G P hv he).map f (Subtype.val_injective.comp e.injective)⟩

open TopComb.Pseudomanifold TopComb.TriangulatedSurfaces ActualSphereGraph

/-- Removing one triangular facet of a closed combinatorial sphere
    retains every edge, because its ridge has exactly two incident facets. -/
theorem sphere_erase_retains_edges (K : PreAbstractSimplicialComplex V) (hS : K.IsCombinatorialSphere 2)
    (T : Finset V) (hTc : T.card=3) (u v : V) (huv : u≠v)
    (he : ({u,v}:Finset V)∈K) :
    ({u,v}:Finset V)∈sdiffFacets K (simplex T) 2 := by
  have hr : K.IsRidge 2 {u,v} := isRidge_iff.mpr ⟨he,Finset.card_pair huv⟩
  have hinc := (isClosedWeakPseudomanifold_iff_encard.mp hS.isClosedWeakPseudomanifold).2 _ hr
  have hother : ∃ F∈K.incidentFacets 2 {u,v}, F≠T := by
    by_contra hn
    push Not at hn
    have hsub : K.incidentFacets 2 {u,v} ⊆ {T} := fun F hF => hn F hF
    have h := Set.encard_le_encard hsub
    rw [hinc,Set.encard_singleton] at h
    norm_num at h
  obtain ⟨F,hF,hFT⟩ := hother
  obtain ⟨hFK,hef,hFc⟩ := mem_incidentFacets_iff.mp hF
  apply mem_sdiffFacets_iff.mpr
  refine ⟨by simp,F,hFK,hFc,?_,hef⟩
  intro h
  have hs : F⊆T := (mem_simplex.mp h).2
  exact hFT (Finset.eq_of_subset_of_card_le hs (by omega))

/-- Actual graph planarity of a combinatorial 2-sphere on its vertex
    labels, by drawing it inside the sphere minus one triangular facet. -/
theorem sphereGraph_planar (K : PreAbstractSimplicialComplex V)
    (hfull : ∀ v : V, ({v}:Finset V)∈K) (hS : K.IsCombinatorialSphere 2)
    (T : Finset V) (hT : T∈K) (hTc : T.card=3) : IsPlanarGraph (sphereGraph K) := by
  let P := sdiffFacets K (simplex T) 2
  have hTK : PreAbstractSimplicialComplex.simplex T ≤ K := by
    intro f hf
    obtain ⟨hn,hs⟩ := mem_simplex.mp hf
    exact (K.isRelLowerSet_faces hT).2 hs hn
  have hP : P.IsCombinatorialBall 2 := hS.isCombinatorialBall_eraseFacets
    (by decide) (isCombinatorialBall_simplex hTc) hTK
  have he (u v : V) (h : (sphereGraph K).Adj u v) : ({u,v}:Finset V)∈P :=
    sphere_erase_retains_edges K hS T hTc u v h.ne (oneSkeleton_adj.mp h).2
  have hv (u : V) : ({u}:Finset V)∈P := by
    obtain ⟨F,hF,hu,hFc⟩ := isPure_iff.mp hS.isPure _ (hfull u)
    have hum : u∈F := Finset.singleton_subset_iff.mp hu
    have hcard := Finset.card_erase_of_mem hum
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<(F.erase u).card by omega)
    have hne := (Finset.mem_erase.mp hv).1
    have hvF := (Finset.mem_erase.mp hv).2
    have hpair : ({u,v}:Finset V)∈K :=
      (K.isRelLowerSet_faces hF).2 (Finset.insert_subset hum (Finset.singleton_subset_iff.mpr hvF)) (by simp)
    exact (P.isRelLowerSet_faces (he u v (oneSkeleton_adj.mpr ⟨hne.symm,hpair⟩))).2 (by simp) (by simp)
  have hpK : P≤K := by
    intro f hf
    obtain ⟨hne,F,hF,_,_,hsub⟩ := mem_sdiffFacets_iff.mp hf
    exact (K.isRelLowerSet_faces hF).2 hsub hne
  have hp : P≤(sphereGraph K).cliqueComplex.toPreAbstractSimplicialComplex := by
    have hh := labeled_precomplex_le_clique (sphereGraph K) P id Function.injective_id
      (fun u v huv he => oneSkeleton_adj.mpr ⟨huv,hpK he⟩)
    simpa [PreAbstractSimplicialComplex.map_id] using hh
  exact planar_of_ball (sphereGraph K) P hP hp hv he

end RandomThresholds.SpherePlanarity
