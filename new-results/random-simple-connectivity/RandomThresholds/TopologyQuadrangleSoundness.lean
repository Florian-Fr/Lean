import RandomThresholds.TopologyMonodromy
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Realization
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Map
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Actual disk witnesses in a graph give equality of the two edge-path
classes across the quadrangular boundary. No numerical disk assumption. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
open AbstractSimplicialComplex
open AbstractSimplicialComplex.EdgePathClass
open PreAbstractSimplicialComplex
open scoped ContinuousMap

variable {W : Type} [DecidableEq W] (G : SimpleGraph W)
variable (P : PreAbstractSimplicialComplex W)

abbrev DiskPolyhedron := {p : Realization G.cliqueComplex // p.1.support ∈ P}

theorem diskPolyhedron_simplyConnected (hP : P.IsCombinatorialBall 2)
    (hp : P ≤ G.cliqueComplex.toPreAbstractSimplicialComplex) :
    SimplyConnectedSpace (DiskPolyhedron G P) := by
  obtain ⟨e⟩ := hP.nonempty_homeomorph_closedBall hp
  let : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0,by simp⟩
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-- Explicit disk-polyhedron point at an actual vertex of the disk. -/
noncomputable def diskVertex (v : W) (hv : ({v} : Finset W) ∈ P) : DiskPolyhedron G P :=
  ⟨vertex G.cliqueComplex v,by simpa [support_vertex] using hv⟩

theorem disk_edge_support {u v : W} (h : G.Adj u v) (hm : ({u,v} : Finset W) ∈ P)
    (t : unitInterval) :
    (edgeSegmentPath ((clique_isEdge_iff G).mpr (Or.inr h)) t).1.support ∈ P := by
  classical
  let q := edgeSegmentPath ((clique_isEdge_iff G).mpr (Or.inr h)) t
  apply (P.isRelLowerSet_faces hm).2
  · intro z hz
    by_contra hn
    have hu : u ≠ z := fun he => hn (he ▸ (by simp : u ∈ ({u,v} : Finset W)))
    have hv : v ≠ z := fun he => hn (he ▸ (by simp : v ∈ ({u,v} : Finset W)))
    apply (Finsupp.mem_support_iff.mp hz)
    simp [edgeSegmentPath_val,hu,hv]
  · exact (G.cliqueComplex.isRelLowerSet_faces (support_mem _ q)).1

/-- Lift the actual straight edge segment to the actual disk. -/
noncomputable def diskEdgePath {u v : W} (hu : ({u} : Finset W) ∈ P)
    (hv : ({v} : Finset W) ∈ P) (h : G.Adj u v) (hm : ({u,v} : Finset W) ∈ P) :
    Path (diskVertex G P u hu) (diskVertex G P v hv) where
  toFun t := ⟨edgeSegmentPath ((clique_isEdge_iff G).mpr (Or.inr h)) t,disk_edge_support G P h hm t⟩
  continuous_toFun := (edgeSegmentPath ((clique_isEdge_iff G).mpr (Or.inr h))).continuous.subtype_mk _
  source' := Subtype.ext (Path.source _)
  target' := Subtype.ext (Path.target _)

theorem diskEdgePath_map {u v : W} (hu : ({u} : Finset W) ∈ P)
    (hv : ({v} : Finset W) ∈ P) (h : G.Adj u v) (hm : ({u,v} : Finset W) ∈ P) :
    (diskEdgePath G P hu hv h hm).map continuous_subtype_val =
      edgeSegmentPath ((clique_isEdge_iff G).mpr (Or.inr h)) := by
  apply Path.ext
  funext t
  rfl

/-- Two actual boundary paths inside a combinatorial two-ball are
homotopic after inclusion into the actual clique complex. -/
theorem disk_quad_edgepath_eq (hP : P.IsCombinatorialBall 2)
    (hp : P ≤ G.cliqueComplex.toPreAbstractSimplicialComplex)
    (r z x w : W) (hrz : G.Adj r z) (hzx : G.Adj z x)
    (hrw : G.Adj r w) (hwx : G.Adj w x)
    (mrz : ({r,z} : Finset W) ∈ P) (mzx : ({z,x} : Finset W) ∈ P)
    (mrw : ({r,w} : Finset W) ∈ P) (mwx : ({w,x} : Finset W) ∈ P) :
    (ofEdge ((clique_isEdge_iff G).mpr (.inr hrz))).comp (ofEdge ((clique_isEdge_iff G).mpr (.inr hzx))) =
      (ofEdge ((clique_isEdge_iff G).mpr (.inr hrw))).comp (ofEdge ((clique_isEdge_iff G).mpr (.inr hwx))) := by
  classical
  have mr : ({r} : Finset W) ∈ P := (P.isRelLowerSet_faces mrz).2 (by simp) (by simp)
  have mz : ({z} : Finset W) ∈ P := (P.isRelLowerSet_faces mrz).2 (by simp) (by simp)
  have mx : ({x} : Finset W) ∈ P := (P.isRelLowerSet_faces mzx).2 (by simp) (by simp)
  have mw : ({w} : Finset W) ∈ P := (P.isRelLowerSet_faces mrw).2 (by simp) (by simp)
  let p := (diskEdgePath G P mr mz hrz mrz).trans (diskEdgePath G P mz mx hzx mzx)
  let q := (diskEdgePath G P mr mw hrw mrw).trans (diskEdgePath G P mw mx hwx mwx)
  let : SimplyConnectedSpace (DiskPolyhedron G P) := diskPolyhedron_simplyConnected G P hP hp
  have H := SimplyConnectedSpace.paths_homotopic p q
  obtain ⟨H⟩ := H
  let incl : C(DiskPolyhedron G P,Realization G.cliqueComplex) := ⟨Subtype.val,continuous_subtype_val⟩
  have Hmap := (H.map incl)
  have Heq : ((p.map continuous_subtype_val).Homotopic (q.map continuous_subtype_val)) := ⟨Hmap⟩
  dsimp [p,q] at Heq
  rw [Path.map_trans,Path.map_trans,diskEdgePath_map,diskEdgePath_map,diskEdgePath_map,diskEdgePath_map] at Heq
  apply (G.cliqueComplex.edgePathClassEquivHomotopicQuotient r x).injective
  simp only [edgePathClassEquivHomotopicQuotient,Equiv.coe_fn_mk]
  rw [edgePathClassToHomotopicQuotient_comp,edgePathClassToHomotopicQuotient_comp,
    edgePathClassToHomotopicQuotient_ofEdge,edgePathClassToHomotopicQuotient_ofEdge,
    edgePathClassToHomotopicQuotient_ofEdge,edgePathClassToHomotopicQuotient_ofEdge]
  exact Quotient.sound Heq

/-- A genuinely injective original disk labeling into the graph, with
all its actual edges present, maps the entire disk complex to the clique
complex. This pays no duplicate or untested triangle assumptions. -/
theorem labeled_precomplex_le_clique {U : Type} [DecidableEq U]
    (D : PreAbstractSimplicialComplex U) (φ : U → W) (_hφ : Function.Injective φ)
    (hedge : ∀ a b : U, a ≠ b → ({a,b} : Finset U) ∈ D → G.Adj (φ a) (φ b)) :
    D.map φ ≤ G.cliqueComplex.toPreAbstractSimplicialComplex := by
  classical
  intro s hs
  obtain ⟨t,ht,rfl⟩ := mem_map_iff.mp hs
  change Finset.image φ t ∈ G.cliqueComplex
  apply SimpleGraph.mem_cliqueComplex_iff.mpr
  refine ⟨(D.isRelLowerSet_faces ht).1.image _,?_⟩
  intro a ha b hb hab
  obtain ⟨a,hat,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b,hbt,rfl⟩ := Finset.mem_image.mp hb
  have han : a ≠ b := fun he => hab (congrArg φ he)
  have hsub : ({a,b} : Finset U) ⊆ t := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact hat
    · exact (Finset.mem_singleton.mp hc).symm ▸ hbt
  exact hedge a b han ((D.isRelLowerSet_faces ht).2 hsub (by simp))

/-- Actual edge-path equality for an injectively labelled combinatorial
disk with its four actual boundary edges. Edges are required only when
they really occur in the disk. -/
theorem labeled_disk_quad_edgepath_eq {U : Type} [DecidableEq U]
    (D : PreAbstractSimplicialComplex U) (hD : D.IsCombinatorialBall 2)
    (φ : U → W) (hφ : Function.Injective φ)
    (hedge : ∀ a b : U, a ≠ b → ({a,b} : Finset U) ∈ D → G.Adj (φ a) (φ b))
    (r z x w : U) (hrz : r ≠ z) (hzx : z ≠ x) (hrw : r ≠ w) (hwx : w ≠ x)
    (mrz : ({r,z} : Finset U) ∈ D) (mzx : ({z,x} : Finset U) ∈ D)
    (mrw : ({r,w} : Finset U) ∈ D) (mwx : ({w,x} : Finset U) ∈ D) :
    (ofEdge ((clique_isEdge_iff G).mpr (.inr (hedge r z hrz mrz)))).comp
      (ofEdge ((clique_isEdge_iff G).mpr (.inr (hedge z x hzx mzx)))) =
    (ofEdge ((clique_isEdge_iff G).mpr (.inr (hedge r w hrw mrw)))).comp
      (ofEdge ((clique_isEdge_iff G).mpr (.inr (hedge w x hwx mwx)))) := by
  classical
  exact disk_quad_edgepath_eq G (D.map φ) (hD.map φ hφ)
    (labeled_precomplex_le_clique G D φ hφ hedge) (φ r) (φ z) (φ x) (φ w)
    (hedge r z hrz mrz) (hedge z x hzx mzx) (hedge r w hrw mrw) (hedge w x hwx mwx)
    (mem_map_iff.mpr ⟨{r,z},mrz,by simp⟩) (mem_map_iff.mpr ⟨{z,x},mzx,by simp⟩)
    (mem_map_iff.mpr ⟨{r,w},mrw,by simp⟩) (mem_map_iff.mpr ⟨{w,x},mwx,by simp⟩)

end RandomThresholds
