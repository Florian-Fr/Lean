import RandomThresholds.PlanarEnumerationLMInterior
import RandomThresholds.LMSprinkleGraph
import RandomThresholds.TopologyQuadrangleSoundness
namespace RandomThresholds.PlanarEnumeration
open Finset AbstractSimplicialComplex AbstractSimplicialComplex.EdgePathClass
open PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open RandomThresholds.LMRootNull RandomThresholds.LMSprinkleGraph
open TopComb.LinialMeshulam
open scoped Classical ContinuousMap
noncomputable section
variable {n : ℕ} (Y : Set (Finset (Fin n))) (P : PC (Fin n))

abbrev LMDiskPolyhedron := {p : Realization (K Y) // p.1.support∈P}

theorem lmDiskPolyhedron_simplyConnected (hP : P.IsCombinatorialBall 2)
    (hp : P≤(K Y).toPreAbstractSimplicialComplex) :
    SimplyConnectedSpace (LMDiskPolyhedron Y P) := by
  obtain ⟨e⟩ := hP.nonempty_homeomorph_closedBall hp
  let : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0,by simp⟩
  exact e.toHomotopyEquiv.simplyConnectedSpace

def lmDiskVertex (v : Fin n) (hv : ({v}:Finset (Fin n))∈P) : LMDiskPolyhedron Y P :=
  ⟨vertex (K Y) v,by simpa [support_vertex] using hv⟩

theorem lmDisk_edge_support {u v : Fin n} (hm : ({u,v}:Finset (Fin n))∈P) (t : unitInterval) :
    (edgeSegmentPath (edge Y u v) t).1.support∈P := by
  let q := edgeSegmentPath (edge Y u v) t
  apply (P.isRelLowerSet_faces hm).2
  · intro z hz
    by_contra hn
    have hu : u≠z := fun h => hn (h ▸ (by simp : u∈({u,v}:Finset (Fin n))))
    have hv : v≠z := fun h => hn (h ▸ (by simp : v∈({u,v}:Finset (Fin n))))
    apply (Finsupp.mem_support_iff.mp hz)
    simp [edgeSegmentPath_val,hu,hv]
  · exact ((K Y).isRelLowerSet_faces (support_mem _ q)).1

def lmDiskEdgePath {u v : Fin n} (hu : ({u}:Finset (Fin n))∈P)
    (hv : ({v}:Finset (Fin n))∈P) (hm : ({u,v}:Finset (Fin n))∈P) :
    Path (lmDiskVertex Y P u hu) (lmDiskVertex Y P v hv) where
  toFun t := ⟨edgeSegmentPath (edge Y u v) t,lmDisk_edge_support Y P hm t⟩
  continuous_toFun := (edgeSegmentPath (edge Y u v)).continuous.subtype_mk _
  source' := Subtype.ext (Path.source _)
  target' := Subtype.ext (Path.target _)

theorem lmDiskEdgePath_map {u v : Fin n} (hu : ({u}:Finset (Fin n))∈P)
    (hv : ({v}:Finset (Fin n))∈P) (hm : ({u,v}:Finset (Fin n))∈P) :
    (lmDiskEdgePath Y P hu hv hm).map continuous_subtype_val=edgeSegmentPath (edge Y u v) := by
  apply Path.ext
  funext t
  rfl

/-- The two-edge boundary path of a genuine triangular disk agrees
with the third boundary edge in the actual sampled LM path groupoid. -/
theorem lmDisk_boundary_path_eq (hP : P.IsCombinatorialBall 2)
    (hp : P≤(K Y).toPreAbstractSimplicialComplex) (u v w : Fin n)
    (huv : ({u,v}:Finset (Fin n))∈P) (hvw : ({v,w}:Finset (Fin n))∈P)
    (huw : ({u,w}:Finset (Fin n))∈P) :
    (e Y u v).comp (e Y v w)=e Y u w := by
  have hu : ({u}:Finset (Fin n))∈P := (P.isRelLowerSet_faces huv).2 (by simp) (by simp)
  have hv : ({v}:Finset (Fin n))∈P := (P.isRelLowerSet_faces huv).2 (by simp) (by simp)
  have hw : ({w}:Finset (Fin n))∈P := (P.isRelLowerSet_faces hvw).2 (by simp) (by simp)
  let p := (lmDiskEdgePath Y P hu hv huv).trans (lmDiskEdgePath Y P hv hw hvw)
  let q := lmDiskEdgePath Y P hu hw huw
  let : SimplyConnectedSpace (LMDiskPolyhedron Y P) := lmDiskPolyhedron_simplyConnected Y P hP hp
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p q
  let incl : C(LMDiskPolyhedron Y P,Realization (K Y)) := ⟨Subtype.val,continuous_subtype_val⟩
  have Hmap := H.map incl
  have Heq : ((p.map continuous_subtype_val).Homotopic (q.map continuous_subtype_val)) := ⟨Hmap⟩
  dsimp [p,q] at Heq
  rw [Path.map_trans,lmDiskEdgePath_map,lmDiskEdgePath_map,lmDiskEdgePath_map] at Heq
  apply ((K Y).edgePathClassEquivHomotopicQuotient u w).injective
  simp only [edgePathClassEquivHomotopicQuotient,Equiv.coe_fn_mk,e]
  rw [edgePathClassToHomotopicQuotient_comp,edgePathClassToHomotopicQuotient_ofEdge,
    edgePathClassToHomotopicQuotient_ofEdge,edgePathClassToHomotopicQuotient_ofEdge]
  exact Quotient.sound Heq

variable {V : Type} [LinearOrder V] [Fintype V]

omit [Fintype V] in
/-- Every genuinely labelled disk triangle is tested present, so all
actual disk faces map into the true LM complex (complete one-skeleton,
no assumed flagness). -/
theorem lmDisk_map_le (D : PC V) (hD : D.IsCombinatorialBall 2)
    (φ : V→Fin n) (hinj : Function.Injective φ)
    (hfaces : ∀ f∈D, f.card=3 → f.image φ∈Y) :
    D.map φ≤(K Y).toPreAbstractSimplicialComplex := by
  intro s hs
  obtain ⟨f,hf,rfl⟩ := mem_map_iff.mp hs
  have hc := hD.isPure.card_le hf
  change f.image φ∈K Y
  apply (mem_lmSimplicial (by decide : 1≤2)).mpr
  refine ⟨(D.isRelLowerSet_faces hf).1.image _,?_⟩
  rw [card_image_of_injective _ hinj]
  by_cases h : f.card=3
  · exact Or.inr ⟨h,hfaces f hf h⟩
  · exact Or.inl (by omega)

omit [Fintype V] in
/-- The actual two-pole witness is sound in the LM groupoid: the
triangular disk's old boundary contributes one true path relation and
the single fresh-pole triangle contributes the other. -/
theorem lmDisk_twoPole_sound (D : OrderedDisk V 0) (φ : Option V→Fin n)
    (hφ : Function.Injective φ)
    (hfaces : ∀ f∈D.disk, f.card=3 → f.image (fun v => φ (some v))∈Y)
    (hpole : ({φ none,φ (some (D.order 1)),φ (some (D.order 2))}:Finset (Fin n))∈Y) :
    twoEdge Y (φ none) (φ (some (D.order 1))) (φ (some (D.order 0))) =
      twoEdge Y (φ none) (φ (some (D.order 2))) (φ (some (D.order 0))) := by
  let ψ : V→Fin n := fun v => φ (some v)
  have hi : Function.Injective ψ := hφ.comp (Option.some_injective V)
  have hD := D.isBall.map ψ hi
  have hL := lmDisk_map_le Y D.disk D.isBall ψ hi hfaces
  have hcap := triangleRoot_boundary D
  have hBound : simplexBoundary (triangleRoot D)≤D.disk := by
    rw [← hcap]
    exact pseudomanifoldBoundary_le _ _
  have hpair (u v : V) (hu : u∈triangleRoot D) (hv : v∈triangleRoot D) (hn : u≠v) :
      ({u,v}:Finset V)∈D.disk := by
    apply hBound
    apply mem_simplexBoundary.mpr
    refine ⟨by simp,Finset.ssubset_iff_subset_ne.mpr ⟨insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hv⟩,?_⟩⟩
    intro he
    have hh := congrArg Finset.card he
    rw [card_pair hn,triangleRoot_card] at hh
    omega
  have hpair' (u v : Fin 3) (hn : u≠v) :
      ({ψ (D.order u),ψ (D.order v)}:Finset (Fin n))∈D.disk.map ψ := by
    have hu : D.order u∈triangleRoot D := by fin_cases u <;> simp [triangleRoot]
    have hv : D.order v∈triangleRoot D := by fin_cases v <;> simp [triangleRoot]
    exact mem_map_iff.mpr ⟨{D.order u,D.order v},hpair _ _ hu hv (D.injective.ne hn),by simp⟩
  have hrel := lmDisk_boundary_path_eq Y (D.disk.map ψ) hD hL
    (ψ (D.order 1)) (ψ (D.order 2)) (ψ (D.order 0))
    (hpair' 1 2 (by decide)) (hpair' 2 0 (by decide)) (hpair' 1 0 (by decide))
  have hrel2 := rootNull_triangle Y (φ none) (φ (some (D.order 1))) (φ (some (D.order 2))) hpole
  unfold twoEdge RootNull at *
  change (e Y (ψ (D.order 1)) (ψ (D.order 2))).comp (e Y (ψ (D.order 2)) (ψ (D.order 0))) =
    e Y (ψ (D.order 1)) (ψ (D.order 0)) at hrel
  change (e Y (φ none) (ψ (D.order 1))).comp (e Y (ψ (D.order 1)) (ψ (D.order 0))) =
    (e Y (φ none) (ψ (D.order 2))).comp (e Y (ψ (D.order 2)) (ψ (D.order 0)))
  rw [← hrel,← comp_assoc]
  exact congrArg (fun p => p.comp (e Y (ψ (D.order 2)) (ψ (D.order 0)))) hrel2

#print axioms lmDisk_twoPole_sound
end
end RandomThresholds.PlanarEnumeration
