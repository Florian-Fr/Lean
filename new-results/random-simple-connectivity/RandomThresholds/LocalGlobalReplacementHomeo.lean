import RandomThresholds.LocalGlobalActualRim

/-! Insert an arbitrary triangulated replacement disk into the actual
old disk, joining the two marked boundaries by the private ordered
annulus. The realization homeomorphism is proved by the compact
same-fiber quotient and exact radial filling. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb Set AbstractSimplicialComplex
noncomputable section

namespace DiskDomain.ActualSubdisk
variable {ι : Type*} {K : AbstractSimplicialComplex ι} {b c : ℕ}
  {γ : WeakDrawnCircle K b} (f : WeakDrawnDisk γ)
  {U : Finset (Finset (Fin f.domain.n))} (d : f.domain.ActualSubdisk U c)

def subCircle : WeakDrawnCircle K c where
  vertex i := f.vertexMap (d.embedding (d.domain.boundaryVertex i))
  edge i := by
    obtain ⟨s,hs,hm⟩ := d.simplexMap (d.domain.rim i) (d.domain.rim_face i)
    obtain ⟨t,ht,hm'⟩ := f.simplicial s hs
    exact K.isEdge_iff.mpr ⟨t,ht,hm' _ (hm _ (by simp [DiskDomain.rim])),
      hm' _ (hm _ (by simp [DiskDomain.rim]))⟩

def subDrawing : WeakDrawnDisk (d.subCircle f) where
  domain := d.domain
  vertexMap := f.vertexMap ∘ d.embedding
  simplicial s hs := by
    obtain ⟨t,ht,hm⟩ := d.simplexMap s hs
    obtain ⟨u,hu,hm'⟩ := f.simplicial t ht
    exact ⟨u,hu,fun v hv => hm' _ (hm _ hv)⟩
  boundary_agrees _ := rfl

variable (e : WeakDrawnDisk (d.subCircle f))

def replacementGluing : RimGluing (f.domain.relabeledComplex (f.domain.outsideGenerators U))
    e.domain.complex K c where
  leftRim := d.outsideRim
  rightRim := e.domain.boundaryVertex
  left_inj := d.outsideRim_injective
  right_inj := e.domain.boundary_inj
  left_edge := d.outsideRim_isEdge
  right_edge := e.domain.boundary_isEdge
  leftMap := f.vertexMap ∘ f.domain.relabelVertex _
  rightMap := e.vertexMap
  left_simplicial s hs := by
    have ht := f.domain.regionPre_le_of_faces (f.domain.outsideGenerators_faces U)
      (f.domain.mem_relabeledComplex.mp hs)
    obtain ⟨t,ht,hm⟩ := f.simplicial _ ht
    exact ⟨t,ht,fun v hv => hm _ (mem_map_of_mem _ hv)⟩
  right_simplicial := e.simplicial
  agreement i := by
    change f.vertexMap (f.domain.relabelVertex _ (d.outsideRim i)) = e.vertexMap (e.domain.boundaryVertex i)
    rw [d.outsideRim_label,e.boundary_agrees]
    rfl

theorem replacement_left_rim (x : (indexCycleComplex c).Realization) :
    d.exteriorMap ((d.replacementGluing f e).leftRimHomeo x).val =
      d.oldSubdiskMap (d.domain.domainRimHomeo x).val := by
  apply Subtype.ext
  rw [d.exteriorMap_val,d.oldSubdiskMap_val,RimGluing.leftRimHomeo_val,DiskDomain.domainRimHomeo_val,
    ← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp]
  congr 1
  funext i
  exact d.outsideRim_label i

theorem replacement_right_rim (x : (indexCycleComplex c).Realization) :
    ((d.replacementGluing f e).rightRimHomeo x).val = (e.domain.domainRimHomeo x).val := by
  apply Subtype.ext
  rw [RimGluing.rightRimHomeo_val,DiskDomain.domainRimHomeo_val]
  rfl

/-- The actual replacement realization has a homeomorphism onto the
original disk. This identifies the old exterior with its original
carrier pointwise (hence preserves the outer boundary). -/
theorem exists_replacementHomeo (hU : U ⊆ f.domain.incidence.faces)
    (hne : U.Nonempty) (hconn : f.domain.incidence.DualConnected U)
    (hminimal : ∀ C ⊆ f.domain.incidence.boundary U, EvenEdges id C → C=∅ ∨ C=f.domain.incidence.boundary U) :
    ∃ h : (d.replacementGluing f e).orderedGlue.Realization ≃ₜ f.domain.complex.Realization,
      ∀ a, h (((d.replacementGluing f e).leftHomeo a).val) = d.exteriorMap a := by
  let G := d.replacementGluing f e
  obtain ⟨hOld,hOldPair⟩ := d.pairHomeo
  obtain ⟨hNew,hNewPair⟩ := e.domain.disk_pair_homeo
  let u := markedSphereHomeo _ hOld hOldPair d.domain.domainRimHomeo
  let hNew' := reMarkDisk _ hNew hNewPair e.domain.domainRimHomeo u
  have hr (x : (indexCycleComplex c).Realization) :
      hNew' (G.rightRimHomeo x).val = sphereInDisk (u x) := by
    change hNew' ((d.replacementGluing f e).rightRimHomeo x).val = _
    rw [d.replacement_right_rim f e]
    exact Subtype.ext (reMarkDisk_boundary _ hNew hNewPair e.domain.domainRimHomeo u x)
  let old : DiskBall → f.domain.complex.Realization := d.oldSubdiskMap ∘ hOld.symm
  have hseam (a : (f.domain.relabeledComplex (f.domain.outsideGenerators U)).Realization) (z : DiskBall) :
      d.exteriorMap a = old z ↔ ∃ x, a=(G.leftRimHomeo x).val ∧ z=sphereInDisk (u x) := by
    constructor
    · intro heq
      have hout : d.exteriorMap a ∈ f.domain.regionCarrier (f.domain.outsideGenerators U) :=
        (f.domain.genRegionHomeo (f.domain.outsideGenerators_faces U) a).property
      have hin : d.exteriorMap a ∈ f.domain.regionCarrier U :=
        heq.symm ▸ (d.carrierHomeo (hOld.symm z)).property
      have hbd := (f.domain.outside_inter_hull hU hne hconn hminimal _).mp ⟨hout,hin⟩
      rw [heq] at hbd
      have hy := (d.oldSubdiskMap_onRim (hOld.symm z)).mp hbd
      let x := d.domain.domainRimHomeo.symm ⟨hOld.symm z,hy⟩
      have hx : (d.domain.domainRimHomeo x).val = hOld.symm z :=
        congrArg Subtype.val (d.domain.domainRimHomeo.apply_symm_apply ⟨hOld.symm z,hy⟩)
      refine ⟨x,d.exteriorMap_injective ?_,Subtype.ext ?_⟩
      · rw [heq,show (G.leftRimHomeo x).val = ((d.replacementGluing f e).leftRimHomeo x).val from rfl,
          d.replacement_left_rim f e,hx]
        rfl
      · change z.val=(u x).val
        rw [show (u x).val=(hOld (d.domain.domainRimHomeo x).val).val from
          markedSphereHomeo_val _ hOld hOldPair d.domain.domainRimHomeo x,hx,hOld.apply_symm_apply]
    · rintro ⟨x,rfl,rfl⟩
      change d.exteriorMap ((d.replacementGluing f e).leftRimHomeo x).val =
        d.oldSubdiskMap (hOld.symm (sphereInDisk (u x)))
      rw [d.replacement_left_rim f e]
      congr 1
      apply hOld.injective
      rw [hOld.apply_symm_apply]
      exact Subtype.ext (markedSphereHomeo_val _ hOld hOldPair d.domain.domainRimHomeo x).symm
  have hcover (y : f.domain.complex.Realization) : y ∈ Set.range d.exteriorMap ∨ y ∈ Set.range old := by
    rw [d.exteriorMap_range,show Set.range old=Set.range d.oldSubdiskMap from by
      exact hOld.symm.surjective.range_comp d.oldSubdiskMap]
    rw [d.oldSubdiskMap_range]
    exact f.domain.outside_cover U y
  let P := G.actualThreePiece
  let Q := radialThreePiece u hNew' hr d.exteriorMap old d.exteriorMap_continuous
    (d.oldSubdiskMap_continuous.comp hOld.symm.continuous) d.exteriorMap_injective
    (d.oldSubdiskMap_injective.comp hOld.symm.injective) hseam hcover
  exact ⟨P.homeo Q,fun a => P.homeo_left Q a⟩

/-- Exact triangle count in the actual replacement, before the final
finite relabeling and degree-one outer boundary bookkeeping. -/
theorem replacement_area_count :
    (RimGluing.finiteFaces (d.replacementGluing f e).orderedGlue 3).card =
      (f.domain.incidence.faces \ U).card + e.domain.area + 2*(c+3) := by
  rw [RimGluing.orderedGlue_triangle_count]
  have hL := congrArg Finset.card (f.domain.genRegion_triangles (f.domain.outsideGenerators_faces U))
  rw [card_image_of_injective _ (f.domain.relabelFace_injective _),f.domain.outsideGenerators_card_three] at hL
  change (sizeFaces (f.domain.relabeledComplex _) 3).card + e.domain.area + 2*(c+3) = _
  rw [hL]

end DiskDomain.ActualSubdisk
end
end RandomThresholds.LocalGlobal
