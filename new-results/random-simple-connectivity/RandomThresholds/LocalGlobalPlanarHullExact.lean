import RandomThresholds.LocalGlobalPlanarHull
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph

/-! The reverse planar inclusion follows from dual connectivity: join
barycenters across shared interior edges, staying off the Jordan boundary.
Every point of a triangle off the boundary joins its barycenter without
meeting the boundary. Thus each triangle lies in the one bounded Jordan
disk forced by the H1 argument. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb Set Metric AbstractSimplicialComplex

/-- Point in a closed face, expressed in its actual barycentric simplex. -/
noncomputable def asFacePoint {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    (x : K.Realization) {s : Finset (Fin n)} (hs : x.val.support ⊆ s) : StandardSimplex s :=
  ⟨x.val,by
    have h := mem_standardSimplex_iff.mpr ⟨Realization.nonneg K x,Realization.sum_eq_one K x,hs⟩
    simpa only [coe_image] using h⟩

/-- Barycenter with exactly the prescribed face support. -/
noncomputable def baryPoint {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (s : TauCeti.SetLike.Face K) : K.Realization :=
  K.faceInclusion s ⟨K.faceBarycenter s,K.faceBarycenter_mem s⟩

theorem baryPoint_support {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (s : TauCeti.SetLike.Face K) :
    (baryPoint K s).val.support = s.val := by
  classical
  ext v
  rw [Finsupp.mem_support_iff]
  change K.faceBarycenter s v ≠ 0 ↔ v ∈ s.val
  rw [K.faceBarycenter_apply]
  have hc : (0:ℝ) < s.val.card := by exact_mod_cast card_pos.mpr (K.isRelLowerSet_faces s.property).1
  by_cases h : v ∈ s.val <;> simp [h,hc.ne']

/-- Actual straight path in one face, from a point to its barycenter. -/
noncomputable def faceBaryLine {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (s : TauCeti.SetLike.Face K) (x : K.Realization) (hx : x.val.support ⊆ s.val) :
    C(unitInterval,K.Realization) :=
  ⟨fun t => K.faceInclusion s (StandardSimplex.lineMap (asFacePoint x hx) ⟨K.faceBarycenter s,K.faceBarycenter_mem s⟩ t),by
    apply (K.continuous_faceInclusion s).comp
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro w
    have hc : Continuous (fun t : unitInterval => (1-(t:ℝ))*x.val w + (t:ℝ)*K.faceBarycenter s w) := by fun_prop
    exact hc.congr (fun t => by
      simp [StandardSimplex.coe_lineMap,AffineMap.lineMap_apply_module,asFacePoint])⟩

@[simp] theorem faceBaryLine_zero {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (s : TauCeti.SetLike.Face K) (x : K.Realization) (hx : x.val.support ⊆ s.val) : faceBaryLine K s x hx 0 = x := by
  apply Subtype.ext
  simp [faceBaryLine,asFacePoint]

@[simp] theorem faceBaryLine_one {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (s : TauCeti.SetLike.Face K) (x : K.Realization) (hx : x.val.support ⊆ s.val) :
    faceBaryLine K s x hx 1 = baryPoint K s := by simp [faceBaryLine,baryPoint]

/-- Every positive-time point has full face support. -/
theorem faceBaryLine_support {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (s : TauCeti.SetLike.Face K) (x : K.Realization) (hx : x.val.support ⊆ s.val)
    (t : unitInterval) (ht : (0:ℝ) < t.val) : (faceBaryLine K s x hx t).val.support = s.val := by
  classical
  ext v
  rw [Finsupp.mem_support_iff]
  have hformula : (faceBaryLine K s x hx t).val v =
      (1-t.val)*x.val v + t.val*K.faceBarycenter s v := by
    simp [faceBaryLine,StandardSimplex.coe_lineMap,AffineMap.lineMap_apply_module,asFacePoint]
  rw [hformula,K.faceBarycenter_apply]
  by_cases hv : v ∈ s.val
  · have hc : (0:ℝ) < s.val.card := by exact_mod_cast card_pos.mpr (K.isRelLowerSet_faces s.property).1
    rw [ite_eq_left hv]
    have hpos : 0 < (1-t.val)*x.val v + t.val*(s.val.card:ℝ)⁻¹ := add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith [t.property.2]) (Realization.nonneg K x v)) (mul_pos ht (inv_pos.mpr hc))
    simpa [hv] using hpos.ne'
  · have hz : x.val v = 0 := Finsupp.notMem_support_iff.mp (fun h => hv (hx h))
    simp [hv,hz]

/-- A continuous real function on a connected interval avoiding 1 has
constant sign relative to 1. -/
theorem interval_side_constant (f : C(unitInterval,ℝ)) (hne : ∀ t, f t ≠ 1) :
    f 0 < 1 ↔ f 1 < 1 := by
  have hc := (isPreconnected_range f.continuous).ordConnected
  constructor <;> intro h <;> by_contra! hn
  · obtain ⟨t,ht⟩ := hc.out (Set.mem_range_self 0) (Set.mem_range_self 1) ⟨h.le,hn⟩
    exact hne t ht
  · obtain ⟨t,ht⟩ := hc.out (Set.mem_range_self 1) (Set.mem_range_self 0) ⟨h.le,hn⟩
    exact hne t ht

namespace DiskDomain
variable {b : ℕ} (D : DiskDomain b)

/-- The boundary of a region contains only two-vertex sides. Thus an
actual point with full triangular support misses the cycle carrier. -/
theorem triangle_point_off_boundary (U : Finset (Finset (Fin D.n))) (x : D.complex.Realization)
    (hcard : x.val.support.card = 3) : x ∉ cycleCarrier D.complex (D.incidence.boundary U) := by
  rintro ⟨e,he,hsub⟩
  have he2 := ((mem_sizeFaces _ _).mp (mem_filter.mp he).1).2
  have hle := Finset.card_le_card hsub
  omega

/-- A point with support exactly an interior side misses the boundary
cycle carrier. -/
theorem interior_edge_point_off_boundary (U : Finset (Finset (Fin D.n))) (x : D.complex.Realization)
    {e : Finset (Fin D.n)} (he : e.card = 2) (hx : x.val.support = e)
    (hne : e ∉ D.incidence.boundary U) : x ∉ cycleCarrier D.complex (D.incidence.boundary U) := by
  rintro ⟨z,hz,hsub⟩
  rw [hx] at hsub
  have hz2 := ((mem_sizeFaces _ _).mp (mem_filter.mp hz).1).2
  exact hne ((eq_of_subset_of_card_le hsub (by omega)).symm ▸ hz)

/-- A point of a triangle off the boundary and its face barycenter are
on the same Jordan side, measured using the norm after the Schoenflies
coordinate homeomorphism. -/
theorem face_side_constant (U : Finset (Finset (Fin D.n))) (e : ℂ ≃ₜ ℂ)
    (he : e '' sphere 0 1 = D.planeBoundary U)
    (s : TauCeti.SetLike.Face D.complex) (hs : s.val.card = 3)
    (x : D.complex.Realization) (hx : x.val.support ⊆ s.val)
    (hxb : x ∉ cycleCarrier D.complex (D.incidence.boundary U)) :
    ‖e.symm (D.planeEmbedding x)‖ < 1 ↔ ‖e.symm (D.planeEmbedding (baryPoint D.complex s))‖ < 1 := by
  let p := faceBaryLine D.complex s x hx
  let f : C(unitInterval,ℝ) := ⟨fun t => ‖e.symm (D.planeEmbedding (p t))‖,
    (e.symm.continuous.comp (D.planeEmbedding_embedding.continuous.comp p.continuous)).norm⟩
  have hf : ∀ t, f t ≠ 1 := by
    intro t ht
    have hmem : D.planeEmbedding (p t) ∈ D.planeBoundary U := by
      rw [← he]
      exact ⟨e.symm (D.planeEmbedding (p t)),mem_sphere_zero_iff_norm.mpr ht,e.apply_symm_apply _⟩
    obtain ⟨y,hy,hEq⟩ := hmem
    have hEq' := D.planeEmbedding_embedding.injective hEq
    rw [hEq'] at hy
    by_cases ht0 : t.val = 0
    · have ht' : t = 0 := Subtype.ext ht0
      subst t
      exact hxb (by simpa [p] using hy)
    · have htpos := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
      exact D.triangle_point_off_boundary U (p t) (by rw [faceBaryLine_support D.complex s x hx t htpos,hs]) hy
  simpa [f,p] using interval_side_constant f hf

/-- Adjacent distinct region triangles have barycenters on the same
Jordan side, since the shared edge's barycenter is interior to the
region and joins both triangular barycenters. -/
theorem adjacent_triangles_side_constant {U : Finset (Finset (Fin D.n))} (hU : U ⊆ D.incidence.faces)
    (e : ℂ ≃ₜ ℂ) (he : e '' sphere 0 1 = D.planeBoundary U)
    {f g : Finset (Fin D.n)} (ha : D.incidence.Adj U f g) :
    ‖e.symm (D.planeEmbedding (baryPoint D.complex ⟨f,((mem_sizeFaces _ _).mp (hU ha.1)).1⟩))‖ < 1 ↔
    ‖e.symm (D.planeEmbedding (baryPoint D.complex ⟨g,((mem_sizeFaces _ _).mp (hU ha.2.1)).1⟩))‖ < 1 := by
  obtain ⟨hf,hg,z,hz,hzf,hzg⟩ := ha
  by_cases hfg : f = g
  · subst g; rfl
  · have hdeg := D.incidence.degree_two_of_two_faces hU hz hf hg hzf hzg hfg
    have hnot : z ∉ D.incidence.boundary U := fun h => by have h' := (mem_filter.mp h).2; omega
    let Z : TauCeti.SetLike.Face D.complex := ⟨z,((mem_sizeFaces _ _).mp hz).1⟩
    let x := baryPoint D.complex Z
    have hx := baryPoint_support D.complex Z
    have hxC := D.interior_edge_point_off_boundary U x ((mem_sizeFaces _ _).mp hz).2 hx hnot
    let F : TauCeti.SetLike.Face D.complex := ⟨f,((mem_sizeFaces _ _).mp (hU hf)).1⟩
    let G : TauCeti.SetLike.Face D.complex := ⟨g,((mem_sizeFaces _ _).mp (hU hg)).1⟩
    have hF := D.face_side_constant U e he F ((mem_sizeFaces _ _).mp (hU hf)).2 x (by rw [hx]; exact (mem_powersetCard.mp hzf).1) hxC
    have hG := D.face_side_constant U e he G ((mem_sizeFaces _ _).mp (hU hg)).2 x (by rw [hx]; exact (mem_powersetCard.mp hzg).1) hxC
    exact hF.symm.trans hG

/-- A nonempty dual-connected old region with minimally even boundary
is exactly the closed bounded Jordan disk of its boundary. -/
theorem planar_hull_eq_filledHull {U : Finset (Finset (Fin D.n))} (hU : U ⊆ D.incidence.faces)
    (hne : U.Nonempty) (hconn : D.incidence.DualConnected U)
    (hminimal : ∀ C ⊆ D.incidence.boundary U, EvenEdges id C → C = ∅ ∨ C = D.incidence.boundary U) :
    D.planeRegion U = TauCeti.filledHull (D.planeBoundary U) := by
  classical
  let C := D.planeBoundary U
  let H := D.planeRegion U
  have hJ := D.planeBoundary_isJordan hU hne hminimal
  have hFull := D.planar_hull_contains_filledHull hU hne hminimal
  obtain ⟨e,heC,heI,heH⟩ := hJ.exists_homeomorph_image_sphere
  have hinside : e 0 ∈ TauCeti.filledHull C \ C := heI ▸ Set.mem_image_of_mem _ (mem_ball_self zero_lt_one)
  obtain ⟨x,⟨f,hf,hsub⟩,hx⟩ := hFull hinside.1
  have hxb : x ∉ cycleCarrier D.complex (D.incidence.boundary U) := fun h => hinside.2 (hx ▸ Set.mem_image_of_mem _ h)
  let F : TauCeti.SetLike.Face D.complex := ⟨f,((mem_sizeFaces _ _).mp (hU hf)).1⟩
  have hFinside : ‖e.symm (D.planeEmbedding (baryPoint D.complex F))‖ < 1 :=
    (D.face_side_constant U e heC F ((mem_sizeFaces _ _).mp (hU hf)).2 x hsub hxb).mp (by rw [hx,e.symm_apply_apply,norm_zero]; norm_num)
  have hAll : ∀ g (hg : g ∈ U), ‖e.symm (D.planeEmbedding (baryPoint D.complex ⟨g,((mem_sizeFaces _ _).mp (hU hg)).1⟩))‖ < 1 := by
    intro g hg
    induction hconn f hf g hg with
    | refl => exact hFinside
    | tail _ h ih => exact (D.adjacent_triangles_side_constant hU e heC h).mp (ih h.1)
  refine subset_antisymm ?_ hFull
  rintro y ⟨z,⟨g,hg,hz⟩,rfl⟩
  by_cases hzC : z ∈ cycleCarrier D.complex (D.incidence.boundary U)
  · have hzmem : D.planeEmbedding z ∈ C := Set.mem_image_of_mem _ hzC
    change D.planeEmbedding z ∈ D.planeBoundary U at hzmem
    rw [← heC] at hzmem
    rw [← heH]
    obtain ⟨w,hw,heq⟩ := hzmem
    exact ⟨w,sphere_subset_closedBall hw,heq⟩
  · have hzI := (D.face_side_constant U e heC ⟨g,((mem_sizeFaces _ _).mp (hU hg)).1⟩
        ((mem_sizeFaces _ _).mp (hU hg)).2 z hz hzC).mpr (hAll g hg)
    rw [← heH]
    exact ⟨e.symm (D.planeEmbedding z),mem_closedBall_zero_iff.mpr hzI.le,e.apply_symm_apply _⟩

/-- The realization of the actual region is a disk, with its genuine
cycle carrier corresponding exactly to the boundary sphere. This is a
pair homeomorphism, derived via Jordan-Schoenflies, not a manifold or
shelling recognition assumption. -/
theorem regionCarrier_disk_homeo {U : Finset (Finset (Fin D.n))} (hU : U ⊆ D.incidence.faces)
    (hne : U.Nonempty) (hconn : D.incidence.DualConnected U)
    (hminimal : ∀ C ⊆ D.incidence.boundary U, EvenEdges id C → C = ∅ ∨ C = D.incidence.boundary U) :
    ∃ h : ↥(D.regionCarrier U) ≃ₜ ↥(closedBall (0 : ℝ × ℝ) 1),
      ∀ x, x.val ∈ cycleCarrier D.complex (D.incidence.boundary U) ↔ ‖(h x : ℝ × ℝ)‖ = 1 := by
  classical
  let C := D.planeBoundary U
  let H := D.planeRegion U
  have hJ := D.planeBoundary_isJordan hU hne hminimal
  have hEq := D.planar_hull_eq_filledHull hU hne hconn hminimal
  obtain ⟨e,heC,-,heH⟩ := hJ.exists_homeomorph_image_sphere
  let f : ↥(D.regionCarrier U) → ℂ := fun x => D.planeEmbedding x.val
  have hf : Topology.IsEmbedding f := D.planeEmbedding_embedding.comp Topology.IsEmbedding.subtypeVal
  have hrange : Set.range f = H := by
    ext z
    exact ⟨fun ⟨x,h⟩ => ⟨x.val,x.property,h⟩,fun ⟨x,h,h'⟩ => ⟨⟨x,h⟩,h'⟩⟩
  let h1 : ↥(D.regionCarrier U) ≃ₜ H := hf.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let h2 : ↥(closedBall (0:ℂ) 1) ≃ₜ H := (e.image (closedBall 0 1)).trans (Homeomorph.setCongr (heH.trans hEq.symm))
  let L := Complex.equivRealProdCLM
  let h3 : ↥(closedBall (0:ℂ) 1) ≃ₜ ↥(closedBall (0:ℝ × ℝ) 1) :=
    (L.unitBallHomeomorph.image (closedBall 0 1)).trans (Homeomorph.setCongr L.image_unitBallHomeomorph_closedBall)
  refine ⟨h1.trans (h2.symm.trans h3),?_⟩
  intro x
  have h1spec : (h1 x : ℂ) = D.planeEmbedding x.val := rfl
  have h2spec : ∀ z : ↥(closedBall (0:ℂ) 1), (h2 z : ℂ) = e z := fun _ => rfl
  have h2inv : (h2.symm (h1 x):ℂ) = e.symm (D.planeEmbedding x.val) := by
    apply e.injective
    rw [← h2spec,h2.apply_symm_apply,h1spec,e.apply_symm_apply]
  change x.val ∈ cycleCarrier D.complex (D.incidence.boundary U) ↔
    ‖L.unitBallHomeomorph (h2.symm (h1 x) : ℂ)‖ = 1
  rw [L.norm_unitBallHomeomorph_eq_one_iff,h2inv]
  constructor
  · intro hx
    have hp : D.planeEmbedding x.val ∈ C := Set.mem_image_of_mem _ hx
    change D.planeEmbedding x.val ∈ D.planeBoundary U at hp
    rw [← heC] at hp
    obtain ⟨z,hz,h⟩ := hp
    rw [← h,e.symm_apply_apply]
    exact mem_sphere_zero_iff_norm.mp hz
  · intro hx
    have hp : D.planeEmbedding x.val ∈ D.planeBoundary U := by
      rw [← heC]
      exact ⟨e.symm (D.planeEmbedding x.val),mem_sphere_zero_iff_norm.mpr hx,e.apply_symm_apply _⟩
    obtain ⟨z,hz,heq⟩ := hp
    exact D.planeEmbedding_embedding.injective heq ▸ hz

end DiskDomain
end RandomThresholds.LocalGlobal
