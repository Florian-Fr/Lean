module

public import TopComb.MW.LML.UpperSeam
public import TopComb.MW.LML.GeneralPositionCollapse
public import TopComb.MW.LML.FixedNeighborhood

@[expose] public section

/-!
# The ambient upper ball and the collapse of its trace spine

Use the common cut-exterior neighborhood of the actual seam face and the two
generic fillings. Its ambient member is a PL ball, avoids the other sheets,
and places the seam on its boundary. The spine of its moving-sheet trace
collapses onto the prescribed moving disk.
-/

noncomputable section

open Set Metric Topology Filter TauCeti

namespace TopComb.MW.LinearFrame.LML.CutCoordinates

open Model

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
variable {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}
variable (C : CutCoordinates D) (Q : FixedChart T)

/-- The transverse component at the seam. -/
def seamFiber : Set (Fin (d - nr) → ℝ) :=
  C.map '' ({(1 / 2 : ℝ)} ×ˢ closedBall 0 2)

theorem seamFiber_subset_cut : C.seamFiber ⊆ C.closedCut := by
  rintro _ ⟨⟨s,a⟩, ⟨hs, ha⟩, rfl⟩
  apply mem_image_of_mem
  have h : s = 1 / 2 := hs
  exact ⟨by rw [h]; norm_num, closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 3) ha⟩

/-- The seam face is the full product of the fixed chart and its normal face. -/
theorem seamFace_eq_prod : C.seamFace Q = (Q.map '' qBox k D.q' D.β) ×ˢ C.seamFiber := by
  ext p
  constructor
  · rintro ⟨z, ⟨hz, ht⟩, rfl⟩
    refine ⟨⟨SurgeryData.qPart z, ⟨hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.2⟩, rfl⟩, ?_⟩
    exact ⟨SurgeryData.uPart z, ⟨ht, mem_closedBall_zero_iff.2 hz.2.2.2.2.1⟩, rfl⟩
  · rintro ⟨⟨q, hq, heq⟩, ⟨⟨s,a⟩, ⟨rfl : s = 1 / 2, ha⟩, hes⟩⟩
    let z : D.ModelPt := (1 / 2,q.1,q.2.1,a,q.2.2)
    refine ⟨z, ⟨?_, rfl⟩, Prod.ext heq hes⟩
    exact ⟨by norm_num [z, Pt.s], by norm_num [z, Pt.s], hq.1, hq.2.1, mem_closedBall_zero_iff.1 ha, hq.2.2⟩

/-- The entire trace of the seam on the moving sheet. -/
theorem seamFace_moving : C.seamFace Q ∩ D.fi '' Cube ni = (T.tube '' tubeDomain k D.q') ×ˢ C.seamFiber := by
  rw [C.seamFace_eq_prod Q]
  exact C.moving_trace Q C.seamFiber_subset_cut

/-- The actual marked ribbon of the seam collapses onto its prescribed core. -/
theorem seamTrace_collapses (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) :
    Collapses (C.seamFace Q ∩ D.fi '' Cube ni) ((D.u '' CubeBd (k+1)) ×ˢ {C.map (1/2,0)}) := by
  let X := T.tube '' tubeDomain k D.q'
  let S := D.u '' CubeBd (k+1)
  have hS : IsCompactPolyhedron S := (L4.isCompactPolyhedron_sphere (k+1)).image D.u_pl.isPLOn
  have hXS := T.collapses_to_core hend
  have hX : IsCompactPolyhedron X := hXS.isCompactPolyhedron hS
  let ins : (Fin D.ca → ℝ) →ᴬ[ℝ] (ℝ × (Fin D.ca → ℝ)) :=
    (ContinuousAffineMap.const ℝ _ (1/2 : ℝ)).prod (ContinuousAffineMap.id ℝ _)
  let f := (ContinuousAffineMap.id ℝ (Fin nr → ℝ)).prodMap (C.map.toContinuousLinearMap.toContinuousAffineMap.comp ins)
  have hf (p : (Fin nr → ℝ) × (Fin D.ca → ℝ)) : f p = (p.1,C.map (1/2,p.2)) := rfl
  have hfi : Function.Injective f := by
    intro p q h
    rw [hf, hf] at h
    obtain ⟨hx, hy⟩ := Prod.mk.inj h
    exact Prod.ext hx (Prod.mk.inj (C.map.injective hy)).2
  have h := (LinearFrame.LML.collapses_prod_cube_zero hX (by norm_num : (0:ℝ) < 2) D.ca).image_of_isPLOn
    (hX.isCompact.prod isCompact_singleton) (isPLOn_continuousAffineMap f _) hfi.injOn
  have h1 : f '' (X ×ˢ closedBall 0 2) = X ×ˢ C.seamFiber := by
    ext p
    constructor
    · rintro ⟨q, ⟨hx, ha⟩, rfl⟩
      exact ⟨hx, ⟨(1/2,q.2), ⟨rfl,ha⟩,rfl⟩⟩
    · rintro ⟨hx, ⟨⟨s,a⟩, ⟨rfl : s = 1 / 2, ha⟩, he⟩⟩
      exact ⟨(p.1,a), ⟨hx,ha⟩, Prod.ext rfl he⟩
  let g : (Fin nr → ℝ) →ᴬ[ℝ] ((Fin nr → ℝ) × (Fin (d - nr) → ℝ)) :=
    (ContinuousAffineMap.id ℝ _).prod (ContinuousAffineMap.const ℝ _ (C.map (1/2,0)))
  have hg (U : Set (Fin nr → ℝ)) : g '' U = U ×ˢ {C.map (1/2,0)} := by
    ext p
    exact ⟨fun ⟨x,hx,e⟩ => e ▸ ⟨hx,rfl⟩, fun h => ⟨p.1,h.1,Prod.ext rfl (mem_singleton_iff.1 h.2).symm⟩⟩
  have h2 : f '' (X ×ˢ {(0 : Fin D.ca → ℝ)}) = g '' X := by
    ext p
    constructor
    · rintro ⟨⟨x,a⟩,⟨hx,rfl : a = 0⟩,rfl⟩
      exact ⟨x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(x,0),⟨hx,rfl⟩,rfl⟩
  have h3 := hXS.image_of_isPLOn hS.isCompact (isPLOn_continuousAffineMap g _) (fun _ _ _ _ he => congrArg Prod.fst he)
  rw [h1,h2] at h
  rw [C.seamFace_moving Q, ← hg]
  exact h.trans h3

end TopComb.MW.LinearFrame.LML.CutCoordinates

namespace TopComb.MW.LML.UpperSpine

open LinearFrame LinearFrame.LML

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
variable {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}
variable {C : CutCoordinates D} {Q : FixedChart T} (S : UpperSpine Q C)

/-- The actual upper filling has an obstacle-free ambient ball neighborhood,
with the common moving-sheet frontier. -/
theorem exists_ballNeighborhood : ∃ B : C.CommonNeighborhood (C.seamFace Q ∪ S.filling) D.othersᶜ,
    IsPLBallE d B.upper := by
  have hcut : S.filling ∩ Prod.snd ⁻¹' C.closedCut ⊆ C.seamFace Q := S.cut_trace.subset.trans S.base_on_face
  have hcol := S.collapses_union_face (C.seamFace_ball Q).isCompactPolyhedron'.isClosed
  exact C.exists_ballNeighborhood Q S.filling_ball.isCompactPolyhedron' S.exterior hcut hcol
    D.others_cpt.isClosed.isOpen_compl (union_subset (disjoint_left.1 (C.seamFace_off Q)) (disjoint_left.1 S.off))

/-- The trace of the spine collapses onto the moving disk, preserving that
entire disk throughout the collapse. -/
theorem traceSpine_collapses (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) :
    Collapses ((C.seamFace Q ∪ S.filling) ∩ D.fi '' Cube ni) S.moving := by
  have hsub : plBoundary (k+1) S.base ⊆ S.moving := S.moving_boundary ▸ plBoundary_subset _ _
  have h := C.seamTrace_collapses Q hend
  rw [← S.base_boundary] at h
  have hmeet : S.moving ∩ (C.seamFace Q ∩ D.fi '' Cube ni) ⊆ plBoundary (k+1) S.base :=
    fun _ hx => S.face_inter_moving.subset ⟨hx.2.1,hx.1⟩
  have hr := h.union_right S.moving_ball.isCompactPolyhedron'.isClosed hmeet
  rw [union_eq_right.2 hsub] at hr
  rwa [union_inter_distrib_right, S.moving_trace]

/-- The moving disk meets the boundary of the sheet sublevel precisely along
its own boundary once that sublevel has been recognized as a ball. -/
theorem proper_moving_of_balls {W : Set ((Fin nr → ℝ) × (Fin (d-nr) → ℝ))}
    (B : C.CommonNeighborhood (C.seamFace Q ∪ S.filling) W)
    (hN : IsPLBallE d B.upper) (hP : IsPLBallE ni B.trace) : IsProperBallPair ni (k+1) B.trace S.moving := by
  have hFI : S.moving ⊆ S.filling := fun _ hx => (S.moving_trace.symm ▸ hx).1
  have hMS : S.moving ⊆ D.fi '' Cube ni := fun _ hx => (S.moving_trace.symm ▸ hx).2
  have hPsub : S.moving ⊆ B.trace := fun _ hx => ⟨B.spine_subset (Or.inr (hFI hx)), hMS hx⟩
  have hf : Module.finrank ℝ ((Fin nr → ℝ) × (Fin (d-nr) → ℝ)) = d := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
    have := D.whitney_r
    omega
  have hbd := (B.proper_of_balls hN hP).2
  rw [plBoundary_eq_frontier_of_finrank hf hN B.upper_poly.isClosed] at hbd
  refine ⟨⟨hP,S.moving_ball,hPsub⟩, ?_⟩
  rw [← hbd, S.moving_boundary]
  ext p
  constructor
  · rintro ⟨hp, _, hfr⟩
    have hZ : p ∈ C.seamFace Q ∪ S.filling := Or.inr (hFI hp)
    have hpN := B.spine_subset hZ
    have hz : B.fn p = 0 := (B.nbhdFn.2.2 _ (B.spine_sub hZ)).2 hZ
    by_cases hk : p.2 ∈ C.closedCut
    · exact S.overlap.le ⟨S.cut_trace.le ⟨hFI hp,hk⟩,hp⟩
    · have hpint : p ∈ interior (C.carrier B.radius) := by
        by_contra hn
        exact hk (C.mem_closedCut_of_mem_frontier_carrier (B.sublevel_sub hpN).1
          ⟨subset_closure (B.spine_sub hZ),hn⟩)
      have hMnh := mem_interior_iff_mem_nhds.1 hpint
      have hcont := B.nbhdFn.1.continuousOn p (B.spine_sub hZ)
      have hlow := hcont.preimage_mem_nhdsWithin (Iio_mem_nhds (hz.trans_lt B.level_pos))
      rw [nhdsWithin_eq_nhds.2 hMnh] at hlow
      exact (hfr.2 (mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (Filter.inter_mem hMnh hlow)
        (fun x hx => ⟨hx.1,(show B.fn x < B.level from hx.2).le⟩)))).elim
  · intro hp
    have hb : p ∈ S.base := plBoundary_subset _ _ hp
    have hm : p ∈ S.moving := plBoundary_subset _ _ (S.moving_boundary.symm ▸ hp)
    have ht : p.2 ∈ C.closedCut := (S.cut_trace.symm ▸ hb).2
    exact ⟨hm, hPsub hm, B.spine_cut_frontier (Or.inr (hFI hm)) ht⟩

end TopComb.MW.LML.UpperSpine
