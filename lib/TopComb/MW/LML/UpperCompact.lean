module

public import TopComb.MW.LML.UpperCut
public import TopComb.PLMfd.Absorb
public import TopComb.Unknot.CollarPush
public import TopComb.Unknot.GaugeChart

@[expose] public section

/-!
# Compact carriers for the upper neighborhood

A compact spine in the open cut exterior fits in the interior of a smaller
cube. Removing the open cut from this smaller closed cube gives a compact
polyhedral carrier. At the cut wall, verticality makes the relative boundary
of the moving sheet coincide with the ambient boundary of the carrier.
-/

noncomputable section

open Set Metric Topology TauCeti

namespace TopComb.MW.LinearFrame.LML.CutCoordinates

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
variable (C : CutCoordinates D)

/-- The product of a closed fixed-sheet cube with the clipped transverse exterior. -/
def carrier (r : ℝ) : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ)) :=
  closedBall 0 r ×ˢ (closedBall 0 r \ interior C.closedCut)

theorem mem_carrier_iff {p : (Fin nr → ℝ) × (Fin (d - nr) → ℝ)} {r : ℝ} :
    p ∈ C.carrier r ↔ p ∈ closedBall 0 r ∧ p.2 ∉ interior C.closedCut := by
  change (p.1 ∈ closedBall 0 r ∧ p.2 ∈ closedBall 0 r ∧ _) ↔ _
  simp only [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, and_assoc]

theorem isCompactPolyhedron_closedCut : IsCompactPolyhedron C.closedCut :=
  (UKCollar.isCompactPolyhedron_prod (UKCollar.isCompactPolyhedron_Icc (-1) (1 / 2))
    (isCell_closedBall_zero (q := D.ca) 3).isCompactPolyhedron).image
      (isPLOn_continuousAffineMap C.map.toContinuousLinearMap.toContinuousAffineMap _)

theorem closure_interior_closedCut : closure (interior C.closedCut) = C.closedCut := by
  have hconv := (convex_cutBox D.ca).linear_image C.map.toLinearMap
  have h0 : (interior C.closedCut).Nonempty := C.interior_image ▸
    ⟨_, mem_image_of_mem C.map (mem_interior_iff_mem_nhds.2 (cutBox_mem_nhds D.ca))⟩
  exact (hconv.closure_interior_eq_closure_of_nonempty_interior h0).trans
    C.isCompactPolyhedron_closedCut.isClosed.closure_eq

private theorem closure_sdiff_of_subset_interior {E : Type*} [TopologicalSpace E] {B K : Set E}
    (hB : IsClosed B) (hKB : K ⊆ interior B) : closure (B \ K) = B \ interior K := by
  apply Subset.antisymm
  · exact closure_minimal (sdiff_subset_sdiff_right interior_subset) (hB.sdiff isOpen_interior)
  · rintro x ⟨hx, hxK⟩
    by_cases h : x ∈ K
    · have hc : x ∈ closure Kᶜ := by rwa [closure_compl, mem_compl_iff]
      exact closure_mono (inter_subset_inter_left _ interior_subset)
        (isOpen_interior.inter_closure ⟨hKB h, hc⟩)
    · exact subset_closure ⟨hx, h⟩

/-- The cut fits strictly inside the transverse carrier, so excising its open
interior agrees with the polyhedral closure of a difference. -/
theorem isCompactPolyhedron_carrier {r : ℝ} (hr : C.closedCut ⊆ ball 0 r) :
    IsCompactPolyhedron (C.carrier r) := by
  have hsub : C.closedCut ⊆ interior (closedBall 0 r) :=
    hr.trans (interior_maximal ball_subset_closedBall isOpen_ball)
  rw [carrier, ← closure_sdiff_of_subset_interior isClosed_closedBall hsub]
  exact UKCollar.isCompactPolyhedron_prod (isCell_closedBall_zero r).isCompactPolyhedron
    ((isCell_closedBall_zero r).isCompactPolyhedron.closure_sdiff C.isCompactPolyhedron_closedCut)

/-- One radius less than one contains both the whole closed cut and a given
compact spine, strictly away from the outer wall of the carrier. -/
theorem exists_carrier_radius {Z : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ))}
    (hZ : IsCompact Z) (hZE : Z ⊆ C.exterior) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ C.closedCut ⊆ ball 0 r ∧ Z ⊆ ball 0 r ∧ Z ⊆ C.carrier r := by
  obtain ⟨rK, hrK, hK⟩ := exists_lt_subset_ball C.isCompactPolyhedron_closedCut.isClosed
    (show C.closedCut ⊆ ball 0 1 from fun _ ⟨v, hv, e⟩ => e ▸ (C.fits hv).2)
  obtain ⟨rZ, hrZ, hZb⟩ := exists_lt_subset_ball hZ.isClosed (show Z ⊆ ball 0 1 from
    fun _ hz => (hZE hz).1)
  let r := max (1 / 2) (max rK rZ)
  have hKr : rK ≤ r := (le_max_left rK rZ).trans (le_max_right _ _)
  have hZr : Z ⊆ ball 0 r := hZb.trans (ball_subset_ball ((le_max_right rK rZ).trans (le_max_right _ _)))
  refine ⟨r, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _),
    max_lt (by norm_num) (max_lt hrK hrZ), hK.trans (ball_subset_ball hKr), hZr, ?_⟩
  exact fun _ hz => C.mem_carrier_iff.2 ⟨ball_subset_closedBall (hZr hz), (hZE hz).2⟩

/-- Inside the open radius of the carrier, the cut accounts for every point
of the carrier frontier. -/
theorem mem_closedCut_of_mem_frontier_carrier {r : ℝ} {p : (Fin nr → ℝ) × (Fin (d - nr) → ℝ)}
    (hp : p ∈ ball 0 r) (hfr : p ∈ frontier (C.carrier r)) : p.2 ∈ C.closedCut := by
  by_contra hz
  apply hfr.2
  exact mem_interior.2 ⟨ball 0 r ∩ Prod.snd ⁻¹' C.closedCutᶜ,
    fun _ ⟨h, hk⟩ => C.mem_carrier_iff.2 ⟨ball_subset_closedBall h, fun hi => hk (interior_subset hi)⟩,
    isOpen_ball.inter (C.isCompactPolyhedron_closedCut.isClosed.isOpen_compl.preimage continuous_snd), hp, hz⟩

/-- The moving sheet clipped to the same carrier is a compact polyhedron. -/
theorem isCompactPolyhedron_movingCarrier {r : ℝ} (hr : C.closedCut ⊆ ball 0 r) :
    IsCompactPolyhedron (C.carrier r ∩ D.fi '' Cube ni) :=
  (C.isCompactPolyhedron_carrier hr).inter ((isCell_closedBall_zero 1).isCompactPolyhedron.image
    D.fi_pl.isPLOn)

/-- At every point above the closed cut the moving sheet contains the complete
cut fiber. In particular the open fiber accumulates on the sheet's cut wall. -/
theorem mem_closure_moving_fiber {p : (Fin nr → ℝ) × (Fin (d - nr) → ℝ)}
    (hx : p.1 ∈ Cube nr) (hp : p ∈ D.fi '' Cube ni) (hK : p.2 ∈ C.closedCut) :
    p ∈ closure {q ∈ D.fi '' Cube ni | q.2 ∈ interior C.closedCut} := by
  have hsub : C.closedCut ⊆ D.U := fun _ ⟨v, hv, e⟩ => e ▸ interior_subset (C.fits hv).1
  have hxM := (D.vert p.1 hx p.2 (hsub hK)).1 hp
  have hf : Continuous (fun t : Fin (d - nr) → ℝ => (p.1, t)) := continuous_const.prodMk continuous_id
  have hcl : p.2 ∈ closure (interior C.closedCut) := by rwa [C.closure_interior_closedCut]
  refine closure_mono ?_ (mem_closure_image hf.continuousAt hcl)
  rintro q ⟨t, ht, rfl⟩
  exact ⟨(D.vert _ hx _ (hsub (interior_subset ht))).2 hxM, ht⟩

/-- An upper set contained in the cut exterior places its entire contact with
the closed cut on its ambient frontier. -/
theorem mem_frontier_of_mem_closedCut {N : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ))}
    (hNE : N ⊆ C.exterior) {p : (Fin nr → ℝ) × (Fin (d - nr) → ℝ)}
    (hp : p ∈ N) (hcut : p.2 ∈ C.closedCut) : p ∈ frontier N := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure hp, ?_⟩
  have hf : Continuous (fun t : Fin (d - nr) → ℝ => (p.1, t)) := continuous_const.prodMk continuous_id
  have hcl : p.2 ∈ closure (interior C.closedCut) := by rwa [C.closure_interior_closedCut]
  refine closure_mono ?_ (mem_closure_image hf.continuousAt hcl)
  rintro q ⟨t, ht, rfl⟩ hN
  exact (hNE hN).2 ht

end TopComb.MW.LinearFrame.LML.CutCoordinates
