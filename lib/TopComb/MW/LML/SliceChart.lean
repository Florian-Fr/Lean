module

public import TopComb.MW.LinearFrame.SurgeryData
public import TopComb.Unknot.CubeForms
public import TopComb.PLMfd.SliceManifold

@[expose] public section

/-!
# A stable Euclidean chart for the slice

The moving sheet has an exact product slab along the fixed sheet. Restrict its given
PL parametrization to that slab. This realizes the product of the open slice with a
normal open cube as an open subset of the sheet's Euclidean parameter space, in the
original parametrization. It is the geometric input to stable tangent triviality in
the annulus-tube construction.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.SurgeryData

open Set Metric TauCeti

variable {d ni nr k : ℕ}

/-- Properness detects membership in the open ambient cube in the moving sheet's original
parameters. -/
theorem image_mem_ball_iff (D : SurgeryData d ni nr k) {x : Fin ni → ℝ} (hx : x ∈ Cube ni) :
    D.fi x ∈ ball 0 1 ↔ x ∈ ball 0 1 := by
  have he := D.fi_proper x hx
  have hf := mem_closedBall_zero_iff.1 (D.fi_maps hx)
  have hs := mem_closedBall_zero_iff.1 hx
  change D.fi x ∈ sphere 0 1 ↔ x ∈ sphere 0 1 at he
  simp only [mem_sphere_zero_iff_norm] at he
  simp only [mem_ball_zero_iff]
  constructor
  · intro h
    exact lt_of_le_of_ne hs fun h' => h.ne (he.mpr h')
  · intro h
    exact lt_of_le_of_ne hf fun h' => h.ne (he.mp h')

/-- A single open PL chart for a stabilization of the entire open slice. Its open domain
is the part of the original parameter cube mapping to the chosen transverse window. -/
theorem exists_stableSliceChart (D : SurgeryData d ni nr k) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ball 0 ε ⊆ D.U ∧
    ∃ W : Set (Fin ni → ℝ), IsOpen W ∧ W ⊆ ball 0 1 ∧
    ∃ e : PLEquiv W ((D.M ∩ ball 0 1) ×ˢ ball (0 : Fin (d - nr) → ℝ) ε),
      ∀ z : W, (e.toHomeomorph z : (Fin nr → ℝ) × (Fin (d - nr) → ℝ)) = D.fi z := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 D.U_nhds
  let ε := min δ 1
  have hε : 0 < ε := lt_min hδ one_pos
  have hεU : ball 0 ε ⊆ D.U := (ball_subset_ball (min_le_left _ _)).trans hδU
  let W := ball (0 : Fin ni → ℝ) 1 ∩ D.fi ⁻¹' (univ ×ˢ ball (0 : Fin (d - nr) → ℝ) ε)
  let S := (D.M ∩ ball 0 1) ×ˢ ball (0 : Fin (d - nr) → ℝ) ε
  have hopen : IsOpen W := (D.fi_pl.continuousOn.mono ball_subset_closedBall).isOpen_inter_preimage
    isOpen_ball (isOpen_univ.prod isOpen_ball)
  have hWC : W ⊆ Cube ni := inter_subset_left.trans ball_subset_closedBall
  have hSY : S ⊆ D.fi '' Cube ni := fun z hz =>
    (D.vert z.1 (D.M_sub hz.1.1) z.2 (hεU hz.2)).mpr hz.1.1
  let H := PLEquiv.ofInjOn' (isCell_closedBall ni).isCompactPolyhedron D.fi_pl.isPLOn D.fi_inj
    (rfl : D.fi '' Cube ni = _)
  have hH (z : Cube ni) : (H.toHomeomorph z : (Fin nr → ℝ) × (Fin (d - nr) → ℝ)) = D.fi z :=
    PLEquiv.ofInjOn'_apply _ _ _ _ z
  have hpair : H.MapsPair W S := by
    intro z
    rw [hH]
    constructor
    · intro hz
      have ht : (D.fi z).2 ∈ ball 0 1 := ball_subset_ball (min_le_right δ 1) hz.2
      have hf : D.fi z ∈ ball 0 1 := by
        rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
        exact ⟨mem_ball_zero_iff.1 hz.1.2, mem_ball_zero_iff.1 ht⟩
      exact ⟨(D.image_mem_ball_iff z.2).mp hf, mem_univ _, hz.2⟩
    · intro hz
      have hf := (D.image_mem_ball_iff z.2).mpr hz.1
      have hp : (D.fi z).1 ∈ ball 0 1 := by
        rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hf
        exact mem_ball_zero_iff.2 hf.1
      have hv := D.vert (D.fi z).1 (ball_subset_closedBall hp) (D.fi z).2 (hεU hz.2.2)
      exact ⟨⟨hv.mp (mem_image_of_mem _ z.2), hp⟩, hz.2.2⟩
  refine ⟨ε, hε, min_le_right _ _, hεU, W, hopen, inter_subset_left,
    H.restrictPair hWC hSY hpair, fun z => ?_⟩
  rw [PLEquiv.restrictPair_apply]
  exact hH ⟨z, hWC z.2⟩

/-- Every point of the slice lying in the open fixed sheet is intrinsically interior.
This includes points on corners of the chosen polyhedral parametrization of the slice. -/
theorem isPLInteriorPoint_of_mem_openSlice (D : SurgeryData d ni nr k) {x : Fin nr → ℝ}
    (hx : x ∈ D.M ∩ ball 0 1) : IsPLInteriorPoint (ni + nr - d) D.M x := by
  let Y := D.fi '' Cube ni
  obtain ⟨a,ha,hU⟩ := Metric.mem_nhds_iff.1 D.U_nhds
  have hz : (0 : Fin (d-nr) → ℝ) ∈ ball 0 a := mem_ball_self ha
  have hv (p : Fin nr → ℝ) (t : Fin (d - nr) → ℝ) (ht : t ∈ ball 0 a) :
      (p,t) ∈ Y ↔ p ∈ D.M := by
    by_cases hp : p ∈ Cube nr
    · exact D.vert p hp t (hU ht)
    · refine ⟨?_, fun h => False.elim (hp (D.M_sub h))⟩
      rintro ⟨z, h, he⟩
      have hb := D.fi_maps h
      rw [he, mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hb
      exact False.elim (hp (mem_closedBall_zero_iff.2 hb.1))
  have hslice : {p | (p, (0 : Fin (d-nr) → ℝ)) ∈ Y} = D.M :=
    Set.ext fun p => hv p 0 hz
  let e := PLEquiv.ofInjOn (isCell_closedBall ni).isCompactPolyhedron D.fi_pl.isPLOn D.fi_inj
  have hY := (isPLBall_closedBall ni).of_plEquiv e
  have hxy : (x, (0 : Fin (d-nr) → ℝ)) ∈ Y := (hv x 0 hz).2 hx.1
  have hinter : IsPLInteriorPoint ni Y (x,0) := by
    refine ⟨Y, subset_rfl, hY, self_mem_nhdsWithin, ?_⟩
    obtain ⟨z,h,he⟩ := hxy
    have he' : (e.toHomeomorph ⟨z,h⟩ : (Fin nr → ℝ) × (Fin (d-nr) → ℝ)) = D.fi z :=
      rfl
    rw [← he, ← he', e.image_plBoundary (isPLBall_closedBall ni), plBoundary_closedBall]
    change z ∉ sphere 0 1
    have hb : D.fi z ∈ ball 0 1 := by
      rw [he, mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      exact ⟨mem_ball_zero_iff.1 hx.2, by simp⟩
    exact fun hzero => (mem_ball_zero_iff.1 hb).ne (mem_sphere_zero_iff_norm.1 ((D.fi_proper z h).2 hzero))
  have h := (isPLInteriorPoint_slice_iff ha hY.isPLManifold
    (fun p t ht => (hv p t ht).trans (hv p 0 hz).symm) hxy).2 hinter
  have hr := D.whitney_r
  rwa [hslice, show ni - (d-nr) = ni+nr-d by omega] at h

end TopComb.MW.LinearFrame.SurgeryData
