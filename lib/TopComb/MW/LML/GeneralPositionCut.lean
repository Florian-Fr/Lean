module

public import TopComb.MW.LML.GeneralPosition

@[expose] public section

/-!
# Choosing the cut after the raised disk

A compact cone missing the origin has a positive margin uniform in a small
open set of apices. This lets the final generic apex depend on the seam and
still avoid the already chosen transverse cut. The other part of the boundary
lies at or above the top face, where the height coordinate controls contact.
-/

noncomputable section

open Set Metric Module TopComb Topology

namespace TopComb.MW.LML

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A compact cone avoiding zero stays uniformly away from zero under a small
change in its apex. -/
theorem coneGap {K : Set E} (hK : IsCompactPolyhedron K) {v : E} (hv : 0 ∉ coneSet v K) :
    ∃ δ > 0, ∀ w ∈ ball v δ, Disjoint (coneSet w K) (closedBall 0 δ) := by
  have hn := (isCompactPolyhedron_coneSet hK).isCompact.isClosed.isOpen_compl.mem_nhds hv
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hn
  refine ⟨r / 2, half_pos hr, fun w hw => disjoint_left.2 ?_⟩
  rintro _ ⟨y, hy, t, ht, rfl⟩ hx
  set x := t • y + (1 - t) • w
  have hx' : ‖x‖ ≤ r / 2 := mem_closedBall_zero_iff.1 hx
  have hd : ‖v - w‖ < r / 2 := by rwa [← dist_eq_norm, dist_comm]
  have ht' : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hb : ‖(1 - t) • (v - w)‖ < r / 2 := by
    rw [norm_smul, Real.norm_of_nonneg ht']
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans_lt hd
  have he : t • y + (1 - t) • v = x + (1 - t) • (v - w) := by dsimp [x]; module
  have hnear : t • y + (1 - t) • v ∈ ball 0 r := by
    rw [he, mem_ball_zero_iff]
    have := norm_add_le x ((1 - t) • (v - w))
    linarith
  exact (hsub hnear) ⟨y, hy, t, ht, rfl⟩

/-- Before choosing a small transverse cut, select a nonempty open set of
possible apices for which the whole cone on `K` stays outside a fixed ball. -/
theorem exists_apexNeighborhood {K W : Set E} {j : ℤ} (hK : IsCompactPolyhedron K)
    (hd : DimLE K j) (h0 : (0 : E) ∉ K) (hr : j + 1 < finrank ℝ E)
    (hW : IsOpen W) (hWne : W.Nonempty) :
    ∃ v ∈ W, ∃ δ > 0, ball v δ ⊆ W ∧
      ∀ w ∈ ball v δ, Disjoint (coneSet w K) (closedBall 0 δ) := by
  have hpt : DimLE ({0} : Set E) 0 :=
    dimLE_of_subset (subset_affineSpan ℝ _) (by rw [direction_affineSpan, vectorSpan_singleton, finrank_bot]; rfl)
  obtain ⟨v, hv, hfree⟩ := genericFilter.exists_mem hW hWne
    ((PushOffK.dimLE_lineSet hd hpt).eventually_genericFilter_not_mem (by simpa using hr))
  have hcone : (0 : E) ∉ coneSet v K := by
    rintro ⟨y, hy, t, ht, he⟩
    rcases eq_or_lt_of_le ht.2 with rfl | ht'
    · have hy0 : 0 = y := by simpa using he
      exact h0 (hy0.symm ▸ hy)
    · exact hfree (PushOffK.mem_lineSet_of_cone hy (mem_singleton (0 : E)) ht' he.symm)
  obtain ⟨r, hr, hgap⟩ := coneGap hK hcone
  obtain ⟨s, hs, hsW⟩ := Metric.isOpen_iff.1 hW v hv
  refine ⟨v, hv, min r s, lt_min hr hs, (ball_subset_ball (min_le_right _ _)).trans hsW, fun w hw => ?_⟩
  exact (hgap w (ball_subset_ball (min_le_left _ _) hw)).mono_right (closedBall_subset_closedBall (min_le_left _ _))

/-- The cone on a prescribed boundary sphere stays outside a closed cut on its
free part. Points of `K` have a uniform clearance supplied by the previous
choice, and the remaining points lie at or above the top face. -/
theorem exists_spanningBall_atCut {k : ℕ} {S Y V W C K : Set E} {j b : ℤ}
    (hS : IsPLSphere k S) (hSd : DimLE S j) (hY : DimLE Y b)
    (hsec : 2 * j + 1 < finrank ℝ E) (hjoin : j + b + 1 < finrank ℝ E)
    (hW : IsOpen W) (hWne : W.Nonempty) (hWV : W ⊆ V) (hV : Convex ℝ V) (hSV : S ⊆ V)
    (L : E →ₗ[ℝ] ℝ) {top : ℝ} (hcut : ∀ z ∈ C, L z ≤ top)
    (hcover : S ⊆ K ∪ {z | top ≤ L z}) (hup : ∀ a ∈ W, top < L a)
    (hgap : ∀ a ∈ W, Disjoint (coneSet a K) C) :
    ∃ B : Set E, IsPLBallE (k + 1) B ∧ plBoundary (k + 1) B = S ∧
      B ⊆ V ∧ B ∩ Y = S ∩ Y ∧ B ∩ C = S ∩ C := by
  obtain ⟨a, ha, hi, hfree⟩ := exists_relativeConeApex hSd hY hsec hjoin hW hWne
  have htrace (O : Set E) (hf : ∀ y ∈ S, ∀ t ∈ Ico (0 : ℝ) 1, t • y + (1 - t) • a ∉ O) :
      coneSet a S ∩ O = S ∩ O := by
    ext z
    constructor
    · rintro ⟨⟨y, hy, t, ht, rfl⟩, hz⟩
      rcases eq_or_lt_of_le ht.2 with rfl | ht'
      · simpa using And.intro hy (by simpa using hz : y ∈ O)
      · exact False.elim (hf y hy t ⟨ht.1, ht'⟩ hz)
    · rintro ⟨hz, ho⟩
      exact ⟨⟨z, hz, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩, ho⟩
  refine ⟨coneSet a S, hS.isPLBall_coneSet hi, plBoundary_coneSet hS hi, ?_, htrace _ hfree, htrace _ ?_⟩
  · rintro _ ⟨y, hy, t, ht, rfl⟩
    exact hV (hSV hy) (hWV ha) ht.1 (sub_nonneg.2 ht.2) (by ring)
  · intro y hy t ht hz
    rcases hcover hy with hK | hu
    · exact disjoint_left.1 (hgap a ha) ⟨y, hK, t, ⟨ht.1, ht.2.le⟩, rfl⟩ hz
    · have hh := hcut _ hz
      change top ≤ L y at hu
      simp only [map_add, map_smul, smul_eq_mul] at hh
      nlinarith [mul_pos (sub_pos.2 ht.2) (sub_pos.2 (hup a ha)), mul_nonneg ht.1 (sub_nonneg.2 hu)]

end TopComb.MW.LML
