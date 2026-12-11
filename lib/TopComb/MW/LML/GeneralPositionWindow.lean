module

public import TopComb.MW.LML.GeneralPositionCut
public import TopComb.MW.LML.UpperCut

@[expose] public section

/-!
# Transverse scale and apex choices for the upper ball

The raised disk is chosen first. In the prescribed splitting of the transverse
coordinates its projection is a compact polyhedron of dimension at most
`k + 1`, disjoint from zero. The cut can then be scaled so that every cone on
the raised disk from an open set of ambient apices misses the whole closed cut.
-/

noncomputable section

open Set Metric Module TopComb Topology

namespace TopComb.MW.LML

open LinearFrame LinearFrame.LML

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}

/-- Dimension upper bound in the finite affine covering sense for a PL ball. -/
theorem dimLE_of_isPLBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} {B : Set E} (hB : IsPLBallE m B) : DimLE B m := by
  obtain ⟨e⟩ := hB
  obtain ⟨f, hf, hfe⟩ := e.exists_isPLOn_toFun
  have hd := L4.CutDown.dimLE_image' (hf.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional (isCompact_unitCube m))
  apply hd.mono _ le_rfl
  intro y hy
  let x := e.toHomeomorph.symm ⟨y, hy⟩
  exact ⟨x, x.2, (hfe x).trans (congrArg Subtype.val (e.toHomeomorph.apply_symm_apply ⟨y, hy⟩))⟩

/-- An open set of apices above the top face, and a fitted cut that every
corresponding cone on the raised disk misses. The bound `η < τ` leaves a
nonempty vertical interval below the raised boundary for the attaching strip. -/
theorem exists_upperApexWindow (D : SurgeryData d ni nr k)
    (e : (ℝ × (Fin D.ca → ℝ)) ≃L[ℝ] (Fin (d - nr) → ℝ)) {τ : ℝ} (hτ : 0 < τ)
    (hτball : e (τ, 0) ∈ ball 0 1) {B : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ))}
    (hB : IsPLBallE (k + 1) B) (hB0 : (0 : Fin (d - nr) → ℝ) ∉ Prod.snd '' B) :
    ∃ (C : CutCoordinates D) (η : ℝ) (W : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ))),
      0 < η ∧ η < τ ∧ (∀ z, C.map z = η • e z) ∧ IsOpen W ∧ W.Nonempty ∧ W ⊆ ball 0 1 ∧
      (∀ a ∈ W, η / 2 < (e.symm a.2).1) ∧
      (∀ z ∈ C.closedCut, (e.symm z).1 ≤ η / 2) ∧
      ∀ a ∈ W, Disjoint (coneSet a B) (Prod.snd ⁻¹' C.closedCut) := by
  let P := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ (Fin nr → ℝ) (Fin (d - nr) → ℝ))
  let K := P '' B
  let O : Set (ℝ × (Fin D.ca → ℝ)) := {z | τ / 2 < z.1} ∩ e ⁻¹' ball 0 1
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_fst).inter (isOpen_ball.preimage e.continuous)
  have hOne : O.Nonempty := ⟨(τ, 0), half_lt_self hτ, hτball⟩
  have hK : IsCompactPolyhedron K := (hB.some.isCompactPolyhedron (isCell_unitCube _).isCompactPolyhedron).image
    (TauCeti.isPLOn_continuousAffineMap P.toContinuousAffineMap B)
  have hK0 : (0 : ℝ × (Fin D.ca → ℝ)) ∉ K := by
    rintro ⟨z, hz, he⟩
    apply hB0
    exact ⟨z, hz, e.symm.injective (he.trans (map_zero _).symm)⟩
  have hd := (dimLE_of_isPLBall hB).image P.toLinearMap.toAffineMap
  have hwr := D.whitney_r
  have hkw := D.k_le
  obtain ⟨v, hv, δ, hδ, hδO, hgap⟩ := exists_apexNeighborhood hK hd hK0 (by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
    unfold SurgeryData.ca
    omega) hO hOne
  obtain ⟨C, η, hη, hη', he⟩ := exists_scaled_cutCoordinates D e (η₀ := min τ (δ / 3)) (lt_min hτ (by positivity))
  let W : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ)) := ball 0 1 ∩ P ⁻¹' ball v δ
  have hητ := hη'.trans_le (min_le_left _ _)
  refine ⟨C, η, W, hη, hητ, he, isOpen_ball.inter (isOpen_ball.preimage P.continuous), ?_, inter_subset_left, ?_, ?_, ?_⟩
  · refine ⟨(0, e v), mem_ball_zero_iff.2 (max_lt (by simp) (mem_ball_zero_iff.1 hv.2)), ?_⟩
    change e.symm (e v) ∈ ball v δ
    simpa using mem_ball_self hδ (x := v)
  · intro a ha
    exact lt_trans (by linarith) (hδO ha.2).1
  · rintro z ⟨p, hp, rfl⟩
    rw [he p, map_smul, e.symm_apply_apply]
    change η * p.1 ≤ η / 2
    nlinarith [mul_le_mul_of_nonneg_left hp.1.2 hη.le]
  · intro a ha
    apply disjoint_left.2
    rintro _ ⟨z, hz, t, ht, rfl⟩ hcut
    obtain ⟨p, hp, hpc⟩ := hcut
    have hp3 : ‖p‖ ≤ 3 := by
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_closedBall_zero_iff.1 hp.2⟩
    have hP : P (t • z + (1 - t) • a) = η • p := by
      change e.symm (t • z + (1 - t) • a).2 = η • p
      rw [← hpc, he p, map_smul, e.symm_apply_apply]
    have hnorm : P (t • z + (1 - t) • a) ∈ closedBall 0 δ := by
      rw [hP, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hη.le]
      nlinarith [hη'.trans_le (min_le_right _ _), mul_le_mul_of_nonneg_left hp3 hη.le]
    exact disjoint_left.1 (hgap _ ha.2) ⟨P z, mem_image_of_mem _ hz, t, ht, by simp⟩ hnorm

end TopComb.MW.LML
