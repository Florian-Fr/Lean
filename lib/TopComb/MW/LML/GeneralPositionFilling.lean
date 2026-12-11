module

public import TopComb.MW.LML.GeneralPositionWindow

@[expose] public section

/-!
# Filling the seam and moving disks with prescribed contact

The two disks with their common boundary form the sphere to be coned. The apex
window controls the cut, while the dimension estimates on the moving sheet
and the other sheets control both of those traces simultaneously.
-/

noncomputable section

open Set Metric Module TopComb

namespace TopComb.MW.LML

open LinearFrame LinearFrame.LML

/-- A PL ball considered as a pair with itself is standard. -/
theorem isStdBallPair_self_of_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {B : Set E} (hB : IsPLBallE m B) : IsStdBallPair m m B B := by
  let e := (isPLBall_crossBall m).some.symm.trans hB.some
  exact ⟨le_rfl, subset_rfl, e, fun x => ⟨fun _ i hi => (i.isLt.not_ge hi).elim, fun _ => (e.toHomeomorph x).2⟩⟩

/-- Two PL disks meeting exactly along their common full boundary form a PL sphere. -/
theorem isPLSphere_union_disks {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} {B P R : Set E} (hb : IsPLBallE (m + 1) B)
    (hp : IsPLBallE (m + 1) P) (hbd : plBoundary (m + 1) B = R)
    (hpd : plBoundary (m + 1) P = R) (hi : B ∩ P = R) : IsPLSphere (m + 1) (B ∪ P) := by
  obtain ⟨e, _, _, _⟩ := (isStdBallPair_self_of_ball hb).exists_glue (isStdBallPair_self_of_ball hp)
    (hi.trans hbd.symm) (hpd.trans hbd.symm) (by rw [hbd, hpd, inter_eq_right.2
      (hbd ▸ plBoundary_subset _ _), inter_eq_right.2 (hpd ▸ plBoundary_subset _ _)])
  exact (isPLSphere_crossSphere (m + 1)).of_plEquiv e

/-- The ambient filling ball for the two disks in a fitted cut. The free part
avoids the full closed cut, the entire moving sheet, and all the other sheets.
The dimensions and the combined obstacle bound follow from the surgery datum. -/
theorem exists_upperFilling {d ni nr k : ℕ} (D : SurgeryData d ni nr k)
    (hm : 2 * k + 3 ≤ ni + nr - d) (C : CutCoordinates D)
    (e : (ℝ × (Fin D.ca → ℝ)) ≃L[ℝ] (Fin (d - nr) → ℝ)) {η : ℝ}
    {P B K R W : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ))}
    (hP : IsPLBallE (k + 1) P) (hB : IsPLBallE (k + 1) B)
    (hpd : plBoundary (k + 1) P = R) (hbd : plBoundary (k + 1) B = R) (hint : B ∩ P = R)
    (hfree : Disjoint (B ∪ P) D.others) (hY : (B ∪ P) ∩ D.fi '' Cube ni = P)
    (hC : (B ∪ P) ∩ Prod.snd ⁻¹' C.closedCut = B) (hE : B ∪ P ⊆ C.exterior)
    (hW : IsOpen W) (hWne : W.Nonempty) (hWV : W ⊆ ball 0 1)
    (hup : ∀ a ∈ W, η / 2 < (e.symm a.2).1) (hcut : ∀ z ∈ C.closedCut, (e.symm z).1 ≤ η / 2)
    (hgap : ∀ a ∈ W, Disjoint (coneSet a K) (Prod.snd ⁻¹' C.closedCut))
    (hcover : B ∪ P ⊆ K ∪ {z | η / 2 ≤ (e.symm z.2).1}) :
    ∃ H, IsPLBallE (k + 2) H ∧ plBoundary (k + 2) H = B ∪ P ∧ H ⊆ C.exterior ∧
      H ∩ Prod.snd ⁻¹' C.closedCut = B ∧ H ∩ D.fi '' Cube ni = P ∧ Disjoint H D.others := by
  let L := (LinearMap.fst ℝ ℝ (Fin D.ca → ℝ)).comp (e.symm.toLinearMap.comp
    (LinearMap.snd ℝ (Fin nr → ℝ) (Fin (d - nr) → ℝ)))
  let Y := D.fi '' Cube ni ∪ D.others
  have hS := isPLSphere_union_disks hB hP hbd hpd hint
  have hSd := (dimLE_of_isPLBall hB).union (dimLE_of_isPLBall hP)
  have hwi := D.whitney_i
  have hwr := D.whitney_r
  have hkw := D.k_le
  have hdY : DimLE Y ((d : ℤ) - k - 3) := ((L4.CutDown.dimLE_image' D.fi_pl).mono subset_rfl (by omega)).union D.others_dim
  obtain ⟨H, hH, hHd, hHV, hHY, hHC⟩ := exists_spanningBall_atCut hS hSd hdY
    (by rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]; omega)
    (by rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]; omega)
    hW hWne hWV (convex_ball 0 1) (fun x hx => (hE hx).1) L (fun _ hz => hcut _ hz) hcover hup hgap
  have hcut' := hHC.trans hC
  have hHdP : P ⊆ H := subset_union_right.trans (hHd ▸ plBoundary_subset _ _)
  refine ⟨H, hH, hHd, fun x hx => ⟨hHV hx, fun hi => ?_⟩, hcut', Subset.antisymm ?_ ?_, disjoint_left.2 ?_⟩
  · have hmem : x ∈ B := hcut' ▸ (show x ∈ H ∩ Prod.snd ⁻¹' C.closedCut from ⟨hx, (show x.2 ∈ C.closedCut from interior_subset hi)⟩)
    exact (hE (Or.inl hmem)).2 hi
  · rintro x ⟨hx, hy⟩
    have hmem := hHY ▸ (show x ∈ H ∩ Y from ⟨hx, Or.inl hy⟩)
    exact hY ▸ (show x ∈ (B ∪ P) ∩ D.fi '' Cube ni from ⟨hmem.1, hy⟩)
  · intro x hx
    exact ⟨hHdP hx, ((show x ∈ (B ∪ P) ∩ D.fi '' Cube ni from hY.symm ▸ hx)).2⟩
  · intro x hx ho
    have hmem := hHY ▸ (show x ∈ H ∩ Y from ⟨hx, Or.inr ho⟩)
    exact disjoint_left.1 hfree hmem.1 ho

end TopComb.MW.LML
