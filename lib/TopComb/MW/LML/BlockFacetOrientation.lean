module

public import TopComb.MW.LML.BlockFacetRescale

@[expose] public section

/-! # Orientation of the normal-facet change -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML.FacetRescale

open Set Metric TauCeti Freudenthal
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {m : ℕ}

/-- Reflection in a horizontal coordinate preserves the north cap, its entire edge,
and both of its distinguished centers. -/
private theorem horizontal_reflection (i : Fin m) :
    let R := diskCoordinateReflection i.castSucc
    (R.toHomeomorph ⟨0,cubeZero⟩).val=0 ∧
    (R.toHomeomorph ⟨northPole m,(north_mem_face m).1⟩).val=northPole m ∧
    R.MapsPair (face m) (face m) ∧ R.MapsPair (edge m) (edge m) := by
  let R := diskCoordinateReflection i.castSucc
  have last (x : Cube (m+1)) : (R.toHomeomorph x).val (Fin.last m) = x.val (Fin.last m) := by
    rw [diskCoordinateReflection_apply,negCoord_apply,ite_eq_right (Fin.castSucc_ne_last i).symm]
  have mem (x : Cube (m+1)) : (R.toHomeomorph x).val ∈ face m ↔ x.val∈face m := by
    change (_∈Cube (m+1) ∧ _=1) ↔ (_∈Cube (m+1) ∧ _=1)
    rw [last,and_iff_right (R.toHomeomorph x).2,and_iff_right x.2]
  have initNorm (x : Cube (m+1)) : ‖Fin.init (R.toHomeomorph x).val‖ = ‖Fin.init x.val‖ := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro j; change |negCoord i.castSucc x.val j.castSucc| ≤ ‖Fin.init x.val‖
      rw [abs_negCoord_apply]; exact norm_le_pi_norm (Fin.init x.val) j
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro j; change |x.val j.castSucc| ≤ ‖Fin.init (R.toHomeomorph x).val‖
      rw [← abs_negCoord_apply i.castSucc x.val j.castSucc]; exact norm_le_pi_norm (Fin.init (R.toHomeomorph x).val) j
  refine ⟨map_zero _,?_,mem,fun x => ?_⟩
  · funext j
    change negCoord i.castSucc (northPole m) j = northPole m j
    by_cases h : j = i.castSucc
    · subst j; simp [negCoord_apply,northPole]
    · simp [negCoord_apply,h]
  · change (_∈face m ∧ _∈sphere (0:V m) 1) ↔ (_∈face m ∧ _∈sphere (0:V m) 1)
    rw [mem,mem_sphere_zero_iff_norm,mem_sphere_zero_iff_norm,initNorm]

/-- For positive transverse rank the fixed normal change may be chosen concordant to the
identity. A horizontal reflection, when needed, keeps the cap, edge and pole marked. -/
theorem exists_concordant (hm : 0 < m) {r : ℝ} (hr : 0<r) (hr1 : r<1) :
    ∃ C : PLEquiv (Cube (m+1)) (Cube (m+1)), Change m r C ∧ DiskConcordant C (PLEquiv.refl _) := by
  obtain ⟨C,hC,_⟩ := exists_exact (m:=m) hr hr1
  let i : Fin m := ⟨0,hm⟩
  let R := diskCoordinateReflection i.castSucc
  rcases diskConcordant_or_reflection i.castSucc C with h|h
  · exact ⟨C,hC,h⟩
  obtain ⟨rz,rp,rf,re⟩ := horizontal_reflection i
  have ez : R.toHomeomorph ⟨0,cubeZero⟩=⟨0,cubeZero⟩ := Subtype.ext rz
  have ep : R.toHomeomorph ⟨northPole m,(north_mem_face m).1⟩=⟨northPole m,(north_mem_face m).1⟩ := Subtype.ext rp
  refine ⟨R.trans C,⟨?_,?_,rf.trans hC.facet,re.trans hC.rim⟩,?_⟩
  · change (C.toHomeomorph (R.toHomeomorph _)).val=0; rw [ez,hC.zero]
  · change (C.toHomeomorph (R.toHomeomorph _)).val=northPole m; rw [ep,hC.pole]
  apply ((DiskConcordant.refl R).comp h).congr (fun _ => rfl)
  intro x
  exact (congrArg Subtype.val (R.toHomeomorph.symm_apply_apply x)).symm

end TopComb.MW.LinearFrame.LML.FacetRescale
