module

public import NeuralCodes.Grid

/-!
# A compact cubical realization for the test in Lemma 4.2

Normalize nonnegative coordinates by their largest entry instead of their sum. The
resulting polyhedron is a finite union of closed faces of the unit box. Positive
rescaling preserves the supporting face in either direction.
-/

@[expose] public section

namespace NeuralCodes.Grid

open Set

variable {n : ℕ} (K : Complex n)

/-- On the part of the unit box where some coordinate equals one, it suffices to require
that the support be contained in a face. -/
private theorem cube_eq :
    cube K = {x : E n | ∀ i, 0 ≤ x i ∧ x i ≤ 1} ∩
      ({x | ∃ i, x i = 1} ∩ ⋃ σ ∈ K, ⋂ i ∉ σ, {x | x i ≤ 0}) := by
  ext x
  simp only [cube, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter]
  refine and_congr_right fun _ => and_congr_right fun h => ?_
  constructor
  · intro hx
    exact ⟨_, hx, fun i hi => le_of_not_gt fun h' => hi (mem_posSet.mpr h')⟩
  · rintro ⟨σ, hσ, hsub⟩
    apply (K.isRelLowerSet_faces hσ).2
    · intro i hi
      by_contra hn
      exact (mem_posSet.mp hi).not_ge (hsub i hn)
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, mem_posSet.mpr (hi ▸ zero_lt_one)⟩

private theorem isClosed_cube : IsClosed (cube K) := by
  rw [cube_eq, ofPred_forall, ofPred_exists]
  refine IsClosed.inter (isClosed_iInter fun i => ?_) (IsClosed.inter
    (isClosed_iUnion_of_finite fun i => ?_) (isClosed_iUnion_of_finite fun σ => ?_))
  · rw [ofPred_and]
    exact (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) continuous_const)
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_iUnion_of_finite fun _ => isClosed_iInter fun i =>
      isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

theorem sup_norm_cube {x : E n} (hx : x ∈ cube K) : ‖x.ofLp‖ = 1 := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_of_nonneg (hx.1 i).1]
    exact (hx.1 i).2
  · obtain ⟨i, hi⟩ := hx.2.1
    have h := norm_le_pi_norm x.ofLp i
    rwa [Real.norm_of_nonneg (hx.1 i).1, hi] at h

/-- The cubical realization in the grid test for Lemma 4.2 is compact. -/
theorem isCompact_cube : IsCompact (cube K) := by
  have h := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_closedBall 0 1)
  apply h.of_isClosed_subset (isClosed_cube K)
  intro x hx
  rw [mem_preimage, Metric.mem_closedBall, dist_zero_right]
  exact (sup_norm_cube K hx).le

theorem sup_norm_pos (x : geomReal K) : 0 < ‖x.val.ofLp‖ := by
  have hx := (mem_cellUnion.mp x.property).1
  obtain ⟨i, hi⟩ := posSet_nonempty hx
  have h := norm_le_pi_norm x.val.ofLp i
  rw [Real.norm_of_nonneg (hx.1 i)] at h
  exact (mem_posSet.mp hi).trans_le h

theorem cube_sum_pos (x : cube K) : 0 < ∑ i, x.val i := by
  obtain ⟨i, hi⟩ := x.property.2.1
  exact Finset.sum_pos' (fun j _ => (x.property.1 j).1)
    ⟨i, Finset.mem_univ _, hi ▸ zero_lt_one⟩

theorem to_cube (x : geomReal K) : ‖x.val.ofLp‖⁻¹ • x.val ∈ cube K := by
  obtain ⟨hx, hK⟩ := mem_cellUnion.mp x.property
  have ht := sup_norm_pos K x
  refine ⟨fun i => ?_, ?_, by rwa [posSet_smul (inv_pos.mpr ht)]⟩
  · simp only [PiLp.smul_apply, smul_eq_mul]
    refine ⟨mul_nonneg (inv_pos.mpr ht).le (hx.1 i), (inv_mul_le_iff₀ ht).mpr ?_⟩
    rw [mul_one, ← Real.norm_of_nonneg (hx.1 i)]
    exact norm_le_pi_norm _ i
  · have hn : (Finset.univ : Finset (Fin n)).Nonempty := by
      obtain ⟨j, -⟩ := posSet_nonempty hx
      exact ⟨j, Finset.mem_univ _⟩
    obtain ⟨i, -, hi⟩ := Finset.univ.exists_max_image x.val.ofLp hn
    have hmax : ‖x.val.ofLp‖ = x.val i := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (hx.1 i)).mpr fun j => ?_) ?_
      · rw [Real.norm_of_nonneg (hx.1 j)]
        exact hi j (Finset.mem_univ _)
      · rw [← Real.norm_of_nonneg (hx.1 i)]
        exact norm_le_pi_norm _ _
    refine ⟨i, ?_⟩
    rw [PiLp.smul_apply, smul_eq_mul, ← hmax, inv_mul_cancel₀ ht.ne']

theorem of_cube (x : cube K) : (∑ i, x.val i)⁻¹ • x.val ∈ geomReal K := by
  have ht := cube_sum_pos K x
  apply mem_cellUnion.mpr
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · exact mul_nonneg (inv_pos.mpr ht).le (x.property.1 i).1
  · simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ ht.ne']
  · rw [posSet_smul (inv_pos.mpr ht)]
    exact x.property.2.2

/-- Normalize by the largest coordinate. The inverse normalizes by the sum. -/
noncomputable def normalize : geomReal K ≃ₜ cube K where
  toFun x := ⟨_, to_cube K x⟩
  invFun x := ⟨_, of_cube K x⟩
  left_inv x := by
    apply Subtype.ext
    change (∑ i, (‖x.val.ofLp‖⁻¹ • x.val) i)⁻¹ • ‖x.val.ofLp‖⁻¹ • x.val = x.val
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, (mem_cellUnion.mp x.property).1.2,
      mul_one, inv_inv, smul_inv_smul₀ (sup_norm_pos K x).ne']
  right_inv x := by
    apply Subtype.ext
    change ‖((∑ i, x.val i)⁻¹ • x.val).ofLp‖⁻¹ • (∑ i, x.val i)⁻¹ • x.val = x.val
    rw [WithLp.ofLp_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (cube_sum_pos K x)).le,
      sup_norm_cube K x.property, mul_one, inv_inv, smul_inv_smul₀ (cube_sum_pos K x).ne']
  continuous_toFun := by
    have hc : Continuous fun x : geomReal K => ‖x.val.ofLp‖ :=
      ((PiLp.continuous_ofLp _ _).comp continuous_subtype_val).norm
    exact ((hc.inv₀ fun x => (sup_norm_pos K x).ne').smul continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have hc : Continuous fun x : cube K => ∑ i, x.val i := by fun_prop
    exact ((hc.inv₀ fun x => (cube_sum_pos K x).ne').smul continuous_subtype_val).subtype_mk _

theorem posSet_normalize (x : geomReal K) :
    posSet (normalize K x).val = posSet x.val :=
  posSet_smul (inv_pos.mpr (sup_norm_pos K x))

/-- Contractibility in the cubical model is the contractibility of Lemma 4.2. -/
theorem contractible_cube_iff : ContractibleSpace (cube K) ↔ IsContractible K := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_geomReal K
  exact (normalize K).contractibleSpace_iff.symm.trans e.contractibleSpace_iff

end NeuralCodes.Grid
