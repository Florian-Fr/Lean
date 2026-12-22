module

public import NeuralCodes.GridGeometry

/-!
# Discretizing a contraction of the cubical realization

Choose one coordinate of value one at each point of the cube. On a sufficiently
fine grid, uniform continuity ensures that a coordinate chosen at a nearby
space-time point is positive at the center. The support at the center is the
required common face.
-/

@[expose] public section

open scoped unitInterval

namespace NeuralCodes.Grid

variable {n m : ℕ} {K : Complex n}

private noncomputable def gridTime (hm : 0 < m) (t : Fin (m + 1)) : I :=
  ⟨(t.val : ℝ) / m, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr hm)).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ t.isLt))⟩

private theorem gridTime_zero (hm : 0 < m) : gridTime hm 0 = 0 := by
  apply Subtype.ext
  change (↑(0 : Fin (m + 1)).val : ℝ) / m = 0
  simp

private theorem gridTime_last (hm : 0 < m) : gridTime hm (Fin.last m) = 1 := by
  apply Subtype.ext
  change (m : ℝ) / m = 1
  exact div_self (Nat.cast_ne_zero.mpr hm.ne')

private theorem gridTime_dist (hm : 0 < m) {t u : Fin (m + 1)} (h : close t.val u.val) :
    dist (gridTime hm t) (gridTime hm u) ≤ 2 / (m : ℝ) := by
  rw [Subtype.dist_eq, Real.dist_eq]
  change |(t.val : ℝ) / m - (u.val : ℝ) / m| ≤ _
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h₁ : (t.val : ℝ) ≤ u.val + 2 := by exact_mod_cast h.1
  have h₂ : (u.val : ℝ) ≤ t.val + 2 := by exact_mod_cast h.2
  rw [abs_le]
  constructor <;> linarith

private theorem posSet_grid (hm : 0 < m) (q : Node K m) :
    posSet (WithLp.toLp 2 fun i => (gridTime hm (q.val i) : ℝ)) = supp q.val := by
  ext i
  simp only [mem_posSet, supp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hm)).trans Nat.cast_pos

private noncomputable def gridPoint (hm : 0 < m) (q : Node K m) : cube K :=
  ⟨WithLp.toLp 2 (fun i => (gridTime hm (q.val i) : ℝ)), fun i => (gridTime hm (q.val i)).property,
    by
      obtain ⟨i, hi⟩ := q.property.1
      refine ⟨i, ?_⟩
      change (gridTime hm (q.val i) : ℝ) = 1
      rw [hi, gridTime_last]
      rfl,
    (posSet_grid hm q).symm ▸ q.property.2⟩

private theorem fine_mesh (δ : ℝ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (hm : 0 < m), ∀ (q r : Node K m) (t u : Fin (m + 1)),
      near q r → close t.val u.val →
      dist (gridTime hm t, gridPoint hm q) (gridTime hm u, gridPoint hm r) < δ := by
  have he : UniformContinuous (fun x : Fin n → ℝ => WithLp.toLp 2 x) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.uniformContinuous
  obtain ⟨η, hη, hdist⟩ := Metric.uniformContinuous_iff.mp he δ hδ
  have hmin := lt_min hδ hη
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / min δ η)
  have hpos : 0 < (m : ℝ) := (div_pos (by norm_num) hmin).trans hm
  have hmesh : 2 / (m : ℝ) < min δ η :=
    (div_lt_iff₀ hpos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hmin).mp hm)
  refine ⟨m, Nat.cast_pos.mp hpos, ?_⟩
  intro q r t u hqr htu
  rw [Prod.dist_eq]
  refine max_lt ((gridTime_dist (Nat.cast_pos.mp hpos) htu).trans_lt (lt_min_iff.mp hmesh).1) ?_
  rw [Subtype.dist_eq]
  apply hdist
  apply (dist_pi_lt_iff hη).mpr
  intro i
  exact (gridTime_dist (Nat.cast_pos.mp hpos) (hqr i)).trans_lt (lt_min_iff.mp hmesh).2

/-- Every contractible finite complex admits a finite grid witness. Choose labels as a
function of the image under the contraction, so that the constant final map gives the
same label everywhere. -/
theorem witness_of_isContractible (h : IsContractible K) : ∃ m, Witness K m := by
  let := isCompact_iff_compactSpace.mp (isCompact_cube K)
  obtain ⟨p, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic _).mp ((contractible_cube_iff K).mpr h)
  have hu := CompactSpace.uniformContinuous_of_continuous H.continuous
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp hu 1 zero_lt_one
  obtain ⟨m, hm, hmesh⟩ := fine_mesh (K := K) δ hδ
  choose label hl using fun x : cube K => x.property.2.1
  have hmem (x : cube K) : label x ∈ posSet x.val :=
    mem_posSet.mpr (by rw [hl]; exact zero_lt_one)
  refine ⟨m, hm, label p, fun q t => label (H (gridTime hm t, gridPoint hm q)),
    PreAbstractSimplicialComplex.singleton_mem_of_mem p.property.2.2 (hmem p), ?_, ?_, ?_⟩
  · intro q
    dsimp only
    rw [gridTime_zero, H.apply_zero, ContinuousMap.id_apply, ← posSet_grid hm q]
    exact hmem (gridPoint hm q)
  · intro q
    dsimp only
    rw [gridTime_last, H.apply_one, ContinuousMap.const_apply]
  · intro q t
    let x := H (gridTime hm t, gridPoint hm q)
    refine ⟨posSet x.val, x.property.2.2, ?_⟩
    intro r u hqr htu
    let y := H (gridTime hm u, gridPoint hm r)
    have hxy : dist x y < 1 := hd (hmesh q r t u hqr htu)
    have hi := (PiLp.dist_apply_le x.val y.val (label y)).trans_lt hxy
    rw [Real.dist_eq, hl y, abs_lt] at hi
    apply mem_posSet.mpr
    change 0 < x.val (label y)
    linarith

end NeuralCodes.Grid
