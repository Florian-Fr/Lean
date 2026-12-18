module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

/-!
# Generic parameters by a dimension count

The injective Whitney move (`PLTop/Whitney/InjStatement.lean`) chooses several parameters
generically: the bend of the band of the core disk, the apex and the cap of the core, and the
correction of the frame field. In each case the bad parameters form a set that is covered by
finitely many images of sets of smaller dimension under maps that are Lipschitz near each point.
Such a set has Hausdorff dimension less than the dimension of the parameter space, so its
complement is dense (Mathlib's `dimH_image_le_of_locally_lipschitzOn` and
`dense_compl_of_dimH_lt_finrank`).

* `dimH_image_le_of_locallyLipschitz`: the image of a subset of `ℝ^m` under a map that is
  Lipschitz near each point has Hausdorff dimension `≤ m`.
* `exists_mem_forall_notMem_image`: in every nonempty open set of a finite-dimensional space `V`
  there is a point outside finitely many such images, if all `m i < dim V`.
-/

noncomputable section

open Set Filter Topology Module
open scoped NNReal

namespace TopComb

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- The image of a subset of `ℝ^m` under a map that is Lipschitz near each point of the subset
has Hausdorff dimension at most `m`. -/
theorem dimH_image_le_of_locallyLipschitz {m : ℕ} {s : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → V} (hf : ∀ x ∈ s, ∃ C : ℝ≥0, ∃ t ∈ 𝓝[s] x, LipschitzOnWith C f t) :
    dimH (f '' s) ≤ m := by
  refine (dimH_image_le_of_locally_lipschitzOn hf).trans ((dimH_mono (subset_univ s)).trans ?_)
  rw [Real.dimH_univ_eq_finrank, Module.finrank_fin_fun]

/-- **Generic parameters.** Let `f i` be Lipschitz near each point of `s i ⊆ ℝ^{m i}`, with
`m i < dim V`, for finitely many `i`. Then every nonempty open set `U ⊆ V` contains a point
outside all the images `f i '' s i`. -/
theorem exists_mem_forall_notMem_image {n : ℕ} {m : Fin n → ℕ}
    (hm : ∀ i, m i < finrank ℝ V) {s : ∀ i, Set (Fin (m i) → ℝ)} {f : ∀ i, (Fin (m i) → ℝ) → V}
    (hf : ∀ i, ∀ x ∈ s i, ∃ C : ℝ≥0, ∃ t ∈ 𝓝[s i] x, LipschitzOnWith C (f i) t)
    {U : Set V} (hU : IsOpen U) (hne : U.Nonempty) : ∃ c ∈ U, ∀ i, c ∉ f i '' s i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨c, hc⟩ := hne
    exact ⟨c, hc, fun i => i.elim0⟩
  have hV : 0 < finrank ℝ V := (Nat.zero_le _).trans_lt (hm ⟨0, hn⟩)
  set B := ⋃ i, f i '' s i with hBdef
  have hB : dimH B < finrank ℝ V := by
    rw [hBdef, dimH_iUnion]
    have hle : ∀ i, dimH (f i '' s i) ≤ ((finrank ℝ V - 1 : ℕ) : ENNReal) := fun i =>
      (dimH_image_le_of_locallyLipschitz (hf i)).trans (by
        exact_mod_cast Nat.le_sub_one_of_lt (hm i))
    refine lt_of_le_of_lt (iSup_le hle) ?_
    exact_mod_cast Nat.sub_lt hV one_pos
  obtain ⟨c, hcU, hcB⟩ := (dense_compl_of_dimH_lt_finrank hB).inter_open_nonempty U hU hne
  exact ⟨c, hcU, fun i hi => hcB (mem_iUnion.2 ⟨i, hi⟩)⟩

end TopComb
