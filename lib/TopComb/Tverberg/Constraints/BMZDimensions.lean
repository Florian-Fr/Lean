module

public import TopComb.Tverberg.Constraints.BMZ
public import TopComb.Tverberg.Constraints.Distance
public import TopComb.Tverberg.Constraints.FaceInclusion

@[expose] public section

/-!
# The dimension-bound deduction from optimal colored Tverberg

The generic deduction behind Theorem 9.3 of *Tverberg plus constraints* takes
`BMZStatement r (d+1)` explicitly. For prime `r`, `TopComb.exists_colored_tverberg_partition` in
`TopComb.ColoredTverberg.Main` proves this input. Restriction to the minimal
simplex is necessary before applying the skeleton constraint.
-/

noncomputable section

open Finset

namespace TopComb

variable {r d k N c : ℕ}

/-- The skeleton constraint applied to a BMZ partition at the minimal
simplex size preserves its rainbow property. -/
theorem bmz_dimension_bound_minimal (hr : 2 ≤ r) (hBMZ : BMZStatement r (d + 1))
    (hk : (r - 1) * d ≤ r * k)
    (col : Fin ((r - 1) * (d + 2) + 1) → Fin c)
    (hcol : ∀ t, (univ.filter fun v => col v = t).card ≤ r - 1)
    (f : (Fin ((r - 1) * (d + 2) + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex ((r - 1) * (d + 2)))) :
    ∃ σ : Fin r → Finset (Fin ((r - 1) * (d + 2) + 1)),
      IsTvPartition f σ ∧ (∀ i, Set.InjOn col (σ i : Set _)) ∧
      ∀ i, (σ i).card ≤ k + 1 := by
  classical
  let K : Cx ((r - 1) * (d + 2)) := cxAtMost univ (k + 1)
  have hcard : (univ : Finset (Fin ((r - 1) * (d + 2) + 1))).card <
      (k + 1 + 1) * r := by
    simp only [card_univ, Fintype.card_fin]
    have hsub : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
    nlinarith
  have hK : TvUnavoidable r f K := tvUnavoidable_cxAtMost univ (k + 1) hcard f
  let g : (Fin ((r - 1) * (d + 2) + 1) → ℝ) → Fin 1 → ℝ :=
    fun x _ => Metric.infDist x K.space
  have hg : Continuous g := continuous_pi fun _ => Metric.continuous_infDist_pt K.space
  obtain ⟨σ, x, _, hdisj, hx, heq, hgeq, hrain⟩ :=
    hBMZ.equal_constraints (by simp [Nat.add_assoc]) col hcol f g hf hg.continuousOn
  have hrpos : 0 < r := by omega
  have hmem := supports_mem_unavoidable_of_equal_infDist hrpos hdisj hx heq
    (fun _ : Fin 1 => K) (fun _ => hK) (fun i j t => congrFun (hgeq i j) t)
  refine ⟨fun i => supp (x i), IsTvPartition.supports hrpos hdisj hx heq,
    fun i => (hrain i).mono (hx i).2, fun i => ?_⟩
  simpa [K, cxAtMost] using (hmem i 0).2

/-- Colored Tverberg with the sharp uniform face-dimension bound,
conditional on BMZ in one higher dimension. -/
theorem exists_bmz_dimension_bound (hr : 2 ≤ r) (hBMZ : BMZStatement r (d + 1))
    (hk : (r - 1) * d ≤ r * k) (hN : (r - 1) * (d + 2) ≤ N)
    (col : Fin (N + 1) → Fin c)
    (hcol : ∀ t, (univ.filter fun v => col v = t).card ≤ r - 1)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ ∧
      (∀ i, Set.InjOn col (σ i : Set _)) ∧ ∀ i, (σ i).card ≤ k + 1 := by
  classical
  let e : Fin ((r - 1) * (d + 2) + 1) ↪ Fin (N + 1) := Fin.castLEEmb (by omega)
  obtain ⟨σ, hσ, hrain, hdim⟩ := bmz_dimension_bound_minimal hr hBMZ hk (col ∘ e)
    (fun t => (color_class_card_comp_embedding_le e col t).trans (hcol t))
    (f ∘ pushVert e) (hf.comp (continuous_pushVert e).continuousOn
      (fun _ hx => pushVert_mem_Simplex e hx))
  exact ⟨fun i => (σ i).map e, hσ.push e,
    fun i => rainbow_map_of_comp_embedding e col (hrain i),
    fun i => by simpa only [card_map] using hdim i⟩

end TopComb
