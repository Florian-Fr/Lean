module

public import AdmissiblePrescribable.Results.OrbitCollapse
public import TopComb.Cyclic.LowDimensions

@[expose] public section

/-!
# Theorem 4.5 in dimensions one and two

Theorem 4.5 of arXiv:1702.05466: for composite `r ≥ 4`, `d ≥ 1` and `n = (r-1)d` there is a
continuous map `[r]^{*(n+1)} → ℝ^d` that collapses no `ℤ/r`-orbit to one point. `theorem_4_5`
(`Section4.lean`) states this for `d ≥ 3`. This file extends the range to `d ≥ 1`, with the
exceptions `(r, d) = (4, 1), (4, 2), (9, 1)`:

* `theorem_4_5_dim_one`: `d = 1` and odd composite `r ≠ 9`;
* `theorem_4_5_all_dims`: all composite `r ≥ 4` and `d ≥ 1` apart from the three pairs;
  `theorem_4_5_all_dims_le` is the same for every `n ≤ (r-1)d`.

As in the paper, the map is a coordinate of a `ℤ/r`-map `[r]^{*(n+1)} → S(W_r^{⊕d})`
(`not_collapsesOrbit_of_equivariant`). The equivariant maps are constructed in
`TopComb/Cyclic/Map.lean` and `TopComb/Cyclic/LowDimensions.lean`. The notation is that of
`Section4.lean`.
-/

noncomputable section

namespace AffineTverbergType
open TopComb AdmissiblePrescribable

variable {r d n : ℕ}

/-- One coordinate of a `ℤ/r`-map `[r]^{*(n+1)} → S(W_r^{⊕d}) ⊆ (ℝ^d)^r` collapses no
`ℤ/r`-orbit to one point. -/
theorem not_collapsesOrbit_of_equivariant [NeZero r]
    {g : (Fin r → Fin (n + 1) → ℝ) → Fin r → Fin d → ℝ} (hgm : Set.MapsTo g (J r n) (SW r d))
    (hge : ∀ z ∈ J r n, g (tupAct (finRotate r) z) = tupAct (finRotate r) (g z))
    {z : Fin r → Fin (n + 1) → ℝ} (hz : z ∈ J r n) : ¬ CollapsesOrbit (fun z => g z 0) z := by
  intro hcol
  rw [collapsesOrbit_iff] at hcol
  have hW := hgm hz
  apply (SW_subset_Wne hW).2
  rw [← pr_of_mem_W hW.1, pr_eq_zero_iff]
  have key : ∀ a : Fin r, g z (-a) = g z 0 := by
    intro a
    have h1 : g (tupAct (finRotate r ^ a.val) z) 0 = g z 0 := by
      rw [tupAct_finRotate_pow_val]
      exact hcol a
    rw [tupAct_finRotate_pow_eq (fun z hz => tupAct_mem_J _ hz) hge _ z hz,
      tupAct_finRotate_pow_val] at h1
    simpa using h1
  intro i j
  rw [← neg_neg i, ← neg_neg j, key, key]

/-- **Theorem 4.5** for `d ≥ 1` and every `n ≤ (r-1)d`: for composite `r ≥ 4` and `d ≥ 1` with
`(r, d)` none of `(4, 1)`, `(4, 2)`, `(9, 1)` there is a continuous map `[r]^{*(n+1)} → ℝ^d` that
collapses no `ℤ/r`-orbit to one point. -/
theorem theorem_4_5_all_dims_le (hr : 4 ≤ r) (hnp : ¬ r.Prime) (hd : 1 ≤ d)
    (hne : (r, d) ∉ ({(4, 1), (4, 2), (9, 1)} : Set (ℕ × ℕ))) (hn : n ≤ (r - 1) * d) :
    ∃ f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (J r n) ∧
      ∀ z ∈ J r n, ¬ CollapsesOrbit f z := by
  have : NeZero r := ⟨by omega⟩
  obtain ⟨g, hgc, hgm, hge⟩ := exists_cyclic_equivariant_map hr hnp hd hne n hn
  exact ⟨fun z => g z 0, (continuous_apply 0).comp_continuousOn hgc,
    fun _ hz => not_collapsesOrbit_of_equivariant hgm hge hz⟩

/-- **Theorem 4.5** for `d ≥ 1`: for composite `r ≥ 4`, `d ≥ 1` and `n = (r-1)d` there is a
continuous map `[r]^{*(n+1)} → ℝ^d` that collapses no `ℤ/r`-orbit to one point, for all `(r, d)`
except `(4, 1)`, `(4, 2)` and `(9, 1)`. For `d ≥ 3` this is `theorem_4_5`. -/
theorem theorem_4_5_all_dims (hr : 4 ≤ r) (hnp : ¬ r.Prime) (hd : 1 ≤ d)
    (hne : (r, d) ∉ ({(4, 1), (4, 2), (9, 1)} : Set (ℕ × ℕ))) :
    ∃ f : (Fin r → Fin ((r - 1) * d + 1) → ℝ) → Fin d → ℝ,
      ContinuousOn f (J r ((r - 1) * d)) ∧ ∀ z ∈ J r ((r - 1) * d), ¬ CollapsesOrbit f z :=
  theorem_4_5_all_dims_le hr hnp hd hne le_rfl

/-- **Theorem 4.5** for `d = 1` and odd composite `r ≠ 9`: there is a continuous map
`[r]^{*r} → ℝ` that collapses no `ℤ/r`-orbit to one point. -/
theorem theorem_4_5_dim_one (hr : 4 ≤ r) (hnp : ¬ r.Prime) (hodd : Odd r) (h9 : r ≠ 9) :
    ∃ f : (Fin r → Fin (r - 1 + 1) → ℝ) → Fin 1 → ℝ,
      ContinuousOn f (J r (r - 1)) ∧ ∀ z ∈ J r (r - 1), ¬ CollapsesOrbit f z := by
  refine theorem_4_5_all_dims_le hr hnp le_rfl ?_ (by omega)
  have h4 : r ≠ 4 := by
    rintro rfl
    exact absurd hodd (by decide)
  simp [h4, h9]

end AffineTverbergType
