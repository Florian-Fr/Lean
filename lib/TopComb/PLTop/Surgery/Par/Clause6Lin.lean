module

public import TopComb.PLTop.PLVocab
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Clause 6 near `X` for `Q` in a linear sheet (C1♭, weak (a⁺))

Near `X`, `Q ⊆ X + V` for a subspace `V` (weak (a⁺)). The U-turn points are
`X + (σ • g + c • B m + w)` with:
* `σ ≥ 0`, along the `G`-curve direction `g ∉ V`;
* `c > 0`, the box scale;
* `m` near the slab direction `u`;
* `w` small with respect to `c`.

If `B u + a • g ∉ V` for every `a ≥ 0` (`u` is on the good side), they all miss `X + V`
(`not_mem_of_good`). The proof is a tube lemma over the convex parameter.

`exists_far_margin`: a compact set of `G`-domain points whose images miss the closed set `Q` keeps a
positive margin, so the `G`-ribbon close to it also misses `Q`.
-/

noncomputable section

open Set Filter Topology Metric

namespace TopComb

namespace C6

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Tube lemma.** If `g ∉ V` and `B u + a • g ∉ V` for all `a ≥ 0`, then for `(m, w)` near
`(u, 0)` no convex combination `a • g + (1 − a) • B m + w`, `a ∈ [0, 1]`, lies in `V`. -/
theorem exists_good_nhds {k : ℕ} (B : (Fin k → ℝ) →ₗ[ℝ] E) {V : Submodule ℝ E} {g : E}
    {u : Fin k → ℝ} (hg : g ∉ V) (hu : ∀ a : ℝ, 0 ≤ a → B u + a • g ∉ V) :
    ∃ η > 0, ∀ m : Fin k → ℝ, ∀ w : E, dist m u < η → ‖w‖ < η → ∀ a ∈ Icc (0 : ℝ) 1,
      a • g + (1 - a) • B m + w ∉ V := by
  have hBc : Continuous B := LinearMap.continuous_of_finiteDimensional B
  have hVc : IsClosed (V : Set E) := V.isClosed_of_finiteDimensional
  have hev : ∀ᶠ p : (Fin k → ℝ) × E in 𝓝 (u, 0), ∀ a ∈ Icc (0 : ℝ) 1,
      a • g + (1 - a) • B p.1 + p.2 ∉ V := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun a ha => ?_
    have hF : Continuous fun z : ((Fin k → ℝ) × E) × ℝ => z.2 • g + (1 - z.2) • B z.1.1 + z.1.2 := by
      fun_prop
    have h0 : a • g + (1 - a) • B u + (0 : E) ∉ V := by
      rw [add_zero]
      intro hmem
      rcases eq_or_lt_of_le ha.2 with rfl | hlt
      · exact hg (by simpa using hmem)
      · have h1 : 0 < 1 - a := by linarith
        refine hu (a / (1 - a)) (div_nonneg ha.1 h1.le) ?_
        have : B u + (a / (1 - a)) • g = (1 - a)⁻¹ • (a • g + (1 - a) • B u) := by
          rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h1.ne', one_smul, add_comm,
            div_eq_inv_mul]
        rw [this]
        exact V.smul_mem _ hmem
    exact hF.continuousAt.eventually (hVc.isOpen_compl.mem_nhds h0)
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨η, hη, fun m w hm hw a ha => hη' (y := (m, w)) ?_ a ha⟩
  rw [Prod.dist_eq, dist_zero_right]
  exact max_lt hm hw

omit [FiniteDimensional ℝ E] in
/-- **The U-turn points miss `X + V`.** With `η` from `exists_good_nhds`: for `σ ≥ 0`, `c > 0`,
`dist m u < η` and `‖w‖ < η c`, the vector `σ • g + c • B m + w` is not in `V`. -/
theorem not_mem_of_good {k : ℕ} (B : (Fin k → ℝ) →ₗ[ℝ] E) {V : Submodule ℝ E} {g : E}
    {u : Fin k → ℝ} {η : ℝ}
    (hη : ∀ m : Fin k → ℝ, ∀ w : E, dist m u < η → ‖w‖ < η → ∀ a ∈ Icc (0 : ℝ) 1,
      a • g + (1 - a) • B m + w ∉ V)
    {σ c : ℝ} (hσ : 0 ≤ σ) (hc : 0 < c) {m : Fin k → ℝ} (hm : dist m u < η) {w : E}
    (hw : ‖w‖ < η * c) : σ • g + c • B m + w ∉ V := by
  intro hmem
  have hs : 0 < σ + c := by linarith
  have ha : σ / (σ + c) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hσ hs.le, (div_le_one hs).2 (by linarith)⟩
  have hw' : ‖(σ + c)⁻¹ • w‖ < η := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_lt_iff₀ hs]
    nlinarith [norm_nonneg w, (lt_of_le_of_lt (norm_nonneg w) hw)]
  refine hη m _ hm hw' _ ha ?_
  have h1 : 1 - σ / (σ + c) = c / (σ + c) := by field_simp; ring
  have : (σ / (σ + c)) • g + (1 - σ / (σ + c)) • B m + (σ + c)⁻¹ • w =
      (σ + c)⁻¹ • (σ • g + c • B m + w) := by
    rw [h1, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, smul_add, smul_add]
  rw [this]
  exact V.smul_mem _ hmem

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Far margin.** Let `Γ` be a compact set and `D` a closed set, with `G` continuous on
`D` and `G '' Γ` disjoint from the closed set `Q`. Then there is `η > 0` such that every point of
`D` within `η` of `Γ` maps outside `Q`. -/
theorem exists_far_margin {F' : Type*} [NormedAddCommGroup F'] {G : E → F'} {D Γ : Set E}
    {Q : Set F'} (hD : IsClosed D) (hG : ContinuousOn G D) (hΓ : IsCompact Γ)
    (hQ : IsClosed Q) (hΓQ : ∀ y ∈ Γ, G y ∉ Q) :
    ∃ η > 0, ∀ w ∈ D, ∀ y ∈ Γ, dist w y < η → G w ∉ Q := by
  have hB : IsClosed (D ∩ G ⁻¹' Q) := hG.preimage_isClosed_of_isClosed hD hQ
  have hdisj : Disjoint Γ (D ∩ G ⁻¹' Q) :=
    Set.disjoint_left.2 fun y hy hy' => hΓQ y hy hy'.2
  obtain ⟨η, hη, hη'⟩ := hdisj.exists_thickenings hΓ hB
  refine ⟨η, hη, fun w hw y hy hwy hwQ => ?_⟩
  refine Set.disjoint_left.1 hη' (mem_thickening_iff.2 ⟨y, hy, ?_⟩)
    (self_subset_thickening hη _ ⟨hw, hwQ⟩)
  exact hwy

end C6

end TopComb
