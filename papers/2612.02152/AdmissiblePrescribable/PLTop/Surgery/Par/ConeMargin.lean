module

public import AdmissiblePrescribable.PLTop.PLVocab

@[expose] public section

/-!
# Conical margin of a polyhedron at a point (C1♭, clause 6 near `X`)

Let `π : E → F` be linear. Suppose a polyhedron `Q` meets the affine subspace `X + ker π` near `X`
only in `X`. Then near `X` the points of `Q` keep a fixed angle away from `X + ker π`
(`IsPolyhedron.exists_cone_margin`):

`∃ θ > 0, ∀ᶠ y in 𝓝 X, y ∈ Q → θ ‖y − X‖ ≤ ‖π (y − X)‖`.

*Use.* For clause 6, take `ker π = M_X` (the `M`-directions at `X`, i.e. `range AFX ⊓ range AGX`).
`F(b_F) ∩ Q ⊆ {X, Y}` gives the hypothesis. A box point
`X + ε₁ B m + (small)` with `‖m‖` bounded below is then not in `Q` once the small part is
`≪ θ ε₁`.

*Proof.* Near `X`, each convex piece of `Q` through `X` is `X +` a polyhedral cone `K`
(`TauCeti.IsConvexPolyhedron.exists_cone`). `K ∩ ker π = 0` by the hypothesis. A closed cone meeting
`ker π` only in `0` has `‖π v‖ ≥ θ ‖v‖` on it, by compactness of the unit sphere.
-/

noncomputable section

open Set Filter Topology Metric

namespace AdmissiblePrescribable

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A positive lower bound for finitely many positive reals. -/
theorem exists_pos_le_of_finite {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ θ > 0, ∀ i, θ ≤ f i := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
  | inr h =>
    have := Fintype.ofFinite ι
    obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    exact ⟨f j, hf j, fun i => hj i (Finset.mem_univ i)⟩

/-- **A closed cone meeting `ker π` only in `0` has `‖π v‖ ≥ θ ‖v‖` on it.** -/
theorem exists_cone_bound (π : E →ₗ[ℝ] F) {K : Set E} (hK : IsClosed K)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ v ∈ K, c • v ∈ K) (hker : ∀ v ∈ K, π v = 0 → v = 0) :
    ∃ θ > 0, ∀ v ∈ K, θ * ‖v‖ ≤ ‖π v‖ := by
  have hπc : Continuous π := LinearMap.continuous_of_finiteDimensional π
  set S := K ∩ sphere (0 : E) 1
  have hS : IsCompact S := (isCompact_sphere 0 1).inter_left hK
  rcases S.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun v hv => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · exfalso
      have hn : ‖v‖⁻¹ • v ∈ S := ⟨hcone _ (inv_nonneg.2 (norm_nonneg v)) v hv, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]⟩
      rw [he] at hn
      exact hn
  · obtain ⟨w, hwS, hmin⟩ := hS.exists_isMinOn hne (hπc.norm.continuousOn)
    have hw0 : w ≠ 0 := by
      intro h; have := hwS.2; rw [h, mem_sphere_zero_iff_norm, norm_zero] at this
      exact zero_ne_one this
    have hpos : 0 < ‖π w‖ := norm_pos_iff.2 fun h => hw0 (hker w hwS.1 h)
    refine ⟨‖π w‖, hpos, fun v hv => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
      have hu : ‖v‖⁻¹ • v ∈ S := ⟨hcone _ (inv_nonneg.2 hnv.le) v hv, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']⟩
      have h1 := hmin hu
      simp only [mem_ofPred_eq, map_smul, norm_smul, norm_inv, norm_norm] at h1
      rw [mul_comm]
      calc ‖v‖ * ‖π w‖ ≤ ‖v‖ * (‖v‖⁻¹ * ‖π v‖) := mul_le_mul_of_nonneg_left h1 hnv.le
        _ = ‖π v‖ := by field_simp

/-- **Conical margin of a convex polyhedron at a point.** -/
theorem _root_.TauCeti.IsConvexPolyhedron.exists_cone_margin {C : Set E}
    (hC : TauCeti.IsConvexPolyhedron C) (π : E →ₗ[ℝ] F) (X : E)
    (hX : ∀ᶠ y in 𝓝 X, y ∈ C → π (y - X) = 0 → y = X) :
    ∃ θ > 0, ∀ᶠ y in 𝓝 X, y ∈ C → θ * ‖y - X‖ ≤ ‖π (y - X)‖ := by
  by_cases hXC : X ∈ C
  · obtain ⟨K, hKpoly, hKcone, hCK, hKC⟩ := hC.exists_cone hXC
    have hker : ∀ v ∈ K, π v = 0 → v = 0 := by
      intro v hv hπv
      -- along `X + c • v`, `c → 0⁺`, the eventual statements hold
      have ht : Tendsto (fun c : ℝ => X + c • v) (𝓝[>] 0) (𝓝 X) := by
        have : Tendsto (fun c : ℝ => X + c • v) (𝓝 0) (𝓝 (X + (0 : ℝ) • v)) :=
          (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      obtain ⟨c, ⟨h1, h2⟩, hc⟩ := ((ht.eventually (hX.and hKC)).and self_mem_nhdsWithin).exists
      have hcv : X + c • v - X = c • v := add_sub_cancel_left X _
      have hmem : X + c • v ∈ C := h2 (by rw [hcv]; exact hKcone c (le_of_lt hc) v hv)
      have := h1 hmem (by rw [hcv, map_smul, hπv, smul_zero])
      have hc0 : c • v = 0 := by rw [← hcv, this, sub_self]
      exact (smul_eq_zero.1 hc0).resolve_left (ne_of_gt hc)
    obtain ⟨θ, hθ, hb⟩ := exists_cone_bound π hKpoly.isClosed hKcone hker
    exact ⟨θ, hθ, Filter.Eventually.of_forall fun y hy => hb _ (hCK y hy)⟩
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hXC] with y hy hyC
    exact absurd hyC hy

/-- **Conical margin of a polyhedron at a point.** If `Q` meets `X + ker π` near `X` only in `X`,
then near `X`, `θ ‖y − X‖ ≤ ‖π (y − X)‖` on `Q`. -/
theorem IsPolyhedron.exists_cone_margin {Q : Set E} (hQ : IsPolyhedron Q) (π : E →ₗ[ℝ] F)
    (X : E) (hX : ∀ᶠ y in 𝓝 X, y ∈ Q → π (y - X) = 0 → y = X) :
    ∃ θ > 0, ∀ᶠ y in 𝓝 X, y ∈ Q → θ * ‖y - X‖ ≤ ‖π (y - X)‖ := by
  obtain ⟨n, C, hC, rfl⟩ := hQ
  have h : ∀ i, ∃ θ > 0, ∀ᶠ y in 𝓝 X, y ∈ C i → θ * ‖y - X‖ ≤ ‖π (y - X)‖ := fun i =>
    (hC i).exists_cone_margin π X (hX.mono fun y hy hyC => hy (mem_iUnion.2 ⟨i, hyC⟩))
  choose θ hθ hev using h
  obtain ⟨θ₀, hθ₀, hle⟩ := exists_pos_le_of_finite θ hθ
  refine ⟨θ₀, hθ₀, ?_⟩
  filter_upwards [Filter.eventually_all.2 hev] with y hy hyQ
  obtain ⟨i, hi⟩ := mem_iUnion.1 hyQ
  exact (mul_le_mul_of_nonneg_right (hle i) (norm_nonneg _)).trans (hy i hi)

end AdmissiblePrescribable
