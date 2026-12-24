module

public import TopComb.TransformationGroups.SmoothApproximation.Approximation
public import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Smooth equivariant homotopies

Let the compact Lie group `G` act smoothly on the manifolds `M` and `N`. Every equivariant map
`M → N` is equivariantly homotopic to a smooth equivariant map, and two smooth equivariant maps that
are equivariantly homotopic are so by a smooth equivariant homotopy (G. E. Bredon, *Introduction to
Compact Transformation Groups*, Academic Press, 1972, Corollary VI.4.3, p. 319).

* `exists_equivariant_homotopy_contMDiff`: the first statement;
* `exists_contMDiff_equivariant_extension`: the second statement, with a homotopy that is defined
  and smooth on `ℝ × M`;
* `exists_contMDiff_equivariant_homotopy`: the second statement, on the manifold with boundary
  `[0, 1] × M`.

For the second statement the homotopy is made constant near the ends and extended to `ℝ × M`, where
`G` acts trivially on `ℝ`; the approximation theorem is applied relative to `{0, 1} × M`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Filter TauCeti TopologicalSpace

open scoped ContDiff Manifold

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ E HG) [IG.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MulAction G M] [ContMDiffSMul IG IM ∞ G M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] (IN : ModelWithCorners ℝ EN HN) [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [T2Space N]
  [SecondCountableTopology N] [MulAction G N] [ContMDiffSMul IG IN ∞ G N]

include IG IM IN in
/-- **Smooth representatives (Bredon, *Introduction to Compact Transformation Groups*, Corollary
VI.4.3, p. 319, first part).** Every equivariant map `φ : M → N` between smooth `G`-manifolds, `G` a
compact Lie group, is equivariantly homotopic to a smooth equivariant map. -/
theorem exists_equivariant_homotopy_contMDiff (φ : C(M, N))
    (hφe : ∀ (g : G) x, φ (g • x) = g • φ x) :
    ∃ (ψ : C(M, N)) (H : φ.Homotopy ψ), ContMDiff IM IN ∞ ψ ∧
      ∀ (g : G) t x, H (t, g • x) = g • H (t, x) := by
  obtain ⟨ψ, H, hH, hψ⟩ := exists_homotopyWithin_contMDiff IG IM IN φ.continuous hφe isClosed_empty
    (fun _ _ hx ↦ hx.elim) (isSmoothOnSet_empty φ) isOpen_univ fun x ↦ mem_univ _
  exact ⟨⟨ψ, hψ.continuous⟩, ⟨⟨H, hH.continuous⟩, hH.apply_zero, hH.apply_one⟩, hψ,
    hH.equivariant⟩

include IG in
/-- **Smooth equivariant homotopies over `ℝ`** (Bredon, *Introduction to Compact Transformation
Groups*, Corollary VI.4.3, p. 319, second part). Let `φ₀, φ₁ : M → N` be smooth maps that are
homotopic through equivariant maps. There is a smooth map `K : ℝ × M → N` with `K(0, x) = φ₀(x)` and
`K(1, x) = φ₁(x)` for which every map `K(t, ·)` is equivariant. -/
theorem exists_contMDiff_equivariant_extension {φ₀ φ₁ : C(M, N)} (hφ₀ : ContMDiff IM IN ∞ φ₀)
    (hφ₁ : ContMDiff IM IN ∞ φ₁) (h : φ₀.Homotopy φ₁)
    (hh : ∀ (g : G) t x, h (t, g • x) = g • h (t, x)) :
    ∃ K : ℝ × M → N, ContMDiff (𝓘(ℝ, ℝ).prod IM) IN ∞ K ∧ (∀ x, K (0, x) = φ₀ x) ∧
      (∀ x, K (1, x) = φ₁ x) ∧ ∀ (g : G) t x, K (t, g • x) = g • K (t, x) := by
  let _ : MulAction G ℝ :=
    { smul := fun _ t ↦ t
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  have : ContMDiffSMul IG (𝓘(ℝ, ℝ).prod IM) ∞ G (ℝ × M) := ⟨by
    have h1 : ContMDiff (IG.prod (𝓘(ℝ, ℝ).prod IM)) IM ∞ fun p : G × ℝ × M ↦ p.1 • p.2.2 :=
      (ContMDiffSMul.contMDiff_smul (I := IG) (I' := IM) (n := ∞) (G := G) (M := M)).comp
        (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))
    exact (contMDiff_fst.comp contMDiff_snd).prodMk h1⟩
  -- The homotopy, constant near the ends and extended to `ℝ × M`.
  let c : ℝ → unitInterval := fun t ↦
    ⟨Real.smoothTransition (3 * t - 1), Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩
  have hc : Continuous c := (Real.smoothTransition.continuous.comp (by fun_prop)).subtype_mk _
  have hc0 (t : ℝ) (ht : t ≤ 1 / 3) : c t = 0 :=
    Subtype.ext (Real.smoothTransition.zero_of_nonpos (by linarith))
  have hc1 (t : ℝ) (ht : 2 / 3 ≤ t) : c t = 1 :=
    Subtype.ext (Real.smoothTransition.one_of_one_le (by linarith))
  let φ : ℝ × M → N := fun p ↦ h (c p.1, p.2)
  have hφ : Continuous φ := h.continuous.comp (by fun_prop)
  let A : Set (ℝ × M) := {p | p.1 = 0 ∨ p.1 = 1}
  have hA : IsClosed A := (isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_fst continuous_const)
  have hφA : IsSmoothOnSet (𝓘(ℝ, ℝ).prod IM) IN A φ := by
    rintro p (hp | hp)
    · refine ⟨{q | q.1 < 1 / 3}, (isOpen_lt continuous_fst continuous_const).mem_nhds ?_, φ,
        (hφ₀.comp contMDiff_snd).contMDiffOn.congr fun q hq ↦ ?_, fun _ _ ↦ rfl⟩
      · change p.1 < 1 / 3
        rw [hp]
        norm_num
      · change h (c q.1, q.2) = φ₀ q.2
        rw [hc0 _ (le_of_lt hq), h.apply_zero]
    · refine ⟨{q | 2 / 3 < q.1}, (isOpen_lt continuous_const continuous_fst).mem_nhds ?_, φ,
        (hφ₁.comp contMDiff_snd).contMDiffOn.congr fun q hq ↦ ?_, fun _ _ ↦ rfl⟩
      · change 2 / 3 < p.1
        rw [hp]
        norm_num
      · change h (c q.1, q.2) = φ₁ q.2
        rw [hc1 _ (le_of_lt hq), h.apply_one]
  obtain ⟨K, H, hH, hK⟩ := exists_homotopyWithin_contMDiff IG (𝓘(ℝ, ℝ).prod IM) IN (G := G) hφ
    (fun g p ↦ hh g (c p.1) p.2) hA (fun _ _ hp ↦ hp) hφA isOpen_univ fun x ↦ mem_univ _
  refine ⟨K, hK, fun x ↦ ?_, fun x ↦ ?_, fun g t x ↦ hH.smul_right g (t, x)⟩
  · rw [hH.eqOn_right (.inl rfl : ((0 : ℝ), x) ∈ A)]
    change h (c 0, x) = φ₀ x
    rw [hc0 0 (by norm_num), h.apply_zero]
  · rw [hH.eqOn_right (.inr rfl : ((1 : ℝ), x) ∈ A)]
    change h (c 1, x) = φ₁ x
    rw [hc1 1 (by norm_num), h.apply_one]

include IG in
/-- **Smooth equivariant homotopies (Bredon, *Introduction to Compact Transformation Groups*,
Corollary VI.4.3, p. 319, second part).** Two smooth maps `φ₀, φ₁ : M → N` that are homotopic
through equivariant maps are so by a homotopy that is smooth on the manifold `[0, 1] × M`. -/
theorem exists_contMDiff_equivariant_homotopy {φ₀ φ₁ : C(M, N)} (hφ₀ : ContMDiff IM IN ∞ φ₀)
    (hφ₁ : ContMDiff IM IN ∞ φ₁) (h : φ₀.Homotopy φ₁)
    (hh : ∀ (g : G) t x, h (t, g • x) = g • h (t, x)) :
    ∃ H : φ₀.Homotopy φ₁, ContMDiff ((𝓡∂ 1).prod IM) IN ∞ H ∧
      ∀ (g : G) t x, H (t, g • x) = g • H (t, x) := by
  obtain ⟨K, hK, hK0, hK1, hKe⟩ := exists_contMDiff_equivariant_extension IG IM IN hφ₀ hφ₁ h hh
  have h1 : ContMDiff ((𝓡∂ 1).prod IM) IN ∞ fun p : unitInterval × M ↦ K (p.1, p.2) :=
    hK.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd)
  exact ⟨⟨⟨fun p ↦ K (p.1, p.2), h1.continuous⟩, hK0, hK1⟩, h1, fun g t x ↦ hKe g t x⟩

end TopComb
