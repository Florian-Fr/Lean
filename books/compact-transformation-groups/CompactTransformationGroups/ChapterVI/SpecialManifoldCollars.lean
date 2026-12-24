module

public import CompactTransformationGroups.Basic
public import TopComb.TransformationGroups.SmoothSpecial.CollarIsotopies

/-!
# Isotopies of collars and invariant tubular neighborhoods

Statement of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Theorem VI.6.1 (p. 328).

The situation is that of p. 328. The map `φ : M → X` is the orbit map of a smooth special
`G`-manifold over the manifold `X` with boundary (see `ChapterVI/SpecialManifolds.lean` for
`TopComb.IsSpecialManifold` and `TopComb.IsSmoothOrbitMap`), and `τ : E(ξ) → M` is an open invariant
tubular neighborhood of `A`, embedded by `f : A → M`, where the vector bundle `ξ` has a smooth inner
product `γ`. The collar `τ* : ℝ₊ × B → X` induced by `τ` is given by `φ(τ(v)) = τ*(‖v‖², π(v))`,
where `π(v) = κ(a) ∈ B` for a vector `v` over `a ∈ A`, and `κ : A → B` is the map induced by `φ`.

`TopComb.IsCollarIsotopy IB J F` says that `F_t : ℝ₊ × B → X`, `t ∈ J`, is an isotopy of collars:
`F_t(s, b)` is smooth in `(t, s, b)`, every `F_t` is a diffeomorphism onto an open subset of `X`,
and `F_t(0, b)` is a boundary point of `X` that does not depend on `t`.
The values of `F` for `t ∉ J` or `s < 0` play no role.
-/

@[expose] public section

noncomputable section

open Set Function MulAction TopComb Manifold Topology Bundle

open scoped ContDiff Manifold

namespace CompactTransformationGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ E HG} [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {m : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X] {φ : M → X}
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin m)) HB}
  [IB.Boundaryless] {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ξ : A → Type*} [TopologicalSpace (TotalSpace V ξ)]
  [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
  [FiberBundle V ξ] [VectorBundle ℝ V ξ] [MulAction G (TotalSpace V ξ)]
  {f : A → M} {τ : TotalSpace V ξ → M} {F : ℝ × (ℝ × B) → X} {κ : A → B}

/-- The square of the norm of a smooth inner product is not negative. -/
private theorem inner_self_nonneg (γ : ContMDiffRiemannianMetric IA ∞ V ξ) (v : TotalSpace V ξ) :
    0 ≤ γ.inner v.proj v.2 v.2 := by
  by_cases hv : v.2 = 0
  · simp [hv]
  · exact (γ.pos _ _ hv).le

include I

/-- **Theorem VI.6.1** (p. 328). Let `τ : E(ξ) → M` be an invariant tubular neighborhood of `A` in
the smooth special `G`-manifold `M` over `X`, and let `F_t : ℝ₊ × B → X`, `0 ≤ t ≤ 1`, be a smooth
isotopy of collars, independent of `t` for `t < ε` and for `t > 1 - ε`, that starts with the collar
induced by `τ`. Then there is a smooth equivariant isotopy `T_t : E(ξ) → M`, `0 ≤ t ≤ 1`, of
invariant tubular neighborhoods of `A` that covers `F`: one has `T_0 = τ` and
`φ(T_t(v)) = F_t(‖v‖², π(v))`. It is independent of `t` for `t ≤ ε / 2` and for `t ≥ 1 - ε / 2`. -/
theorem theorem_VI_6_1 (hM : IsSpecialManifold I G IM M m)
    (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ) (hτ : IsInvariantTube G IA IM f τ)
    (γ : ContMDiffRiemannianMetric IA ∞ V ξ) (hF : IsCollarIsotopy IB (Icc 0 1) F)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, t < ε → ∀ q : ℝ × B, 0 ≤ q.1 → F (t, q) = F (0, q))
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 - ε < t → ∀ q : ℝ × B, 0 ≤ q.1 → F (t, q) = F (1, q))
    (hτF : ∀ v, φ (τ v) = F (0, (γ.inner v.proj v.2 v.2, κ v.proj))) :
    ∃ T : unitInterval × TotalSpace V ξ → M,
      ContMDiff ((𝓡∂ 1).prod (IA.prod 𝓘(ℝ, V))) IM ∞ T ∧
        (∀ t, IsInvariantTube G IA IM f fun v ↦ T (t, v)) ∧ (∀ v, T (0, v) = τ v) ∧
        (∀ (t : unitInterval) v, φ (T (t, v)) = F (t, (γ.inner v.proj v.2 v.2, κ v.proj))) ∧
        ∀ (t : unitInterval) v, ((t : ℝ) ≤ ε / 2 → T (t, v) = τ v) ∧
          (1 - ε / 2 ≤ (t : ℝ) → T (t, v) = T (1, v)) := by
  obtain ⟨T, hT, hTt, hT0, hT1, hTF⟩ := hF.exists_isInvariantTube_lift_Icc hε hε' h0 h1 hM hφ hτ
    (c := fun v ↦ (γ.inner v.proj v.2 v.2, κ v.proj)) (inner_self_nonneg γ) (fun a ↦ by simp) hτF
  exact ⟨fun p ↦ T (p.1, p.2), hT.comp ((contMDiff_subtypeVal_Icc.comp
    contMDiff_fst).prodMk contMDiff_snd), fun t ↦ hTt t, fun v ↦ hT0 _ v (by simp; positivity),
    fun t v ↦ hTF t t.2 v, fun t v ↦ ⟨hT0 t v, hT1 t v⟩⟩

/-- **Theorem VI.6.1** (p. 328), isotopies over an open interval. If the isotopy `F_t` of collars is
defined for the times `t` in an open set `J ⊇ [0, 1]`, then the isotopy `T` exists without the
assumption that `F_t` is independent of `t` near `0` and near `1`. -/
theorem theorem_VI_6_1_of_isOpen (hM : IsSpecialManifold I G IM M m)
    (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ) (hτ : IsInvariantTube G IA IM f τ)
    (γ : ContMDiffRiemannianMetric IA ∞ V ξ) {J : Set ℝ} (hJ : IsOpen J) (h01 : Icc 0 1 ⊆ J)
    (hF : IsCollarIsotopy IB J F)
    (hτF : ∀ v, φ (τ v) = F (0, (γ.inner v.proj v.2 v.2, κ v.proj))) :
    ∃ T : unitInterval × TotalSpace V ξ → M,
      ContMDiff ((𝓡∂ 1).prod (IA.prod 𝓘(ℝ, V))) IM ∞ T ∧
        (∀ t, IsInvariantTube G IA IM f fun v ↦ T (t, v)) ∧ (∀ v, T (0, v) = τ v) ∧
        ∀ (t : unitInterval) v, φ (T (t, v)) = F (t, (γ.inner v.proj v.2 v.2, κ v.proj)) := by
  obtain ⟨ν, hν, hνJ, hν1⟩ := exists_contDiff_eqOn_Icc hJ h01
  obtain ⟨T, hT, hTt, hT0, hTF⟩ := hF.exists_isInvariantTube_lift hM hφ hτ
    (c := fun v ↦ (γ.inner v.proj v.2 v.2, κ v.proj)) (inner_self_nonneg γ) (fun a ↦ by simp) hν hνJ
    (fun v ↦ by rw [hν1 0 (by simp), hτF])
  exact ⟨fun p ↦ T (p.1, p.2), hT.comp ((contMDiff_subtypeVal_Icc.comp
    contMDiff_fst).prodMk contMDiff_snd), fun t ↦ hTt t, hT0,
    fun t v ↦ by rw [hTF, hν1 t t.2]⟩

end CompactTransformationGroups
