module

public import KushkuleyBalanov.Chapter3.InvariantFoliationCompact
public import TopComb.TransformationGroups.CompactFixedTube.Tube

/-!
# Chapter 3, §3.3. Invariant foliations of the fixed point sets for compact Lie groups

Remark 3.3 considers Lemma 3.6 and Lemma A for the action of `N(H)` on the set `M^H` of the fixed
points of a subgroup `H`, where the set `M^{>H}` of the points of `M^H` whose isotropy group is
larger than `H` takes the place of `M'`. Here the compact Lie group `G` acts smoothly on the closed
manifold `M`.

* `remark_3_3_compact_function`: a smooth function `f ≥ 0` on `M`, invariant under `N(H)`, with zero
  set `M^{>H}` in `M^H` and without critical points on the part of `M^H` with `0 < f ≤ c`, as in
  Lemma 3.6;
* `remark_3_3_compact`: the foliation of the part of `M^H` near `M^{>H}` by smooth curves in `M^H`
  which end in `M^{>H}`, as in Lemma A, with the continuous projection to `M^{>H}`, equivariant
  under `N(H)`.

The case of finite groups is `remark_3_3`. The subgroup `H` is arbitrary. If `H` is not an isotropy
group, for example if it is not closed, then `M^{>H} = M^H`. The set `M^H` may have components of
several dimensions, `M^H/N(H)` does not have to be connected, and the action does not have to be
effective.

The parameter of the curves is given by a function `F` with `f = exp(-1/F)`, which is smooth outside
its zero set.

## Reference

A. Kushkuley, Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, Lecture Notes
in Mathematics 1632, Springer, 1996, §3.3, pp. 58–61.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.NonprincipalTube TopComb.CompactNonprincipalTube TopComb.CompactFixedTube Set
  Topology MulAction Manifold
open TopComb.StrongWhitney.Kink (glue_strictMonoOn)
open scoped ContDiff

namespace KushkuleyBalanov

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E) ∞ G M]

include I

/-- **Remark 3.3 for compact Lie groups** (p. 60). The compact Lie group `G` acts smoothly on the
closed manifold `M`; let `M^H` be the set of the fixed points of the subgroup `H` and `M^{>H}` the
set of the points of `M^H` whose isotropy group is larger than `H`. There is a continuous function
`F ≥ 0` on `M`, invariant under the normalizer of `H`, whose zero set in `M^H` is `M^{>H}`; it is
smooth where it is positive, and `exp(-1/F)` is smooth on `M`. It has no critical points on the part
of `M^H` with `0 < F ≤ c₀`: through each such point there is a smooth curve in `M^H` along which the
derivative of `F` is not zero. For `0 < c ≤ c₀` the set `{x ∈ M^H | 0 < F(x) ≤ c}` is foliated by
smooth curves from the level `F = c` which end in `M^{>H}`, with a continuous projection
`π_H : {x ∈ M^H | F(x) ≤ c} → M^{>H}`; everything is equivariant under the normalizer of `H`, and so
under `W(H) = N(H)/H`. -/
theorem remark_3_3_compact (H : Subgroup G) :
    ∃ (F : M → ℝ) (c₀ : ℝ), 0 < c₀ ∧ Continuous F ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ F {x | 0 < F x} ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x => expNegInvGlue (F x)) ∧ (∀ x, 0 ≤ F x) ∧
      (∀ n ∈ Subgroup.normalizer (H : Set G), ∀ x, F (n • x) = F x) ∧
      (∀ x : M, H ≤ stabilizer G x → (F x = 0 ↔ H < stabilizer G x)) ∧
      (∀ x : M, H ≤ stabilizer G x → 0 < F x → F x ≤ c₀ → ∃ σ : ℝ → M, σ 0 = x ∧
        ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞ σ 0 ∧ (∀ᶠ s in 𝓝 0, H ≤ stabilizer G (σ s)) ∧
        HasDerivAt (fun s => F (σ s)) (F x) 0) ∧
      (∀ x : M, x ∈ fixedLocus (toPermHom G M) H ↔ H ≤ stabilizer G x) ∧
      ∀ c, 0 < c → c ≤ c₀ → ∃ (γ : M → ℝ → M) (π q : M → M),
        IsFoliatedTube 𝓘(ℝ, E) (toPermHom G M) H F c γ π q := by
  have hfix : ∀ x : M, x ∈ fixedLocus (toPermHom G M) H ↔ H ≤ stabilizer G x := fun x => Iff.rfl
  by_cases hH : IsClosed (H : Set G)
  · obtain ⟨F, hF, hFs, hf, h0, hi, hz, c₀, hc₀, hr, ht⟩ :=
      exists_isFoliatedTube_fixed I 𝓘(ℝ, E) (M := M) hH
    exact ⟨F, c₀, hc₀, hF, hFs.mono fun x hx h => (ne_of_gt hx) ((hz x).mpr h), hf, h0, hi,
      fun x _ => hz x, hr, hfix, ht⟩
  · -- if `H` is not closed, then every point of `M^H` has a larger isotropy group
    have hlt : ∀ x : M, H ≤ stabilizer G x → H < stabilizer G x := fun x hx =>
      lt_of_le_of_ne hx fun h => hH (h ▸ isClosed_stabilizer_of_contMDiffSMul I 𝓘(ℝ, E) x)
    exact ⟨fun _ => 0, 1, one_pos, continuous_const, contMDiffOn_const, contMDiff_const,
      fun _ => le_rfl, fun _ _ _ => rfl, fun x hx => iff_of_true rfl (hlt x hx),
      fun x _ hx => absurd hx (lt_irrefl _), hfix,
      fun c hc _ => ⟨fun x _ => x, id, id, isFoliatedTube_const hc (Or.inl rfl)⟩⟩

/-- **Remark 3.3 for Lemma 3.6 and compact Lie groups** (p. 60). There are a smooth function `f` on
`M`, invariant under the normalizer of `H`, and a number `c > 0` such that (a) `f` is nonnegative
with zero set `M^{>H}` in `M^H`, and (b) `f` has no critical points on the part of `M^H` with
`0 < f ≤ c`: through each such point there is a smooth curve in `M^H` along which the derivative of
`f` is not zero. -/
theorem remark_3_3_compact_function (H : Subgroup G) :
    ∃ (f : M → ℝ) (c : ℝ), 0 < c ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ n ∈ Subgroup.normalizer (H : Set G), ∀ x, f (n • x) = f x) ∧
      (∀ x : M, H ≤ stabilizer G x → (f x = 0 ↔ H < stabilizer G x)) ∧
      ∀ x : M, H ≤ stabilizer G x → 0 < f x → f x ≤ c → ∃ σ : ℝ → M, σ 0 = x ∧
        ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞ σ 0 ∧ (∀ᶠ s in 𝓝 0, H ≤ stabilizer G (σ s)) ∧
        ∃ d, d ≠ 0 ∧ HasDerivAt (fun s => f (σ s)) d 0 := by
  obtain ⟨F, c₀, hc₀, -, -, hf, h0, hi, hz, hr, -⟩ := remark_3_3_compact I (E := E) (M := M) H
  have hpos : ∀ x, 0 < expNegInvGlue (F x) ↔ 0 < F x := fun x => by
    have h1 := glue_strictMonoOn.lt_iff_lt (mem_Ici.mpr le_rfl) (h0 x)
    rwa [expNegInvGlue.zero] at h1
  refine ⟨fun x => expNegInvGlue (F x), expNegInvGlue c₀, expNegInvGlue.pos_of_pos hc₀, hf,
    fun x => expNegInvGlue.nonneg _, fun n hn x => congrArg expNegInvGlue (hi n hn x),
    fun x hx => ?_, fun x hx hx0 hxc => ?_⟩
  · rw [← hz x hx]
    have h1 := not_congr (hpos x)
    rwa [not_lt, not_lt, (expNegInvGlue.nonneg _).ge_iff_eq', (h0 x).ge_iff_eq'] at h1
  · have h1 := (hpos x).mp hx0
    obtain ⟨σ, h2, h3, h4, h5⟩ :=
      hr x hx h1 ((glue_strictMonoOn.le_iff_le (h0 x) hc₀.le).mp hxc)
    refine ⟨σ, h2, h3, h4, expNegInvGlue (F x) * (F x ^ 2)⁻¹ * F x, ?_, ?_⟩
    · have h6 := (hpos x).mpr h1
      exact ne_of_gt (by positivity)
    · have h6 := hasDerivAt_expNegInvGlue h1
      rw [← h2] at h6
      have h7 := h6.comp (0 : ℝ) h5
      rwa [h2] at h7

end KushkuleyBalanov
