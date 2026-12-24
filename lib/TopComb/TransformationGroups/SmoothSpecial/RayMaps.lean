module

public import TopComb.TransformationGroups.SmoothSpecial.CosetMaps
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.UrysohnsLemma

/-!
# Equivariant maps on rays

Let `K` act on `V` transitively on the unit sphere, let `H` be the isotropy group of a unit vector
`v₀`, and let `σ : V × E → N` be a product slice. A `K`-equivariant map `f : V × E → N` that maps
every point `(v, y)` into the orbit of `σ(v, y)` is determined by its values
`f(r v₀, y) = g(r, y) σ(r v₀, y)`, `r ≥ 0`, where `g(r, y)` normalizes `H`, and `g(0, y)` also
normalizes `K`. This file is about such families `g` along `P(r, y) = σ(r v₀, y)`.

The main result `TopComb.IsRay.exists_smooth` changes a family near `0 × L`, for a compact set
`L ⊆ E`, such that it becomes independent of `r` and smooth in `y`. It is the topological part of
the local smoothing step in Section VI.6 of G. E. Bredon, *Introduction to Compact Transformation
Groups*, Academic Press, 1972.

* `TopComb.IsRayBase`: the isotropy groups along `P`;
* `TopComb.IsRay`: the families `g`;
* `TopComb.IsRay.exists_smooth`: the smoothing.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Filter

open scoped ContDiff Manifold

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type*} [TopologicalSpace E]
  {N : Type*} [TopologicalSpace N] [MulAction G N]

/-- **The base points of a family of rays.** The isotropy group of `P(r, y)` is `H` for `r > 0`
and `K` for `r = 0`, where `H ≤ K` are closed subgroups. -/
structure IsRayBase (H K : Subgroup G) (P : ℝ × E → N) : Prop where
  continuous : Continuous P
  isClosed_left : IsClosed (H : Set G)
  isClosed_right : IsClosed (K : Set G)
  le : H ≤ K
  eq_iff : ∀ r, 0 < r → ∀ (y : E) (g g' : G), g • P (r, y) = g' • P (r, y) ↔ g⁻¹ * g' ∈ H
  eq_iff_zero : ∀ (y : E) (g g' : G), g • P (0, y) = g' • P (0, y) ↔ g⁻¹ * g' ∈ K

/-- **Families of group elements along rays**: `g(r, y)` normalizes `H`, `g(0, y)` also normalizes
`K`, and `(r, y) ↦ g(r, y) P(r, y)` is continuous for `r ≥ 0`. -/
structure IsRay (H K : Subgroup G) (P : ℝ × E → N) (g : ℝ × E → G) : Prop where
  mem : ∀ r, 0 ≤ r → ∀ y, g (r, y) ∈ Subgroup.normalizer (H : Set G)
  mem_zero : ∀ y, g (0, y) ∈ Subgroup.normalizer (K : Set G)
  continuousOn : ContinuousOn (fun z ↦ g z • P z) {z | 0 ≤ z.1}

variable {H K : Subgroup G} {P : ℝ × E → N} {g g' : ℝ × E → G}

namespace IsRayBase

variable (hP : IsRayBase H K P)

include hP

/-- `H` fixes all points `P(r, y)`, `r ≥ 0`. -/
theorem smul_eq {z : ℝ × E} (hz : 0 ≤ z.1) {a b : G} (h : (a : G ⧸ H) = b) : a • P z = b • P z := by
  have h1 := QuotientGroup.eq.1 h
  obtain ⟨r, y⟩ := z
  rcases (show 0 ≤ r from hz).eq_or_lt with h0 | h0
  · subst h0
    exact (hP.eq_iff_zero y a b).2 (hP.le h1)
  · exact (hP.eq_iff r h0 y a b).2 h1

/-- For `r > 0` the class of `a` modulo `H` is determined by `a P(r, y)`. -/
theorem coe_eq_of_smul_eq {z : ℝ × E} (hz : 0 < z.1) {a b : G} (h : a • P z = b • P z) :
    (a : G ⧸ H) = b :=
  QuotientGroup.eq.2 ((hP.eq_iff z.1 hz z.2 a b).1 h)

end IsRayBase

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [T2Space N] [ContinuousSMul G N]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
/-- **Limits of a family along rays.** -/
theorem IsRay.smul_eq_of_tendsto (hP : IsRayBase H K P) (hg : IsRay H K P g) {z₀ : ℝ × E}
    (hz₀ : 0 ≤ z₀.1) {l : Filter (ℝ × E)} [l.NeBot] (hl : l ≤ 𝓝[{z | 0 ≤ z.1}] z₀) {a : G}
    (ha : Tendsto g l (𝓝 a)) : a • P z₀ = g z₀ • P z₀ := by
  have h1 : Tendsto (fun z ↦ g z • P z) l (𝓝 (a • P z₀)) :=
    ha.smul ((hP.continuous.tendsto z₀).mono_left (hl.trans nhdsWithin_le_nhds))
  exact tendsto_nhds_unique h1 ((hg.continuousOn z₀ hz₀).mono_left hl)

omit [IsTopologicalGroup G] [T2Space G] [T2Space N] in
/-- **The continuity criterion.** The function `z ↦ g(z) P(z)` is continuous at `z₀` if every limit
`a` of `g` at `z₀` satisfies `a P(z₀) = g(z₀) P(z₀)`. -/
theorem IsRayBase.continuousWithinAt_of_tendsto (hP : IsRayBase H K P) {z₀ : ℝ × E}
    (h : ∀ l : Ultrafilter (ℝ × E), (l : Filter (ℝ × E)) ≤ 𝓝[{z | 0 ≤ z.1}] z₀ → ∀ a : G,
      Tendsto g l (𝓝 a) → a • P z₀ = g z₀ • P z₀) :
    ContinuousWithinAt (fun z ↦ g z • P z) {z | 0 ≤ z.1} z₀ := by
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun l hl ↦ ?_
  obtain ⟨a, -, ha⟩ := isCompact_univ.ultrafilter_le_nhds (l.map g) (by simp)
  have ha' : Tendsto g l (𝓝 a) := ha
  change Tendsto _ _ (𝓝 (g z₀ • P z₀))
  rw [← h l hl a ha']
  exact ha'.smul ((hP.continuous.tendsto z₀).mono_left (hl.trans nhdsWithin_le_nhds))

omit [T2Space G] [T2Space N] in
/-- If the class of `g(z)` modulo `H` is continuous, then `g(z) P(z)` is continuous. -/
theorem IsRayBase.continuousWithinAt_of_coe (hP : IsRayBase H K P) {z₀ : ℝ × E} (hz₀ : 0 ≤ z₀.1)
    (h : ContinuousWithinAt (fun z ↦ (g z : G ⧸ H)) {z | 0 ≤ z.1} z₀) :
    ContinuousWithinAt (fun z ↦ g z • P z) {z | 0 ≤ z.1} z₀ := by
  have := hP.isClosed_left
  refine hP.continuousWithinAt_of_tendsto fun l hl a ha ↦ hP.smul_eq hz₀ ?_
  exact tendsto_nhds_unique ((QuotientGroup.continuous_mk.tendsto a).comp ha) (h.mono_left hl)

omit [IsTopologicalGroup G] [T2Space G] in
/-- For `r > 0` the class of `g(r, y)` modulo `H` is continuous. -/
theorem IsRay.continuousAt_coe (hP : IsRayBase H K P) (hg : IsRay H K P g) {z₀ : ℝ × E}
    (hz₀ : 0 < z₀.1) : ContinuousAt (fun z ↦ (g z : G ⧸ H)) z₀ := by
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun l hl ↦ ?_
  obtain ⟨a, -, ha⟩ := isCompact_univ.ultrafilter_le_nhds (l.map g) (by simp)
  have ha' : Tendsto g l (𝓝 a) := ha
  have hl' : (l : Filter (ℝ × E)) ≤ 𝓝[{z | 0 ≤ z.1}] z₀ :=
    le_inf hl (le_principal_iff.2 (hl ((continuous_fst.tendsto z₀).eventually
      (eventually_ge_nhds hz₀))))
  change Tendsto _ _ (𝓝 (g z₀ : G ⧸ H))
  rw [← hP.coe_eq_of_smul_eq hz₀ (hg.smul_eq_of_tendsto hP hz₀.le hl' ha')]
  exact (continuous_quot_mk.tendsto a).comp ha'

omit [IsTopologicalGroup G] [T2Space G] in
/-- **Change of the parameter of the rays.** Let `ℓ(r, y) ≥ r` be continuous. Then
`g(ℓ(r, y), y)` is a family along rays if `g(ℓ(0, y), y)` normalizes `K`. -/
theorem IsRay.comp_level (hP : IsRayBase H K P) (hg : IsRay H K P g) {ℓ : ℝ × E → ℝ}
    (hℓ : Continuous ℓ) (hle : ∀ z, 0 ≤ z.1 → z.1 ≤ ℓ z)
    (h0 : ∀ y, g (ℓ (0, y), y) ∈ Subgroup.normalizer (K : Set G)) :
    IsRay H K P (fun z ↦ g (ℓ z, z.2)) where
  mem r hr y := hg.mem _ (hr.trans (hle (r, y) hr)) y
  mem_zero := h0
  continuousOn z₀ hz₀ := by
    have hz₀' : 0 ≤ z₀.1 := hz₀
    have hℓ₀ := hz₀'.trans (hle z₀ hz₀)
    refine hP.continuousWithinAt_of_tendsto fun l hl a ha ↦ ?_
    have h1 : Tendsto (fun z : ℝ × E ↦ (ℓ z, z.2)) l (𝓝[{z | 0 ≤ z.1}] (ℓ z₀, z₀.2)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((hℓ.prodMk continuous_snd).tendsto z₀).mono_left (hl.trans nhdsWithin_le_nhds)
      · filter_upwards [hl self_mem_nhdsWithin] with z hz
        exact (show 0 ≤ z.1 from hz).trans (hle z hz)
    have h2 : a • P (ℓ z₀, z₀.2) = g (ℓ z₀, z₀.2) • P (ℓ z₀, z₀.2) :=
      hg.smul_eq_of_tendsto hP hℓ₀ (l := map (fun z : ℝ × E ↦ (ℓ z, z.2)) l) h1
        (tendsto_map'_iff.2 ha)
    rcases hℓ₀.eq_or_lt with h3 | h3
    · have h4 : z₀.1 = 0 := le_antisymm (h3 ▸ hle z₀ hz₀) hz₀
      have h5 : (ℓ z₀, z₀.2) = z₀ := Prod.ext (h3.symm.trans h4.symm) rfl
      rw [h5] at h2 ⊢
      exact h2
    · exact hP.smul_eq hz₀ (hP.coe_eq_of_smul_eq h3 h2)

omit [CompactSpace G] [T2Space G] in
/-- Limits of `g` at `(0, y)` belong to `N(H) ∩ N(K)`. -/
theorem IsRay.mem_of_tendsto (hP : IsRayBase H K P) (hg : IsRay H K P g) {z₀ : ℝ × E}
    (hz₀ : z₀.1 = 0) {l : Filter (ℝ × E)} [l.NeBot] (hl : l ≤ 𝓝[{z | 0 ≤ z.1}] z₀) {a : G}
    (ha : Tendsto g l (𝓝 a)) :
    a ∈ Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G) := by
  refine ⟨?_, ?_⟩
  · refine (Subgroup.isClosed_normalizer hP.isClosed_left).mem_of_tendsto ha ?_
    filter_upwards [hl self_mem_nhdsWithin] with z hz using hg.mem z.1 hz z.2
  · obtain ⟨r, y⟩ := z₀
    obtain rfl : r = 0 := hz₀
    have h1 := (hP.eq_iff_zero y _ _).1 (hg.smul_eq_of_tendsto hP le_rfl hl ha)
    have h2 := (Subgroup.normalizer (K : Set G)).mul_mem (hg.mem_zero y)
      ((Subgroup.normalizer (K : Set G)).inv_mem (Subgroup.le_normalizer h1))
    rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at h2

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [T2Space N] [ContinuousSMul G N] in
/-- Families that agree modulo `H` near a point have the same continuity there. -/
theorem IsRayBase.continuousWithinAt_congr (hP : IsRayBase H K P) {z₀ : ℝ × E} (hz₀ : 0 ≤ z₀.1)
    (h : ContinuousWithinAt (fun z ↦ g z • P z) {z | 0 ≤ z.1} z₀)
    (hgg' : ∀ᶠ z in 𝓝 z₀, 0 ≤ z.1 → (g' z : G ⧸ H) = g z) :
    ContinuousWithinAt (fun z ↦ g' z • P z) {z | 0 ≤ z.1} z₀ := by
  refine h.congr_of_eventuallyEq ?_ (hP.smul_eq hz₀ (hgg'.self_of_nhds hz₀))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hgg', self_mem_nhdsWithin] with z hz hz0
  exact hP.smul_eq hz0 (hz hz0)

/-- A cut-off function of the radius. -/
theorem exists_radius_cutoff {a b : ℝ} (hab : a < b) : ∃ β : ℝ → ℝ, Continuous β ∧
    (∀ r, β r ∈ Icc (0 : ℝ) 1) ∧ (∀ r ≤ a, β r = 1) ∧ ∀ r, b ≤ r → β r = 0 := by
  obtain ⟨β, h0, h1, h2⟩ := exists_continuous_zero_one_of_isClosed (isClosed_Ici (a := b))
    (isClosed_Iic (a := a)) (Set.disjoint_left.2 fun r (h : b ≤ r) (h' : r ≤ a) ↦
      absurd (h.trans h') (not_le.2 hab))
  exact ⟨β, β.continuous, h2, fun r hr ↦ h1 hr, fun r hr ↦ h0 hr⟩

/-! ### Pushing a family into `N(H) ∩ N(K)` -/

section Push

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG) [ChartedSpace HG G]
  [LieGroup I ∞ G]

include I in
/-- **Pushing a family into `Q = N(H) ∩ N(K)`.** For a compact set `J ⊆ E` and `ρ > 0` there are
`r₁ ∈ (0, ρ)` and, for each continuous `c : E → [0, 1]` with support in the interior of `J`, a
family `g'` with values in `Q` for `r ≤ r₁` and `c(y) = 1`, which agrees with `g` for `r ≥ ρ`, for
`c(y) = 0`, and wherever `g` has values in `Q`. -/
theorem IsRay.exists_push (hP : IsRayBase H K P) (hg : IsRay H K P g) {J : Set E}
    (hJ : IsCompact J) {ρ : ℝ} (hρ : 0 < ρ) {c : E → ℝ} (hc : Continuous c)
    (hc01 : ∀ y, c y ∈ Icc (0 : ℝ) 1) (hcJ : tsupport c ⊆ interior J) :
    ∃ g', IsRay H K P g' ∧ ∃ r₁, 0 < r₁ ∧ r₁ < ρ ∧
      (∀ r y, 0 ≤ r → r ≤ r₁ → c y = 1 →
        g' (r, y) ∈ Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)) ∧
      (∀ r y, ρ ≤ r → g' (r, y) = g (r, y)) ∧ (∀ r y, c y = 0 → g' (r, y) = g (r, y)) ∧
      ∀ z, g z ∈ Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G) →
        g' z = g z := by
  set Q := Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)
  have hNc : IsClosed (Subgroup.normalizer (H : Set G) : Set G) :=
    Subgroup.isClosed_normalizer hP.isClosed_left
  have hQc : IsClosed (Q : Set G) := hNc.inter (Subgroup.isClosed_normalizer hP.isClosed_right)
  have hHQ : H ≤ Q := le_inf Subgroup.le_normalizer fun h hh ↦
    Subgroup.le_normalizer (hP.le hh)
  obtain ⟨O, δ, hO, hQO, hδ, hδN, hδ1, hδ0, hδQ, hδq⟩ :=
    exists_pushIntoSubgroup_of_le (I := I) hQc hNc (inf_le_left : Q ≤ _)
  -- For small `r` the elements `g(r, y)` belong to `O`.
  have hsmall : ∀ y₀, ∀ᶠ z in 𝓝[{z : ℝ × E | 0 ≤ z.1}] (0, y₀), g z ∈ O := by
    intro y₀
    by_contra hcon
    rw [not_eventually] at hcon
    have := frequently_iff_neBot.1 hcon
    obtain ⟨l, hl⟩ := Ultrafilter.exists_le
      (𝓝[{z : ℝ × E | 0 ≤ z.1}] (0, y₀) ⊓ 𝓟 {z | g z ∉ O})
    obtain ⟨a, -, ha⟩ := isCompact_univ.ultrafilter_le_nhds (l.map g) (by simp)
    have ha' : Tendsto g l (𝓝 a) := ha
    have h1 := hg.mem_of_tendsto hP rfl (hl.trans inf_le_left) ha'
    have h2 : ∀ᶠ z in (l : Filter (ℝ × E)), g z ∈ O := ha' (hO.mem_nhds (hQO h1))
    have h3 : ∀ᶠ z in (l : Filter (ℝ × E)), g z ∉ O :=
      hl (mem_inf_of_right (mem_principal_self _))
    obtain ⟨z, hz, hz'⟩ := (h2.and h3).exists
    exact hz' hz
  obtain ⟨r₂, hr₂, hr₂ρ, hr₂O⟩ : ∃ r₂, 0 < r₂ ∧ r₂ < ρ ∧ ∀ r y, 0 ≤ r → r < r₂ → y ∈ J →
      g (r, y) ∈ O := by
    have h1 : ∀ y ∈ J, ∃ V ∈ 𝓝 y, ∃ ε > 0, ∀ r, 0 ≤ r → r < ε → ∀ y' ∈ V, g (r, y') ∈ O := by
      intro y _
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (mem_nhdsWithin_iff_eventually.1 (hsmall y))
      obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 hA
      refine ⟨B, hB, ε, hε, fun r hr hrε y' hy' ↦ hAB (mk_mem_prod (hεA ?_) hy') hr⟩
      rwa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hr]
    choose! V hV ε hε hVO using h1
    obtain ⟨t, htJ, ht⟩ := hJ.elim_nhds_subcover V hV
    obtain ⟨e, he, heρ, het⟩ : ∃ e, 0 < e ∧ e < ρ ∧ ∀ y ∈ t, e ≤ ε y := by
      have h2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ y ∈ t, e ≤ ε y :=
        (Finset.eventually_all t).2 fun y hy ↦ mem_nhdsWithin_of_mem_nhds
          (eventually_le_nhds (hε y (htJ y hy)))
      have h3 : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < ρ :=
        mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hρ)
      obtain ⟨e, h4, h5, h6⟩ := (h2.and (h3.and self_mem_nhdsWithin)).exists
      exact ⟨e, h6, h5, h4⟩
    refine ⟨e, he, heρ, fun r y hr hre hy ↦ ?_⟩
    obtain ⟨y', hy', hyy'⟩ := mem_iUnion₂.1 (ht hy)
    exact hVO y' (htJ y' hy') r hr (hre.trans_le (het y' hy')) y hyy'
  obtain ⟨β, hβ, hβ01, hβ1, hβ0⟩ := exists_radius_cutoff (show r₂ / 3 < r₂ / 2 by linarith)
  let t : ℝ × E → ℝ := fun z ↦ 1 - c z.2 * β z.1
  have ht : Continuous t :=
    continuous_const.sub ((hc.comp continuous_snd).mul (hβ.comp continuous_fst))
  have ht01 : ∀ z, t z ∈ Icc (0 : ℝ) 1 := fun z ↦ by
    have h1 := mul_nonneg (hc01 z.2).1 (hβ01 z.1).1
    have h2 := mul_le_mul (hc01 z.2).2 (hβ01 z.1).2 (hβ01 z.1).1 zero_le_one
    exact ⟨by simp only [t]; linarith, by simp only [t]; linarith⟩
  have hkey : ∀ z, t z = 1 → δ (t z) (g z) * g z = g z := fun z hz ↦ by
    rw [hz, hδ1, one_mul]
  have hkeyQ : ∀ z, g z ∈ Q → δ (t z) (g z) * g z = g z := fun z hz ↦ by
    rw [hδQ _ _ hz, one_mul]
  have hQ0 : ∀ y, g (0, y) ∈ Q := fun y ↦ ⟨hg.mem 0 le_rfl y, hg.mem_zero y⟩
  refine ⟨fun z ↦ δ (t z) (g z) * g z, ⟨fun r hr y ↦ ?_, fun y ↦ ?_, fun z₀ hz₀ ↦ ?_⟩, r₂ / 3,
    by positivity, by linarith, fun r y hr hr' hcy ↦ ?_, fun r y hr ↦ hkey _ ?_,
    fun r y hcy ↦ hkey _ ?_, hkeyQ⟩
  · exact mul_mem (hδN _ _ (hg.mem r hr y)) (hg.mem r hr y)
  · rw [hkeyQ _ (hQ0 y)]
    exact hg.mem_zero y
  · by_cases hreg : z₀.1 < r₂ ∧ z₀.2 ∈ interior J
    · -- The region where the elements `δ` are used.
      have hregO : ∀ z : ℝ × E, 0 ≤ z.1 → z.1 < r₂ → z.2 ∈ interior J → g z ∈ O ∩ _ :=
        fun z h1 h2 h3 ↦ ⟨hr₂O z.1 z.2 h1 h2 (interior_subset h3), hg.mem z.1 h1 z.2⟩
      refine hP.continuousWithinAt_of_tendsto fun l hl a ha ↦ ?_
      obtain ⟨b, -, hb⟩ := isCompact_univ.ultrafilter_le_nhds (l.map g) (by simp)
      have hb' : Tendsto g l (𝓝 b) := hb
      have hbP := hg.smul_eq_of_tendsto hP hz₀ hl hb'
      have hz₀O := hregO z₀ hz₀ hreg.1 hreg.2
      -- The limit `b` of `g`, and the value of `δ` at `b`.
      have hbO : b ∈ O ∩ (Subgroup.normalizer (H : Set G) : Set G) ∧
          (δ (t z₀) b * b) • P z₀ = (δ (t z₀) (g z₀) * g z₀) • P z₀ := by
        rcases (show 0 ≤ z₀.1 from hz₀).eq_or_lt with h0 | h0
        · have h1 := hg.mem_of_tendsto hP h0.symm hl hb'
          have h2 : g z₀ ∈ Q := by
            have h3 := hQ0 z₀.2
            rwa [show ((0 : ℝ), z₀.2) = z₀ from Prod.ext h0 rfl] at h3
          refine ⟨⟨hQO h1, h1.1⟩, ?_⟩
          rw [hkeyQ z₀ h2, hδQ _ _ h1, one_mul, hbP]
        · have h1 := QuotientGroup.eq.1 (hP.coe_eq_of_smul_eq h0 hbP.symm)
          have h2 := hδq (g z₀) hz₀O _ (hHQ h1)
          rw [mul_inv_cancel_left] at h2
          refine ⟨⟨h2.1, ?_⟩, ?_⟩
          · have h3 := mul_mem hz₀O.2 (hHQ h1).1
            rwa [mul_inv_cancel_left] at h3
          · rw [h2.2, mul_smul, mul_smul, hbP]
      have h1 : Tendsto (fun z ↦ (t z, g z)) l
          (𝓝[Icc 0 1 ×ˢ (O ∩ (Subgroup.normalizer (H : Set G) : Set G))] (t z₀, b)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨((ht.tendsto z₀).mono_left
          (hl.trans nhdsWithin_le_nhds)).prodMk_nhds hb', ?_⟩
        filter_upwards [hl self_mem_nhdsWithin, hl (mem_nhdsWithin_of_mem_nhds
          ((continuous_fst.tendsto z₀).eventually (eventually_lt_nhds hreg.1))),
          hl (mem_nhdsWithin_of_mem_nhds
          (continuous_snd.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hreg.2)))]
          with z h2 h3 h4
        exact ⟨ht01 z, hregO z h2 h3 h4⟩
      have h2 : Tendsto (fun z ↦ δ (t z) (g z)) l (𝓝 (δ (t z₀) b)) :=
        (hδ (t z₀, b) ⟨ht01 z₀, hbO.1⟩).tendsto.comp h1
      rw [tendsto_nhds_unique ha (h2.mul hb')]
      exact hbO.2
    · -- Elsewhere the family is not changed.
      refine hP.continuousWithinAt_congr hz₀ (hg.continuousOn z₀ hz₀) ?_
      have h1 : ∀ᶠ z in 𝓝 z₀, t z = 1 := by
        rcases not_and_or.1 hreg with h | h
        · filter_upwards [(continuous_fst.tendsto z₀).eventually
            (eventually_gt_nhds (show r₂ / 2 < z₀.1 by linarith [not_lt.1 h]))] with z hz
          simp only [t]
          rw [hβ0 z.1 hz.le, mul_zero, sub_zero]
        · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
            ((isClosed_tsupport c).isOpen_compl.mem_nhds fun h' ↦ h (hcJ h'))] with z hz
          simp only [t]
          rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, sub_zero]
      filter_upwards [h1] with z hz _
      rw [hkey z hz]
  · have h1 : t (r, y) = 0 := by
      simp only [t]
      rw [hcy, hβ1 r hr', one_mul, sub_self]
    have hyJ : y ∈ interior J := hcJ (subset_tsupport _ (by
      rw [mem_support, hcy]
      exact one_ne_zero))
    beta_reduce
    rw [h1]
    exact hδ0 _ ⟨hr₂O r y hr (by linarith) (interior_subset hyJ), hg.mem r hr y⟩
  · simp only [t]
    rw [hβ0 r (by linarith), mul_zero, sub_zero]
  · simp only [t]
    rw [hcy, zero_mul, sub_zero]

end Push

/-! ### Smoothing -/

section Smooth

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG) [I.Boundaryless]
  [ChartedSpace HG G] [LieGroup I ∞ G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : ℝ × E → N} {g : ℝ × E → G}

/-- **Smoothing of a family along rays.** Let `L` be a compact subset of the open set `W ⊆ E`, let
`ρ > 0`, and let `A ⊆ E` be a closed set such that for `y` near `A ∩ W` and `r ≤ ρ` the class of
`g(r, y)` modulo `H` does not depend on `r` and is smooth in `y`. Then there is a family `g'` which
agrees with `g` modulo `H` for `r ≥ ρ`, for `y` off a compact subset `J` of `W`, and for `y ∈ A`,
such that for `y` near `L` and small `r` the class of `g'(r, y)` does not depend on `r` and is
smooth in `y`. -/
theorem IsRay.exists_smooth (hP : IsRayBase H K P) (hg : IsRay H K P g) {L W : Set E}
    (hL : IsCompact L) (hW : IsOpen W) (hLW : L ⊆ W) {ρ : ℝ} (hρ : 0 < ρ) {A UA : Set E}
    (hA : IsClosed A) (hUA : IsOpen UA) (hAW : A ∩ W ⊆ UA)
    (hcon : ∀ y ∈ UA, ∀ r, 0 ≤ r → r ≤ ρ → (g (r, y) : G ⧸ H) = g (0, y))
    (hsm : ∀ y ∈ UA, SmoothModAt I H (fun y ↦ g (0, y)) y) :
    ∃ g', IsRay H K P g' ∧
      (∃ J ⊆ W, IsCompact J ∧ ∀ r y, 0 ≤ r → (ρ ≤ r ∨ y ∉ J ∨ y ∈ A) →
        (g' (r, y) : G ⧸ H) = g (r, y)) ∧
      ∃ UL, IsOpen UL ∧ L ⊆ UL ∧ ∃ ρ', 0 < ρ' ∧ ∃ s : E → G,
        (∀ y ∈ UL, s y ∈ Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)) ∧
        (∀ y ∈ UL, SmoothModAt I H s y) ∧
        ∀ r y, 0 ≤ r → r ≤ ρ' → y ∈ UL → (g' (r, y) : G ⧸ H) = s y := by
  classical
  set Q := Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hQc : IsClosed (Q : Set G) := (Subgroup.isClosed_normalizer hP.isClosed_left).inter
    (Subgroup.isClosed_normalizer hP.isClosed_right)
  have hHQ : H ≤ Q := le_inf Subgroup.le_normalizer fun h hh ↦
    Subgroup.le_normalizer (hP.le hh)
  -- Compact sets and cut-off functions.
  have hcut : ∀ {A B : Set E}, IsCompact A → IsCompact B → A ⊆ interior B →
      ∃ c : E → ℝ, Continuous c ∧ (∀ y, c y ∈ Icc (0 : ℝ) 1) ∧ tsupport c ⊆ interior B ∧
        ∀ y ∈ A, c y = 1 := by
    intro A B hA hB hAB
    obtain ⟨c, h1, h2, h3⟩ := exists_tsupport_one_of_isOpen_isClosed isOpen_interior
      (hB.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hB.isClosed))
      hA.isClosed hAB
    exact ⟨c, c.continuous, h3, h1, h2⟩
  obtain ⟨K₀, hK₀, hLK₀, hK₀W⟩ := exists_compact_between hL hW hLW
  obtain ⟨K₁, hK₁, hLK₁, hK₁₀⟩ := exists_compact_between hL isOpen_interior hLK₀
  obtain ⟨K₂, hK₂, hLK₂, hK₂₁⟩ := exists_compact_between hL isOpen_interior hLK₁
  obtain ⟨K₃, hK₃, hLK₃, hK₃₂⟩ := exists_compact_between hL isOpen_interior hLK₂
  obtain ⟨c₁, hc₁, hc₁01, hc₁s, hc₁1⟩ := hcut hK₁ hK₀ hK₁₀
  obtain ⟨c₂, hc₂, hc₂01, hc₂s, hc₂1⟩ := hcut hK₂ hK₁ hK₂₁
  obtain ⟨c₃, hc₃, hc₃01, hc₃s, hc₃1⟩ := hcut hK₃ hK₂ hK₃₂
  have hoff : ∀ {c : E → ℝ} {B : Set E}, tsupport c ⊆ interior B → ∀ y ∉ interior B, c y = 0 :=
    fun h y hy ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hy (h h')
  -- First step: values in `Q`.
  obtain ⟨g₁, hg₁, r₁, hr₁, hr₁ρ, hg₁Q, hg₁ρ, hg₁c, hg₁g⟩ :=
    hg.exists_push I hP hK₀ hρ hc₁ hc₁01 hc₁s
  have hg₁A : ∀ y ∈ UA, ∀ r, 0 ≤ r → g₁ (r, y) = g (r, y) := by
    intro y hy r hr
    rcases le_total ρ r with h | h
    · exact hg₁ρ r y h
    · refine hg₁g _ ?_
      have h1 := QuotientGroup.eq.1 (hcon y hy r hr h).symm
      have h2 := Q.mul_mem (show g (0, y) ∈ Q from ⟨hg.mem 0 le_rfl y, hg.mem_zero y⟩) (hHQ h1)
      rwa [mul_inv_cancel_left] at h2
  -- Second step: values that do not depend on `r`.
  obtain ⟨β₂, hβ₂, hβ₂01, hβ₂1, hβ₂0⟩ := exists_radius_cutoff (show r₁ / 2 < r₁ by linarith)
  let ℓ : ℝ × E → ℝ := fun z ↦ z.1 + c₂ z.2 * β₂ z.1 * (r₁ - z.1)
  have hℓ : Continuous ℓ := continuous_fst.add (((hc₂.comp continuous_snd).mul
    (hβ₂.comp continuous_fst)).mul (continuous_const.sub continuous_fst))
  have hℓr : ∀ r y, r₁ ≤ r → ℓ (r, y) = r := fun r y hr ↦ by
    simp only [ℓ]
    rw [hβ₂0 r hr, mul_zero, zero_mul, add_zero]
  have hℓ0 : ∀ r y, c₂ y = 0 → ℓ (r, y) = r := fun r y hy ↦ by
    simp only [ℓ]
    rw [hy, zero_mul, zero_mul, add_zero]
  have hℓle : ∀ r y, r ≤ r₁ → r ≤ ℓ (r, y) ∧ ℓ (r, y) ≤ r₁ := fun r y hr ↦ by
    have h1 := mul_nonneg (hc₂01 y).1 (hβ₂01 r).1
    have h2 := mul_le_mul (hc₂01 y).2 (hβ₂01 r).2 (hβ₂01 r).1 zero_le_one
    have h3 := mul_nonneg h1 (sub_nonneg.2 hr)
    have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hr)
    simp only [ℓ]
    constructor <;> linarith
  let g₂ : ℝ × E → G := fun z ↦ g₁ (ℓ z, z.2)
  have hg₂ : IsRay H K P g₂ := by
    refine hg₁.comp_level hP hℓ (fun z _ ↦ ?_) fun y ↦ ?_
    · rcases le_total z.1 r₁ with h | h
      · exact (hℓle z.1 z.2 h).1
      · exact (hℓr z.1 z.2 h).ge
    · by_cases hy : c₂ y = 0
      · rw [hℓ0 0 y hy]
        exact hg₁.mem_zero y
      · have h1 := hℓle 0 y hr₁.le
        exact (hg₁Q _ y h1.1 h1.2 (hc₁1 y (interior_subset (hc₂s (subset_tsupport _ hy))))).2
  -- Third step: a homotopy to a smooth map.
  let U : Set E := interior K₂
  have hUK₁ : ∀ y ∈ U, c₁ y = 1 := fun y hy ↦
    hc₁1 y (interior_subset (hK₂₁ (interior_subset hy)))
  have hUW : U ⊆ W := fun y hy ↦ hK₀W (interior_subset (hK₁₀ (interior_subset
    (hK₂₁ (interior_subset hy)))))
  let s₀ : E → G := fun y ↦ g₁ (r₁, y)
  have hg₂s₀ : ∀ r y, r ≤ r₁ / 2 → y ∈ U → g₂ (r, y) = s₀ y := fun r y hr hy ↦ by
    have h1 : ℓ (r, y) = r₁ := by
      simp only [ℓ]
      rw [hc₂1 y (interior_subset hy), hβ₂1 r hr]
      ring
    simp only [g₂, s₀]
    rw [h1]
  have hs₀c : ContinuousOn (fun y ↦ (s₀ y : G ⧸ H)) U := fun y _ ↦
    (ContinuousAt.comp (f := fun y ↦ (r₁, y)) (x := y) (hg₁.continuousAt_coe hP (z₀ := (r₁, y)) hr₁)
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hs₀A : ∀ y ∈ UA, (s₀ y : G ⧸ H) = g (0, y) := fun y hy ↦ by
    simp only [s₀]
    rw [hg₁A y hy r₁ hr₁.le, hcon y hy r₁ hr₁.le hr₁ρ.le]
  obtain ⟨Γ, hΓQ, hΓc, hΓ0, hΓA, hΓ1⟩ := exists_smoothMod_homotopy (I := I) hP.isClosed_left hQc
    hHQ (isOpen_interior : IsOpen U) (s := s₀)
    (fun y hy ↦ hg₁Q r₁ y hr₁.le le_rfl (hUK₁ y hy)) hs₀c hA hUA
    (fun y hy ↦ hAW ⟨hy.1, hUW hy.2⟩) fun y hy ↦ (hsm y hy.1).congr (by
      filter_upwards [hUA.mem_nhds hy.1] with z hz using hs₀A z hz)
  obtain ⟨β₃, hβ₃, -, hβ₃1, hβ₃0⟩ := exists_radius_cutoff (show r₁ / 8 < r₁ / 4 by linarith)
  let g₃ : ℝ × E → G := fun z ↦
    if z.2 ∈ U ∧ z.1 ≤ r₁ / 2 then Γ (c₃ z.2 * β₃ z.1) z.2 else g₂ z
  have hg₃1 : ∀ z : ℝ × E, z.2 ∈ U → z.1 ≤ r₁ / 2 → g₃ z = Γ (c₃ z.2 * β₃ z.1) z.2 :=
    fun z h1 h2 ↦ ite_eq_left ⟨h1, h2⟩
  have hg₃2 : ∀ z : ℝ × E, ¬(z.2 ∈ U ∧ z.1 ≤ r₁ / 2) → g₃ z = g₂ z := fun z h ↦ ite_eq_right h
  have hg₃g₂ : ∀ z : ℝ × E, c₃ z.2 * β₃ z.1 = 0 → (g₃ z : G ⧸ H) = g₂ z := fun z hz ↦ by
    by_cases h : z.2 ∈ U ∧ z.1 ≤ r₁ / 2
    · rw [hg₃1 z h.1 h.2, hz, hΓ0 _ h.1, ← hg₂s₀ z.1 z.2 h.2 h.1]
    · rw [hg₃2 z h]
  have hg₃ : IsRay H K P g₃ := by
    refine ⟨fun r hr y ↦ ?_, fun y ↦ ?_, fun z₀ hz₀ ↦ ?_⟩
    · by_cases h : (r, y).2 ∈ U ∧ (r, y).1 ≤ r₁ / 2
      · rw [hg₃1 _ h.1 h.2]
        exact (hΓQ _ _ h.1).1
      · rw [hg₃2 _ h]
        exact hg₂.mem r hr y
    · by_cases h : y ∈ U
      · rw [hg₃1 (0, y) h (by change (0 : ℝ) ≤ r₁ / 2; positivity)]
        exact (hΓQ _ _ h).2
      · rw [hg₃2 _ fun h' ↦ h h'.1]
        exact hg₂.mem_zero y
    · by_cases h : z₀.2 ∈ U ∧ z₀.1 < r₁ / 2
      · refine hP.continuousWithinAt_of_coe hz₀ (ContinuousAt.continuousWithinAt ?_)
        have h1 : ContinuousAt (fun z : ℝ × E ↦ (Γ (c₃ z.2 * β₃ z.1) z.2 : G ⧸ H)) z₀ :=
          ContinuousAt.comp (f := fun z : ℝ × E ↦ (c₃ z.2 * β₃ z.1, z.2)) (x := z₀)
            (hΓc.continuousAt ((isOpen_univ.prod isOpen_interior).mem_nhds ⟨mem_univ _, h.1⟩))
            (((hc₃.comp continuous_snd).mul (hβ₃.comp continuous_fst)).prodMk
              continuous_snd).continuousAt
        refine h1.congr ?_
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds h.1), (continuous_fst.tendsto z₀).eventually
          (eventually_lt_nhds h.2)] with z h2 h3
        rw [hg₃1 z h2 h3.le]
      · refine hP.continuousWithinAt_congr hz₀ (hg₂.continuousOn z₀ hz₀) ?_
        rcases not_and_or.1 h with h | h
        · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
            ((isClosed_tsupport c₃).isOpen_compl.mem_nhds fun h' ↦ h (hc₃s h'))] with z hz _
          exact hg₃g₂ z (by rw [image_eq_zero_of_notMem_tsupport hz, zero_mul])
        · filter_upwards [(continuous_fst.tendsto z₀).eventually
            (eventually_gt_nhds (show r₁ / 4 < z₀.1 by linarith [not_lt.1 h]))] with z hz _
          exact hg₃g₂ z (by rw [hβ₃0 z.1 hz.le, mul_zero])
  refine ⟨g₃, hg₃, ⟨K₀, hK₀W, hK₀, fun r y hr hry ↦ ?_⟩, interior K₃, isOpen_interior, hLK₃,
    r₁ / 8, by positivity, Γ 1, fun y hy ↦ hΓQ 1 y (hK₃₂ (interior_subset hy)),
    fun y hy ↦ hΓ1 y (hK₃₂ (interior_subset hy)), fun r y hr hr' hy ↦ ?_⟩
  · -- The points where the family is not changed.
    by_cases hyA : y ∈ A ∧ y ∈ W
    · have hyUA := hAW hyA
      by_cases h : y ∈ U ∧ r ≤ r₁ / 2
      · rw [hg₃1 (r, y) h.1 h.2, hΓA _ y ⟨hyA.1, h.1⟩, hs₀A y hyUA,
          hcon y hyUA r hr (by linarith [h.2])]
      · rw [hg₃2 (r, y) h]
        simp only [g₂]
        rcases le_total r r₁ with h1 | h1
        · have h2 := hℓle r y h1
          rw [hg₁A y hyUA _ (hr.trans h2.1), hcon y hyUA _ (hr.trans h2.1) (h2.2.trans hr₁ρ.le),
            hcon y hyUA r hr (h1.trans hr₁ρ.le)]
        · rw [hℓr r y h1, hg₁A y hyUA r hr]
    · have h1 : ρ ≤ r ∨ y ∉ interior K₀ := by
        rcases hry with h | h | h
        · exact Or.inl h
        · exact Or.inr fun h' ↦ h (interior_subset h')
        · exact Or.inr fun h' ↦ hyA ⟨h, hK₀W (interior_subset h')⟩
      rcases h1 with h | h
      · rw [hg₃2 (r, y) fun h' ↦ by linarith [h'.2, show (r, y).1 = r from rfl]]
        simp only [g₂]
        rw [hℓr r y (hr₁ρ.le.trans h), hg₁ρ r y h]
      · have h2 : y ∉ interior K₁ := fun h' ↦ h (hK₁₀ (interior_subset h'))
        have h3 : y ∉ U := fun h' ↦ h2 (hK₂₁ (interior_subset h'))
        rw [hg₃2 (r, y) fun h' ↦ h3 h'.1]
        simp only [g₂]
        rw [hℓ0 r y (hoff hc₂s y h2), hg₁c r y (hoff hc₁s y h)]
  · rw [hg₃1 (r, y) (hK₃₂ (interior_subset hy)) (by change r ≤ r₁ / 2; linarith)]
    rw [hc₃1 y (interior_subset hy), hβ₃1 r hr', one_mul]

end Smooth

end TopComb
