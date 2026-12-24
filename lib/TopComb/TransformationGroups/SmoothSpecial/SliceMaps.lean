module

public import TopComb.TransformationGroups.SmoothSpecial.RayMaps
public import TopComb.TransformationGroups.SmoothSpecial.TubeSlice
public import TopComb.TransformationGroups.SmoothApproximation.SphereConjugation

/-!
# Equivariant maps over the coordinates of a slice

Let `σ : V × E → N` be a product slice at an orbit of type `G/K`, where `K` acts linearly and
isometrically on `V` and transitively on the unit sphere. This file treats `K`-equivariant maps
`f : V × E → N` that map each point `(v, y)` into the orbit of `σ(v, y)`. They are the equivariant
maps `M → N` over the orbit space, expressed in a slice of `M` with the same coordinates on the
orbit space. They correspond to the families of group elements along rays of
`TopComb.IsRay`.

* `TopComb.IsSphereRep`: transitive representations with a chosen unit vector;
* `TopComb.IsSliceMap`: the maps `f`;
* `TopComb.IsSliceMap.exists_isRay`: the family along rays of `f`;
* `TopComb.IsRay.exists_isSliceMap`: the map given by a family along rays.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Filter

open scoped ContDiff Manifold

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Transitive representations.** The closed subgroup `K` acts on `V` by isometries, transitively
on the unit sphere, and the unit vector `v₀` has isotropy group `H`. -/
structure IsSphereRep (K H : Subgroup G) [DistribMulAction K V] (v₀ : V) : Prop where
  isClosed : IsClosed (K : Set G)
  norm_smul : ∀ (k : K) (v : V), ‖k • v‖ = ‖v‖
  norm_eq_one : ‖v₀‖ = 1
  exists_smul_eq : ∀ u : V, ‖u‖ = 1 → ∃ k : K, k • v₀ = u
  smul_eq_iff : ∀ k : K, k • v₀ = v₀ ↔ (k : G) ∈ H
  le : H ≤ K

namespace IsSphereRep

variable {K H : Subgroup G} [DistribMulAction K V] {v₀ : V}

omit [NormedSpace ℝ V] in
theorem isClosed_left [ContinuousSMul K V] (h : IsSphereRep K H v₀) : IsClosed (H : Set G) := by
  have h1 : IsClosed {k : K | k • v₀ = v₀} :=
    isClosed_eq (continuous_id.smul continuous_const) continuous_const
  have h2 : (H : Set G) = (↑) '' {k : K | k • v₀ = v₀} := by
    ext g
    constructor
    · intro hg
      exact ⟨⟨g, h.le hg⟩, (h.smul_eq_iff _).2 hg, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact (h.smul_eq_iff k).1 hk
  rw [h2]
  exact h.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ h1

/-- Every vector is `k (‖v‖ v₀)`. -/
theorem exists_smul_norm [SMulCommClass K ℝ V] (h : IsSphereRep K H v₀) (v : V) :
    ∃ k : K, k • ‖v‖ • v₀ = v := by
  by_cases hv : v = 0
  · exact ⟨1, by simp [hv]⟩
  · have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    obtain ⟨k, hk⟩ := h.exists_smul_eq (‖v‖⁻¹ • v) (by
      rw [_root_.norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'])
    exact ⟨k, by rw [smul_comm, hk, smul_inv_smul₀ hv']⟩

/-- An element of `K` that fixes `r v₀`, `r > 0`, belongs to `H`. -/
theorem mem_of_smul_smul_eq [SMulCommClass K ℝ V] (h : IsSphereRep K H v₀) {r : ℝ} (hr : r ≠ 0)
    {k : K} (hk : k • r • v₀ = r • v₀) : (k : G) ∈ H := by
  rw [smul_comm] at hk
  exact (h.smul_eq_iff k).1 (smul_right_injective _ hr hk)

theorem smul_smul_eq_of_mem [SMulCommClass K ℝ V] (h : IsSphereRep K H v₀) (r : ℝ) {k : K}
    (hk : (k : G) ∈ H) : k • r • v₀ = r • v₀ := by
  rw [smul_comm, (h.smul_eq_iff k).2 hk]

end IsSphereRep

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  [MulAction G N] {K H : Subgroup G} [DistribMulAction K V] {v₀ : V}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ f : V × E → N}

/-- The isotropy groups of `σ(r v₀, y)`: a product slice gives a base for families along rays. -/
theorem IsSphereRep.isRayBase [SMulCommClass K ℝ V] [ContinuousSMul K V]
    (h : IsSphereRep K H v₀) (hσ : IsProductSlice I IN K σ) :
    IsRayBase H K (fun z : ℝ × E ↦ σ (z.1 • v₀, z.2)) where
  continuous := hσ.contMDiff.continuous.comp
    ((continuous_fst.smul continuous_const).prodMk continuous_snd)
  isClosed_left := h.isClosed_left
  isClosed_right := h.isClosed
  le := h.le
  eq_iff r hr y g g' := by
    constructor
    · intro hg
      have h1 : (g⁻¹ * g') • σ (r • v₀, y) = σ (r • v₀, y) := by
        rw [mul_smul, ← show g • σ (r • v₀, y) = g' • σ (r • v₀, y) from hg, inv_smul_smul]
      obtain ⟨k, hk, hkv, -⟩ := hσ.snd_eq h1
      rw [← hk]
      exact h.mem_of_smul_smul_eq hr.ne' hkv
    · intro hg
      have h1 := hσ.smul ⟨g⁻¹ * g', h.le hg⟩ (r • v₀) y
      rw [h.smul_smul_eq_of_mem r hg] at h1
      change g • σ (r • v₀, y) = g' • σ (r • v₀, y)
      conv_lhs => rw [h1]
      rw [smul_smul, mul_inv_cancel_left]
  eq_iff_zero y g g' := by
    constructor
    · intro hg
      have h1 : (g⁻¹ * g') • σ ((0 : ℝ) • v₀, y) = σ ((0 : ℝ) • v₀, y) := by
        rw [mul_smul, ← show g • σ ((0 : ℝ) • v₀, y) = g' • σ ((0 : ℝ) • v₀, y) from hg,
          inv_smul_smul]
      obtain ⟨k, hk, -, -⟩ := hσ.snd_eq h1
      rw [← hk]
      exact k.2
    · intro hg
      have h1 := hσ.smul ⟨g⁻¹ * g', hg⟩ ((0 : ℝ) • v₀) y
      rw [zero_smul, smul_zero] at h1
      change g • σ ((0 : ℝ) • v₀, y) = g' • σ ((0 : ℝ) • v₀, y)
      rw [zero_smul]
      conv_lhs => rw [h1]
      rw [smul_smul, mul_inv_cancel_left]

variable (K σ f) in
/-- **Equivariant maps over the coordinates of a slice**: the map `f : V × E → N` is continuous and
`K`-equivariant, and `f(q)` lies on the orbit of `σ(q)`. -/
structure IsSliceMap : Prop where
  continuous : Continuous f
  smul : ∀ (k : K) (v : V) (y : E), f (k • v, y) = (k : G) • f (v, y)
  exists_eq : ∀ q, ∃ g : G, f q = g • σ q

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [T2Space N] [ContinuousSMul G N]
  [SMulCommClass K ℝ V] [ContinuousSMul K V]

omit [T2Space G] [T2Space N] [ContinuousSMul G N] in
/-- An element `g` with `f(r v₀, y) = g σ(r v₀, y)`, `r > 0`, normalizes `H`. -/
theorem IsSliceMap.mem_normalizer (h : IsSphereRep K H v₀) (hσ : IsProductSlice I IN K σ)
    (hf : ∀ (k : K) (v : V) (y : E), f (k • v, y) = (k : G) • f (v, y)) {r : ℝ} (hr : 0 < r) {y : E}
    {g : G} (hg : f (r • v₀, y) = g • σ (r • v₀, y)) : g ∈ Subgroup.normalizer (H : Set G) := by
  have hP := h.isRayBase hσ
  rw [← inv_mem_iff, mem_normalizer_iff_forall_conj_mem h.isClosed_left]
  intro a ha
  have h1 := hf ⟨a, h.le ha⟩ (r • v₀) y
  rw [h.smul_smul_eq_of_mem r ha, hg, smul_smul] at h1
  have h2 := (hP.eq_iff r hr y g (a * g)).1 h1
  rw [← mul_assoc] at h2
  rwa [inv_inv]

omit [T2Space G] [T2Space N] [ContinuousSMul G N] [SMulCommClass K ℝ V] [ContinuousSMul K V] in
/-- An element `g` with `f(0, y) = g σ(0, y)` normalizes `K`. -/
theorem IsSliceMap.mem_normalizer_zero (hK : IsClosed (K : Set G)) (hσ : IsProductSlice I IN K σ)
    (hf : ∀ (k : K) (v : V) (y : E), f (k • v, y) = (k : G) • f (v, y)) {y : E} {g : G}
    (hg : f (0, y) = g • σ (0, y)) : g ∈ Subgroup.normalizer (K : Set G) := by
  rw [← inv_mem_iff, mem_normalizer_iff_forall_conj_mem hK]
  intro a ha
  have h1 := hf ⟨a, ha⟩ 0 y
  rw [smul_zero, hg, smul_smul] at h1
  have h2 : (g⁻¹ * (a * g)) • σ (0, y) = σ (0, y) := by
    rw [mul_smul, ← h1, inv_smul_smul]
  obtain ⟨k, hk, -, -⟩ := hσ.snd_eq h2
  rw [← mul_assoc] at hk
  rw [inv_inv, ← hk]
  exact k.2

omit [T2Space G] in
/-- **The family along rays of an equivariant map.** -/
theorem IsSliceMap.exists_isRay (h : IsSphereRep K H v₀) (hσ : IsProductSlice I IN K σ)
    (hf : IsSliceMap K σ f) :
    ∃ g : ℝ × E → G, IsRay H K (fun z : ℝ × E ↦ σ (z.1 • v₀, z.2)) g ∧
      ∀ r y, 0 ≤ r → f (r • v₀, y) = g (r, y) • σ (r • v₀, y) := by
  classical
  choose a ha using hf.exists_eq
  have hNc := Subgroup.isClosed_normalizer h.isClosed_left
  -- The values at `r = 0` are limits.
  have h0 : ∀ y : E, ∃ b ∈ Subgroup.normalizer (H : Set G), f (0, y) = b • σ (0, y) := by
    intro y
    obtain ⟨l, hl⟩ := Ultrafilter.exists_le (𝓝[>] (0 : ℝ))
    obtain ⟨b, -, hb⟩ := isCompact_univ.ultrafilter_le_nhds (l.map fun r : ℝ ↦ a (r • v₀, y))
      (by simp)
    have hb' : Tendsto (fun r : ℝ ↦ a (r • v₀, y)) l (𝓝 b) := hb
    have hray : Tendsto (fun r : ℝ ↦ (r • v₀, y)) l (𝓝 ((0 : V), y)) := by
      refine Tendsto.mono_left ?_ (hl.trans nhdsWithin_le_nhds)
      exact ((continuous_id.smul continuous_const).prodMk continuous_const).tendsto' _ _
        (by simp)
    refine ⟨b, hNc.mem_of_tendsto hb' ?_, ?_⟩
    · filter_upwards [hl self_mem_nhdsWithin] with r hr
      exact IsSliceMap.mem_normalizer h hσ hf.smul hr (ha _)
    · refine tendsto_nhds_unique ((hf.continuous.tendsto _).comp hray) ?_
      refine (hb'.smul ((hσ.contMDiff.continuous.tendsto _).comp hray)).congr fun r ↦ (ha _).symm
  choose b hbN hb using h0
  let g : ℝ × E → G := fun z ↦ if z.1 = 0 then b z.2 else a (z.1 • v₀, z.2)
  have hg : ∀ r y, f (r • v₀, y) = g (r, y) • σ (r • v₀, y) := fun r y ↦ by
    by_cases hr : r = 0
    · simp only [g]
      rw [ite_eq_left hr, hr, zero_smul, hb]
    · simp only [g]
      rw [ite_eq_right hr]
      exact ha _
  have hg0 : ∀ y, g (0, y) = b y := fun y ↦ ite_eq_left rfl
  refine ⟨g, ⟨fun r hr y ↦ ?_, fun y ↦ ?_, ?_⟩, fun r y _ ↦ hg r y⟩
  · rcases hr.eq_or_lt with h1 | h1
    · rw [← h1, hg0]
      exact hbN y
    · exact IsSliceMap.mem_normalizer h hσ hf.smul h1 (hg r y)
  · rw [hg0]
    exact IsSliceMap.mem_normalizer_zero h.isClosed hσ hf.smul (hb y)
  · refine Continuous.continuousOn ?_
    exact (hf.continuous.comp ((continuous_fst.smul continuous_const).prodMk
      continuous_snd)).congr fun z ↦ hg z.1 z.2

omit [IsTopologicalGroup G] [T2Space G] [T2Space N] in
/-- **The equivariant map given by a family along rays.** -/
theorem IsRay.exists_isSliceMap (h : IsSphereRep K H v₀) (hσ : IsProductSlice I IN K σ)
    {g : ℝ × E → G} (hg : IsRay H K (fun z : ℝ × E ↦ σ (z.1 • v₀, z.2)) g) :
    ∃ f : V × E → N, IsSliceMap K σ f ∧
      ∀ r y, 0 ≤ r → f (r • v₀, y) = g (r, y) • σ (r • v₀, y) := by
  have hP := h.isRayBase hσ
  have : CompactSpace K := isCompact_iff_compactSpace.1 h.isClosed.isCompact
  choose κ hκ using h.exists_smul_norm
  let F : ℝ × E → N := fun z ↦ g z • σ (z.1 • v₀, z.2)
  -- The value `k F(r, y)` depends on `k r v₀` only.
  have hkey : ∀ (k k' : K) (r : ℝ) (y : E), 0 ≤ r → k • r • v₀ = k' • r • v₀ →
      (k : G) • F (r, y) = (k' : G) • F (r, y) := by
    intro k k' r y hr hkk'
    have h1 : (k'⁻¹ * k) • r • v₀ = r • v₀ := by rw [mul_smul, hkk', inv_smul_smul]
    have h2 : ((k'⁻¹ * k : K) : G) • F (r, y) = F (r, y) := by
      simp only [F]
      rw [smul_smul]
      rcases hr.eq_or_lt with h0 | h0
      · subst h0
        refine (hP.eq_iff_zero y _ _).2 ?_
        have h3 := (Subgroup.mem_normalizer_iff.1 (inv_mem (hg.mem_zero y))
          ((k'⁻¹ * k : K) : G)⁻¹).1 (K.inv_mem (k'⁻¹ * k : K).2)
        rwa [inv_inv, ← mul_inv_rev] at h3
      · refine (hP.eq_iff r h0 y _ _).2 ?_
        have h3 := (Subgroup.mem_normalizer_iff.1 (inv_mem (hg.mem r hr y))
          ((k'⁻¹ * k : K) : G)⁻¹).1 (H.inv_mem (h.mem_of_smul_smul_eq h0.ne' h1))
        rwa [inv_inv, ← mul_inv_rev] at h3
    calc (k : G) • F (r, y) = (k' : G) • ((k'⁻¹ * k : K) : G) • F (r, y) := by
          rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, smul_inv_smul]
      _ = _ := by rw [h2]
  let f : V × E → N := fun q ↦ (κ q.1 : G) • F (‖q.1‖, q.2)
  have hf : ∀ (k : K) (r : ℝ) (y : E), 0 ≤ r → f (k • r • v₀, y) = (k : G) • F (r, y) := by
    intro k r y hr
    have h1 : ‖k • r • v₀‖ = r := by
      rw [h.norm_smul, _root_.norm_smul, h.norm_eq_one, mul_one, Real.norm_of_nonneg hr]
    have h2 := hκ (k • r • v₀)
    rw [h1] at h2
    simp only [f]
    rw [h1]
    exact hkey _ _ r y hr h2
  refine ⟨f, ⟨?_, fun k v y ↦ ?_, fun q ↦ ?_⟩, fun r y hr ↦ ?_⟩
  · refine continuous_iff_ultrafilter.2 fun q l hl ↦ ?_
    obtain ⟨k, -, hk⟩ := isCompact_univ.ultrafilter_le_nhds (l.map fun q : V × E ↦ κ q.1) (by simp)
    have hk' : Tendsto (fun q : V × E ↦ κ q.1) l (𝓝 k) := hk
    have h1 : Tendsto (fun q : V × E ↦ (‖q.1‖, q.2)) l (𝓝[{z | 0 ≤ z.1}] (‖q.1‖, q.2)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun q : V × E ↦ norm_nonneg q.1⟩
      exact ((continuous_fst.norm.prodMk continuous_snd).tendsto q).mono_left hl
    have h2 : Tendsto (fun q : V × E ↦ F (‖q.1‖, q.2)) l (𝓝 (F (‖q.1‖, q.2))) :=
      (hg.continuousOn (‖q.1‖, q.2) (norm_nonneg _)).tendsto.comp h1
    have h3 : k • ‖q.1‖ • v₀ = q.1 := by
      have h4 : Tendsto (fun q : V × E ↦ κ q.1 • ‖q.1‖ • v₀) l (𝓝 (k • ‖q.1‖ • v₀)) :=
        hk'.smul (((continuous_fst.norm.smul continuous_const).tendsto q).mono_left hl)
      refine tendsto_nhds_unique (h4.congr fun q : V × E ↦ hκ q.1) ?_
      exact (continuous_fst.tendsto q).mono_left hl
    have h5 : f q = (k : G) • F (‖q.1‖, q.2) := by
      conv_lhs => rw [show q = (k • ‖q.1‖ • v₀, q.2) from Prod.ext h3.symm rfl]
      exact hf k _ _ (norm_nonneg _)
    rw [h5]
    exact ((continuous_subtype_val.tendsto k).comp hk').smul h2
  · conv_lhs => rw [← hκ v, smul_smul]
    rw [hf _ _ _ (norm_nonneg _), Subgroup.coe_mul, mul_smul]
  · refine ⟨κ q.1 * g (‖q.1‖, q.2) * (κ q.1 : G)⁻¹, ?_⟩
    have h1 := hσ.smul (κ q.1) (‖q.1‖ • v₀) q.2
    rw [hκ] at h1
    change f q = _ • σ (q.1, q.2)
    rw [h1, smul_smul, inv_mul_cancel_right, mul_smul]
  · have h1 := hf 1 r y hr
    rwa [one_smul, Subgroup.coe_one, one_smul] at h1

end TopComb
