module

public import TopComb.TransformationGroups.SmoothSpecial.SliceMaps
public import TopComb.TransformationGroups.SmoothTubes.Division

/-!
# Scaling of equivariant maps in a slice

Let `σ : V × E → N` be a product slice and let `f : V × E → N` be a `K`-equivariant map with
`f(v, y) = g(v, y) σ(v, y)`. For `s ≠ 0` the point `Θ(s, v, y) = g(s v, y) σ(v, y)` depends on `f`
only. If `f` is smooth near `(0, y)`, then `Θ` extends smoothly to `s = 0`, where it is a map that
is homogeneous in `v`. This is the first step of the smoothing of equivariant maps near the boundary
of the orbit space in Section VI.6 of G. E. Bredon, *Introduction to Compact Transformation Groups*,
Academic Press, 1972; it replaces `f` near a given closed set by a homogeneous map.

* `TopComb.scaleMap σ g`: the map `Θ`;
* `TopComb.contMDiffAt_scaleMap`: it is smooth at `(s, v, y)` if `f` is smooth near `(s v, y)`;
* `TopComb.exists_scaleMap_zero`: the values at `s = 0`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Filter

open scoped ContDiff Manifold

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type*} [TopologicalSpace N] [MulAction G N]

open Classical in
/-- **The scaling** `Θ(s, v, y) = g(s v, y) σ(v, y)`, extended to `s = 0` by its limit. -/
def scaleMap (σ : V × E → N) (g : V × E → G) (z : ℝ × (V × E)) : N :=
  if z.1 = 0 then @limUnder _ _ _ ⟨σ z.2⟩ (𝓝[≠] (0 : ℝ)) fun s ↦ g (s • z.2.1, z.2.2) • σ z.2
  else g (z.1 • z.2.1, z.2.2) • σ z.2

omit [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem scaleMap_of_ne (σ : V × E → N) (g : V × E → G) {s : ℝ} (hs : s ≠ 0) (q : V × E) :
    scaleMap σ g (s, q) = g (s • q.1, q.2) • σ q :=
  ite_eq_right hs

omit [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem scaleMap_zero_eq [T2Space N] {σ : V × E → N} {g : V × E → G} {q : V × E} {p : N}
    (h : Tendsto (fun s : ℝ ↦ g (s • q.1, q.2) • σ q) (𝓝[≠] 0) (𝓝 p)) :
    scaleMap σ g (0, q) = p := by
  have : Nonempty N := ⟨p⟩
  exact (ite_eq_left rfl).trans h.limUnder_eq

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [ChartedSpace HN N]
  {K H : Subgroup G} [DistribMulAction K V] {v₀ : V} [SMulCommClass K ℝ V]
  {σ f : V × E → N} {g : V × E → G}

/-- Elements that agree on `σ(s v, y)`, `s ≠ 0`, agree on `σ(v, y)`. -/
theorem IsProductSlice.smul_eq_smul_of_scaled (hσ : IsProductSlice I IN K σ) {s : ℝ} (hs : s ≠ 0)
    {v : V} {y : E} {a b : G} (h : a • σ (s • v, y) = b • σ (s • v, y)) :
    a • σ (v, y) = b • σ (v, y) := by
  have h1 : (b⁻¹ * a) • σ (s • v, y) = σ (s • v, y) := by rw [mul_smul, h, inv_smul_smul]
  obtain ⟨k, hk, hkv, -⟩ := hσ.snd_eq h1
  rw [smul_comm] at hkv
  have h2 := hσ.smul k v y
  rw [smul_right_injective V hs hkv, hk] at h2
  conv_rhs => rw [h2]
  rw [smul_smul, mul_inv_cancel_left]

variable [LieGroup I ∞ G] [ContMDiffSMul I IN ∞ G N] [T2Space N]

/-- **Smoothness of the scaling.** If `f` is smooth near `(s v, y)`, then the scaling is smooth at
`(s, v, y)`. -/
theorem contMDiffAt_scaleMap [CompleteSpace V] (hσ : IsProductSlice I IN K σ)
    (hg : ∀ q, f q = g q • σ q) {U : Set (V × E)} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, V × E) IN ∞ f U) {z₀ : ℝ × (V × E)}
    (hz₀ : (z₀.1 • z₀.2.1, z₀.2.2) ∈ U) :
    ContMDiffAt 𝓘(ℝ, ℝ × (V × E)) IN ∞ (scaleMap σ g) z₀ := by
  let x : ℝ × (V × E) → V × E := fun z ↦ (z.1 • z.2.1, z.2.2)
  have hx : ContDiff ℝ ∞ x := by fun_prop
  obtain ⟨U₁, hU₁, hpU₁, a, q, -, -, ha, hq, haq⟩ := hσ.exists_lift (g (x z₀)) (x z₀)
  rw [← hg] at hpU₁
  have hBo : IsOpen (U ∩ f ⁻¹' U₁) := hf.continuousOn.isOpen_inter_preimage hU hU₁
  set B := U ∩ f ⁻¹' U₁ with hB
  have hw : ∀ x ∈ B, ∃ k : K, (k : G) = (g x)⁻¹ * a (f x) ∧ k • (q (f x)).1 = x.1 ∧
      (q (f x)).2 = x.2 := by
    intro x hx
    have h1 := haq (f x) hx.2
    have h2 : ((g x)⁻¹ * a (f x)) • σ ((q (f x)).1, (q (f x)).2) = σ (x.1, x.2) := by
      change ((g x)⁻¹ * a (f x)) • σ (q (f x)) = σ x
      rw [mul_smul, h1, hg x, inv_smul_smul]
    exact hσ.snd_eq h2
  let w : ℝ × (V × E) → V := fun z ↦ (q (f (x z))).1
  have hfB : ContMDiffOn 𝓘(ℝ, V × E) IN ∞ f B := hf.mono inter_subset_left
  have hxB : ∀ z, x z ∈ B → ContMDiffAt 𝓘(ℝ, ℝ × (V × E)) IN ∞ (f ∘ x) z := fun z hz ↦
    ContMDiffAt.comp z (hfB.contMDiffAt (hBo.mem_nhds hz)) hx.contMDiff.contMDiffAt
  have hwd : ∀ z, x z ∈ B → ContDiffAt ℝ ∞ w z := fun z hz ↦ by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × (V × E)) 𝓘(ℝ, V × E) ∞ (q ∘ f ∘ x) z :=
      ContMDiffAt.comp z (hq.contMDiffAt (hU₁.mem_nhds hz.2)) (hxB z hz)
    exact contDiffAt_fst.comp z h1.contDiffAt
  have hDd : ∀ z, x z ∈ B → ContDiffAt ℝ ∞ (divideByParameter w) z := by
    intro z hz
    by_cases hz0 : z.1 = 0
    · obtain ⟨s, q₀⟩ := z
      obtain rfl : s = 0 := hz0
      have h1 := hwd _ hz
      rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h1 ⊢
      refine contMDiffAt_divideByParameter h1 ?_
      have h2 : ∀ᶠ q : V × E in 𝓝 q₀, x (0, q) ∈ B :=
        (hx.continuous.comp (Continuous.prodMk_right (0 : ℝ))).continuousAt.preimage_mem_nhds
          (hBo.mem_nhds hz)
      filter_upwards [h2] with q hq
      obtain ⟨k, -, hk, -⟩ := hw _ hq
      have h3 : k • w (0, q) = 0 := hk.trans (zero_smul ℝ q.1)
      rw [← inv_smul_smul k (w (0, q)), h3, smul_zero]
    · refine ((contDiffAt_fst.inv hz0).smul (hwd z hz)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        (isOpen_ne.mem_nhds hz0)] with z' hz'
      exact divideByParameter_of_ne w hz'
  -- The local formula.
  let F : ℝ × (V × E) → N := fun z ↦ a (f (x z)) • σ (divideByParameter w z, z.2.2)
  have hF : ∀ z, x z ∈ B → ContMDiffAt 𝓘(ℝ, ℝ × (V × E)) IN ∞ F z := fun z hz ↦ by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × (V × E)) I ∞ (a ∘ f ∘ x) z :=
      ContMDiffAt.comp z (ha.contMDiffAt (hU₁.mem_nhds hz.2)) (hxB z hz)
    have h2 : ContDiffAt ℝ ∞ (fun z : ℝ × (V × E) ↦ (divideByParameter w z, z.2.2)) z :=
      (hDd z hz).prodMk (by fun_prop)
    exact ContMDiffAt.comp (g := fun p : G × (V × E) ↦ p.1 • σ p.2) z
      hσ.contMDiff_smul.contMDiffAt (h1.prodMk h2.contMDiffAt)
  have hne : ∀ z, x z ∈ B → z.1 ≠ 0 → scaleMap σ g z = F z := by
    intro z hz hz0
    obtain ⟨k, hk, hkw, -⟩ := hw _ hz
    have h1 : z.1⁻¹ • w z = k⁻¹ • z.2.1 := by
      have h2 : k • w z = z.1 • z.2.1 := hkw
      rw [← inv_smul_smul k (w z), h2, smul_comm (k⁻¹) z.1, inv_smul_smul₀ hz0]
    have h2 : a (f (x z)) = g (x z) * k := by rw [hk, mul_inv_cancel_left]
    simp only [F]
    rw [divideByParameter_of_ne w hz0, h1, hσ.smul, h2, smul_smul, Subgroup.coe_inv,
      mul_inv_cancel_right]
    exact scaleMap_of_ne σ g hz0 z.2
  have heq : ∀ z, x z ∈ B → scaleMap σ g z = F z := by
    intro z hz
    by_cases hz0 : z.1 = 0
    · obtain ⟨s, q₀⟩ := z
      obtain rfl : s = 0 := hz0
      refine scaleMap_zero_eq ?_
      have h1 : Tendsto (fun s : ℝ ↦ (s, q₀)) (𝓝[≠] 0) (𝓝 ((0 : ℝ), q₀)) :=
        ((Continuous.prodMk_left q₀).tendsto' (0 : ℝ) _ rfl).mono_left nhdsWithin_le_nhds
      refine ((hF _ hz).continuousAt.tendsto.comp h1).congr' ?_
      filter_upwards [h1.eventually (hx.continuous.continuousAt.preimage_mem_nhds
        (hBo.mem_nhds hz)), self_mem_nhdsWithin] with s hs hs0
      exact (hne (s, q₀) hs hs0).symm.trans (scaleMap_of_ne σ g hs0 q₀)
    · exact hne z hz hz0
  have hz₀B : x z₀ ∈ B := ⟨hz₀, hpU₁⟩
  refine (hF z₀ hz₀B).congr_of_eventuallyEq ?_
  filter_upwards [hx.continuous.continuousAt.preimage_mem_nhds (hBo.mem_nhds hz₀B)] with z hz
  exact heq z hz

omit [LieGroup I ∞ G] [ContMDiffSMul I IN ∞ G N] in
/-- The scaling is continuous at the points with `s ≠ 0`. -/
theorem continuousAt_scaleMap [CompactSpace G] [ContinuousSMul G N] (hσ : IsProductSlice I IN K σ)
    (hfc : Continuous f) (hg : ∀ q, f q = g q • σ q) {z₀ : ℝ × (V × E)} (hz₀ : z₀.1 ≠ 0) :
    ContinuousAt (scaleMap σ g) z₀ := by
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun l hl ↦ ?_
  let x : ℝ × (V × E) → V × E := fun z ↦ (z.1 • z.2.1, z.2.2)
  have hx : Continuous x := by fun_prop
  obtain ⟨b, -, hb⟩ := isCompact_univ.ultrafilter_le_nhds (l.map (g ∘ x)) (by simp)
  have hb' : Tendsto (g ∘ x) l (𝓝 b) := hb
  have hσc := hσ.contMDiff.continuous
  have h1 : b • σ (x z₀) = g (x z₀) • σ (x z₀) := by
    have h2 : Tendsto (fun z ↦ f (x z)) l (𝓝 (b • σ (x z₀))) :=
      (hb'.smul (((hσc.comp hx).tendsto z₀).mono_left hl)).congr fun z ↦ (hg (x z)).symm
    rw [← hg]
    exact tendsto_nhds_unique h2 (((hfc.comp hx).tendsto z₀).mono_left hl)
  have h2 : scaleMap σ g z₀ = b • σ z₀.2 :=
    (scaleMap_of_ne σ g hz₀ z₀.2).trans (hσ.smul_eq_smul_of_scaled hz₀ h1).symm
  rw [h2]
  refine (hb'.smul (((hσc.comp continuous_snd).tendsto z₀).mono_left hl)).congr' ?_
  filter_upwards [hl (continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hz₀))]
    with z hz
  exact (scaleMap_of_ne σ g hz z.2).symm

omit [LieGroup I ∞ G] [ContMDiffSMul I IN ∞ G N] [T2Space N] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- At `s = 1` the scaling is `f`. -/
theorem scaleMap_one (hg : ∀ q, f q = g q • σ q) (q : V × E) : scaleMap σ g (1, q) = f q := by
  rw [scaleMap_of_ne σ g one_ne_zero, one_smul, hg]

omit [SMulCommClass K ℝ V] [LieGroup I ∞ G] [ContMDiffSMul I IN ∞ G N] [T2Space N]
  [ChartedSpace HG G] [ChartedSpace HN N] [DistribMulAction K V] [TopologicalSpace G]
  [NormedSpace ℝ E] in
/-- Continuity of the scaling on the line through a point with `s = 0`. -/
theorem tendsto_scaleMap_line {q : V × E} (h : ContinuousAt (scaleMap σ g) (0, q)) :
    Tendsto (fun s : ℝ ↦ g (s • q.1, q.2) • σ q) (𝓝[≠] 0) (𝓝 (scaleMap σ g (0, q))) := by
  have h1 : Tendsto (fun s : ℝ ↦ (s, q)) (𝓝[≠] 0) (𝓝 ((0 : ℝ), q)) :=
    ((Continuous.prodMk_left q).tendsto' (0 : ℝ) _ rfl).mono_left nhdsWithin_le_nhds
  refine (h.tendsto.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using scaleMap_of_ne σ g hs q

omit [LieGroup I ∞ G] [ContMDiffSMul I IN ∞ G N] in
/-- The scaling is `K`-equivariant in `v`. -/
theorem scaleMap_smul [ContinuousConstSMul G N] (hσ : IsProductSlice I IN K σ)
    (hf : ∀ (k : K) (v : V) (y : E), f (k • v, y) = (k : G) • f (v, y))
    (hg : ∀ q, f q = g q • σ q) {s : ℝ} {y : E}
    (hs : s = 0 → ∀ v, ContinuousAt (scaleMap σ g) (0, (v, y))) (k : K) (v : V) :
    scaleMap σ g (s, (k • v, y)) = (k : G) • scaleMap σ g (s, (v, y)) := by
  have hne : ∀ s : ℝ, s ≠ 0 →
      g (s • k • v, y) • σ (k • v, y) = (k : G) • g (s • v, y) • σ (v, y) := by
    intro s hs
    have h1 : g (s • k • v, y) • σ (s • k • v, y) =
        (k * g (s • v, y) * (k : G)⁻¹) • σ (s • k • v, y) := by
      rw [← hg, ← smul_comm k s v, hf, hσ.smul, hg, smul_smul, smul_smul, inv_mul_cancel_right]
    rw [hσ.smul_eq_smul_of_scaled hs h1, hσ.smul, smul_smul, inv_mul_cancel_right, mul_smul]
  by_cases h0 : s = 0
  · subst h0
    refine tendsto_nhds_unique (tendsto_scaleMap_line (hs rfl (k • v))) ?_
    refine ((tendsto_scaleMap_line (hs rfl v)).const_smul (k : G)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using (hne s hs).symm
  · rw [scaleMap_of_ne σ g h0, scaleMap_of_ne σ g h0]
    exact hne s h0

omit [SMulCommClass K ℝ V] [LieGroup I ∞ G] [ContMDiffSMul I IN ∞ G N] [ChartedSpace HG G]
  [ChartedSpace HN N] [DistribMulAction K V] [NormedSpace ℝ E] in
/-- The scaling maps `(s, q)` into the orbit of `σ(q)`. -/
theorem exists_scaleMap_eq [CompactSpace G] [ContinuousSMul G N] {s : ℝ} {q : V × E}
    (hs : s = 0 → ContinuousAt (scaleMap σ g) (0, q)) :
    ∃ a : G, scaleMap σ g (s, q) = a • σ q := by
  by_cases h0 : s = 0
  · subst h0
    have h1 : IsClosed (range fun a : G ↦ a • σ q) :=
      (isCompact_range (continuous_id.smul continuous_const)).isClosed
    obtain ⟨a, ha⟩ := h1.mem_of_tendsto (tendsto_scaleMap_line (hs rfl))
      (Eventually.of_forall fun s ↦ mem_range_self _)
    exact ⟨a, ha.symm⟩
  · exact ⟨_, scaleMap_of_ne σ g h0 q⟩

omit [LieGroup I ∞ G] [ContMDiffSMul I IN ∞ G N] in
/-- **The scaling at `s = 0`** is homogeneous: `Θ(0, r v₀, y) = n σ(r v₀, y)` for `r ≥ 0`, with an
element `n` of `N(H) ∩ N(K)`. -/
theorem exists_scaleMap_zero [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G N]
    [ContinuousSMul K V] (h : IsSphereRep K H v₀) (hσ : IsProductSlice I IN K σ)
    (hf : IsSliceMap K σ f) (hg : ∀ q, f q = g q • σ q) {y : E}
    (hy : ∀ v, ContinuousAt (scaleMap σ g) (0, (v, y))) :
    ∃ n ∈ Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G),
      ∀ r : ℝ, 0 ≤ r → scaleMap σ g (0, (r • v₀, y)) = n • σ (r • v₀, y) := by
  obtain ⟨l, hl⟩ := Ultrafilter.exists_le (𝓝[>] (0 : ℝ))
  obtain ⟨b, -, hb⟩ := isCompact_univ.ultrafilter_le_nhds (l.map fun s : ℝ ↦ g (s • v₀, y))
    (by simp)
  have hb' : Tendsto (fun s : ℝ ↦ g (s • v₀, y)) l (𝓝 b) := hb
  have hl0 : ∀ᶠ s in (l : Filter ℝ), 0 < s := hl self_mem_nhdsWithin
  have hray : Tendsto (fun r : ℝ ↦ (r • v₀, y)) l (𝓝 ((0 : V), y)) := by
    refine Tendsto.mono_left ?_ (hl.trans nhdsWithin_le_nhds)
    exact ((continuous_id.smul continuous_const).prodMk continuous_const).tendsto' _ _
      (by simp)
  have hb0 : f (0, y) = b • σ (0, y) := by
    refine tendsto_nhds_unique ((hf.continuous.tendsto _).comp hray) ?_
    exact (hb'.smul ((hσ.contMDiff.continuous.tendsto _).comp hray)).congr fun r ↦ (hg _).symm
  refine ⟨b, ⟨?_, IsSliceMap.mem_normalizer_zero h.isClosed hσ hf.smul hb0⟩, fun r hr ↦ ?_⟩
  · refine (Subgroup.isClosed_normalizer h.isClosed_left).mem_of_tendsto hb' ?_
    filter_upwards [hl0] with s hs using IsSliceMap.mem_normalizer h hσ hf.smul hs (hg _)
  · rcases hr.eq_or_lt with h0 | h0
    · subst h0
      rw [zero_smul]
      refine tendsto_nhds_unique (tendsto_scaleMap_line (hy 0)) ?_
      refine tendsto_const_nhds.congr fun s ↦ ?_
      change b • σ (0, y) = g (s • (0 : V), y) • σ (0, y)
      rw [smul_zero, ← hg, hb0]
    · have h1 : Tendsto (fun s : ℝ ↦ s / r) l (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact ((continuous_id.div_const r).tendsto' 0 0 (zero_div r)).mono_left
            (hl.trans nhdsWithin_le_nhds)
        · filter_upwards [hl0] with s hs using (div_pos hs h0).ne'
      refine tendsto_nhds_unique ((tendsto_scaleMap_line (hy (r • v₀))).comp h1) ?_
      refine (hb'.smul tendsto_const_nhds).congr fun s ↦ ?_
      simp only [comp_apply]
      rw [smul_smul, div_mul_cancel₀ s h0.ne']

omit [T2Space N] in
/-- **Smoothness of the group elements.** If `y ↦ n(y) σ(v₀, y)` is smooth, then `n` is smooth
modulo `H`. -/
theorem IsSphereRep.smoothModAt [FiniteDimensional ℝ EG] [T2Space G]
    [CompactSpace G] [FiniteDimensional ℝ V] [ContinuousSMul K V]
    (h : IsSphereRep K H v₀) (hσ : IsProductSlice I IN K σ) {n : E → G} {y₀ : E}
    (hn : ContMDiffAt 𝓘(ℝ, E) IN ∞ (fun y ↦ n y • σ (v₀, y)) y₀) : SmoothModAt I H n y₀ := by
  obtain ⟨U₁, hU₁, hpU₁, a, q, ha₀, hq₀, ha, hq, haq⟩ := hσ.exists_lift (n y₀) (v₀, y₀)
  set p : E → N := fun y ↦ n y • σ (v₀, y) with hp
  have hp₀ : p y₀ = n y₀ • σ (v₀, y₀) := rfl
  obtain ⟨κ, W, hW, hvW, hκ, hκv⟩ := exists_smooth_lift_sphere (I := I) h.isClosed
    h.exists_smul_eq h.norm_eq_one
  have hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun y ↦ (q (p y)).1) y₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V × E) ∞ (q ∘ p) y₀ :=
      ContMDiffAt.comp y₀ (hq.contMDiffAt (hU₁.mem_nhds hpU₁)) hn
    exact contMDiffAt_iff_contDiffAt.2 (contDiffAt_fst.comp y₀ h1.contDiffAt)
  have hu₀ : (q (p y₀)).1 = v₀ := by rw [hp₀, hq₀]
  have hu₀W : (q (p y₀)).1 ∈ W := hu₀ ▸ hvW
  refine ⟨fun y ↦ a (p y) * κ (q (p y)).1, ContMDiffAt.mul (ContMDiffAt.comp y₀
    (ha.contMDiffAt (hU₁.mem_nhds hpU₁)) hn) (ContMDiffAt.comp (g := fun u ↦ (κ u : G)) y₀
    (hκ.contMDiffAt (hW.mem_nhds hu₀W)) hu), ?_⟩
  filter_upwards [hn.continuousAt.preimage_mem_nhds (hU₁.mem_nhds hpU₁),
    hu.continuousAt.preimage_mem_nhds (hW.mem_nhds hu₀W)] with y hy1 hy2
  have h1 : ((n y)⁻¹ * a (p y)) • σ ((q (p y)).1, (q (p y)).2) = σ (v₀, y) := by
    change ((n y)⁻¹ * a (p y)) • σ (q (p y)) = σ (v₀, y)
    rw [mul_smul, haq _ hy1, inv_smul_smul]
  obtain ⟨k, hk, hkv, -⟩ := hσ.snd_eq h1
  have hu1 : (q (p y)).1 = k⁻¹ • v₀ := by rw [← hkv, inv_smul_smul]
  have h2 : κ (q (p y)).1 • v₀ = (q (p y)).1 :=
    hκv _ hy2 ((congrArg norm hu1).trans (by rw [h.norm_smul, h.norm_eq_one]))
  have h3 : (k * κ (q (p y)).1) • v₀ = v₀ := by rw [mul_smul, h2, hkv]
  have h4 := (h.smul_eq_iff _).1 h3
  rw [Subgroup.coe_mul, hk, mul_assoc] at h4
  exact (QuotientGroup.eq.2 h4).symm

end TopComb
