module

public import AdmissiblePrescribable.PLTop.DisjInv
public import AdmissiblePrescribable.PLTop.Tube
public import AdmissiblePrescribable.PLTop.TwoPiece
public import AdmissiblePrescribable.PLTop.Codim
public import AdmissiblePrescribable.PLTop.GPTransfer
public import AdmissiblePrescribable.PLTop.PolyBasic

@[expose] public section

/-!
# The paths of a step (Thm 6.1)

Let `g` satisfy `StepInv D i g` with the ball `δ : I^q → ℝ^d` (`q = qᵢ`), and let
`σ' = σ_{i+1}`, `x' = x_{i+1}`, `y' = y_{i+1}`. A step starts with two two-segment paths:
* `θ₊ = x' → c₊ → y'` in `relint σ'`, avoiding (off its ends) the closed cover of `SI(g) ∩ σ'`
  (`IsStrongGP.dimLE_selfInt`) and the planes `x' + (J^X_{i+1})⁻¹(range A_X)`,
  `y' + (J^Y_{i+1})⁻¹(range A_Y)` (`exists_path_openFace_indep`);
* `γ = w_X → c₋ → w_Y` in `int I^q`, avoiding (off its ends) the points `w` with `δ(w)` not
  *strongly clean* (exactly one preimage in each `relint σⱼ`, `j ≤ i`, and no other preimage in
  `|K|`; these lie in `δ⁻¹` of the images of the `(i+2)`-fold points on `σ₀, …, σᵢ, ρ`, of
  dimension `≤ q - 2` by `IsStrongGP`, `DimLE.image_of_isPiecewiseAffineOn` and
  `DimLE.inter_preimage`), and the planes `w_X + A_X⁻¹(range J^X_{i+1})`,
  `w_Y + A_Y⁻¹(range J^Y_{i+1})` (`exists_path_cube`).

`Paths D i hi g δ wX wY AX AY` records the two middle points and the properties used later:
unique preimages along `θ₊`, injectivity of `g` on `σ'` near `θ₊` (local injectivity at the
interior points from avoiding the closed cover of `SI`, at `x'`, `y'` from the affine sheets;
then compactness, `exists_injOn_thickening`), strong cleanness along `γ`, and the directions of
the paths at their ends (outside the planes above).

The closed curve `λ = g(θ₊) ∪ δ(γ)` is `Paths.loop` (`DisjLoop.lean`).
-/

noncomputable section

open Set Filter Topology Module Finset

namespace AdmissiblePrescribable

/-! ### Two-segment paths -/

section TwoSeg

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The two segments `a → c → b`. -/
def twoSeg (a c b : E) : Set E :=
  segment ℝ a c ∪ segment ℝ c b

/-- The path `a → c → b` on `[0, 1]`, with the corner `c` at `1/2`. -/
def twoPath (a c b : E) (s : ℝ) : E :=
  if s ≤ 1 / 2 then AffineMap.lineMap a c (2 * s) else AffineMap.lineMap c b (2 * s - 1)

theorem twoPath_zero (a c b : E) : twoPath a c b 0 = a := by
  simp [twoPath]

theorem twoPath_half (a c b : E) : twoPath a c b (1 / 2) = c := by
  norm_num [twoPath]

theorem twoPath_one (a c b : E) : twoPath a c b 1 = b := by
  norm_num [twoPath]

theorem left_mem_twoSeg (a c b : E) : a ∈ twoSeg a c b :=
  Or.inl (left_mem_segment ℝ a c)

theorem right_mem_twoSeg (a c b : E) : b ∈ twoSeg a c b :=
  Or.inr (right_mem_segment ℝ c b)

theorem twoSeg_symm (a c b : E) : twoSeg a c b = twoSeg b c a := by
  rw [twoSeg, twoSeg, segment_symm ℝ a c, segment_symm ℝ c b, union_comm]

/-- On `[0, 1/2]` the path is the first segment. -/
private theorem twoPath_of_le {a c b : E} {s : ℝ} (hs : s ≤ 1 / 2) :
    twoPath a c b s = AffineMap.lineMap a c (2 * s) :=
  ite_eq_left hs

/-- On `[1/2, 1]` the path is the second segment. -/
private theorem twoPath_of_ge {a c b : E} {s : ℝ} (hs : 1 / 2 ≤ s) :
    twoPath a c b s = AffineMap.lineMap c b (2 * s - 1) := by
  rcases hs.lt_or_eq with hs | rfl
  · exact ite_eq_right (not_le.2 hs)
  · rw [twoPath_half]
    norm_num

theorem twoPath_image (a c b : E) : twoPath a c b '' Icc 0 1 = twoSeg a c b := by
  apply Set.Subset.antisymm
  · rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    rcases le_total s (1 / 2) with hs | hs
    · rw [twoPath_of_le hs]
      exact Or.inl ((segment_eq_image_lineMap ℝ a c).symm ▸
        ⟨2 * s, ⟨by linarith, by linarith⟩, rfl⟩)
    · rw [twoPath_of_ge hs]
      exact Or.inr ((segment_eq_image_lineMap ℝ c b).symm ▸
        ⟨2 * s - 1, ⟨by linarith, by linarith⟩, rfl⟩)
  · rintro _ (h | h)
    · rw [segment_eq_image_lineMap] at h
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := h
      refine ⟨t / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [twoPath_of_le (by linarith)]
      congr 1
      ring
    · rw [segment_eq_image_lineMap] at h
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := h
      refine ⟨(t + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [twoPath_of_ge (by linarith)]
      congr 1
      ring

/-- A two-segment path with independent directions is injective. -/
theorem twoPath_injOn {a c b : E} (h : LinearIndependent ℝ ![c - a, b - c]) :
    InjOn (twoPath a c b) (Icc 0 1) := by
  have h' := LinearIndependent.pair_iff.1 h
  intro s _ s' _ hss'
  rcases le_total s (1 / 2) with hs | hs <;> rcases le_total s' (1 / 2) with hs' | hs'
  · rw [twoPath_of_le hs, twoPath_of_le hs', AffineMap.lineMap_apply_module',
      AffineMap.lineMap_apply_module'] at hss'
    have := (h' (2 * s - 2 * s') 0 (by linear_combination (norm := module) hss')).1
    linarith
  · rw [twoPath_of_le hs, twoPath_of_ge hs', AffineMap.lineMap_apply_module',
      AffineMap.lineMap_apply_module'] at hss'
    have := h' (2 * s - 1) (-(2 * s' - 1)) (by linear_combination (norm := module) hss')
    linarith [this.1, this.2]
  · rw [twoPath_of_ge hs, twoPath_of_le hs', AffineMap.lineMap_apply_module',
      AffineMap.lineMap_apply_module'] at hss'
    have := h' (2 * s' - 1) (-(2 * s - 1)) (by linear_combination (norm := module) -hss')
    linarith [this.1, this.2]
  · rw [twoPath_of_ge hs, twoPath_of_ge hs', AffineMap.lineMap_apply_module',
      AffineMap.lineMap_apply_module'] at hss'
    have := (h' 0 (2 * s - 2 * s') (by linear_combination (norm := module) hss')).2
    linarith

/-- Near its start, the path is the segment towards the corner. -/
theorem twoPath_eq_lineMap_left {a c b : E} {s : ℝ} (hs : s ≤ 1 / 2) :
    twoPath a c b s = AffineMap.lineMap a c (2 * s) :=
  twoPath_of_le hs

/-- Near its end, the path is the segment from the corner. -/
theorem twoPath_eq_lineMap_right {a c b : E} {s : ℝ} (hs : 1 / 2 ≤ s) :
    twoPath a c b s = AffineMap.lineMap c b (2 * s - 1) :=
  twoPath_of_ge hs

/-- The end `a` lies on `[c, b]` only if the directions are dependent. -/
theorem left_notMem_segment {a c b : E} (h : LinearIndependent ℝ ![c - a, b - c]) :
    a ∉ segment ℝ c b := by
  rw [segment_eq_image_lineMap]
  rintro ⟨t, -, ht⟩
  rw [AffineMap.lineMap_apply_module'] at ht
  have := (LinearIndependent.pair_iff.1 h 1 t (by linear_combination (norm := module) ht)).1
  exact one_ne_zero this

/-- The end `b` lies on `[a, c]` only if the directions are dependent. -/
theorem right_notMem_segment {a c b : E} (h : LinearIndependent ℝ ![c - a, b - c]) :
    b ∉ segment ℝ a c := by
  rw [segment_eq_image_lineMap]
  rintro ⟨t, -, ht⟩
  rw [AffineMap.lineMap_apply_module'] at ht
  have := (LinearIndependent.pair_iff.1 h (t - 1) (-1)
    (by linear_combination (norm := module) ht)).2
  norm_num at this

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

theorem isCompact_twoSeg (a c b : E) : IsCompact (twoSeg a c b) := by
  rw [twoSeg, segment_eq_image_lineMap, segment_eq_image_lineMap]
  exact (isCompact_Icc.image AffineMap.lineMap_continuous).union
    (isCompact_Icc.image AffineMap.lineMap_continuous)

theorem continuous_twoPath (a c b : E) : Continuous (twoPath a c b) := by
  refine Continuous.if_le (AffineMap.lineMap_continuous.comp (continuous_const.mul continuous_id))
    (AffineMap.lineMap_continuous.comp ((continuous_const.mul continuous_id).sub
      continuous_const)) continuous_id continuous_const fun s hs => ?_
  rw [hs]
  norm_num

end TwoSeg

theorem isPiecewiseAffineOn_twoPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a c b : E) : TauCeti.IsPiecewiseAffineOn (twoPath a c b) univ := by
  classical
  have hP : IsPolyhedron (Iic (1 / 2 : ℝ)) :=
    isPolyhedron_of_isConvexPolyhedron (isConvexPolyhedron_Iic _)
  have hQ : IsPolyhedron (Ici (1 / 2 : ℝ)) :=
    isPolyhedron_of_isConvexPolyhedron (isConvexPolyhedron_Ici _)
  have h1 : ∀ s : ℝ, (AffineMap.lineMap (0 : ℝ) 2 : ℝ →ᵃ[ℝ] ℝ) s = 2 * s := fun s => by
    rw [AffineMap.lineMap_apply_module']
    simp [mul_comm]
  have h2 : ∀ s : ℝ, (AffineMap.lineMap (-1 : ℝ) 1 : ℝ →ᵃ[ℝ] ℝ) s = 2 * s - 1 := fun s => by
    rw [AffineMap.lineMap_apply_module']
    simp only [smul_eq_mul]
    ring
  have h := (isPiecewiseAffineOn_affineMap ((AffineMap.lineMap a c).comp
    (AffineMap.lineMap (0 : ℝ) 2)) (Iic (1 / 2))).piecewise hP hQ
    (isPiecewiseAffineOn_affineMap ((AffineMap.lineMap c b).comp
      (AffineMap.lineMap (-1 : ℝ) 1)) (Ici (1 / 2))) fun s hs => by
      rw [le_antisymm hs.1 hs.2, AffineMap.comp_apply, AffineMap.comp_apply, h1, h2]
      norm_num
  rw [Iic_union_Ici] at h
  refine h.congr fun s _ => ?_
  rcases le_or_gt s (1 / 2) with hs | hs
  · rw [Set.piecewise_eq_of_mem _ _ _ (show s ∈ Set.Iic (1 / 2) from hs), twoPath_of_le hs,
      AffineMap.comp_apply, h1]
  · rw [Set.piecewise_eq_of_notMem _ _ _ (show s ∉ Set.Iic (1 / 2) from not_le.2 hs),
      twoPath_of_ge hs.le, AffineMap.comp_apply, h2]

/-- The image of a two-segment path with independent directions under a map that is PL and
injective on it is a PL arc. -/
theorem isPLBallIn_one_image_twoSeg {n m : ℕ} {a c b : Fin n → ℝ}
    (h : LinearIndependent ℝ ![c - a, b - c]) {Φ : (Fin n → ℝ) → Fin m → ℝ}
    (hΦ : TauCeti.IsPiecewiseAffineOn Φ (twoSeg a c b)) (hinj : InjOn Φ (twoSeg a c b)) :
    IsPLBallIn 1 (Φ '' twoSeg a c b) := by
  let π : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).toAffineMap
  have hπI : π '' unitCube 1 = Set.Icc 0 1 := by
    ext s
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu.1 0, hu.2 0⟩
    · intro hs
      exact ⟨fun _ => s, ⟨fun _ => hs.1, fun _ => hs.2⟩, rfl⟩
  have hπ : ∀ u ∈ unitCube 1, π u ∈ Set.Icc 0 1 := fun u hu =>
    hπI ▸ Set.mem_image_of_mem π hu
  have hmaps : MapsTo (twoPath a c b ∘ π) (unitCube 1) (twoSeg a c b) := fun u hu =>
    twoPath_image a c b ▸ Set.mem_image_of_mem _ (hπ u hu)
  refine ⟨Φ ∘ (twoPath a c b ∘ π), hΦ.comp ((isPiecewiseAffineOn_twoPath a c b).comp
    (isPiecewiseAffineOn_affineMap π _) (mapsTo_univ _ _)) hmaps,
    fun u hu u' hu' huu' => ?_, ?_⟩
  · have h1 := twoPath_injOn h (hπ u hu) (hπ u' hu') (hinj (hmaps hu) (hmaps hu') huu')
    funext k
    rw [Subsingleton.elim k 0]
    exact h1
  · rw [Set.image_comp, Set.image_comp, hπI, twoPath_image]

/-! ### Two compactness lemmas -/

/-- **Injectivity near a compact set.** If `g` is continuous on `S`, injective on a compact
`C ⊆ S`, and injective on `S` near each point of `C`, then `g` is injective on `S` near `C`. -/
theorem exists_injOn_thickening {X Y : Type*} [MetricSpace X] [MetricSpace Y] {S C : Set X}
    (hC : IsCompact C) (hCS : C ⊆ S) {g : X → Y} (hg : ContinuousOn g S) (hinj : InjOn g C)
    (hloc : ∀ p ∈ C, ∃ ε > 0, InjOn g (S ∩ Metric.ball p ε)) :
    ∃ ε > 0, InjOn g (S ∩ Metric.thickening ε C) := by
  by_contra hcon
  push Not at hcon
  have hseq : ∀ n : ℕ, ∃ p q c c' : X, p ∈ S ∧ q ∈ S ∧ c ∈ C ∧ c' ∈ C ∧
      dist p c < 1 / ((n : ℝ) + 1) ∧ dist q c' < 1 / ((n : ℝ) + 1) ∧ g p = g q ∧ p ≠ q := by
    intro n
    have h := hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    simp only [InjOn, not_forall] at h
    obtain ⟨p, ⟨hpS, hpC⟩, q, ⟨hqS, hqC⟩, hgpq, hpq⟩ := h
    obtain ⟨c, hc, hpc⟩ := Metric.mem_thickening_iff.1 hpC
    obtain ⟨c', hc', hqc'⟩ := Metric.mem_thickening_iff.1 hqC
    exact ⟨p, q, c, c', hpS, hqS, hc, hc', hpc, hqc', hgpq, hpq⟩
  choose p q c c' hpS hqS hc hc' hpc hqc' hgpq hpq using hseq
  obtain ⟨⟨a, a'⟩, ⟨ha, ha'⟩, φ, hφ, hlim⟩ :=
    (hC.prod hC).tendsto_subseq (x := fun n => (c n, c' n)) fun n => ⟨hc n, hc' n⟩
  have hsmall : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hlim' : ∀ (u v : ℕ → X) (b : X), (∀ n, dist (u n) (v n) < 1 / ((n : ℝ) + 1)) →
      Tendsto (v ∘ φ) atTop (𝓝 b) → Tendsto (u ∘ φ) atTop (𝓝 b) := by
    intro u v b huv hv
    rw [tendsto_iff_dist_tendsto_zero] at hv ⊢
    have h2 := hsmall.add hv
    rw [zero_add] at h2
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_triangle _ (v (φ n)) _).trans
      (add_le_add_left (huv (φ n)).le _)) h2
  have hpφ : Tendsto (p ∘ φ) atTop (𝓝 a) :=
    hlim' p c a hpc ((continuous_fst.tendsto _).comp hlim)
  have hqφ : Tendsto (q ∘ φ) atTop (𝓝 a') :=
    hlim' q c' a' hqc' ((continuous_snd.tendsto _).comp hlim)
  have hgp : Tendsto (g ∘ p ∘ φ) atTop (𝓝 (g a)) :=
    (hg a (hCS ha)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hpφ, Eventually.of_forall fun n => hpS (φ n)⟩)
  have hgq : Tendsto (g ∘ p ∘ φ) atTop (𝓝 (g a')) :=
    ((hg a' (hCS ha')).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hqφ, Eventually.of_forall fun n => hqS (φ n)⟩)).congr
      fun n => (hgpq (φ n)).symm
  obtain rfl : a = a' := hinj ha ha' (tendsto_nhds_unique hgp hgq)
  obtain ⟨ε, hε, hεinj⟩ := hloc a ha
  obtain ⟨n, hn1, hn2⟩ := ((hpφ.eventually (Metric.ball_mem_nhds a hε)).and
    (hqφ.eventually (Metric.ball_mem_nhds a hε))).exists
  exact hpq (φ n) (hεinj ⟨hpS _, hn1⟩ ⟨hqS _, hn2⟩ (hgpq _))

/-- **Near a unique preimage.** If `c₀` is the only point of the compact set `C` that the
continuous `φ` maps to `z`, then points of `C` mapped near `z` are near `c₀`. -/
theorem exists_near_of_unique {X Y : Type*} [MetricSpace X] [MetricSpace Y] {C : Set X}
    (hC : IsCompact C) {φ : X → Y} (hφ : ContinuousOn φ C) {c₀ : X} {z : Y}
    (huniq : ∀ c ∈ C, φ c = z → c = c₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ c ∈ C, dist (φ c) z < η → dist c c₀ < ε := by
  set S := C ∩ (Metric.ball c₀ ε)ᶜ
  have hSc : IsCompact S := hC.inter_right Metric.isOpen_ball.isClosed_compl
  have hmem : ∀ c ∈ C, ¬ dist c c₀ < ε → c ∈ S := fun c hc hcon =>
    ⟨hc, fun h => hcon (Metric.mem_ball.1 h)⟩
  have hne : ∀ c ∈ S, φ c ≠ z := by
    rintro c ⟨hcC, hcB⟩ hφc
    apply hcB
    rw [huniq c hcC hφc]
    exact Metric.mem_ball_self hε
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · refine ⟨1, one_pos, fun c hc _ => ?_⟩
    by_contra hcon
    have := hmem c hc hcon
    rw [hSe] at this
    exact this
  · have hcont : ContinuousOn (fun c => dist (φ c) z) S :=
      (continuous_id.dist continuous_const).comp_continuousOn (hφ.mono Set.inter_subset_left)
    obtain ⟨c₁, hc₁, hmin⟩ := hSc.exists_isMinOn hSne hcont
    refine ⟨dist (φ c₁) z, dist_pos.2 (hne c₁ hc₁), fun c hc hcd => ?_⟩
    by_contra hcon
    exact absurd (isMinOn_iff.1 hmin c (hmem c hc hcon)) (not_le.2 hcd)

/-! ### Auxiliary facts for the construction of the paths -/

/-- A point of `a → c → b` other than its ends lies on one of the half-open segments, so it
avoids a set that these segments avoid. -/
private theorem notMem_of_mem_twoSeg {E : Type*} [AddCommGroup E] [Module ℝ E] {a c b : E}
    {S : Set E} (hac : ∀ t ∈ Set.Ioc (0 : ℝ) 1, AffineMap.lineMap a c t ∉ S)
    (hcb : ∀ t ∈ Set.Ico (0 : ℝ) 1, AffineMap.lineMap c b t ∉ S) {p : E}
    (hp : p ∈ twoSeg a c b) (hpa : p ≠ a) (hpb : p ≠ b) : p ∉ S := by
  rcases hp with hp | hp <;> rw [segment_eq_image_lineMap] at hp <;>
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hp
  · refine hac t ⟨lt_of_le_of_ne ht0 ?_, ht1⟩
    rintro rfl
    exact hpa (AffineMap.lineMap_apply_zero _ _)
  · refine hcb t ⟨ht0, lt_of_le_of_ne ht1 ?_⟩
    rintro rfl
    exact hpb (AffineMap.lineMap_apply_one _ _)

/-- For an injective linear map `A`, `dim A⁻¹(U) = dim (range A ⊓ U)`. -/
private theorem finrank_comap_of_injective {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {A : V →ₗ[ℝ] W} (hA : Function.Injective A)
    (U : Submodule ℝ W) : finrank ℝ (U.comap A) = finrank ℝ ↥(LinearMap.range A ⊓ U) := by
  rw [← Submodule.map_comap_eq]
  exact (Submodule.equivMapOfInjective A hA _).finrank_eq

/-- The ranges of two injective linear maps into `ℝ^d` spanning `ℝ^d` meet in dimension
`a + b - d`. -/
private theorem finrank_inf_add {d a b : ℕ} {A : (Fin a → ℝ) →ₗ[ℝ] Fin d → ℝ}
    {B : (Fin b → ℝ) →ₗ[ℝ] Fin d → ℝ} (hA : Function.Injective A) (hB : Function.Injective B)
    (hAB : LinearMap.range A ⊔ LinearMap.range B = ⊤) :
    finrank ℝ ↥(LinearMap.range A ⊓ LinearMap.range B) + d = a + b := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A) (LinearMap.range B)
  rw [hAB, finrank_top, Module.finrank_fin_fun, LinearMap.finrank_range_of_inj hA,
    LinearMap.finrank_range_of_inj hB, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  omega

/-- The difference of two points of a face is a direction of the face. -/
private theorem sub_mem_faceDir {N : ℕ} {σ : Finset (Fin (N + 1))} {p q : Fin (N + 1) → ℝ}
    (hp : p ∈ face σ) (hq : q ∈ face σ) : p - q ∈ faceDir σ := by
  rw [mem_faceDir]
  refine ⟨?_, fun u hu => ?_⟩
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hp.1.2, hq.1.2, sub_self]
  · rw [Pi.sub_apply, zero_of_mem_face hp hu, zero_of_mem_face hq hu, sub_self]

/-- An affine map whose linear part is injective in the edge coordinates of `σ` is injective on
the face `σ`. -/
private theorem eq_of_mem_face_of_eq {N d : ℕ} {σ : Finset (Fin (N + 1))} (hσ : σ.Nonempty)
    {A : (Fin (N + 1) → ℝ) →ᵃ[ℝ] Fin d → ℝ} (hA : Function.Injective (A.linear ∘ₗ edgeMap σ))
    {u v : Fin (N + 1) → ℝ} (hu : u ∈ face σ) (hv : v ∈ face σ) (huv : A u = A v) : u = v := by
  have hdir := sub_mem_faceDir hu hv
  rw [← range_edgeMap hσ] at hdir
  obtain ⟨w, hw⟩ := hdir
  have h0 : (A.linear ∘ₗ edgeMap σ) w = (A.linear ∘ₗ edgeMap σ) 0 := by
    rw [LinearMap.comp_apply, hw, ← vsub_eq_sub, AffineMap.linear_apply_vsub, huv, vsub_self,
      map_zero]
  rw [hA h0, map_zero] at hw
  exact sub_eq_zero.1 hw.symm

namespace DisjData

variable {r d : ℕ} (D : DisjData r d)

/-- The sheets `J^Xⱼ` are injective. -/
private theorem injective_JX' (j : Fin r) : Function.Injective (D.JX j).2 := by
  obtain ⟨c, hc, hX, -⟩ := D.exists_sheetSign
  refine sheetSign_ne_zero_injective (l := List.ofFn D.JX) ?_ (List.mem_ofFn.2 ⟨j, rfl⟩)
  rcases hc with rfl | rfl <;> simp [hX]

/-- The sheets `J^Yⱼ` are injective. -/
private theorem injective_JY' (j : Fin r) : Function.Injective (D.JY j).2 := by
  obtain ⟨c, hc, -, hY⟩ := D.exists_sheetSign
  refine sheetSign_ne_zero_injective (l := List.ofFn D.JY) ?_ (List.mem_ofFn.2 ⟨j, rfl⟩)
  rcases hc with rfl | rfl <;> simp [hY]

/-- The sheet `J^Xⱼ` is defined on `ℝ^{dⱼ}`. -/
private theorem fst_JX (j : Fin r) : (D.JX j).1 = D.dd j := by
  change #(D.σ j) - 1 = D.dd j
  rw [D.card_σ j, Nat.add_sub_cancel]

/-- The sheet `J^Yⱼ` is defined on `ℝ^{dⱼ}`. -/
private theorem fst_JY (j : Fin r) : (D.JY j).1 = D.dd j := by
  change #(D.σ j) - 1 = D.dd j
  rw [D.card_σ j, Nat.add_sub_cancel]

/-- `q_{i+1} + 2 ≤ d_{i+1}`. -/
private theorem qq_succ_add_two_le {i : ℕ} (hi : i + 1 < r) :
    D.qq (i + 1) + 2 ≤ D.dd ⟨i + 1, hi⟩ := by
  by_cases h : i + 3 ≤ r
  · exact D.qq_add_two_le_dd ⟨i + 1, hi⟩ (by simp) (by simp only; omega)
  · have h1 : D.qq (i + 1) = 0 := by
      rw [show i + 1 = r - 1 by omega]
      exact D.qq_last
    have h2 : D.dd ⟨i + 1, hi⟩ = D.dd D.last :=
      congrArg D.dd (Fin.ext (by simp only [last]; omega))
    have h3 := D.three_le_dd_last
    omega

/-- `qᵢ = ∑_{j ≤ i} dⱼ - i d`. -/
private theorem qq_eq_sum (i : ℕ) (hi : i < r) :
    (D.qq i : ℤ) = ∑ l : Fin (i + 1), (D.dd ⟨l, by omega⟩ : ℤ) - i * d := by
  induction i with
  | zero =>
    rw [D.qq_zero, Fin.sum_univ_one]
    simp [i0]
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 : ((D.qq (i + 1) + d : ℕ) : ℤ) = ((D.qq i + D.dd ⟨i + 1, hi⟩ : ℕ) : ℤ) := by
      rw [D.qq_succ i hi]
    push_cast at h2
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    push_cast
    linarith

/-- **The paths of a step** (see the module docstring). The step goes from level `i` to level
`i + 1`; the paths run in `σ' = σ ⟨i + 1, hi⟩` and in `I^q`, `q = qq i`. -/
structure Paths (i : ℕ) (hi : i + 1 < r) (g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ)
    (δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ) (wX wY : Fin (D.qq i) → ℝ)
    (AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ) where
  /-- The corner `c₊` of `θ₊`. -/
  cp : Fin (D.N + 1) → ℝ
  /-- The corner `c₋` of `γ`. -/
  cm : Fin (D.qq i) → ℝ
  cp_indep : LinearIndependent ℝ ![cp - D.x ⟨i + 1, hi⟩, D.y ⟨i + 1, hi⟩ - cp]
  cm_indep : LinearIndependent ℝ ![cm - wX, wY - cm]
  θ_sub : twoSeg (D.x ⟨i + 1, hi⟩) cp (D.y ⟨i + 1, hi⟩) ⊆ openFace (D.σ ⟨i + 1, hi⟩)
  γ_sub : twoSeg wX cm wY ⊆ interior (unitCube (D.qq i))
  /-- Off its ends, `θ₊` consists of points with a unique preimage in `|K|`. -/
  uniq : ∀ p ∈ twoSeg (D.x ⟨i + 1, hi⟩) cp (D.y ⟨i + 1, hi⟩), p ≠ D.x ⟨i + 1, hi⟩ →
    p ≠ D.y ⟨i + 1, hi⟩ → ∀ q ∈ D.K.space, g q = g p → q = p
  /-- `g` is injective on `σ'` near `θ₊`. -/
  injOn : ∃ O : Set (Fin (D.N + 1) → ℝ), IsOpen O ∧
    twoSeg (D.x ⟨i + 1, hi⟩) cp (D.y ⟨i + 1, hi⟩) ⊆ O ∧ InjOn g (O ∩ face (D.σ ⟨i + 1, hi⟩))
  /-- Off its ends, `δ ∘ γ` consists of strongly clean points: every preimage lies in some
  `relint σⱼ`, `j ≤ i`, and is the only preimage in `σⱼ`. -/
  sclean : ∀ w ∈ twoSeg wX cm wY, w ≠ wX → w ≠ wY → ∀ p ∈ D.K.space, g p = δ w →
    ∃ j : Fin r, (j : ℕ) ≤ i ∧ p ∈ openFace (D.σ j) ∧
      ∀ p' ∈ face (D.σ j), g p' = δ w → p' = p
  /-- The directions at the ends lie outside the planes. -/
  dir_pX : (D.AX ⟨i + 1, hi⟩).linear (cp - D.x ⟨i + 1, hi⟩) ∉ LinearMap.range AX.linear
  dir_pY : (D.AY ⟨i + 1, hi⟩).linear (cp - D.y ⟨i + 1, hi⟩) ∉ LinearMap.range AY.linear
  dir_mX : AX.linear (cm - wX) ∉ LinearMap.range (D.JX ⟨i + 1, hi⟩).2
  dir_mY : AY.linear (cm - wY) ∉ LinearMap.range (D.JY ⟨i + 1, hi⟩).2
  /-- `δ` is two-piece along the legs of `γ` at their interior points, crossing its walls
  transversally (the two-piece hypothesis of C1♭). -/
  leg1_two : ∀ t ∈ Set.Ioo (0 : ℝ) 1, TwoPieceAt δ (AffineMap.lineMap wX cm t) (cm - wX)
  leg2_two : ∀ t ∈ Set.Ioo (0 : ℝ) 1, TwoPieceAt δ (AffineMap.lineMap cm wY t) (wY - cm)
  /-- `δ` is affine near the corner of `γ`. -/
  cm_aff : ∃ B : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ, ∀ᶠ w in 𝓝 cm, δ w = B w
  /-- For a middle step, the leg directions at the ends lie off the planes `V_X(i+1)`,
  `V_Y(i+1)` (a hypothesis of C1♭ on the planes of `Q`). -/
  dirV_mX : i + 2 < r →
    AX.linear (cm - wX) ∉ ⨅ (l : Fin r) (_ : l ≠ ⟨i + 1, hi⟩), LinearMap.range (D.JX l).2
  dirV_mY : i + 2 < r →
    AY.linear (cm - wY) ∉ ⨅ (l : Fin r) (_ : l ≠ ⟨i + 1, hi⟩), LinearMap.range (D.JY l).2

variable {D}

/-- The intersection `L = range A_X ⊓ range J^X_{i+1}` has dimension `q_{i+1}`. -/
private theorem finrank_inf_X {i : ℕ} (hi : i + 1 < r) {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
    {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ} {wX wY : Fin (D.qq i) → ℝ}
    {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ} (hδ : D.BallInv i g δ wX wY AX AY) :
    finrank ℝ ↥(LinearMap.range AX.linear ⊓ LinearMap.range (D.JX ⟨i + 1, hi⟩).2) =
      D.qq (i + 1) := by
  have h := finrank_inf_add hδ.injective_X (D.injective_JX' _) (hδ.sup_X hi)
  have h2 := D.qq_succ i hi
  have h3 := D.fst_JX ⟨i + 1, hi⟩
  omega

/-- The intersection `range A_Y ⊓ range J^Y_{i+1}` has dimension `q_{i+1}`. -/
private theorem finrank_inf_Y {i : ℕ} (hi : i + 1 < r) {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
    {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ} {wX wY : Fin (D.qq i) → ℝ}
    {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ} (hδ : D.BallInv i g δ wX wY AX AY) :
    finrank ℝ ↥(LinearMap.range AY.linear ⊓ LinearMap.range (D.JY ⟨i + 1, hi⟩).2) =
      D.qq (i + 1) := by
  have h := finrank_inf_add hδ.injective_Y (D.injective_JY' _) (hδ.sup_Y hi)
  have h2 := D.qq_succ i hi
  have h3 := D.fst_JY ⟨i + 1, hi⟩
  omega

/-- **The path `θ₊`** in `relint σⱼ`, for a map `g` in strong general position that agrees on
`σⱼ` near `xⱼ`, `yⱼ` with the sheets `A^Xⱼ`, `A^Yⱼ`: it avoids, off its ends, the closed cover of
`SI(g) ∩ σⱼ` and the planes `xⱼ + e((J^Xⱼ)⁻¹ V_X)`, `yⱼ + e((J^Yⱼ)⁻¹ V_Y)` (`e` the edge
coordinates of `σⱼ`). -/
theorem exists_cp {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} (hsgp : IsStrongGP D.K g)
    (hcont : ContinuousOn g D.K.space) (j : Fin r)
    (hsx : ∃ ε > 0, ∀ p ∈ face (D.σ j), dist p (D.x j) < ε → g p = D.AX j p)
    (hsy : ∃ ε > 0, ∀ p ∈ face (D.σ j), dist p (D.y j) < ε → g p = D.AY j p)
    (h3 : 3 ≤ #(D.σ j)) {VX VY : Submodule ℝ (Fin d → ℝ)}
    (hVX : (finrank ℝ ↥(LinearMap.range (D.JX j).2 ⊓ VX) : ℤ) ≤ #(D.σ j) - 3)
    (hVY : (finrank ℝ ↥(LinearMap.range (D.JY j).2 ⊓ VY) : ℤ) ≤ #(D.σ j) - 3) :
    ∃ cp : Fin (D.N + 1) → ℝ, LinearIndependent ℝ ![cp - D.x j, D.y j - cp] ∧
      twoSeg (D.x j) cp (D.y j) ⊆ openFace (D.σ j) ∧
      (∀ p ∈ twoSeg (D.x j) cp (D.y j), p ≠ D.x j → p ≠ D.y j →
        ∀ q ∈ D.K.space, g q = g p → q = p) ∧
      (∃ O : Set (Fin (D.N + 1) → ℝ), IsOpen O ∧ twoSeg (D.x j) cp (D.y j) ⊆ O ∧
        InjOn g (O ∩ face (D.σ j))) ∧
      (D.AX j).linear (cp - D.x j) ∉ VX ∧ (D.AY j).linear (cp - D.y j) ∉ VY := by
  have hσK := D.exact.1 j
  have hσne : (D.σ j).Nonempty := D.K.nonempty_of_mem _ hσK
  have hgx : g (D.x j) = D.X := by
    obtain ⟨ε, hε, hεA⟩ := hsx
    rw [hεA _ (openFace_subset_face _ (D.x_mem_openFace j)) (by rwa [dist_self]), D.AX_x]
  have hgy : g (D.y j) = D.Y := by
    obtain ⟨ε, hε, hεA⟩ := hsy
    rw [hεA _ (openFace_subset_face _ (D.y_mem_openFace j)) (by rwa [dist_self]), D.AY_y]
  obtain ⟨n, P, hSI, hP⟩ := hsgp.dimLE_selfInt D.card_faces hσK
  have hCcl : IsClosed (⋃ k, (P k : Set (Fin (D.N + 1) → ℝ))) :=
    isClosed_iUnion_of_finite fun k => (P k).isClosed_of_finiteDimensional
  set Px := AffineSubspace.mk' (D.x j) ((VX.comap (D.JX j).2).map (edgeMap (D.σ j)))
  set Py := AffineSubspace.mk' (D.y j) ((VY.comap (D.JY j).2).map (edgeMap (D.σ j)))
  have hPx : DimLE (Px : Set (Fin (D.N + 1) → ℝ)) ((#(D.σ j) : ℤ) - 3) :=
    dimLE_of_subset subset_rfl (le_trans (by
      rw [AffineSubspace.direction_mk']
      exact_mod_cast (Submodule.finrank_map_le _ _).trans
        (finrank_comap_of_injective (D.injective_JX' j) VX).le) hVX)
  have hPy : DimLE (Py : Set (Fin (D.N + 1) → ℝ)) ((#(D.σ j) : ℤ) - 3) :=
    dimLE_of_subset subset_rfl (le_trans (by
      rw [AffineSubspace.direction_mk']
      exact_mod_cast (Submodule.finrank_map_le _ _).trans
        (finrank_comap_of_injective (D.injective_JY' j) VY).le) hVY)
  have hC : DimLE (⋃ k, (P k : Set (Fin (D.N + 1) → ℝ))) ((#(D.σ j) : ℤ) - 3) :=
    ⟨n, P, subset_rfl, hP⟩
  have hxy : D.x j ≠ D.y j := fun h => D.X_ne_Y (by rw [← hgx, ← hgy, h])
  obtain ⟨cp, hcp, hind, -, hac, hcb⟩ := exists_path_openFace_indep ((hC.union hPx).union hPy)
    h3 (D.x_mem_openFace j) (D.y_mem_openFace j) hxy
  have hθ : twoSeg (D.x j) cp (D.y j) ⊆ openFace (D.σ j) :=
    Set.union_subset ((convex_openFace _).segment_subset (D.x_mem_openFace j) hcp)
      ((convex_openFace _).segment_subset hcp (D.y_mem_openFace j))
  have hθK : twoSeg (D.x j) cp (D.y j) ⊆ face (D.σ j) := hθ.trans (openFace_subset_face _)
  have hnotS : ∀ p ∈ twoSeg (D.x j) cp (D.y j), p ≠ D.x j → p ≠ D.y j →
      p ∉ (⋃ k, (P k : Set (Fin (D.N + 1) → ℝ))) ∪ (Px : Set (Fin (D.N + 1) → ℝ)) ∪
        (Py : Set (Fin (D.N + 1) → ℝ)) :=
    fun p hp h1 h2 => notMem_of_mem_twoSeg hac hcb hp h1 h2
  have huniq : ∀ p ∈ twoSeg (D.x j) cp (D.y j), p ≠ D.x j → p ≠ D.y j →
      ∀ q ∈ D.K.space, g q = g p → q = p := by
    intro p hp h1 h2 q hq hgq
    by_contra hqp
    exact hnotS p hp h1 h2 (Or.inl (Or.inl (hSI ⟨hθK hp, q, hq, hqp, hgq⟩)))
  refine ⟨cp, hind, hθ, huniq, ?_, fun h => ?_, fun h => ?_⟩
  · -- `g` is injective on `θ₊`
    have hinjθ : InjOn g (twoSeg (D.x j) cp (D.y j)) := by
      intro p hp p' hp' hgpp'
      have hXY : g (D.x j) ≠ g (D.y j) := by
        rw [hgx, hgy]
        exact D.X_ne_Y
      by_cases hp1 : p ≠ D.x j ∧ p ≠ D.y j
      · exact (huniq p hp hp1.1 hp1.2 p' (face_subset_space hσK (hθK hp')) hgpp'.symm).symm
      by_cases hp2 : p' ≠ D.x j ∧ p' ≠ D.y j
      · exact huniq p' hp' hp2.1 hp2.2 p (face_subset_space hσK (hθK hp)) hgpp'
      rw [not_and_or, not_not, not_not] at hp1 hp2
      rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl
      · rfl
      · exact absurd hgpp' hXY
      · exact absurd hgpp'.symm hXY
      · rfl
    -- `g` is locally injective on `σⱼ` along `θ₊`
    have hloc : ∀ p ∈ twoSeg (D.x j) cp (D.y j), ∃ ε > 0,
        InjOn g (face (D.σ j) ∩ Metric.ball p ε) := by
      intro p hp
      by_cases hpx : p = D.x j
      · obtain ⟨ε, hε, hεA⟩ := hsx
        refine ⟨ε, hε, fun u hu v hv huv => ?_⟩
        rw [hpx] at hu hv
        rw [hεA u hu.1 hu.2, hεA v hv.1 hv.2] at huv
        exact eq_of_mem_face_of_eq hσne (D.injective_JX' j) hu.1 hv.1 huv
      by_cases hpy : p = D.y j
      · obtain ⟨ε, hε, hεA⟩ := hsy
        refine ⟨ε, hε, fun u hu v hv huv => ?_⟩
        rw [hpy] at hu hv
        rw [hεA u hu.1 hu.2, hεA v hv.1 hv.2] at huv
        exact eq_of_mem_face_of_eq hσne (D.injective_JY' j) hu.1 hv.1 huv
      obtain ⟨ε, hε, hεC⟩ := Metric.isOpen_iff.1 hCcl.isOpen_compl p
        fun h => hnotS p hp hpx hpy (Or.inl (Or.inl h))
      refine ⟨ε, hε, fun u hu v hv huv => ?_⟩
      by_contra huv'
      exact hεC hu.2 (hSI ⟨hu.1, v, face_subset_space hσK hv.1, Ne.symm huv', huv.symm⟩)
    obtain ⟨ε, hε, hεinj⟩ := exists_injOn_thickening (isCompact_twoSeg _ _ _) hθK
      (hcont.mono (face_subset_space hσK)) hinjθ hloc
    exact ⟨Metric.thickening ε _, Metric.isOpen_thickening, Metric.self_subset_thickening hε _,
      by rwa [Set.inter_comm]⟩
  · -- the corner is off `Px`
    apply hac 1 ⟨one_pos, le_rfl⟩
    rw [AffineMap.lineMap_apply_one]
    refine Or.inl (Or.inr ?_)
    have hdir := sub_mem_faceDir (openFace_subset_face _ hcp)
      (openFace_subset_face _ (D.x_mem_openFace j))
    rw [← range_edgeMap hσne] at hdir
    obtain ⟨u, hu⟩ := hdir
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, ← hu]
    refine Submodule.mem_map_of_mem ?_
    change (D.AX j).linear (edgeMap (D.σ j) u) ∈ VX
    rwa [hu]
  · -- the corner is off `Py`
    apply hcb 0 ⟨le_rfl, zero_lt_one⟩
    rw [AffineMap.lineMap_apply_zero]
    refine Or.inr ?_
    have hdir := sub_mem_faceDir (openFace_subset_face _ hcp)
      (openFace_subset_face _ (D.y_mem_openFace j))
    rw [← range_edgeMap hσne] at hdir
    obtain ⟨u, hu⟩ := hdir
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, ← hu]
    refine Submodule.mem_map_of_mem ?_
    change (D.AY j).linear (edgeMap (D.σ j) u) ∈ VY
    rwa [hu]

/-- **Strongly clean points.** The points of `I^q` whose image under the ball is not strongly
clean lie in a set of dimension `≤ qᵢ - 2`: `δ⁻¹` of the images of the `(i+2)`-fold points on
`ρ, σ₀, …, σᵢ`, `ρ ∈ K`. -/
private theorem exists_bad {i : ℕ} (hi : i + 1 < r) {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
    (hg : D.StepInv i g) {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ} {wX wY : Fin (D.qq i) → ℝ}
    {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ} (hδ : D.BallInv i g δ wX wY AX AY) :
    ∃ B : Set (Fin (D.qq i) → ℝ), DimLE B ((D.qq i : ℤ) - 2) ∧
      ∀ w ∈ unitCube (D.qq i), w ∉ B → ∀ p ∈ D.K.space, g p = δ w →
        ∃ j : Fin r, (j : ℕ) ≤ i ∧ p ∈ openFace (D.σ j) ∧
          ∀ p' ∈ face (D.σ j), g p' = δ w → p' = p := by
  -- the faces `τ, σ₀, …, σᵢ`
  let ρ : Finset (Fin (D.N + 1)) → Fin (i + 2) → Finset (Fin (D.N + 1)) := fun τ =>
    Fin.cons τ fun l : Fin (i + 1) => D.σ ⟨l, by omega⟩
  let π : (Fin (i + 2) → Fin (D.N + 1) → ℝ) →ᵃ[ℝ] Fin (D.N + 1) → ℝ :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (i + 2) => Fin (D.N + 1) → ℝ) 0).toAffineMap
  refine ⟨unitCube (D.qq i) ∩ δ ⁻¹' ⋃ τ ∈ D.K.faces, g '' (π '' coinSet g (ρ τ)), ?_, ?_⟩
  · refine DimLE.inter_preimage (convex_unitCube _) hδ.pl hδ.inj
      (DimLE.biUnion D.K.faces.toFinite fun τ hτ => ?_)
    have hρK : ∀ l, ρ τ l ∈ D.K.faces := fun l => by
      induction l using Fin.cases with
      | zero => exact hτ
      | succ l => exact D.exact.1 _
    refine DimLE.image_of_isPiecewiseAffineOn hg.gp.1.isPiecewiseAffineOn ?_
      (((hg.sgp (i + 2) (ρ τ) (by omega) hρK).image π).mono subset_rfl ?_)
    · rintro _ ⟨z, hz, rfl⟩
      exact face_subset_space hτ (hz.1 0)
    · have hsum := D.qq_eq_sum i (by omega)
      have hτd : (#τ : ℤ) + 1 ≤ d := by exact_mod_cast D.card_faces τ hτ
      have hcard : ∀ l : Fin (i + 1),
          ((#(D.σ ⟨l, by omega⟩) : ℕ) : ℤ) - 1 = (D.dd ⟨l, by omega⟩ : ℤ) := fun l => by
        rw [D.card_σ]
        push_cast
        ring
      rw [Fin.sum_univ_succ]
      simp only [ρ, Fin.cons_zero, Fin.cons_succ, hcard]
      push_cast
      linarith
  · intro w hw hwB
    have hex : ∀ k : Fin r, (k : ℕ) ≤ i → ∃ u ∈ openFace (D.σ k), g u = δ w := fun k hk =>
      hδ.sub k hk ⟨w, hw, rfl⟩
    choose! u hu hgu using hex
    -- every preimage of `δ w` in `|K|` is one of the `u k`
    have key : ∀ p ∈ D.K.space, g p = δ w → ∃ k : Fin r, (k : ℕ) ≤ i ∧ p = u k := by
      intro p hp hgp
      by_contra hcon
      push Not at hcon
      have hl : ∀ l : Fin (i + 1), ((⟨l, by omega⟩ : Fin r) : ℕ) ≤ i := fun l =>
        Nat.le_of_lt_succ l.isLt
      refine hwB ⟨hw, Set.mem_biUnion (x := supp p) hp.2.2 ⟨p,
        ⟨Fin.cons p fun l : Fin (i + 1) => u ⟨l, by omega⟩,
          ⟨fun l => ?_, fun l₁ l₂ h => ?_, fun l₁ l₂ => ?_⟩, rfl⟩, hgp⟩⟩
      · induction l using Fin.cases with
        | zero => exact mem_face_supp ⟨hp.1, hp.2.1⟩
        | succ l => exact openFace_subset_face _ (hu _ (hl l))
      · induction l₁ using Fin.cases with
        | zero =>
          induction l₂ using Fin.cases with
          | zero => rfl
          | succ l₂ => exact absurd h (hcon _ (hl l₂))
        | succ l₁ =>
          induction l₂ using Fin.cases with
          | zero => exact absurd h.symm (hcon _ (hl l₁))
          | succ l₂ =>
            by_cases h12 : (l₁ : ℕ) = l₂
            · rw [Fin.ext h12]
            · exact absurd h (ne_of_mem_face_of_disjoint
                (D.exact.2.1 _ _ fun h' => h12 (by have := congrArg Fin.val h'; exact this))
                (openFace_subset_face _ (hu _ (hl l₁))) (openFace_subset_face _ (hu _ (hl l₂))))
      · have hall : ∀ l, g ((Fin.cons p fun l : Fin (i + 1) => u ⟨l, by omega⟩ :
            Fin (i + 2) → Fin (D.N + 1) → ℝ) l) = δ w := fun l => by
          induction l using Fin.cases with
          | zero => exact hgp
          | succ l => exact hgu _ (hl l)
        rw [hall, hall]
    intro p hp hgp
    obtain ⟨k, hk, rfl⟩ := key p hp hgp
    refine ⟨k, hk, hu k hk, fun p' hp' hgp' => ?_⟩
    obtain ⟨k', hk', rfl⟩ := key p' (face_subset_space (D.exact.1 k) hp') hgp'
    by_cases hkk : k' = k
    · rw [hkk]
    · exact absurd rfl (ne_of_mem_face_of_disjoint (D.exact.2.1 k' k hkk)
        (openFace_subset_face _ (hu k' hk')) hp')

/-- The plane `V_X(j) = ⋂_{l ≠ j} range J^X_l` has dimension at most `d - d_j`. -/
private theorem finrank_VXn_add_le (j : Fin r) :
    finrank ℝ ↥(⨅ (l : Fin r) (_ : l ≠ j), LinearMap.range (D.JX l).2) + D.dd j ≤ d := by
  have hbot : (⨅ (l : Fin r) (_ : l ≠ j), LinearMap.range (D.JX l).2) ⊓
      LinearMap.range (D.JX j).2 = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hv
    refine D.range_JX_inter fun l => ?_
    by_cases hl : l = j
    · exact hl ▸ h2
    · exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h1 l) hl
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (⨅ (l : Fin r) (_ : l ≠ j), LinearMap.range (D.JX l).2) (LinearMap.range (D.JX j).2)
  rw [hbot, finrank_bot, add_zero, LinearMap.finrank_range_of_inj (injective_JX' D j),
    Module.finrank_fin_fun] at h
  have h2 := Submodule.finrank_le ((⨅ (l : Fin r) (_ : l ≠ j), LinearMap.range (D.JX l).2) ⊔
    LinearMap.range (D.JX j).2)
  rw [Module.finrank_fin_fun] at h2
  have h3 := fst_JX D j
  omega

/-- `finrank_VXn_add_le` at `Y`. -/
private theorem finrank_VYn_add_le (j : Fin r) :
    finrank ℝ ↥(⨅ (l : Fin r) (_ : l ≠ j), LinearMap.range (D.JY l).2) + D.dd j ≤ d := by
  have hbot : (⨅ (l : Fin r) (_ : l ≠ j), LinearMap.range (D.JY l).2) ⊓
      LinearMap.range (D.JY j).2 = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hv
    refine D.range_JY_inter fun l => ?_
    by_cases hl : l = j
    · exact hl ▸ h2
    · exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h1 l) hl
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (⨅ (l : Fin r) (_ : l ≠ j), LinearMap.range (D.JY l).2) (LinearMap.range (D.JY j).2)
  rw [hbot, finrank_bot, add_zero, LinearMap.finrank_range_of_inj (injective_JY' D j),
    Module.finrank_fin_fun] at h
  have h2 := Submodule.finrank_le ((⨅ (l : Fin r) (_ : l ≠ j), LinearMap.range (D.JY l).2) ⊔
    LinearMap.range (D.JY j).2)
  rw [Module.finrank_fin_fun] at h2
  have h3 := fst_JY D j
  omega

/-- **The path `γ`** in `int I^q`: it avoids, off its ends, the points with a non strongly clean
image and the planes `w_X + A_X⁻¹ V_X`, `w_Y + A_Y⁻¹ V_Y`. -/
private theorem exists_cm {i : ℕ} (hi : i + 1 < r) {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
    (hg : D.StepInv i g) {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ} {wX wY : Fin (D.qq i) → ℝ}
    {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ} (hδ : D.BallInv i g δ wX wY AX AY)
    {VX VY : Submodule ℝ (Fin d → ℝ)}
    (hVX : (finrank ℝ ↥(LinearMap.range AX.linear ⊓ VX) : ℤ) ≤ (D.qq i : ℤ) - 2)
    (hVY : (finrank ℝ ↥(LinearMap.range AY.linear ⊓ VY) : ℤ) ≤ (D.qq i : ℤ) - 2)
    {VX' VY' : Submodule ℝ (Fin d → ℝ)}
    (hVX' : (finrank ℝ ↥(LinearMap.range AX.linear ⊓ VX') : ℤ) ≤ (D.qq i : ℤ) - 2)
    (hVY' : (finrank ℝ ↥(LinearMap.range AY.linear ⊓ VY') : ℤ) ≤ (D.qq i : ℤ) - 2) :
    ∃ cm : Fin (D.qq i) → ℝ, LinearIndependent ℝ ![cm - wX, wY - cm] ∧
      twoSeg wX cm wY ⊆ interior (unitCube (D.qq i)) ∧
      (∀ w ∈ twoSeg wX cm wY, w ≠ wX → w ≠ wY → ∀ p ∈ D.K.space, g p = δ w →
        ∃ j : Fin r, (j : ℕ) ≤ i ∧ p ∈ openFace (D.σ j) ∧
          ∀ p' ∈ face (D.σ j), g p' = δ w → p' = p) ∧
      AX.linear (cm - wX) ∉ VX ∧ AY.linear (cm - wY) ∉ VY ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, TwoPieceAt δ (AffineMap.lineMap wX cm t) (cm - wX)) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, TwoPieceAt δ (AffineMap.lineMap cm wY t) (wY - cm)) ∧
      (∃ B : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ, ∀ᶠ w in 𝓝 cm, δ w = B w) ∧
      AX.linear (cm - wX) ∉ VX' ∧ AY.linear (cm - wY) ∉ VY' := by
  classical
  obtain ⟨B, hB, hBc⟩ := exists_bad hi hg hδ
  -- the walls of `δ`, their zero sets, and their codimension-2 intersections
  obtain ⟨ι, _, f, hf, hwall⟩ := exists_walls hδ.pl
  choose Q hQdir hQmem using fun j => exists_affineSubspace_eq_zero (hf j)
  set eι := Fintype.equivFin ι
  set Z : Set (Fin (D.qq i) → ℝ) := ⋃ p ∈ {p : ι × ι | ¬ ∃ c : ℝ, f p.2 = c • f p.1},
    {w | f p.1 w = 0 ∧ f p.2 w = 0}
  have hZ : DimLE Z ((D.qq i : ℤ) - 2) :=
    DimLE.biUnion (Set.toFinite _) fun p hp => dimLE_zero_inter (hf p.1) hp
  set Mx := AffineSubspace.mk' wX (VX.comap AX.linear)
  set My := AffineSubspace.mk' wY (VY.comap AY.linear)
  have hMx : DimLE (Mx : Set (Fin (D.qq i) → ℝ)) ((D.qq i : ℤ) - 2) :=
    dimLE_of_subset subset_rfl (by
      rw [AffineSubspace.direction_mk', finrank_comap_of_injective hδ.injective_X]
      exact hVX)
  have hMy : DimLE (My : Set (Fin (D.qq i) → ℝ)) ((D.qq i : ℤ) - 2) :=
    dimLE_of_subset subset_rfl (by
      rw [AffineSubspace.direction_mk', finrank_comap_of_injective hδ.injective_Y]
      exact hVY)
  set Mx' := AffineSubspace.mk' wX (VX'.comap AX.linear)
  set My' := AffineSubspace.mk' wY (VY'.comap AY.linear)
  have hMx' : DimLE (Mx' : Set (Fin (D.qq i) → ℝ)) ((D.qq i : ℤ) - 2) :=
    dimLE_of_subset subset_rfl (by
      rw [AffineSubspace.direction_mk', finrank_comap_of_injective hδ.injective_X]
      exact hVX')
  have hMy' : DimLE (My' : Set (Fin (D.qq i) → ℝ)) ((D.qq i : ℤ) - 2) :=
    dimLE_of_subset subset_rfl (by
      rw [AffineSubspace.direction_mk', finrank_comap_of_injective hδ.injective_Y]
      exact hVY')
  obtain ⟨cm, hcm, hind, hcR, -, hac, hcb⟩ := exists_path_cube' (D.two_le_qq i (by omega))
    (((((hB.union hMx).union hMy).union hZ).union hMx').union hMy') hδ.wX_mem hδ.wY_mem
    hδ.wX_ne_wY
    (fun j => Q (eι.symm j)) fun j => hQdir _
  have hcf : ∀ j, f j cm ≠ 0 := fun j h =>
    hcR (eι j) (by rw [Equiv.symm_apply_apply]; exact (hQmem j cm).2 h)
  have hconv := (convex_unitCube (D.qq i)).interior
  have hγ : twoSeg wX cm wY ⊆ interior (unitCube (D.qq i)) :=
    Set.union_subset (hconv.segment_subset hδ.wX_mem hcm) (hconv.segment_subset hcm hδ.wY_mem)
  have hne₁ : cm - wX ≠ 0 := hind.ne_zero 0
  have hne₂ : wY - cm ≠ 0 := hind.ne_zero 1
  refine ⟨cm, hind, hγ, fun w hw hwX hwY => hBc w (interior_subset (hγ hw))
    fun h => notMem_of_mem_twoSeg hac hcb hw hwX hwY
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))),
    fun h => ?_, fun h => ?_, fun t ht => ?_, fun t ht => ?_,
    (hwall cm hcm).1 hcf, fun h => ?_, fun h => ?_⟩
  rotate_left 2
  · -- the first leg
    have hy : AffineMap.lineMap wX cm t ∈ interior (unitCube (D.qq i)) :=
      hγ (Or.inl (segment_eq_image_lineMap ℝ wX cm ▸ ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩))
    refine (hwall _ hy).2 _ hne₁ (fun j hj hlin => hcf j ?_) fun j j' hj hj' => ?_
    · have h := (f j).linear_apply_vsub cm (AffineMap.lineMap wX cm t)
      rw [vsub_eq_sub, vsub_eq_sub, hj, sub_zero, AffineMap.lineMap_apply_module',
        show cm - (t • (cm - wX) + wX) = (1 - t) • (cm - wX) by module, map_smul, hlin,
        smul_zero] at h
      exact h.symm
    · by_contra hc
      exact hac t ⟨ht.1, ht.2.le⟩
        (Or.inl (Or.inl (Or.inr (mem_biUnion (x := (j, j')) hc ⟨hj, hj'⟩))))
  · -- the second leg
    have hy : AffineMap.lineMap cm wY t ∈ interior (unitCube (D.qq i)) :=
      hγ (Or.inr (segment_eq_image_lineMap ℝ cm wY ▸ ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩))
    refine (hwall _ hy).2 _ hne₂ (fun j hj hlin => hcf j ?_) fun j j' hj hj' => ?_
    · have h := (f j).linear_apply_vsub (AffineMap.lineMap cm wY t) cm
      rw [vsub_eq_sub, vsub_eq_sub, hj, AffineMap.lineMap_apply_module', add_sub_cancel_right,
        map_smul, hlin, smul_zero] at h
      linarith
    · by_contra hc
      exact hcb t ⟨ht.1.le, ht.2⟩
        (Or.inl (Or.inl (Or.inr (mem_biUnion (x := (j, j')) hc ⟨hj, hj'⟩))))
  · apply hac 1 ⟨one_pos, le_rfl⟩
    rw [AffineMap.lineMap_apply_one]
    refine Or.inl (Or.inr ?_)
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    exact h
  · apply hcb 0 ⟨le_rfl, zero_lt_one⟩
    rw [AffineMap.lineMap_apply_zero]
    refine Or.inr ?_
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    exact h
  · apply hac 1 ⟨one_pos, le_rfl⟩
    rw [AffineMap.lineMap_apply_one]
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    exact h
  · apply hcb 0 ⟨le_rfl, zero_lt_one⟩
    rw [AffineMap.lineMap_apply_zero]
    refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    exact h

/-- **The paths of a step exist.** -/
theorem exists_paths {i : ℕ} (hi : i + 1 < r) {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
    (hg : D.StepInv i g) {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ} {wX wY : Fin (D.qq i) → ℝ}
    {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ} (hδ : D.BallInv i g δ wX wY AX AY) :
    Nonempty (D.Paths i hi g δ wX wY AX AY) := by
  have hX := finrank_inf_X hi hδ
  have hY := finrank_inf_Y hi hδ
  have h1 := D.qq_succ_add_two_le hi
  have h2 := D.card_σ ⟨i + 1, hi⟩
  have h3 := D.qq_succ i hi
  have h4 := D.le_sub_two ⟨i + 1, hi⟩
  obtain ⟨cp, hcpi, hθ, huniq, hinj, hpX, hpY⟩ := exists_cp hg.sgp hg.continuousOn ⟨i + 1, hi⟩
    (hg.sheet_x _) (hg.sheet_y _) (by omega)
    (VX := LinearMap.range AX.linear) (VY := LinearMap.range AY.linear)
    (by rw [inf_comm, hX]; omega) (by rw [inf_comm, hY]; omega)
  classical
  -- the planes `V_X(i+1)`, `V_Y(i+1)`, for a middle step
  set VXn : Submodule ℝ (Fin d → ℝ) :=
    if i + 2 < r then ⨅ (l : Fin r) (_ : l ≠ ⟨i + 1, hi⟩), LinearMap.range (D.JX l).2 else ⊥
  set VYn : Submodule ℝ (Fin d → ℝ) :=
    if i + 2 < r then ⨅ (l : Fin r) (_ : l ≠ ⟨i + 1, hi⟩), LinearMap.range (D.JY l).2 else ⊥
  have hVn : ∀ (A : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ) (W : Submodule ℝ (Fin d → ℝ)),
      finrank ℝ ↥W + D.dd ⟨i + 1, hi⟩ ≤ d →
      (finrank ℝ ↥(LinearMap.range A.linear ⊓ (if i + 2 < r then W else ⊥)) : ℤ) ≤
        (D.qq i : ℤ) - 2 := by
    intro A W hW
    have hq := D.two_le_qq i (by omega)
    by_cases h2 : i + 2 < r
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      have hq1 := D.two_le_qq (i + 1) (by omega)
      have hle := Submodule.finrank_mono (inf_le_right : LinearMap.range A.linear ⊓ W ≤ W)
      have : (finrank ℝ ↥(LinearMap.range A.linear ⊓ W) : ℤ) ≤ (finrank ℝ W : ℤ) := by
        exact_mod_cast hle
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), inf_bot_eq, finrank_bot]
      push_cast
      omega
  obtain ⟨cm, hcmi, hγ, hsc, hmX, hmY, hl1, hl2, hcaff, hvX, hvY⟩ := exists_cm hi hg hδ
    (VX := LinearMap.range (D.JX ⟨i + 1, hi⟩).2) (VY := LinearMap.range (D.JY ⟨i + 1, hi⟩).2)
    (by rw [hX]; omega) (by rw [hY]; omega) (VX' := VXn) (VY' := VYn)
    (hVn AX _ (finrank_VXn_add_le (D := D) _)) (hVn AY _ (finrank_VYn_add_le (D := D) _))
  exact ⟨⟨cp, cm, hcpi, hcmi, hθ, hγ, huniq, hinj, hsc, hpX, hpY, hmX, hmY, hl1, hl2, hcaff,
    fun h2 => by simpa [VXn, h2] using hvX, fun h2 => by simpa [VYn, h2] using hvY⟩⟩

namespace Paths

variable {i : ℕ} {hi : i + 1 < r} {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
  {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ} {wX wY : Fin (D.qq i) → ℝ}
  {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ} (P : D.Paths i hi g δ wX wY AX AY)

/-- The path `θ₊` in `relint σ'`. -/
def θ : Set (Fin (D.N + 1) → ℝ) := twoSeg (D.x ⟨i + 1, hi⟩) P.cp (D.y ⟨i + 1, hi⟩)

/-- The path `γ` in `int I^q`. -/
def γ : Set (Fin (D.qq i) → ℝ) := twoSeg wX P.cm wY

/-- The closed curve `λ = g(θ₊) ∪ δ(γ)`. -/
def Λ : Set (Fin d → ℝ) := g '' P.θ ∪ δ '' P.γ

/-- The closed curve `λ`, run through on `[0, 1]`: `g ∘ θ₊` from `X` to `Y`, then `δ ∘ γ` back. -/
def loop (s : ℝ) : Fin d → ℝ :=
  if s ≤ 1 / 2 then g (twoPath (D.x ⟨i + 1, hi⟩) P.cp (D.y ⟨i + 1, hi⟩) (2 * s))
  else δ (twoPath wY P.cm wX (2 * s - 1))

/-- The direction of `g(θ₊)` at `X`. -/
def vXp : Fin d → ℝ := (D.AX ⟨i + 1, hi⟩).linear (P.cp - D.x ⟨i + 1, hi⟩)

/-- The direction of `δ(γ)` at `X`. -/
def vXm : Fin d → ℝ := AX.linear (P.cm - wX)

/-- The direction of `g(θ₊)` at `Y`. -/
def vYp : Fin d → ℝ := (D.AY ⟨i + 1, hi⟩).linear (P.cp - D.y ⟨i + 1, hi⟩)

/-- The direction of `δ(γ)` at `Y`. -/
def vYm : Fin d → ℝ := AY.linear (P.cm - wY)

end Paths

end DisjData

end AdmissiblePrescribable
