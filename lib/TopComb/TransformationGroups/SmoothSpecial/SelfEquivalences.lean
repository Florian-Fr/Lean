module

public import TopComb.TransformationGroups.SmoothSpecial.EquivalenceOver
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Topology.Homotopy.Basic

/-!
# Smooth and topological equivalences of special `G`-manifolds over `X`

Let `φ : M → X` and `ψ : N → X` be special `G`-manifolds over `X`. An equivalence over `X` is an
equivariant homeomorphism `M → N` over `X` (`TopComb.IsHomeoOver`), and a smooth equivalence is an
equivariant diffeomorphism over `X` (`TopComb.IsDiffeoOver`). For comparable manifolds every
equivalence over `X` is isotopic over `X` to a smooth one
(`TopComb.HasComparableSlices.exists_isDiffeoOver_homotopicWith`), and smooth equivalences that are
isotopic over `X` are smoothly isotopic over `X`
(`TopComb.HasComparableSlices.isSmoothlyIsotopicOver`). For `M = N` this is the bijection
`π₀Diffeo_X^G(M) → π₀Homeo_X^G(M)` of Theorem VI.6.4 of G. E. Bredon, *Introduction to Compact
Transformation Groups*, Academic Press, 1972 (`TopComb.HasComparableSlices.bijective_forgetSmooth`).
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Filter

open scoped ContDiff Manifold

namespace TopComb

section Defs

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [MulAction G N]
  {φ : M → X} {ψ : N → X} {f g h : M → N}

omit [TopologicalSpace X] [ChartedSpace HM M] [ChartedSpace HN N] in
variable (G φ ψ) in
/-- **Equivalences over `X`**: equivariant homeomorphisms over `X`. -/
structure IsHomeoOver (h : M → N) : Prop extends IsMapOver G φ ψ h where
  exists_inverse : ∃ k : N → M, Continuous k ∧ LeftInverse k h ∧ RightInverse k h

omit [TopologicalSpace X] in
variable (G IM IN φ ψ) in
/-- **Smooth equivalences over `X`** (Bredon, *Introduction to Compact Transformation Groups*,
Section VI.6, p. 327): equivariant diffeomorphisms over `X`. -/
structure IsDiffeoOver (h : M → N) : Prop extends IsMapOver G φ ψ h where
  contMDiff : ContMDiff IM IN ∞ h
  exists_inverse : ∃ k : N → M, ContMDiff IN IM ∞ k ∧ LeftInverse k h ∧ RightInverse k h

omit [TopologicalSpace X] in
theorem IsDiffeoOver.isHomeoOver (hh : IsDiffeoOver G IM IN φ ψ h) : IsHomeoOver G φ ψ h :=
  let ⟨k, hk, h1, h2⟩ := hh.exists_inverse
  ⟨hh.toIsMapOver, k, hk.continuous, h1, h2⟩

omit [TopologicalSpace X] in
variable (G φ ψ) in
/-- **Isotopies over `X`**: `f` and `g` are joined by a homotopy through equivalences over `X`. -/
def IsIsotopicOver (f g : M → N) : Prop :=
  ∃ Φ : unitInterval × M → N, Continuous Φ ∧ (∀ t, IsHomeoOver G φ ψ fun p ↦ Φ (t, p)) ∧
    (∀ p, Φ (0, p) = f p) ∧ ∀ p, Φ (1, p) = g p

omit [TopologicalSpace X] in
variable (G IM IN φ ψ) in
/-- **Smooth isotopies over `X`** (Bredon, *Introduction to Compact Transformation Groups*, Section
VI.6, p. 332): `f` and `g` are joined by a smooth map `[0, 1] × M → N` through smooth equivalences
over `X`. -/
def IsSmoothlyIsotopicOver (f g : M → N) : Prop :=
  ∃ Φ : unitInterval × M → N, ContMDiff ((𝓡∂ 1).prod IM) IN ∞ Φ ∧
    (∀ t, IsDiffeoOver G IM IN φ ψ fun p ↦ Φ (t, p)) ∧ (∀ p, Φ (0, p) = f p) ∧ ∀ p, Φ (1, p) = g p

omit [TopologicalSpace X] in
theorem IsSmoothlyIsotopicOver.isIsotopicOver (h : IsSmoothlyIsotopicOver G IM IN φ ψ f g) :
    IsIsotopicOver G φ ψ f g :=
  let ⟨Φ, h1, h2, h3, h4⟩ := h
  ⟨Φ, h1.continuous, fun t ↦ (h2 t).isHomeoOver, h3, h4⟩

omit [TopologicalSpace X] [ChartedSpace HM M] [ChartedSpace HN N] in
theorem IsIsotopicOver.refl (hf : IsHomeoOver G φ ψ f) : IsIsotopicOver G φ ψ f f :=
  ⟨fun p ↦ f p.2, hf.continuous.comp continuous_snd, fun _ ↦ hf, fun _ ↦ rfl, fun _ ↦ rfl⟩

omit [TopologicalSpace X] [ChartedSpace HM M] [ChartedSpace HN N] in
theorem IsIsotopicOver.symm (h : IsIsotopicOver G φ ψ f g) : IsIsotopicOver G φ ψ g f :=
  let ⟨Φ, h1, h2, h3, h4⟩ := h
  ⟨fun p ↦ Φ (unitInterval.symm p.1, p.2),
    h1.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd),
    fun t ↦ h2 (unitInterval.symm t), fun p ↦ by simp [h4], fun p ↦ by simp [h3]⟩

omit [TopologicalSpace X] [ChartedSpace HM M] [ChartedSpace HN N] in
theorem IsIsotopicOver.trans (hfg : IsIsotopicOver G φ ψ f g) (hgh : IsIsotopicOver G φ ψ g h) :
    IsIsotopicOver G φ ψ f h := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := hfg
  obtain ⟨Ψ, k1, k2, k3, k4⟩ := hgh
  have hf : f = fun p ↦ Φ (0, p) := funext fun p ↦ (h3 p).symm
  have hg : g = fun p ↦ Φ (1, p) := funext fun p ↦ (h4 p).symm
  have hh : h = fun p ↦ Ψ (1, p) := funext fun p ↦ (k4 p).symm
  let f' : C(M, N) := ⟨f, hf ▸ (h2 0).continuous⟩
  let g' : C(M, N) := ⟨g, hg ▸ (h2 1).continuous⟩
  let h' : C(M, N) := ⟨h, hh ▸ (k2 1).continuous⟩
  let H₁ : ContinuousMap.HomotopyWith f' g' fun k ↦ IsHomeoOver G φ ψ k :=
    { toFun := Φ, continuous_toFun := h1, map_zero_left := h3, map_one_left := h4,
      prop' := fun t ↦ h2 t }
  let H₂ : ContinuousMap.HomotopyWith g' h' fun k ↦ IsHomeoOver G φ ψ k :=
    { toFun := Ψ, continuous_toFun := k1, map_zero_left := k3, map_one_left := k4,
      prop' := fun t ↦ k2 t }
  let H := H₁.trans H₂
  exact ⟨H, H.continuous, fun t ↦ H.prop t, H.apply_zero, H.apply_one⟩

/-! ### Smooth isotopies form an equivalence relation -/

/-- A smooth map `ℝ → [0, 1]` that is `0` for `t ≤ 0` and `1` for `t ≥ 1`. -/
theorem exists_smooth_clamp : ∃ c : ℝ → unitInterval, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ c ∧
    (∀ t ≤ 0, c t = 0) ∧ ∀ t, 1 ≤ t → c t = 1 := by
  refine ⟨fun t ↦ projIcc 0 1 zero_le_one (Real.smoothTransition t), ?_, fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.smoothTransition :=
      Real.smoothTransition.contDiff.contMDiff
    exact contMDiffOn_univ.1 ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)).comp h1.contMDiffOn
      fun t _ ↦ ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩)
  · beta_reduce
    rw [Real.smoothTransition.zero_of_nonpos ht, projIcc_left]
    rfl
  · beta_reduce
    rw [Real.smoothTransition.one_of_one_le ht, projIcc_right]
    rfl

omit [TopologicalSpace X] in
/-- A smooth isotopy with parameter `t ∈ ℝ` gives a smooth isotopy. -/
theorem IsSmoothlyIsotopicOver.of_line {Φ : ℝ × M → N}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod IM) IN ∞ Φ)
    (hΦt : ∀ t, IsDiffeoOver G IM IN φ ψ fun p ↦ Φ (t, p)) {a b : ℝ} (hf : ∀ p, Φ (a, p) = f p)
    (hg : ∀ p, Φ (b, p) = g p) : IsSmoothlyIsotopicOver G IM IN φ ψ f g := by
  have h1 : ContMDiff ((𝓡∂ 1).prod IM) (𝓘(ℝ, ℝ).prod IM) ∞
      fun p : unitInterval × M ↦ (a + (p.1 : ℝ) * (b - a), p.2) := by
    have h2 : ContDiff ℝ ∞ fun t : ℝ ↦ a + t * (b - a) := by fun_prop
    exact (h2.contMDiff.comp (contMDiff_subtypeVal_Icc.comp contMDiff_fst)).prodMk contMDiff_snd
  refine ⟨fun p ↦ Φ (a + (p.1 : ℝ) * (b - a), p.2), hΦ.comp h1,
    fun t ↦ hΦt (a + (t : ℝ) * (b - a)), fun p ↦ ?_,
    fun p ↦ ?_⟩
  · simp [hf]
  · simp [hg]

omit [TopologicalSpace X] in
theorem IsSmoothlyIsotopicOver.refl (hf : IsDiffeoOver G IM IN φ ψ f) :
    IsSmoothlyIsotopicOver G IM IN φ ψ f f :=
  ⟨fun p ↦ f p.2, hf.contMDiff.comp contMDiff_snd, fun _ ↦ hf, fun _ ↦ rfl, fun _ ↦ rfl⟩

omit [TopologicalSpace X] in
/-- A smooth isotopy extends to a smooth family with parameter `t ∈ ℝ` that is constant for `t ≤ 0`
and for `t ≥ 1`. -/
theorem IsSmoothlyIsotopicOver.exists_line (h : IsSmoothlyIsotopicOver G IM IN φ ψ f g) :
    ∃ Φ : ℝ × M → N, ContMDiff (𝓘(ℝ, ℝ).prod IM) IN ∞ Φ ∧
      (∀ t, IsDiffeoOver G IM IN φ ψ fun p ↦ Φ (t, p)) ∧ (∀ t ≤ 0, ∀ p, Φ (t, p) = f p) ∧
      ∀ t, 1 ≤ t → ∀ p, Φ (t, p) = g p := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := h
  obtain ⟨c, hc, hc0, hc1⟩ := exists_smooth_clamp
  refine ⟨fun p ↦ Φ (c p.1, p.2), h1.comp ((hc.comp contMDiff_fst).prodMk contMDiff_snd),
    fun t ↦ h2 (c t), fun t ht p ↦ ?_, fun t ht p ↦ ?_⟩
  · beta_reduce
    rw [hc0 t ht, h3]
  · beta_reduce
    rw [hc1 t ht, h4]

omit [TopologicalSpace X] in
theorem IsSmoothlyIsotopicOver.symm (h : IsSmoothlyIsotopicOver G IM IN φ ψ f g) :
    IsSmoothlyIsotopicOver G IM IN φ ψ g f := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := h.exists_line
  exact .of_line h1 h2 (h4 1 le_rfl) (h3 0 le_rfl)

omit [TopologicalSpace X] in
theorem IsSmoothlyIsotopicOver.trans (hfg : IsSmoothlyIsotopicOver G IM IN φ ψ f g)
    (hgh : IsSmoothlyIsotopicOver G IM IN φ ψ g h) : IsSmoothlyIsotopicOver G IM IN φ ψ f h := by
  classical
  obtain ⟨Φ, h1, h2, h3, h4⟩ := hfg.exists_line
  obtain ⟨Ψ, k1, k2, k3, k4⟩ := hgh.exists_line
  let Θ : ℝ × M → N := fun p ↦ if p.1 < 3 / 2 then Φ p else Ψ (p.1 - 2, p.2)
  have hΘ1 : ∀ p : ℝ × M, p.1 < 2 → Θ p = Φ p := fun p hp ↦ by
    by_cases h' : p.1 < 3 / 2
    · exact ite_eq_left h'
    · refine (ite_eq_right h').trans ?_
      rw [k3 _ (by linarith), ← h4 p.1 (by linarith [not_lt.1 h']) p.2]
  have hΘ2 : ∀ p : ℝ × M, 1 < p.1 → Θ p = Ψ (p.1 - 2, p.2) := fun p hp ↦ by
    by_cases h' : p.1 < 3 / 2
    · refine (ite_eq_left h').trans ?_
      rw [k3 _ (by linarith), ← h4 p.1 hp.le p.2]
    · exact ite_eq_right h'
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod IM) ∞
      fun p : ℝ × M ↦ (p.1 - 2, p.2) := by
    have h5 : ContDiff ℝ ∞ fun t : ℝ ↦ t - 2 := by fun_prop
    exact (h5.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hΘ : ContMDiff (𝓘(ℝ, ℝ).prod IM) IN ∞ Θ := by
    intro p
    rcases lt_or_ge p.1 2 with hp | hp
    · refine (h1 p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with q hq
        using hΘ1 q hq
    · refine ((k1.comp hs) p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (show (1 : ℝ) < p.1 by linarith)] with q hq using hΘ2 q hq
  refine .of_line hΘ (fun t ↦ ?_) (a := 0) (b := 3) (fun p ↦ ?_) fun p ↦ ?_
  · rcases lt_or_ge t 2 with ht | ht
    · have h5 : (fun p ↦ Θ (t, p)) = fun p ↦ Φ (t, p) := funext fun p ↦ hΘ1 (t, p) ht
      rw [h5]
      exact h2 t
    · have h5 : (fun p ↦ Θ (t, p)) = fun p ↦ Ψ (t - 2, p) :=
        funext fun p ↦ hΘ2 (t, p) (show (1 : ℝ) < t by linarith)
      rw [h5]
      exact k2 _
  · rw [hΘ1 (0, p) (show (0 : ℝ) < 2 by norm_num), h3 0 le_rfl]
  · rw [hΘ2 (3, p) (show (1 : ℝ) < 3 by norm_num)]
    exact k4 _ (by norm_num) p

omit [TopologicalSpace X] [ChartedSpace HM M] in
variable (G φ) in
/-- Isotopy over `X`, as an equivalence relation on the self-equivalences of `M` over `X`. -/
def homeoOverSetoid : Setoid {f : M → M // IsHomeoOver G φ φ f} where
  r f g := IsIsotopicOver G φ φ f.1 g.1
  iseqv := ⟨fun f ↦ .refl f.2, fun h ↦ h.symm, fun h h' ↦ h.trans h'⟩

omit [TopologicalSpace X] in
variable (G IM φ) in
/-- Smooth isotopy over `X`, as an equivalence relation on the smooth self-equivalences of `M` over
`X`. -/
def diffeoOverSetoid : Setoid {f : M → M // IsDiffeoOver G IM IM φ φ f} where
  r f g := IsSmoothlyIsotopicOver G IM IM φ φ f.1 g.1
  iseqv := ⟨fun f ↦ .refl f.2, fun h ↦ h.symm, fun h h' ↦ h.trans h'⟩

omit [TopologicalSpace X] [ChartedSpace HM M] in
variable (G φ) in
/-- **`π₀Homeo_X^G(M)`**: the self-equivalences of `M` over `X` modulo isotopy over `X`. -/
abbrev HomeoOverClasses : Type _ := Quotient (homeoOverSetoid G φ)

omit [TopologicalSpace X] in
variable (G IM φ) in
/-- **`π₀Diffeo_X^G(M)`** (Bredon, *Introduction to Compact Transformation Groups*, Section VI.6,
p. 332): the smooth self-equivalences of `M` over `X` modulo smooth isotopy over `X`. -/
abbrev DiffeoOverClasses : Type _ := Quotient (diffeoOverSetoid G IM φ)

omit [TopologicalSpace X] in
variable (G IM φ) in
/-- **The forgetful map** `π₀Diffeo_X^G(M) → π₀Homeo_X^G(M)`. -/
def forgetSmooth : DiffeoOverClasses G IM φ → HomeoOverClasses G φ :=
  Quotient.map (fun f ↦ ⟨f.1, f.2.isHomeoOver⟩) fun _ _ h ↦ h.isIsotopicOver

end Defs

/-! ### Smoothing of equivalences and of isotopies -/

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [MulAction G N] [ContMDiffSMul I IN ∞ G N]
  {X : Type*} [TopologicalSpace X] {φ : M → X} {ψ : N → X} {m : ℕ}
  [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless] [CompactSpace G] [T2Space M]
  [T2Space N] [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M]
  [SecondCountableTopology M] [FiniteDimensional ℝ EN] [IN.Boundaryless] [IsManifold IN ∞ N]
  [SecondCountableTopology N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X] [T2Space X]
  {f g h h' : M → N}

omit [T2Space X] [SecondCountableTopology M] [SecondCountableTopology N] [IM.Boundaryless]
  [IsManifold IM ∞ M] [IN.Boundaryless] [IsManifold IN ∞ N] [FiniteDimensional ℝ EN]
  [ContMDiffSMul I IN ∞ G N] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [IsManifold (𝓡∂ (m + 1)) ∞ X] [ChartedSpace HN N] in
include I IM in
variable (I IM) in
omit [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless] in
/-- If `M` and `N` are equivalent over `X`, then every equivariant map `M → N` over `X` is an
equivalence over `X`. -/
theorem IsHomeoOver.of_isMapOver (hh : IsHomeoOver G φ ψ h) (hφ : IsOrbitMap G φ)
    (hψ : IsOrbitMap G ψ) (hh' : IsMapOver G φ ψ h') : IsHomeoOver G φ ψ h' := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have : LocallyCompactSpace HM := IM.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace HM M
  obtain ⟨k, -, hk, -⟩ := hh.exists_inverse
  have hb := hh'.bijective hφ hψ fun p ↦
    hh.toIsMapOver.stabilizer_eq hk.injective hψ hh' p
  obtain ⟨k', h1, h2⟩ := bijective_iff_has_inverse.1 hb
  exact ⟨hh', k', hh'.continuous_leftInverse hφ hψ h1 h2, h1, h2⟩

omit [T2Space X] in
/-- For comparable special `G`-manifolds, a smooth equivalence over `X` is the same as an
equivalence over `X` that is a smooth map. -/
theorem HasComparableSlices.isDiffeoOver (hMN : HasComparableSlices I G IM IN φ ψ m)
    (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ) (hψ : IsSmoothOrbitMap G IN (𝓡∂ (m + 1)) ψ)
    (hh : IsHomeoOver G φ ψ h) (hs : ContMDiff IM IN ∞ h) : IsDiffeoOver G IM IN φ ψ h := by
  obtain ⟨k, -, h1, h2⟩ := hh.exists_inverse
  refine ⟨hh.toIsMapOver, hs, k, ?_, h1, h2⟩
  have h3 := hMN.contMDiffOn_leftInverse hφ hψ hh.toIsMapOver h1 h2 isOpen_univ hs.contMDiffOn
  rwa [preimage_univ, contMDiffOn_univ] at h3

/-- **Smoothing of equivalences over `X`.** Let `M` and `N` be comparable special `G`-manifolds over
`X`. Every equivalence `h : M → N` over `X` is isotopic over `X` to a smooth equivalence. -/
theorem HasComparableSlices.exists_isDiffeoOver (hMN : HasComparableSlices I G IM IN φ ψ m)
    (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ) (hψ : IsSmoothOrbitMap G IN (𝓡∂ (m + 1)) ψ)
    (hh : IsHomeoOver G φ ψ h) :
    ∃ h' : M → N, IsDiffeoOver G IM IN φ ψ h' ∧ IsIsotopicOver G φ ψ h' h := by
  let _ := trivialMulActionReal G
  have hF : IsMapOver G (Prod.map φ (id : ℝ → ℝ)) (Prod.map ψ (id : ℝ → ℝ))
      (Prod.map h (id : ℝ → ℝ)) :=
    { continuous := hh.continuous.prodMap continuous_id
      map_smul := fun g p ↦ Prod.ext (hh.map_smul g p.1) rfl
      comp_eq := fun p ↦ Prod.ext (hh.comp_eq p.1) rfl }
  have hT : IsClosed ((univ : Set X) ×ˢ Ici (1 : ℝ)) := isClosed_univ.prod isClosed_Ici
  have hW : IsOpen ((univ : Set X) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  obtain ⟨F, hF, ⟨O, hO, hTO, hFO⟩, hFh⟩ := hMN.exists_isSmoothNear_line hφ hψ hF hT hW
    (prod_mono_right fun t (ht : (1 : ℝ) ≤ t) ↦ lt_of_lt_of_le zero_lt_one ht) isClosed_empty
    isSmoothNear_empty
  have hFt : ∀ t : ℝ, IsHomeoOver G φ ψ fun p ↦ (F (p, t)).1 := fun t ↦
    hh.of_isMapOver I IM hφ.toIsOrbitMap hψ.toIsOrbitMap
      { continuous := continuous_fst.comp (hF.continuous.comp (by fun_prop))
        map_smul := fun g p ↦ congrArg Prod.fst (hF.map_smul g (p, t))
        comp_eq := fun p ↦ congrArg Prod.fst (hF.comp_eq (p, t)) }
  have hs : ContMDiff IM IN ∞ fun p ↦ (F (p, 1)).1 := by
    intro p
    have h1 : ContMDiffAt (IM.prod 𝓘(ℝ, ℝ)) (IN.prod 𝓘(ℝ, ℝ)) ∞ F (p, 1) :=
      hFO.contMDiffAt ((hO.preimage (hφ.continuous.prodMap continuous_id)).mem_nhds
        (hTO (Or.inr ⟨mem_univ _, le_refl (1 : ℝ)⟩)))
    have h2 : ContMDiffAt IM (IM.prod 𝓘(ℝ, ℝ)) ∞ (fun p : M ↦ (p, (1 : ℝ))) p :=
      contMDiffAt_id.prodMk contMDiffAt_const
    exact ContMDiffAt.fst (ContMDiffAt.comp (g := F) p h1 h2)
  refine ⟨_, hMN.isDiffeoOver hφ hψ (hFt 1) hs, .symm ⟨fun p ↦ (F (p.2, (p.1 : ℝ))).1, ?_,
    fun t ↦ hFt t, fun p ↦ ?_, fun p ↦ ?_⟩⟩
  · exact continuous_fst.comp (hF.continuous.comp (by fun_prop))
  · beta_reduce
    rw [hFh (p, ((0 : unitInterval) : ℝ)) fun h1 ↦ lt_irrefl (0 : ℝ) h1.2]
    rfl
  · rfl

/-- **Smoothing of isotopies over `X`.** Let `M` and `N` be comparable special `G`-manifolds over
`X`. Smooth equivalences `M → N` over `X` that are isotopic over `X` are smoothly isotopic over
`X`. -/
theorem HasComparableSlices.isSmoothlyIsotopicOver (hMN : HasComparableSlices I G IM IN φ ψ m)
    (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ) (hψ : IsSmoothOrbitMap G IN (𝓡∂ (m + 1)) ψ)
    (hf : IsDiffeoOver G IM IN φ ψ f) (hg : IsDiffeoOver G IM IN φ ψ g)
    (hfg : IsIsotopicOver G φ ψ f g) : IsSmoothlyIsotopicOver G IM IN φ ψ f g := by
  let _ := trivialMulActionReal G
  obtain ⟨Φ, h1, h2, h3, h4⟩ := hfg
  let c : ℝ → unitInterval := fun t ↦ projIcc 0 1 zero_le_one (3 * t - 1)
  have hc : Continuous c := continuous_projIcc.comp (by fun_prop)
  have hc0 : ∀ t < (1 / 3 : ℝ), c t = 0 := fun t ht ↦ projIcc_of_le_left _ (by linarith)
  have hc1 : ∀ t : ℝ, (2 / 3 : ℝ) < t → c t = 1 := fun t ht ↦ projIcc_of_right_le _ (by linarith)
  let F₀ : M × ℝ → N × ℝ := fun p ↦ (Φ (c p.2, p.1), p.2)
  have hF₀ : IsMapOver G (Prod.map φ (id : ℝ → ℝ)) (Prod.map ψ (id : ℝ → ℝ)) F₀ :=
    { continuous := (h1.comp ((hc.comp continuous_snd).prodMk continuous_fst)).prodMk
        continuous_snd
      map_smul := fun g p ↦ Prod.ext ((h2 (c p.2)).map_smul g p.1) rfl
      comp_eq := fun p ↦ Prod.ext ((h2 (c p.2)).comp_eq p.1) rfl }
  have hT : IsClosed ((univ : Set X) ×ˢ Icc (1 / 4 : ℝ) (3 / 4)) := isClosed_univ.prod isClosed_Icc
  have hW : IsOpen ((univ : Set X) ×ˢ Ioo (0 : ℝ) 1) := isOpen_univ.prod isOpen_Ioo
  have hC : IsClosed ((univ : Set X) ×ˢ (Iic (1 / 4 : ℝ) ∪ Ici (3 / 4))) :=
    isClosed_univ.prod (isClosed_Iic.union isClosed_Ici)
  have hs : IsSmoothNear (IM.prod 𝓘(ℝ, ℝ)) (IN.prod 𝓘(ℝ, ℝ)) (Prod.map φ (id : ℝ → ℝ)) F₀
      ((univ : Set X) ×ˢ (Iic (1 / 4 : ℝ) ∪ Ici (3 / 4))) := by
    refine ⟨univ ×ˢ (Iio (1 / 3 : ℝ) ∪ Ioi (2 / 3)),
      isOpen_univ.prod (isOpen_Iio.union isOpen_Ioi), prod_mono_right (union_subset_union
        (fun t (ht : t ≤ (1 / 4 : ℝ)) ↦ show t < 1 / 3 by linarith)
        fun t (ht : (3 / 4 : ℝ) ≤ t) ↦ show 2 / 3 < t by linarith), ?_⟩
    rintro ⟨p, t⟩ ⟨-, ht⟩
    refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.prodMk ?_ contMDiffAt_snd)
    rcases ht with ht | ht
    · refine ((hf.contMDiff.comp contMDiff_fst) (p, t)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds ht] with q hq
      change Φ (c q.2, q.1) = f q.1
      rw [hc0 q.2 hq, h3]
    · refine ((hg.contMDiff.comp contMDiff_fst) (p, t)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds ht] with q hq
      change Φ (c q.2, q.1) = g q.1
      rw [hc1 q.2 hq, h4]
  obtain ⟨F, hF, ⟨O, hO, hTO, hFO⟩, hFh⟩ := hMN.exists_isSmoothNear_line hφ hψ hF₀ hT hW
    (prod_mono_right fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩) hC hs
  have hFs : ContMDiff (IM.prod 𝓘(ℝ, ℝ)) (IN.prod 𝓘(ℝ, ℝ)) ∞ F := by
    intro p
    refine hFO.contMDiffAt ((hO.preimage (hφ.continuous.prodMap continuous_id)).mem_nhds (hTO ?_))
    rcases le_or_gt p.2 (1 / 4) with h5 | h5
    · exact Or.inl ⟨mem_univ _, Or.inl h5⟩
    · rcases le_or_gt (3 / 4) p.2 with h6 | h6
      · exact Or.inl ⟨mem_univ _, Or.inr h6⟩
      · exact Or.inr ⟨mem_univ _, h5.le, h6.le⟩
  refine .of_line (Φ := fun p ↦ (F (p.2, p.1)).1) (a := 0) (b := 1)
    (contMDiff_fst.comp (hFs.comp (contMDiff_snd.prodMk contMDiff_fst))) (fun t ↦ ?_)
    (fun p ↦ ?_) fun p ↦ ?_
  · refine hMN.isDiffeoOver hφ hψ (hf.isHomeoOver.of_isMapOver I IM hφ.toIsOrbitMap
      hψ.toIsOrbitMap
      { continuous := continuous_fst.comp (hF.continuous.comp (by fun_prop))
        map_smul := fun g p ↦ congrArg Prod.fst (hF.map_smul g (p, t))
        comp_eq := fun p ↦ congrArg Prod.fst (hF.comp_eq (p, t)) }) ?_
    exact contMDiff_fst.comp (hFs.comp (contMDiff_id.prodMk contMDiff_const))
  · rw [hFh (p, 0) fun h5 ↦ lt_irrefl (0 : ℝ) h5.2.1]
    change Φ (c 0, p) = f p
    rw [hc0 0 (by norm_num), h3]
  · rw [hFh (p, 1) fun h5 ↦ lt_irrefl (1 : ℝ) h5.2.2]
    change Φ (c 1, p) = g p
    rw [hc1 1 (by norm_num), h4]

/-- **Smooth and topological self-equivalences** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem VI.6.4 (p. 332)). For a special `G`-manifold `M` over `X` whose slices satisfy the
condition of linearity, the forgetful map `π₀Diffeo_X^G(M) → π₀Homeo_X^G(M)` is bijective. -/
theorem HasComparableSlices.bijective_forgetSmooth (hM : HasComparableSlices I G IM IM φ φ m)
    (hφ : IsSmoothOrbitMap G IM (𝓡∂ (m + 1)) φ) : Bijective (forgetSmooth G IM φ) := by
  constructor
  · rintro ⟨f⟩ ⟨g⟩ h
    exact Quotient.sound (s := diffeoOverSetoid G IM φ)
      (hM.isSmoothlyIsotopicOver hφ hφ f.2 g.2 (Quotient.exact (s := homeoOverSetoid G φ) h))
  · rintro ⟨h⟩
    obtain ⟨h', h1, h2⟩ := hM.exists_isDiffeoOver hφ hφ h.2
    exact ⟨Quotient.mk (diffeoOverSetoid G IM φ) ⟨h', h1⟩,
      Quotient.sound (s := homeoOverSetoid G φ) h2⟩

end TopComb
