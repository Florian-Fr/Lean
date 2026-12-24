module

public import TopComb.TransformationGroups.SmoothKnots.RotationGauge
public import TopComb.TransformationGroups.SmoothKnots.ModelTube

/-!
# Equivalences near the fixed points

Let `M` and `M'` be `O(n)`-knot manifolds over `(X, Σ)`, let `τ : ℂⁿ × N → M` and
`τ' : ℂⁿ × N' → M'` be tubes of the fixed point sets, over the tubular neighbourhoods `κ` and `κ'`
of `Σ` in `X`, and suppose that `κ` and `κ'` agree near `Σ` up to a rotation of `ℂ`. Then every
equivariant homeomorphism `M ≅ M'` over `X` can be changed near the fixed points so that it becomes
linear in the fibres of the tubes, hence smooth (compare G. E. Bredon, *Introduction to Compact
Transformation Groups*, Academic Press, 1972, p. 336).

* `TopComb.IsKnotTube.exists_isMapOver_near`: this statement.
-/

@[expose] public section

noncomputable section

open Set Function Matrix MulAction Manifold Topology Filter TauCeti

open scoped ContDiff Manifold ComplexConjugate

namespace TopComb

/-- **The inverse of an injective local diffeomorphism.** -/
theorem _root_.IsLocalDiffeomorph.exists_leftInverse {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
    {B : Type*} [TopologicalSpace B] [ChartedSpace H' B] [Nonempty A] {f : A → B}
    (hf : IsLocalDiffeomorph I I' ∞ f) (hinj : Injective f) :
    ∃ g : B → A, LeftInverse g f ∧ ContMDiffOn I' I ∞ g (range f) := by
  refine ⟨invFun f, leftInverse_invFun hinj, ?_⟩
  rintro _ ⟨a, rfl⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  refine ((hf a).contMDiffAt_localInverse).congr_of_eventuallyEq ?_
  filter_upwards [(hf a).localInverse_eventuallyEq_right] with b hb
  have h1 : f ((hf a).localInverse b) = b := hb
  rw [← h1, leftInverse_invFun hinj, h1]

/-- Points near the origin of `ℝ₊ × ℂ`. -/
theorem exists_norm_baseShrink_lt {r : ℝ} (hr : 0 < r) :
    ∃ a > 0, ∀ p : ℝ × ℂ, 0 ≤ p.1 → ‖baseShrink a p‖ < r := by
  have ha : 0 < min 1 r := lt_min one_pos hr
  refine ⟨min 1 r, ha, fun p hp ↦ ?_⟩
  have h1 := baseQuad_baseShrink_lt ha hp
  have h2 := baseShrink_nonneg (a := min 1 r) hp
  have h3 := Complex.normSq_nonneg (baseShrink (min 1 r) p).2
  have h4 : baseQuad (baseShrink (min 1 r) p) =
    (baseShrink (min 1 r) p).1 + Complex.normSq (baseShrink (min 1 r) p).2 := rfl
  have h5 : (min 1 r) ^ 2 ≤ min 1 r := by nlinarith [min_le_left 1 r]
  refine lt_of_lt_of_le ?_ (min_le_right 1 r)
  rw [Prod.norm_def, max_lt_iff, Real.norm_of_nonneg h2]
  refine ⟨by linarith, ?_⟩
  rw [Complex.normSq_eq_norm_sq] at h3 h4
  exact lt_of_pow_lt_pow_left₀ 2 ha.le (by linarith)

/-- Rotations commute with the radial maps. -/
theorem baseShrink_rotation (a : ℝ) {c : ℂ} (hc : ‖c‖ = 1) (p : ℝ × ℂ) :
    baseShrink a (p.1, c * p.2) = ((baseShrink a p).1, c * (baseShrink a p).2) := by
  have h : baseQuad (p.1, c * p.2) = baseQuad p := by
    simp only [baseQuad, map_mul, Complex.normSq_eq_norm_sq c, hc]
    ring
  rw [baseShrink, h, baseShrink]
  exact Prod.ext rfl (mul_smul_comm _ _ _).symm

section Near

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X]
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)}
  {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
  {φ : M → X} {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M']
  [MulAction (orthogonalGroup (Fin n) ℝ) M'] {φ' : M' → X}
  {N : Type*} [TopologicalSpace N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] {τ : FramePair n × N → M} {κ : (ℝ × ℂ) × N → X}
  {N' : Type*} [TopologicalSpace N'] [Nonempty N'] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N']
  {τ' : FramePair n × N' → M'} {κ' : (ℝ × ℂ) × N' → X}

omit [T2Space X] in
/-- **Change of an equivalence near the fixed points.** Let `h : M → M'` be an equivariant map over
`X`, and suppose that the tubular neighbourhoods `κ` and `κ'` of `Σ` in `X` agree near `Σ` up to a
rotation. There is an equivariant map `M → M'` over `X` that is over a neighbourhood of `Σ` a smooth
map with smooth inverse. -/
theorem IsKnotTube.exists_isMapOver_near (hτ : IsKnotTube Z φ τ κ) (hτ' : IsKnotTube Z φ' τ' κ')
    (hφ : IsOrbitMap (orthogonalGroup (Fin n) ℝ) φ)
    (hφ' : IsOrbitMap (orthogonalGroup (Fin n) ℝ) φ') (hn : 2 ≤ n) {h : M → M'}
    (hh : IsMapOver (orthogonalGroup (Fin n) ℝ) φ φ' h) {c : N → ℂ}
    (hc : ContMDiff (𝓡 k) 𝓘(ℝ, ℂ) ∞ c) (hc1 : ∀ y, ‖c y‖ = 1) {r : ℝ} (hr : 0 < r)
    (hκ : ∀ (p : ℝ × ℂ) (y : N), ‖p‖ < r → 0 ≤ p.1 →
      ∃ y', κ (p, y) = κ' ((p.1, c y * p.2), y')) :
    ∃ (u : M → M') (A : Set X), IsMapOver (orthogonalGroup (Fin n) ℝ) φ φ' u ∧ IsOpen A ∧
      Subtype.val '' Z ⊆ A ∧ ContMDiffOn (𝓡 (2 * n + k)) (𝓡 (2 * n + k)) ∞ u (φ ⁻¹' A) ∧
      ∃ v : M' → M, ContMDiffOn (𝓡 (2 * n + k)) (𝓡 (2 * n + k)) ∞ v (φ' ⁻¹' A) ∧
        ∀ p, φ p ∈ A → v (u p) = p := by
  classical
  obtain ⟨κi, hκi, hκκ⟩ := hτ.exists_base_inverse
  obtain ⟨κi', hκi', hκκ'⟩ := hτ'.exists_base_inverse
  obtain ⟨τi, hττ, hτi⟩ := hτ.isLocalDiffeomorph.exists_leftInverse hτ.injective
  obtain ⟨τi', hττ', hτi'⟩ := hτ'.isLocalDiffeomorph.exists_leftInverse hτ'.injective
  obtain ⟨a, ha, har⟩ := exists_norm_baseShrink_lt hr
  have hopen := hτ.isLocalDiffeomorph.isOpen_range
  have hopen' := hτ'.isLocalDiffeomorph.isOpen_range
  have hτs := hτ.isLocalDiffeomorph.contMDiff
  have hτs' := hτ'.isLocalDiffeomorph.contMDiff
  have hsh := contDiff_vecShrink (n := n) ha
  -- The tube `j` with the image of `τ` over a small neighbourhood of `Σ`.
  let j : FramePair n × N → M := fun q ↦ τ (vecShrink a q.1, q.2)
  have hj : ContMDiff (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) ∞ j :=
    hτs.comp ((hsh.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hjφ : ∀ z y, φ (j (z, y)) = κ (baseShrink a (gramTheta z), y) := fun z y ↦ by
    change φ (τ (vecShrink a z, y)) = _
    rw [hτ.proj_eq, gramTheta_vecShrink ha]
  -- The coordinates of `h ∘ j` in the tube `τ'`.
  let P : FramePair n × N → FramePair n × N' := fun q ↦ τi' (h (j q))
  let b : (ℝ × ℂ) × N → N' := fun q ↦ (κi' (κ (baseShrink a q.1, q.2))).2
  have hκ' : ∀ (p : ℝ × ℂ) (y : N), 0 ≤ p.1 → κ (baseShrink a p, y) =
      κ' (((baseShrink a p).1, c y * (baseShrink a p).2), b (p, y)) := fun p y hp ↦ by
    have h1 := baseShrink_nonneg (a := a) hp
    obtain ⟨y', hy'⟩ := hκ _ y (har p hp) h1
    change _ = κ' (_, (κi' (κ (baseShrink a p, y))).2)
    rw [hy', hκκ' _ h1]
  have hP : ∀ z y, h (j (z, y)) ∈ range τ' := by
    intro z y
    have h1 := baseShrink_nonneg (a := a) (gramTheta_nonneg z)
    obtain ⟨z', hz'⟩ := exists_gramTheta_eq hn (p := ((baseShrink a (gramTheta z)).1,
      c y * (baseShrink a (gramTheta z)).2)) h1
    have h2 : φ' (h (j (z, y))) = φ' (τ' (z', b (gramTheta z, y))) := by
      rw [hh.comp_eq, hjφ, hτ'.proj_eq, hz', hκ' _ _ (gramTheta_nonneg z)]
    obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 ((hφ'.eq_iff _ _).1 h2))
    exact ⟨(g • z', b (gramTheta z, y)), by rw [hτ'.map_smul, hg]⟩
  have hτP : ∀ q, τ' (P q) = h (j q) := by
    rintro ⟨z, y⟩
    obtain ⟨q', hq'⟩ := hP z y
    change τ' (τi' (h (j (z, y)))) = _
    rw [← hq', hττ']
  have hPb : ∀ z y, gramTheta (P (z, y)).1 = ((baseShrink a (gramTheta z)).1,
      c y * (baseShrink a (gramTheta z)).2) ∧ (P (z, y)).2 = b (gramTheta z, y) := by
    intro z y
    have h1 : κ' (gramTheta (P (z, y)).1, (P (z, y)).2) =
        κ' (((baseShrink a (gramTheta z)).1, c y * (baseShrink a (gramTheta z)).2),
          b (gramTheta z, y)) := by
      rw [← hκ' _ _ (gramTheta_nonneg z), ← hjφ, ← hh.comp_eq, ← hτP, ← hτ'.proj_eq]
    have h2 := congrArg κi' h1
    rw [hκκ' _ (gramTheta_nonneg _),
      hκκ' _ (baseShrink_nonneg (a := a) (gramTheta_nonneg z))] at h2
    exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  have hPc : Continuous P := hτi'.continuousOn.comp_continuous
    (hh.continuous.comp hj.continuous) fun q ↦ hP q.1 q.2
  -- The family of equivariant maps of `ℂⁿ`.
  let Q : FramePair n × N → FramePair n := fun q ↦ vecGrow a (P q).1
  have hPa : ∀ z y, baseQuad (gramTheta (P (z, y)).1) < a ^ 2 := fun z y ↦ by
    rw [(hPb z y).1, ← baseShrink_rotation a (hc1 y)]
    exact baseQuad_baseShrink_lt ha (gramTheta_nonneg z)
  have hQc : Continuous Q := (contDiffOn_vecGrow a).continuousOn.comp_continuous
    (continuous_fst.comp hPc) fun q ↦ hPa q.1 q.2
  have hjs : ∀ (g : orthogonalGroup (Fin n) ℝ) z y, j (g • z, y) = g • j (z, y) := fun g z y ↦ by
    change τ (vecShrink a (g • z), y) = _
    rw [vecShrink_smul, hτ.map_smul]
  have hQs : ∀ (g : orthogonalGroup (Fin n) ℝ) z y, Q (g • z, y) = g • Q (z, y) := fun g z y ↦ by
    have h1 : P (g • z, y) = (g • (P (z, y)).1, (P (z, y)).2) := by
      refine hτ'.injective ?_
      rw [hτP, hjs, hh.map_smul, ← hτP, hτ'.map_smul]
    change vecGrow a (P (g • z, y)).1 = _
    rw [h1, vecGrow, gramTheta_smul, smul_comm]
    rfl
  have hQθ : ∀ z y, gramTheta (Q (z, y)) = ((gramTheta z).1, c y * (gramTheta z).2) :=
    fun z y ↦ by
      change gramTheta (vecGrow a (P (z, y)).1) = _
      rw [gramTheta_vecGrow, (hPb z y).1, ← baseShrink_rotation a (hc1 y),
        baseGrow_baseShrink ha (p := ((gramTheta z).1, c y * (gramTheta z).2))
          (gramTheta_nonneg z)]
  obtain ⟨f, W, hf, hf1, hW, hWs, hWθ, hW1, hW2⟩ :=
    exists_eq_complexMul_near_zero hn hc hc1 hQc hQs hQθ
  -- The map `m = u ∘ j`.
  have hb : ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) (𝓡 k) ∞ b {q | 0 ≤ q.1.1} := by
    have hsb : ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) ∞
        (fun q : (ℝ × ℂ) × N ↦ (baseShrink a q.1, q.2)) {q | 0 ≤ q.1.1} := by
      refine ((contDiffOn_baseShrink a).contMDiffOn.comp contMDiffOn_fst fun q hq ↦ ?_).prodMk
        contMDiffOn_snd
      have := baseQuad_nonneg (p := q.1) hq
      change 0 < 1 + _
      positivity
    have h1 := hτ.contMDiffOn_base.comp hsb fun q hq ↦ baseShrink_nonneg hq
    refine contMDiff_snd.comp_contMDiffOn (hκi'.comp h1 fun q hq ↦ ?_)
    change κ (baseShrink a q.1, q.2) ∈ κ' '' {p | 0 ≤ p.1.1}
    rw [hκ' q.1 q.2 hq]
    exact ⟨_, baseShrink_nonneg (a := a) (p := q.1) hq, rfl⟩
  have hbθ : ContMDiff (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 k) ∞
      fun q : FramePair n × N ↦ b (gramTheta q.1, q.2) :=
    hb.comp_contMDiff ((contDiff_gramTheta.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
      fun q ↦ gramTheta_nonneg q.1
  let m : FramePair n × N → M' := fun q ↦ τ' (vecShrink a (W q), b (gramTheta q.1, q.2))
  have hmc : Continuous m := hτs'.continuous.comp
    ((hsh.continuous.comp hW).prodMk hbθ.continuous)
  have hmh : ∀ z y, 2 ≤ ‖gramTheta z‖ → m (z, y) = h (j (z, y)) := fun z y hz ↦ by
    change τ' (vecShrink a (W (z, y)), b (gramTheta z, y)) = _
    rw [hW2 z y hz, ← hτP]
    refine congrArg τ' (Prod.ext ?_ (hPb z y).2.symm)
    exact vecShrink_vecGrow ha (hPa z y)
  have hmφ : ∀ z y, φ' (m (z, y)) = φ (j (z, y)) := fun z y ↦ by
    change φ' (τ' (vecShrink a (W (z, y)), b (gramTheta z, y))) = _
    rw [hτ'.proj_eq, gramTheta_vecShrink ha, hWθ, baseShrink_rotation a (hc1 y), hjφ,
      hκ' _ _ (gramTheta_nonneg z)]
  have hms : ∀ (g : orthogonalGroup (Fin n) ℝ) z y, m (g • z, y) = g • m (z, y) := fun g z y ↦ by
    change τ' (vecShrink a (W (g • z, y)), b (gramTheta (g • z), y)) = _
    rw [hWs, vecShrink_smul, gramTheta_smul, hτ'.map_smul]
  -- The inverse of `j`.
  let ji : M → FramePair n × N := fun x ↦ (vecGrow a (τi x).1, (τi x).2)
  have hjj : ∀ q, ji (j q) = q := fun q ↦ by
    change (vecGrow a (τi (τ (vecShrink a q.1, q.2))).1, (τi (τ (vecShrink a q.1, q.2))).2) = q
    rw [hττ, vecGrow_vecShrink ha]
  have hjr : range j = τ '' {q | baseQuad (gramTheta q.1) < a ^ 2} := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨(vecShrink a q.1, q.2), ?_, rfl⟩
      change baseQuad (gramTheta (vecShrink a q.1)) < a ^ 2
      rw [gramTheta_vecShrink ha]
      exact baseQuad_baseShrink_lt ha (gramTheta_nonneg q.1)
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(vecGrow a q.1, q.2), congrArg τ (Prod.ext (vecShrink_vecGrow ha hq) rfl)⟩
  have hjo : IsOpen (range j) := by
    rw [hjr]
    refine hτ.isLocalDiffeomorph.isOpenMap _ (isOpen_lt ?_ continuous_const)
    exact contDiff_baseQuad.continuous.comp (contDiff_gramTheta.continuous.comp continuous_fst)
  have hjis : ContMDiffOn (𝓡 (2 * n + k)) (𝓘(ℝ, FramePair n).prod (𝓡 k)) ∞ ji (range j) := by
    have h1 : ContMDiffOn (𝓡 (2 * n + k)) (𝓘(ℝ, FramePair n).prod (𝓡 k)) ∞ τi (range j) :=
      hτi.mono (by rw [hjr]; exact image_subset_range _ _)
    refine ((contDiffOn_vecGrow a).contMDiffOn.comp (contMDiff_fst.comp_contMDiffOn h1) ?_).prodMk
      (contMDiff_snd.comp_contMDiffOn h1)
    rw [hjr]
    rintro _ ⟨q, hq, rfl⟩
    change baseQuad (gramTheta (τi (τ q)).1) < a ^ 2
    rw [hττ]
    exact hq
  -- The map `u`.
  let u : M → M' := fun x ↦ if x ∈ range j then m (ji x) else h x
  have huj : ∀ q, u (j q) = m q := fun q ↦ by
    change ite _ _ _ = _
    rw [ite_eq_left (mem_range_self q), hjj]
  have hu0 : ∀ x ∉ range j, u x = h x := fun x hx ↦ ite_eq_right hx
  have hu : IsMapOver (orthogonalGroup (Fin n) ℝ) φ φ' u := by
    refine ⟨continuous_iff_continuousAt.2 fun x ↦ ?_, fun g x ↦ ?_, fun x ↦ ?_⟩
    · by_cases hx : x ∈ range j
      · refine (hmc.continuousAt.comp (hjis.continuousOn.continuousAt
          (hjo.mem_nhds hx))).congr_of_eventuallyEq ?_
        filter_upwards [hjo.mem_nhds hx] with x hx
        exact ite_eq_left hx
      · let K : Set M := j '' ((gramTheta ⁻¹' Metric.closedBall 0 2) ×ˢ univ)
        have hK : IsCompact K := (((KnotModel.isProperMap_gramTheta (n := n)).isCompact_preimage
          (isCompact_closedBall _ _)).prod isCompact_univ).image hj.continuous
        have hxK : x ∉ K := fun h ↦ hx (image_subset_range _ _ h)
        refine hh.continuous.continuousAt.congr_of_eventuallyEq ?_
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with x' hx'
        by_cases hxr : x' ∈ range j
        · obtain ⟨⟨z, y⟩, rfl⟩ := hxr
          rw [huj, hmh]
          by_contra! h1
          exact hx' ⟨(z, y), ⟨mem_closedBall_zero_iff.2 h1.le, mem_univ y⟩, rfl⟩
        · exact hu0 x' hxr
    · by_cases hx : x ∈ range j
      · obtain ⟨⟨z, y⟩, rfl⟩ := hx
        rw [← hjs, huj, huj, hms]
      · have hgx : g • x ∉ range j := by
          rintro ⟨⟨z, y⟩, hz⟩
          exact hx ⟨(g⁻¹ • z, y), by rw [hjs, hz, inv_smul_smul]⟩
        rw [hu0 x hx, hu0 _ hgx, hh.map_smul]
    · by_cases hx : x ∈ range j
      · obtain ⟨⟨z, y⟩, rfl⟩ := hx
        rw [huj, hmφ]
      · rw [hu0 x hx, hh.comp_eq]
  -- The neighbourhood of `Σ`.
  let B : Set (ℝ × ℂ) := {p | baseQuad p < a ^ 2} ∩ baseGrow a ⁻¹' Metric.ball 0 1
  have hB : IsOpen B := (contDiffOn_baseGrow a).continuousOn.isOpen_inter_preimage
    (isOpen_lt contDiff_baseQuad.continuous continuous_const) Metric.isOpen_ball
  let A : Set X := κ '' {p | 0 ≤ p.1.1} ∩ κi ⁻¹' (Prod.fst ⁻¹' B)
  have hA : IsOpen A :=
    hκi.continuousOn.isOpen_inter_preimage hτ.isOpen_base (hB.preimage continuous_fst)
  have hAκ : ∀ x ∈ A, ∃ z y, ‖gramTheta z‖ < 1 ∧ x = φ (j (z, y)) := by
    rintro _ ⟨⟨⟨p, y⟩, hp, rfl⟩, hx⟩
    rw [mem_preimage, hκκ _ hp] at hx
    obtain ⟨hx1, hx2⟩ : baseQuad p < a ^ 2 ∧ baseGrow a p ∈ Metric.ball 0 1 := hx
    obtain ⟨z, hz⟩ := exists_gramTheta_eq hn (baseGrow_nonneg (a := a) (p := p) hp)
    refine ⟨z, y, by rw [hz]; exact mem_ball_zero_iff.1 hx2, ?_⟩
    rw [hjφ, hz, baseShrink_baseGrow ha hx1]
  have hAj : ∀ x, φ x ∈ A → ∃ z y, ‖gramTheta z‖ < 1 ∧ x = j (z, y) := by
    intro x hx
    obtain ⟨z, y, hz, h1⟩ := hAκ _ hx
    obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 ((hφ.eq_iff _ _).1 h1))
    exact ⟨g • z, y, by rwa [gramTheta_smul], by rw [hjs, hg]⟩
  have hφc := hφ.continuous
  have huA : ContMDiffOn (𝓡 (2 * n + k)) (𝓡 (2 * n + k)) ∞ u (φ ⁻¹' A) := by
    have h1 : φ ⁻¹' A ⊆ range j := fun x hx ↦ by
      obtain ⟨z, y, -, rfl⟩ := hAj x hx
      exact mem_range_self _
    have h2 : ContMDiff (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) ∞
        fun q : FramePair n × N ↦
          τ' (vecShrink a (complexMul (f q.2) q.1), b (gramTheta q.1, q.2)) :=
      hτs'.comp ((hsh.contMDiff.comp (contDiff_complexMul.contMDiff.comp
        ((hf.comp contMDiff_snd).prodMk_space contMDiff_fst))).prodMk hbθ)
    refine (h2.comp_contMDiffOn (hjis.mono h1)).congr fun x hx ↦ ?_
    obtain ⟨z, y, hz, rfl⟩ := hAj x hx
    rw [huj, Function.comp_apply, hjj, ← hW1 z y hz.le]
  -- The inverse of `u` over `A`.
  let v : M' → M := fun x ↦ j (complexMul (conj (f (κi (φ' x)).2)) (vecGrow a (τi' x).1),
    (κi (φ' x)).2)
  refine ⟨u, A, hu, hA, ?_, huA, v, ?_, fun x hx ↦ ?_⟩
  · rw [← hτ.range_zero]
    rintro _ ⟨y, rfl⟩
    refine ⟨⟨(0, y), le_refl (0 : ℝ), rfl⟩, ?_⟩
    rw [mem_preimage, hκκ (0, y) (le_refl (0 : ℝ))]
    refine ⟨?_, ?_⟩
    · change baseQuad 0 < a ^ 2
      simp only [baseQuad, Prod.fst_zero, Prod.snd_zero, map_zero, add_zero]
      positivity
    · change baseGrow a 0 ∈ Metric.ball 0 1
      simp [baseGrow]
  · -- The points over `A` lie in the tube `τ'`.
    have h1 : ∀ x, φ' x ∈ A → ∃ z y, baseQuad (gramTheta z) < a ^ 2 ∧ x = τ' (z, y) := by
      intro x hx
      obtain ⟨z, y, -, h1⟩ := hAκ _ hx
      rw [← hmφ] at h1
      obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 ((hφ'.eq_iff _ _).1 h1))
      refine ⟨g • vecShrink a (W (z, y)), b (gramTheta z, y), ?_, by rw [hτ'.map_smul, ← hg]⟩
      rw [gramTheta_smul, gramTheta_vecShrink ha]
      exact baseQuad_baseShrink_lt ha (gramTheta_nonneg _)
    have h2 : φ' ⁻¹' A ⊆ range τ' := fun x hx ↦ by
      obtain ⟨z, y, -, rfl⟩ := h1 x hx
      exact mem_range_self _
    have h3 : ContMDiffOn (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) ∞ φ' (φ' ⁻¹' A) := by
      have h4 : ContMDiff (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡∂ (k + 2 + 1)) ∞
          fun q : FramePair n × N' ↦ κ' (gramTheta q.1, q.2) :=
        hτ'.contMDiffOn_base.comp_contMDiff
          ((contDiff_gramTheta.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
          fun q ↦ gramTheta_nonneg q.1
      refine (h4.comp_contMDiffOn (hτi'.mono h2)).congr fun x hx ↦ ?_
      obtain ⟨q, rfl⟩ := h2 hx
      rw [Function.comp_apply, hττ', hτ'.proj_eq]
    have h4 : ContMDiffOn (𝓡 (2 * n + k)) (𝓡 k) ∞ (fun x ↦ (κi (φ' x)).2) (φ' ⁻¹' A) :=
      contMDiff_snd.comp_contMDiffOn (hκi.comp h3 fun x hx ↦ hx.1)
    have h5 : ContMDiffOn (𝓡 (2 * n + k)) 𝓘(ℝ, FramePair n) ∞ (fun x ↦ vecGrow a (τi' x).1)
        (φ' ⁻¹' A) := by
      refine (contDiffOn_vecGrow a).contMDiffOn.comp
        (contMDiff_fst.comp_contMDiffOn (hτi'.mono h2)) fun x hx ↦ ?_
      obtain ⟨z, y, hz, rfl⟩ := h1 x hx
      change baseQuad (gramTheta (τi' (τ' (z, y))).1) < a ^ 2
      rw [hττ']
      exact hz
    refine hj.comp_contMDiffOn (ContMDiffOn.prodMk ?_ h4)
    refine contDiff_complexMul.contMDiff.comp_contMDiffOn (ContMDiffOn.prodMk_space ?_ h5)
    exact Complex.conjCLE.contDiff.contMDiff.comp_contMDiffOn (hf.comp_contMDiffOn h4)
  · obtain ⟨z, y, hz, rfl⟩ := hAj x hx
    have h1 : (κi (φ' (u (j (z, y))))).2 = y := by
      rw [hu.comp_eq, hjφ, hκκ _ (baseShrink_nonneg (a := a) (gramTheta_nonneg z))]
    have h2 : vecGrow a (τi' (u (j (z, y)))).1 = complexMul (f y) z := by
      rw [huj]
      change vecGrow a (τi' (τ' (vecShrink a (W (z, y)), _))).1 = _
      rw [hττ', vecGrow_vecShrink ha, hW1 z y hz.le]
    change j (complexMul (conj (f (κi (φ' (u (j (z, y))))).2))
      (vecGrow a (τi' (u (j (z, y)))).1), (κi (φ' (u (j (z, y))))).2) = _
    rw [h1, h2, complexMul_complexMul]
    have h3 : conj (f y) * f y = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hf1]
      simp
    rw [h3, complexMul_one]

end Near

end TopComb
