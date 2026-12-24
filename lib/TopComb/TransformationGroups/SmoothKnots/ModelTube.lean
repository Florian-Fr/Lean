module

public import TopComb.TransformationGroups.SmoothKnots.BaseTube
public import TopComb.TransformationGroups.SmoothKnots.Pairs

/-!
# The tube of the fixed point set of `M(s)`

The radial diffeomorphisms `σ` of `ℂⁿ` onto the ball `‖z‖² < a` and `ρ` of `ℝ₊ × ℂ` onto
`{p₀ + |p₁|² < a²}`, given by `σ(z) = √(a/√(1 + ‖z‖⁴)) z`, satisfy `θ ∘ σ = ρ ∘ θ`. With them the
tube of the zero set of a regular family `s : X → ℝ₊ × ℂ` gives a tube `ℂⁿ × N → M(s)` over
`(ℝ₊ × ℂ) × N → X`.

* `TopComb.gramTheta_vecShrink`: `θ ∘ σ = ρ ∘ θ`.
* `TopComb.IsRegularFamily.exists_isKnotTube`: the tube of the fixed point set of `M(s)`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Matrix Manifold Topology Module TauCeti
open TopComb.Whitney

open scoped ContDiff Manifold

namespace TopComb

/-- The function `p₀ + |p₁|²` on `ℝ × ℂ`; its composite with `θ` is `‖z‖⁴`. -/
def baseQuad (p : ℝ × ℂ) : ℝ := p.1 + Complex.normSq p.2

theorem contDiff_baseQuad : ContDiff ℝ ∞ baseQuad :=
  contDiff_fst.add (contDiff_normSq.comp contDiff_snd)

theorem baseQuad_nonneg {p : ℝ × ℂ} (hp : 0 ≤ p.1) : 0 ≤ baseQuad p :=
  add_nonneg hp (Complex.normSq_nonneg _)

theorem baseQuad_smul (c : ℝ) (p : ℝ × ℂ) :
    baseQuad (c ^ 2 * p.1, (c : ℝ) • p.2) = c ^ 2 * baseQuad p := by
  simp only [baseQuad, Complex.real_smul, map_mul, Complex.normSq_ofReal]
  ring

/-- The radial map `ρ` of `ℝ₊ × ℂ` onto `{p₀ + |p₁|² < a²}`. -/
def baseShrink (a : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  ((a / √(1 + baseQuad p)) ^ 2 * p.1, (a / √(1 + baseQuad p)) • p.2)

/-- The inverse of `TopComb.baseShrink`. -/
def baseGrow (a : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  ((1 / √(a ^ 2 - baseQuad p)) ^ 2 * p.1, (1 / √(a ^ 2 - baseQuad p)) • p.2)

theorem baseShrink_zero (a : ℝ) : baseShrink a 0 = 0 := by
  simp [baseShrink]

theorem baseShrink_nonneg {a : ℝ} {p : ℝ × ℂ} (hp : 0 ≤ p.1) : 0 ≤ (baseShrink a p).1 :=
  mul_nonneg (sq_nonneg _) hp

theorem baseGrow_nonneg {a : ℝ} {p : ℝ × ℂ} (hp : 0 ≤ p.1) : 0 ≤ (baseGrow a p).1 :=
  mul_nonneg (sq_nonneg _) hp

theorem baseQuad_baseShrink {a : ℝ} {p : ℝ × ℂ} (hp : 0 ≤ p.1) :
    baseQuad (baseShrink a p) = a ^ 2 * baseQuad p / (1 + baseQuad p) := by
  have h := baseQuad_nonneg hp
  rw [baseShrink, baseQuad_smul, div_pow, Real.sq_sqrt (by positivity)]
  ring

theorem sub_baseQuad_baseShrink {a : ℝ} {p : ℝ × ℂ} (hp : 0 ≤ p.1) :
    a ^ 2 - baseQuad (baseShrink a p) = a ^ 2 / (1 + baseQuad p) := by
  have h := baseQuad_nonneg hp
  rw [baseQuad_baseShrink hp]
  field_simp
  ring

theorem baseQuad_baseShrink_lt {a : ℝ} (ha : 0 < a) {p : ℝ × ℂ} (hp : 0 ≤ p.1) :
    baseQuad (baseShrink a p) < a ^ 2 := by
  have h := baseQuad_nonneg hp
  have h1 := sub_baseQuad_baseShrink (a := a) hp
  have h2 : 0 < a ^ 2 / (1 + baseQuad p) := by positivity
  linarith

theorem one_add_baseQuad_baseGrow {a : ℝ} {p : ℝ × ℂ} (hpa : baseQuad p < a ^ 2) :
    1 + baseQuad (baseGrow a p) = a ^ 2 / (a ^ 2 - baseQuad p) := by
  have h : 0 < a ^ 2 - baseQuad p := by linarith
  rw [baseGrow, baseQuad_smul, div_pow, Real.sq_sqrt h.le]
  field_simp
  ring

private theorem comp_scale {b c : ℝ} (h : b * c = 1) (p : ℝ × ℂ) :
    (b ^ 2 * (c ^ 2 * p.1), b • (c • p.2)) = p := by
  refine Prod.ext ?_ ?_
  · change b ^ 2 * (c ^ 2 * p.1) = p.1
    rw [← mul_assoc, ← mul_pow, h, one_pow, one_mul]
  · change b • (c • p.2) = p.2
    rw [smul_smul, h, one_smul]

theorem baseGrow_baseShrink {a : ℝ} (ha : 0 < a) {p : ℝ × ℂ} (hp : 0 ≤ p.1) :
    baseGrow a (baseShrink a p) = p := by
  have h := baseQuad_nonneg hp
  have h1 : (1 / √(a ^ 2 - baseQuad (baseShrink a p))) * (a / √(1 + baseQuad p)) = 1 := by
    rw [sub_baseQuad_baseShrink hp, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
    have h2 : 0 < √(1 + baseQuad p) := Real.sqrt_pos.2 (by positivity)
    field_simp
  exact comp_scale h1 p

theorem baseShrink_baseGrow {a : ℝ} (ha : 0 < a) {p : ℝ × ℂ} (hpa : baseQuad p < a ^ 2) :
    baseShrink a (baseGrow a p) = p := by
  have h : 0 < a ^ 2 - baseQuad p := by linarith
  have h1 : (a / √(1 + baseQuad (baseGrow a p))) * (1 / √(a ^ 2 - baseQuad p)) = 1 := by
    rw [one_add_baseQuad_baseGrow hpa, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
    have h2 : 0 < √(a ^ 2 - baseQuad p) := Real.sqrt_pos.2 h
    field_simp
  exact comp_scale h1 p

theorem contDiffOn_baseShrink (a : ℝ) :
    ContDiffOn ℝ ∞ (baseShrink a) {p | 0 < 1 + baseQuad p} := by
  have h1 : ContDiffOn ℝ ∞ (fun p ↦ a / √(1 + baseQuad p)) {p | 0 < 1 + baseQuad p} := by
    refine contDiffOn_const.div (ContDiffOn.sqrt (contDiff_const.add contDiff_baseQuad).contDiffOn
      fun p hp ↦ ne_of_gt hp) fun p hp ↦ (Real.sqrt_pos.2 hp).ne'
  exact ((h1.pow 2).mul contDiff_fst.contDiffOn).prodMk (h1.smul contDiff_snd.contDiffOn)

theorem contDiffOn_baseGrow (a : ℝ) :
    ContDiffOn ℝ ∞ (baseGrow a) {p | baseQuad p < a ^ 2} := by
  have h1 : ContDiffOn ℝ ∞ (fun p ↦ 1 / √(a ^ 2 - baseQuad p)) {p | baseQuad p < a ^ 2} := by
    refine contDiffOn_const.div (ContDiffOn.sqrt (contDiff_const.sub contDiff_baseQuad).contDiffOn
      fun p hp ↦ (sub_pos.2 hp).ne') fun p hp ↦ (Real.sqrt_pos.2 (sub_pos.2 hp)).ne'
  exact ((h1.pow 2).mul contDiff_fst.contDiffOn).prodMk (h1.smul contDiff_snd.contDiffOn)

section Vec

variable {n : ℕ}

theorem pairGram_const_smul (c : ℝ) (v : FramePair n) : pairGram (c • v) = c ^ 2 • pairGram v := by
  have h := pairGram_add_smul 0 v c
  have h0 : pairGram (0 : FramePair n) = 0 := by
    simp [pairGram, Complex.ext_iff]
  have h1 : pairGramPolar 0 v = 0 := by
    simp [pairGramPolar, Complex.ext_iff]
  rwa [zero_add, h0, h1, smul_zero, zero_add, zero_add] at h

/-- `θ(c z) = (c⁴ θ₀(z), c² θ₁(z))`. -/
theorem gramTheta_const_smul (c : ℝ) (v : FramePair n) :
    gramTheta (c • v) = ((c ^ 2) ^ 2 * (gramTheta v).1, c ^ 2 • (gramTheta v).2) := by
  refine Prod.ext ?_ ?_
  · simp only [gramTheta_fst, pairGram_const_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Complex.real_smul, map_mul, Complex.normSq_ofReal]
    ring
  · simp only [gramTheta_snd, pairGram_const_smul, Prod.smul_snd]

/-- The radial map `σ` of `ℂⁿ` onto the ball `‖z‖² < a`. -/
def vecShrink (a : ℝ) (v : FramePair n) : FramePair n :=
  √(a / √(1 + baseQuad (gramTheta v))) • v

/-- The inverse of `TopComb.vecShrink`. -/
def vecGrow (a : ℝ) (v : FramePair n) : FramePair n :=
  √(1 / √(a ^ 2 - baseQuad (gramTheta v))) • v

/-- **The radial maps of `ℂⁿ` and of `ℝ₊ × ℂ` correspond under `θ`.** -/
theorem gramTheta_vecShrink {a : ℝ} (ha : 0 < a) (v : FramePair n) :
    gramTheta (vecShrink a v) = baseShrink a (gramTheta v) := by
  rw [vecShrink, gramTheta_const_smul, Real.sq_sqrt (by positivity)]
  rfl

theorem gramTheta_vecGrow (a : ℝ) (v : FramePair n) :
    gramTheta (vecGrow a v) = baseGrow a (gramTheta v) := by
  rw [vecGrow, gramTheta_const_smul, Real.sq_sqrt (by positivity)]
  rfl

theorem vecGrow_vecShrink {a : ℝ} (ha : 0 < a) (v : FramePair n) :
    vecGrow a (vecShrink a v) = v := by
  have h0 := gramTheta_nonneg v
  have h := baseQuad_nonneg h0
  rw [vecGrow, gramTheta_vecShrink ha, sub_baseQuad_baseShrink h0, vecShrink, smul_smul,
    ← Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
  have h2 : 0 < √(1 + baseQuad (gramTheta v)) := Real.sqrt_pos.2 (by positivity)
  have h3 : 1 / (a / √(1 + baseQuad (gramTheta v))) * (a / √(1 + baseQuad (gramTheta v))) = 1 := by
    field_simp
  rw [h3, Real.sqrt_one, one_smul]

theorem vecShrink_vecGrow {a : ℝ} (ha : 0 < a) {v : FramePair n}
    (hv : baseQuad (gramTheta v) < a ^ 2) : vecShrink a (vecGrow a v) = v := by
  have h : 0 < a ^ 2 - baseQuad (gramTheta v) := by linarith
  rw [vecShrink, gramTheta_vecGrow, one_add_baseQuad_baseGrow hv, vecGrow, smul_smul,
    ← Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
  have h2 : 0 < √(a ^ 2 - baseQuad (gramTheta v)) := Real.sqrt_pos.2 h
  have h3 : a / (a / √(a ^ 2 - baseQuad (gramTheta v))) *
      (1 / √(a ^ 2 - baseQuad (gramTheta v))) = 1 := by
    field_simp
  rw [h3, Real.sqrt_one, one_smul]

theorem contDiff_vecShrink {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (vecShrink a : FramePair n → FramePair n) := by
  have h (v : FramePair n) : 0 < 1 + baseQuad (gramTheta v) := by
    have := baseQuad_nonneg (gramTheta_nonneg v)
    positivity
  refine ContDiff.smul (ContDiff.sqrt (contDiff_const.div (ContDiff.sqrt (contDiff_const.add
    (contDiff_baseQuad.comp contDiff_gramTheta)) fun v ↦ (h v).ne') fun v ↦ ?_) fun v ↦ ?_)
    contDiff_id
  · exact (Real.sqrt_pos.2 (h v)).ne'
  · exact (div_pos ha (Real.sqrt_pos.2 (h v))).ne'

theorem contDiffOn_vecGrow (a : ℝ) :
    ContDiffOn ℝ ∞ (vecGrow a : FramePair n → FramePair n)
      {v | baseQuad (gramTheta v) < a ^ 2} := by
  refine ContDiffOn.smul (ContDiffOn.sqrt (contDiffOn_const.div (ContDiffOn.sqrt
    (contDiff_const.sub (contDiff_baseQuad.comp contDiff_gramTheta)).contDiffOn
      fun v hv ↦ (sub_pos.2 hv).ne') fun v hv ↦ ?_) fun v hv ↦ ?_) contDiffOn_id
  · exact (Real.sqrt_pos.2 (sub_pos.2 hv)).ne'
  · exact (div_pos one_pos (Real.sqrt_pos.2 (sub_pos.2 hv))).ne'

theorem vecShrink_smul (a : ℝ) (g : orthogonalGroup (Fin n) ℝ) (v : FramePair n) :
    vecShrink a (g • v) = g • vecShrink a v := by
  rw [vecShrink, gramTheta_smul, vecShrink, smul_comm]

end Vec

section Tube

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]
  {s : X → ℝ × ℂ} {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N] [Nonempty N]
  [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] [IsManifold (𝓡 k) ∞ N] {j : N → X}
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)}
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) (KnotModel n s)]

/-- **The tube of the fixed point set of `M(s)`** (Bredon, *Introduction to Compact Transformation
Groups*, p. 334): it is a product `ℂⁿ × N`, and the orbit map is `θ × 1` in it. -/
theorem IsRegularFamily.exists_isKnotTube (hs : IsRegularFamily (k + 2) s)
    (hM : IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin (2 * n + k)))
      ((𝓡∂ (k + 2 + 1)).prod 𝓘(ℝ, FramePair n)) (KnotModel.incl : KnotModel n s → X × FramePair n))
    (hj : IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin k)) (𝓡∂ (k + 2 + 1)) j)
    (hjZ : range j = Subtype.val '' Z) (hzero : ∀ x, s x = 0 ↔ x ∈ Subtype.val '' Z) :
    ∃ (τ : FramePair n × N → KnotModel n s) (κ : (ℝ × ℂ) × N → X),
      IsKnotTube Z KnotModel.proj τ κ := by
  obtain ⟨ε, κ, V, r, hε, hV, hr, hrj, hκ, hκV, hVκ⟩ := hs.exists_baseTube hj
    fun x ↦ (hzero x).trans (by rw [hjZ])
  let a := √ε
  have ha : 0 < a := Real.sqrt_pos.2 hε
  have haε : a ^ 2 = ε := Real.sq_sqrt hε.le
  have hsh : ∀ p : ℝ × ℂ, 0 ≤ p.1 → 0 ≤ (baseShrink a p).1 ∧
      (baseShrink a p).1 + Complex.normSq (baseShrink a p).2 < ε := fun p hp ↦
    ⟨baseShrink_nonneg hp, haε ▸ baseQuad_baseShrink_lt ha hp⟩
  have hκ₁ : ∀ (p : ℝ × ℂ) (y : N), 0 ≤ p.1 → κ (baseShrink a p, y) ∈ V ∧
      s (κ (baseShrink a p, y)) = baseShrink a p ∧ r (κ (baseShrink a p, y)) = y :=
    fun p y hp ↦ hκV (baseShrink a p, y) (hsh p hp).1 (hsh p hp).2
  let κ₁ : (ℝ × ℂ) × N → X := fun q ↦ κ (baseShrink a q.1, q.2)
  let κ' : X → (ℝ × ℂ) × N := fun x ↦ (baseGrow a (s x), r x)
  have hs0 : ∀ x ∈ V, baseQuad (s x) < a ^ 2 := fun x hx ↦ haε.symm ▸ (hVκ x hx).1
  have hκV' : ∀ x ∈ V, κ₁ (κ' x) = x := fun x hx ↦ by
    change κ (baseShrink a (baseGrow a (s x)), r x) = x
    rw [baseShrink_baseGrow ha (hs0 x hx)]
    exact (hVκ x hx).2
  have himg : κ₁ '' {p | 0 ≤ p.1.1} = V := by
    refine Subset.antisymm ?_ fun x hx ↦ ⟨κ' x, baseGrow_nonneg (hs.nonneg x), hκV' x hx⟩
    rintro _ ⟨q, hq, rfl⟩
    exact (hκ₁ q.1 q.2 hq).1
  have hκ₁s : ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) (𝓡∂ (k + 2 + 1)) ∞ κ₁ {p | 0 ≤ p.1.1} := by
    refine hκ.comp (((contDiffOn_baseShrink a).contMDiffOn.comp contMDiffOn_fst fun q hq ↦ ?_)
      |>.prodMk contMDiffOn_snd) fun q hq ↦ hsh q.1 hq
    have := baseQuad_nonneg (p := q.1) hq
    change 0 < 1 + _
    positivity
  have hκ's : ContMDiffOn (𝓡∂ (k + 2 + 1)) (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) ∞ κ' V :=
    ((contDiffOn_baseGrow a).contMDiffOn.comp hs.contMDiff.contMDiffOn hs0).prodMk hr
  have hτ : ∀ q : FramePair n × N, gramTheta (vecShrink a q.1) = s (κ₁ (gramTheta q.1, q.2)) :=
    fun q ↦ by rw [gramTheta_vecShrink ha, (hκ₁ _ q.2 (gramTheta_nonneg q.1)).2.1]
  let τ : FramePair n × N → KnotModel n s := fun q ↦
    KnotModel.mk (κ₁ (gramTheta q.1, q.2)) (vecShrink a q.1) (hτ q)
  let τ' : KnotModel n s → FramePair n × N := fun p ↦ (vecGrow a p.vec, r p.proj)
  have hproj := hM.contMDiff_proj
  have hvec := hM.contMDiff_vec
  have hτs : ContMDiff (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) ∞ τ := by
    refine hM.contMDiff_iff.2 (ContMDiff.prodMk ?_ ?_)
    · exact hκ₁s.comp_contMDiff ((contDiff_gramTheta.contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd) fun q ↦ gramTheta_nonneg q.1
    · exact (contDiff_vecShrink ha).contMDiff.comp contMDiff_fst
  have hτ's : ContMDiffOn (𝓡 (2 * n + k)) (𝓘(ℝ, FramePair n).prod (𝓡 k)) ∞ τ'
      (KnotModel.proj ⁻¹' V) := by
    refine ((contDiffOn_vecGrow a).contMDiffOn.comp hvec.contMDiffOn fun p hp ↦ ?_).prodMk
      (hr.comp hproj.contMDiffOn fun p hp ↦ hp)
    change baseQuad (gramTheta p.vec) < a ^ 2
    rw [p.gramTheta_vec]
    exact hs0 _ hp
  have hττ : ∀ q, τ' (τ q) = q := fun q ↦
    Prod.ext (vecGrow_vecShrink ha q.1) (hκ₁ _ q.2 (gramTheta_nonneg q.1)).2.2
  have hττ' : ∀ p ∈ KnotModel.proj ⁻¹' V, τ (τ' p) = p := fun p hp ↦ by
    refine KnotModel.ext ?_ ?_
    · change κ₁ (gramTheta (vecGrow a p.vec), r p.proj) = p.proj
      rw [gramTheta_vecGrow, p.gramTheta_vec]
      exact hκV' _ hp
    · refine vecShrink_vecGrow ha ?_
      rw [p.gramTheta_vec]
      exact hs0 _ hp
  let Φ : PartialDiffeomorph (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) (FramePair n × N)
      (KnotModel n s) ∞ :=
    { toFun := τ
      invFun := τ'
      source := univ
      target := KnotModel.proj ⁻¹' V
      map_source' := fun q _ ↦ (hκ₁ _ q.2 (gramTheta_nonneg q.1)).1
      map_target' := fun _ _ ↦ mem_univ _
      left_inv' := fun q _ ↦ hττ q
      right_inv' := hττ'
      open_source := isOpen_univ
      open_target := hV.preimage KnotModel.continuous_proj
      contMDiffOn_toFun := hτs.contMDiffOn
      contMDiffOn_invFun := hτ's }
  refine ⟨τ, κ₁, fun q ↦ Φ.isLocalDiffeomorphAt _ _ _ (mem_univ q), (LeftInverse.injective hττ),
    fun g v y ↦ ?_, hκ₁s, himg ▸ hV, ⟨κ', himg.symm ▸ hκ's, fun q hq ↦ ?_⟩, fun _ _ ↦ rfl, ?_⟩
  · refine KnotModel.ext ?_ (vecShrink_smul a g v)
    change κ₁ (gramTheta (g • v), y) = κ₁ (gramTheta v, y)
    rw [gramTheta_smul]
  · obtain ⟨-, h1, h2⟩ := hκ₁ q.1 q.2 hq
    refine Prod.ext ?_ h2
    change baseGrow a (s (κ (baseShrink a q.1, q.2))) = q.1
    rw [h1, baseGrow_baseShrink ha hq]
  · rw [← hjZ]
    refine congrArg range (funext fun y ↦ ?_)
    obtain ⟨-, h1, h2⟩ := hκ₁ 0 y le_rfl
    obtain ⟨y', hy'⟩ : κ (baseShrink a 0, y) ∈ range j := by
      rw [hjZ, ← hzero, h1, baseShrink_zero]
    change κ (baseShrink a 0, y) = j y
    rw [← hy', hrj] at h2
    rw [← hy', h2]

end Tube

end TopComb
