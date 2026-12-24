module

public import TopComb.TransformationGroups.KnotSpaceClass
public import TopComb.TransformationGroups.KnotSpaceCollar
public import TopComb.TransformationGroups.OverHigherDisksExhaust

/-!
# Every `O(n)`-space of Section V.10 is the space of a family of Gram matrices

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section V.10.
Let `X` be contractible with a collar `c : B × [0, 2] → X` of its boundary, `A ⊆ B` closed with
`B - A` connected, and `n ≥ 2`. Every `O(n)`-space `W` over `X` with orbit types `O(n)/O(n)` on `A`,
`O(n)/O(n - 1)` on `B - A` and `O(n)/O(n - 2)` off `B` is equivalent over `X` to `W(S)` for a
family `S` of Gram matrices (`TopComb.exists_gramSpaceOver_equivalent`).

First let `A = ∅` (`TopComb.exists_framePair_map`), and let `K = O(n - 1)`, `H = O(n - 2)`. Over the
collar `W` is `M_π ×_S Q` for a principal bundle `Q → B` with the group `S = (N(H) ∩ N(K))/H`,
and over the rest of `X`, which is contractible, it has an equivariant map to `O(n)/H`, that is, an
orthonormal pair `μ`. At the inner end of the collar `μ([gH, q]) = g (e₀, e₁) ν(q)` with
`ν(q) ∈ O(2)`, and `g (e₀, e₁) D(t) ν(q)`, `D(t) = diag(1, √(1 - t²))`, extends `μ` over the collar.
The Gram matrix of `μ` descends to `X`.

In general, this is applied to `X - A` with the collar `(b, t) ↦ c(b, δ(b) t)` of `B - A`, and `μ`
is multiplied by a function vanishing on `A`.
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Matrix unitInterval Module Topology TopologicalSpace TauCeti

open scoped TopComb.SecondClassification

namespace TopComb

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

section Frames

variable {m N : ℕ}

/-- `J = (e₀, …, e_m)`, an `N × (m+1)` matrix. -/
local notation "J" => frameMatrix N (m + 1) (m + 1)

set_option quotPrecheck false in
/-- The mapping cylinder `M_π` of `π : O(N)/O(N - m - 1) → O(N)/O(N - m)`. -/
local notation "Mπ" => TauCeti.MappingCylinder
  (cosetProjection (orthogonalStabilizer_succ_le N m)).toContinuousMap

/-- **The frames `[t, gH] ↦ g J D(t)`** of the mapping cylinder `M_π`, `D(t) = A(t e_m)`. -/
def rampFrame (hN : m + 1 ≤ N) : C(Mπ, Matrix (Fin N) (Fin (m + 1)) ℝ) :=
  MappingCylinder.lift
    ⟨fun p => cosetFrame hN le_rfl p.2 * defectRoot ((p.1 : ℝ) • lastVector m),
      ((cosetFrame hN le_rfl).continuous.comp continuous_snd).matrix_mul
        (continuous_defectRoot.comp ((continuous_subtype_val.comp continuous_fst).smul
          continuous_const))⟩
    (cosetFrame hN (Nat.le_succ m)) fun x => by
      induction x using QuotientGroup.induction_on with
      | H g =>
        change cosetFrame hN le_rfl (g : orthogonalGroup (Fin N) ℝ ⧸ _) *
          defectRoot (((1 : I) : ℝ) • lastVector m) =
            cosetFrame hN (Nat.le_succ m) (g : orthogonalGroup (Fin N) ℝ ⧸ _)
        rw [Icc.coe_one, one_smul, defectRoot_lastVector, cosetFrame_mk, cosetFrame_mk,
          Matrix.mul_assoc, frame_mul_one_sub_outer]

theorem rampFrame_mkCyl (hN : m + 1 ≤ N) (t : I) (g : orthogonalGroup (Fin N) ℝ) :
    rampFrame hN (MappingCylinder.mkCyl _ (t, (g : orthogonalGroup (Fin N) ℝ ⧸ _))) =
      g.1 * J * defectRoot ((t : ℝ) • lastVector m) := by
  rw [rampFrame, MappingCylinder.lift_mkCyl]
  rfl

variable {Q : Type*} [TopologicalSpace Q]
  [MulAction (normalizerInfQuotient (orthogonalStabilizer_succ_le N m)) Q]
  (ν : C(Q, orthogonalGroup (Fin (m + 1)) ℝ))

/-- **The frames `[[t, gH], q] ↦ g J D(t) ν(q)`** over a collar. -/
def rampCollarFrame (hN : m + 1 ≤ N) (hν : ∀ n q,
    (ν (normalizerInfQuotientMk (orthogonalStabilizer_succ_le N m) n • q)).1 =
      compressFrame m n.1 * (ν q).1) :
    C(BalancedProduct (normalizerInfQuotient (orthogonalStabilizer_succ_le N m)) Mπ Q,
      Matrix (Fin N) (Fin (m + 1)) ℝ) :=
  ⟨Quotient.lift (fun p : Mπ × Q => rampFrame hN p.1 * (ν p.2).1) fun p p' h => by
      obtain ⟨a, rfl⟩ := h
      obtain ⟨n, rfl⟩ := surjective_normalizerInfQuotientMk _ a
      obtain ⟨x, q⟩ := p'
      obtain ⟨t, g, rfl⟩ := exists_eq_mkCyl x
      have hn := Subgroup.mem_inf.1 n.2
      have hni := transpose_compressFrame_mul hN hn.1
      change rampFrame hN (normalizerInfQuotientMk _ n • MappingCylinder.mkCyl _ _) *
        (ν (normalizerInfQuotientMk _ n • q)).1 = rampFrame hN (MappingCylinder.mkCyl _ _) *
          (ν q).1
      rw [normalizerInfQuotientMk_smul_mkCyl, rampFrame_mkCyl, rampFrame_mkCyl, hν]
      change g.1 * (n.1⁻¹ : orthogonalGroup (Fin N) ℝ).1 * J * _ * _ = _
      rw [Matrix.mul_assoc g.1, mul_frame_eq hN (Subgroup.inv_mem _ hn.1), compressFrame_inv,
        Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (ν q).1,
        ← compressFrame_mul_defectRoot hN hn.1 hn.2, ← Matrix.mul_assoc g.1,
        Matrix.mul_assoc (g.1 * J), ← Matrix.mul_assoc _ _ (ν q).1, ← Matrix.mul_assoc _ᵀ, hni,
        Matrix.one_mul, ← Matrix.mul_assoc],
    Continuous.quotient_lift (((rampFrame hN).continuous.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp (ν.continuous.comp continuous_snd))) _⟩

theorem rampCollarFrame_mk (hN : m + 1 ≤ N) (hν) (t : I) (g : orthogonalGroup (Fin N) ℝ) (q : Q) :
    rampCollarFrame ν hN hν (BalancedProduct.mk _
      (MappingCylinder.mkCyl _ (t, (g : orthogonalGroup (Fin N) ℝ ⧸ _))) q) =
      g.1 * J * defectRoot ((t : ℝ) • lastVector m) * (ν q).1 := by
  change rampFrame hN (MappingCylinder.mkCyl _ (t, (g : orthogonalGroup (Fin N) ℝ ⧸ _))) *
    (ν q).1 = _
  rw [rampFrame_mkCyl]

end Frames

/-! ### Pairs of vectors as matrices -/

section Pairs

variable {n : ℕ}

/-- The pair of the columns of an `n × 2` matrix. -/
def columnPair (M : Matrix (Fin n) (Fin 2) ℝ) : FramePair n :=
  (WithLp.toLp 2 fun i => M i 0, WithLp.toLp 2 fun i => M i 1)

theorem continuous_columnPair :
    Continuous (columnPair : Matrix (Fin n) (Fin 2) ℝ → FramePair n) := by
  unfold columnPair
  fun_prop

theorem columnPair_mul (g : orthogonalGroup (Fin n) ℝ) (M : Matrix (Fin n) (Fin 2) ℝ) :
    columnPair (g.1 * M) = g • columnPair M :=
  rfl

theorem transpose_mul_self_apply (M : Matrix (Fin n) (Fin 2) ℝ) :
    (Mᵀ * M) 0 0 = ‖(columnPair M).1‖ ^ 2 ∧ (Mᵀ * M) 1 1 = ‖(columnPair M).2‖ ^ 2 ∧
      (Mᵀ * M) 0 1 = inner ℝ (columnPair M).1 (columnPair M).2 ∧
        (Mᵀ * M) 1 0 = inner ℝ (columnPair M).1 (columnPair M).2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    rfl
  · rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    rfl
  · rw [real_inner_comm, PiLp.inner_apply]
    rfl
  · rw [PiLp.inner_apply]
    rfl

/-- **The first component of the Gram matrix of a pair is the trace.** -/
theorem pairGram_columnPair_fst (M : Matrix (Fin n) (Fin 2) ℝ) :
    (pairGram (columnPair M)).1 = (Mᵀ * M).trace := by
  obtain ⟨h₁, h₂, -, -⟩ := transpose_mul_self_apply M
  rw [Matrix.trace_fin_two, h₁, h₂]
  rfl

/-- **`r² - |w|²` is four times the determinant.** -/
theorem pairGram_columnPair_det (M : Matrix (Fin n) (Fin 2) ℝ) :
    (pairGram (columnPair M)).1 ^ 2 - ‖(pairGram (columnPair M)).2‖ ^ 2 = 4 * (Mᵀ * M).det := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := transpose_mul_self_apply M
  rw [Matrix.det_fin_two, h₁, h₂, h₃, h₄, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [pairGram]
  ring

/-- The Gram matrix of a pair depends only on `Mᵀ M`. -/
theorem pairGram_columnPair_congr {M M' : Matrix (Fin n) (Fin 2) ℝ} (h : Mᵀ * M = M'ᵀ * M') :
    pairGram (columnPair M) = pairGram (columnPair M') := by
  obtain ⟨h₁, h₂, h₃, -⟩ := transpose_mul_self_apply M
  obtain ⟨h₁', h₂', h₃', -⟩ := transpose_mul_self_apply M'
  rw [h] at h₁ h₂ h₃
  simp only [pairGram, ← h₁, ← h₂, ← h₃, ← h₁', ← h₂', ← h₃']

end Pairs

/-! ### The equivariant map to the pairs of vectors -/

section Main

variable {n : ℕ} {B X : Type} [TopologicalSpace B] [TopologicalSpace X]

/-- `J = (e₀, e₁)`, an `n × 2` matrix. -/
local notation "J" => frameMatrix n (1 + 1) (1 + 1)

theorem trace_det_ramp (t : ℝ) (U : orthogonalGroup (Fin (1 + 1)) ℝ) (ht : ‖t • lastVector 1‖ ≤ 1)
    {M : Matrix (Fin n) (Fin (1 + 1)) ℝ} (hM : Mᵀ * M = 1) :
    ((M * defectRoot (t • lastVector 1) * U.1)ᵀ *
        (M * defectRoot (t • lastVector 1) * U.1)).trace = 2 - t ^ 2 ∧
      ((M * defectRoot (t • lastVector 1) * U.1)ᵀ *
        (M * defectRoot (t • lastVector 1) * U.1)).det = 1 - t ^ 2 := by
  have hU : U.1 * U.1ᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 U.2
  have hU' : U.1ᵀ * U.1 = 1 := (mem_orthogonalGroup_iff' _ _).1 U.2
  have h : (M * defectRoot (t • lastVector 1) * U.1)ᵀ *
      (M * defectRoot (t • lastVector 1) * U.1) =
        U.1ᵀ * (1 - outer (t • lastVector 1)) * U.1 := by
    rw [← defectRoot_mul_self ht]
    calc _ = U.1ᵀ * ((defectRoot (t • lastVector 1))ᵀ * (Mᵀ * M) *
          defectRoot (t • lastVector 1)) * U.1 := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hM, transpose_defectRoot, Matrix.mul_one]
  rw [h]
  constructor
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, trace_sub, trace_outer,
      norm_smul, norm_lastVector, mul_one, Real.norm_eq_abs, sq_abs, trace_one]
    simp
  · rw [det_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, det_fin_two]
    simp [Matrix.sub_apply, outer_apply, lastVector]
    ring

theorem isProper_of_connected [MetrizableSpace X] [ConnectedSpace B]
    (hn : 1 + 1 ≤ n) (c : BoundaryCollar B X) {τ : X → OrbitType (orthogonalGroup (Fin n) ℝ)}
    (hτ₀ : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk (orthogonalStabilizer n 1))
    (hτ₁ : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk (orthogonalStabilizer n (1 + 1)))
    {W : Type} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] [T2Space W] (s : SpaceOver τ W) :
    IsProper.{0, 0, 0, 0} (orthogonalStabilizer_succ_le n 1) c s := by
  have : MetrizableSpace B := c.isClosedEmbedding_bottom.isEmbedding.metrizableSpace
  have h := isProperTube_of_isPreconnected (orthogonalStabilizer_succ_le n 1)
    (s.collarPart c) (isFiniteDimRealLieGroup_orthogonalGroup n)
    (HereditarilyParacompact.of_metrizableSpace) (isClosed_orthogonalStabilizer n (1 + 1))
    (isClosed_orthogonalStabilizer n 1) (isPreconnected_fixedPointsNormalizer_frame hn)
    (fun b => hτ₀ b) fun z hz => hτ₁ _ fun b hb =>
      hz (congrArg Prod.snd (c.injective_onI hb))
  let j : ↥(s.part (range c.collarMap)) ≃ₜ ↥(s.proj ⁻¹' range c.onI) :=
    Homeomorph.setCongr (by rw [s.coe_part, BoundaryCollar.range_collarMap])
  exact isProper_of_isProperTube _ c s (s.collarPart c) j
    (fun g w => rfl) (fun w => (s.onI_collarPart_proj c w).symm) h

/-- The Gram matrix of an equivariant map `μ : W → ℝⁿ × ℝⁿ` descends to the orbit space `X`. -/
theorem exists_gram_descend {τ : X → OrbitType (orthogonalGroup (Fin n) ℝ)}
    {W : Type} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
    (s : SpaceOver τ W) (μ : C(W, FramePair n))
    (hμ : ∀ (g : orthogonalGroup (Fin n) ℝ) w, μ (g • w) = g • μ w) :
    ∃ S : C(X, gramCone), ∀ w, pairGram (μ w) = S (s.proj w) := by
  let pr : C(W, X) := ⟨s.proj, s.continuous_proj⟩
  have hq : IsQuotientMap pr := s.homeo.isQuotientMap.comp isQuotientMap_quotient_mk'
  let G : C(W, gramCone) := ⟨fun y => ⟨pairGram (μ y), pairGram_mem _⟩,
    (continuous_pairGram.comp μ.continuous).subtype_mk _⟩
  have hG : FactorsThrough G pr := fun y y' h => by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact (s.homeo.injective h)))
    refine Subtype.ext ?_
    change pairGram (μ (g • y')) = pairGram (μ y')
    rw [hμ, pairGram_smul]
  exact ⟨hq.lift G hG, fun y =>
    congrArg Subtype.val (ContinuousMap.congr_fun (hq.lift_comp G hG) y).symm⟩

/-- **The equivariant map to the pairs of vectors**: let `X` be contractible with a collar of its
connected boundary `B`, and let `W` be an `O(n)`-space over `X` with orbit types
`O(n)/O(n - 1)` over `B` and `O(n)/O(n - 2)` elsewhere. There is an equivariant map
`μ : W → ℝⁿ × ℝⁿ` whose Gram matrix `(r, w)` is a function of the points of `X` with `r > 0`,
`|w| = r` on `B` and `|w| < r` elsewhere. -/
theorem exists_framePair_map [MetrizableSpace X] [ContractibleSpace X] [ConnectedSpace B]
    (hn : 1 + 1 ≤ n) (c : BoundaryCollar B X) {τ : X → OrbitType (orthogonalGroup (Fin n) ℝ)}
    (hτ₀ : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk (orthogonalStabilizer n 1))
    (hτ₁ : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk (orthogonalStabilizer n (1 + 1)))
    {W : Type} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] [T2Space W] (s : SpaceOver τ W) :
    ∃ μ : C(W, FramePair n), (∀ (g : orthogonalGroup (Fin n) ℝ) w, μ (g • w) = g • μ w) ∧
      ∃ S : C(X, gramCone), (∀ w, pairGram (μ w) = S (s.proj w)) ∧ (∀ x, 0 < (S x).1.1) ∧
        (∀ b, ‖(S (c.onI (b, 0))).1.2‖ = (S (c.onI (b, 0))).1.1) ∧
          ∀ x, (∀ b, x ≠ c.onI (b, 0)) → ‖(S x).1.2‖ < (S x).1.1 := by
  classical
  obtain ⟨Q, _, _, _, pQ, hQ, e, he, hep⟩ := isProper_of_connected hn c hτ₀ hτ₁ s
  -- the frames over the rest of `X`
  have : ContractibleSpace c.regular := c.contractibleSpace_regular
  have hreg : ∀ x : c.regular, τ x.1 = OrbitType.mk (orthogonalStabilizer n (1 + 1)) :=
    fun x => hτ₁ _ fun b hb => by
      have h := x.2
      rw [hb] at h
      exact zero_ne_one ((c.onI_mem_regular_iff b 0).1 h)
  obtain ⟨κ, hκ⟩ := exists_map_coset_of_contractible (isFiniteDimRealLieGroup_orthogonalGroup n)
    (HereditarilyParacompact.of_metrizableSpace) (s.restrict c.regular)
    (isClosed_orthogonalStabilizer n (1 + 1)) hreg
  let M₁ : C(s.part c.regular, Matrix (Fin n) (Fin (1 + 1)) ℝ) := (cosetFrame hn le_rfl).comp κ
  have hM₁s : ∀ (g : orthogonalGroup (Fin n) ℝ) w, M₁ (g • w) = g.1 * M₁ w := fun g w => by
    change cosetFrame hn le_rfl (κ (g • w)) = g.1 * cosetFrame hn le_rfl (κ w)
    rw [hκ, cosetFrame_smul]
  have hM₁t : ∀ w, (M₁ w)ᵀ * M₁ w = 1 := fun w => transpose_cosetFrame_mul hn _
  -- the points of the collar
  let w : I → orthogonalGroup (Fin n) ℝ → Q → W := fun t g q => (e (BalancedProduct.mk _
    (MappingCylinder.mkCyl _ (t, (g : orthogonalGroup (Fin n) ℝ ⧸ _))) q)).1
  have hw : ∀ y : ↥(s.proj ⁻¹' range c.onI), ∃ t g q, y.1 = w t g q := fun y => by
    obtain ⟨z, rfl⟩ := e.surjective y
    induction z using Quotient.inductionOn with
    | h z =>
    obtain ⟨x, q⟩ := z
    obtain ⟨t, g, rfl⟩ := exists_eq_mkCyl x
    exact ⟨t, g, q, rfl⟩
  have hwp : ∀ t g q, s.proj (w t g q) = c.onI (pQ q, unitInterval.symm t) := fun t g q => by
    refine (hep _ _).trans ?_
    rw [MappingCylinder.height_mkCyl]
  have hws : ∀ t g g' q, w t (g * g') q = g • w t g' q := fun t g g' q => by
    refine Eq.trans ?_ (he g _ q)
    rw [MappingCylinder.smul_mkCyl]
    rfl
  have hw0 : ∀ g q, w 0 g q ∈ s.part c.regular := fun g q => by
    change s.proj (w 0 g q) ∈ c.regular
    rw [hwp, unitInterval.symm_zero]
    exact c.top_mem_regular _
  let w₀ : Q → s.part c.regular := fun q => ⟨w 0 1 q, hw0 1 q⟩
  have hw₀c : Continuous w₀ := (continuous_subtype_val.comp (e.continuous.comp
    (continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)))).subtype_mk _
  -- the matrices `ν(q)`
  have hfix : ∀ q, J * ((J)ᵀ * M₁ (w₀ q)) = M₁ (w₀ q) := fun q =>
    frame_mul_transpose_mul_eq_of_forall le_rfl fun g hg => by
      rw [← hM₁s]
      congr 1
      apply Subtype.ext
      change g • w 0 1 q = w 0 1 q
      rw [← hws, mul_one]
      have h : (g : orthogonalGroup (Fin n) ℝ ⧸ orthogonalStabilizer n (1 + 1)) =
          (1 : orthogonalGroup (Fin n) ℝ) := by
        rw [eq_comm, QuotientGroup.eq, inv_one, one_mul]
        exact hg
      change (e (BalancedProduct.mk _ (MappingCylinder.mkCyl _ (0, _)) q)).1 = _
      rw [h]
  have hνm : ∀ q, (J)ᵀ * M₁ (w₀ q) ∈ orthogonalGroup (Fin (1 + 1)) ℝ := fun q => by
    rw [mem_orthogonalGroup_iff']
    have h : (J * ((J)ᵀ * M₁ (w₀ q)))ᵀ * (J * ((J)ᵀ * M₁ (w₀ q))) = 1 := by rw [hfix, hM₁t]
    rwa [transpose_mul J, Matrix.mul_assoc, ← Matrix.mul_assoc (J)ᵀ J,
      transpose_frame_mul_frame hn, Matrix.one_mul] at h
  let ν : C(Q, orthogonalGroup (Fin (1 + 1)) ℝ) := ⟨fun q => ⟨(J)ᵀ * M₁ (w₀ q), hνm q⟩,
    (continuous_const.matrix_mul (M₁.continuous.comp hw₀c)).subtype_mk _⟩
  have hJν : ∀ q, J * (ν q).1 = M₁ (w₀ q) := hfix
  have hM₁w : ∀ g q, M₁ ⟨w 0 g q, hw0 g q⟩ = g.1 * J * (ν q).1 := fun g q => by
    rw [Matrix.mul_assoc, hJν, ← hM₁s]
    congr 1
    apply Subtype.ext
    change w 0 g q = g • w 0 1 q
    rw [← hws, mul_one]
  have hν : ∀ k q, (ν (normalizerInfQuotientMk (orthogonalStabilizer_succ_le n 1) k • q)).1 =
      compressFrame 1 k.1 * (ν q).1 := fun k q => by
    have h : w₀ (normalizerInfQuotientMk (orthogonalStabilizer_succ_le n 1) k • q) =
        ⟨w 0 k.1 q, hw0 k.1 q⟩ := by
      apply Subtype.ext
      change (e (BalancedProduct.mk _ _ (_ • q))).1 = (e (BalancedProduct.mk _ _ q)).1
      congr 2
      rw [BalancedProduct.mk_eq_mk_iff]
      refine ⟨normalizerInfQuotientMk (orthogonalStabilizer_succ_le n 1) k, ?_, rfl⟩
      rw [normalizerInfQuotientMk_smul_mkCyl, mul_inv_cancel]
    change (J)ᵀ * M₁ (w₀ _) = _
    rw [h, hM₁w, mul_frame_eq hn (Subgroup.mem_inf.1 k.2).1, Matrix.mul_assoc, ← Matrix.mul_assoc,
      transpose_frame_mul_frame hn, Matrix.one_mul]
  -- the frames of the points of the collar
  let M₂ : C(↥(s.proj ⁻¹' range c.onI), Matrix (Fin n) (Fin (1 + 1)) ℝ) :=
    (rampCollarFrame ν hn hν).comp ⟨e.symm, e.symm.continuous⟩
  have hM₂ : ∀ t g q (h : w t g q ∈ s.proj ⁻¹' range c.onI), M₂ ⟨w t g q, h⟩ =
      g.1 * J * defectRoot ((t : ℝ) • lastVector 1) * (ν q).1 := fun t g q h => by
    change rampCollarFrame ν hn hν (e.symm (e _)) = _
    rw [e.symm_apply_apply, rampCollarFrame_mk]
  -- the glued frames
  let μ : W → Matrix (Fin n) (Fin (1 + 1)) ℝ := fun y =>
    if h : s.proj y ∈ c.regular then M₁ ⟨y, h⟩
    else M₂ ⟨y, c.mem_range_of_notMem_regular h⟩
  have hμ₁ : ∀ y (h : s.proj y ∈ c.regular), μ y = M₁ ⟨y, h⟩ := fun y h => dite_eq_left h
  have hμw : ∀ t g q, μ (w t g q) =
      g.1 * J * defectRoot ((t : ℝ) • lastVector 1) * (ν q).1 := fun t g q => by
    by_cases h : s.proj (w t g q) ∈ c.regular
    · have ht : t = 0 := by
        have h1 := h
        rw [hwp] at h1
        have h2 := (c.onI_mem_regular_iff (pQ q) (unitInterval.symm t)).1 h1
        rw [← unitInterval.symm_symm t, h2, unitInterval.symm_one]
      subst ht
      have h3 : defectRoot (((0 : I) : ℝ) • lastVector 1) = 1 := by
        rw [Icc.coe_zero, zero_smul, defectRoot]
        ext i j
        simp [outer_apply]
      rw [hμ₁ _ h, hM₁w, h3, Matrix.mul_one]
    · rw [← hM₂ t g q (c.mem_range_of_notMem_regular h)]
      exact dite_eq_right h
  have hμ₂ : ∀ y (h : s.proj y ∈ range c.onI), μ y = M₂ ⟨y, h⟩ := fun y h => by
    obtain ⟨t, g, q, hy⟩ := hw ⟨y, h⟩
    change y = w t g q at hy
    subst hy
    rw [hμw, hM₂]
  have hμc : Continuous μ := by
    rw [← continuousOn_univ, ← preimage_univ (f := s.proj), ← c.regular_union_range,
      preimage_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (c.isClosed_regular.preimage s.continuous_proj)
      (c.isClosed_range_onI.preimage s.continuous_proj)
    · rw [continuousOn_iff_continuous_domRestrict]
      exact M₁.continuous.congr fun y => (hμ₁ y.1 y.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      exact M₂.continuous.congr fun y => (hμ₂ y.1 y.2).symm
  have hcases : ∀ y : W, (∃ h : s.proj y ∈ c.regular, True) ∨ ∃ t g q, y = w t g q := fun y => by
    by_cases h : s.proj y ∈ c.regular
    · exact Or.inl ⟨h, trivial⟩
    · exact Or.inr (hw ⟨y, c.mem_range_of_notMem_regular h⟩)
  have hμs : ∀ (g : orthogonalGroup (Fin n) ℝ) y, μ (g • y) = g.1 * μ y := fun g y => by
    rcases hcases y with ⟨h, -⟩ | ⟨t, g', q, rfl⟩
    · have h' : s.proj (g • y) ∈ c.regular := by rwa [s.proj_smul]
      rw [hμ₁ _ h, hμ₁ _ h']
      exact hM₁s g ⟨y, h⟩
    · rw [← hws, hμw, hμw]
      change g.1 * g'.1 * J * _ * _ = _
      simp only [Matrix.mul_assoc]
  -- the Gram matrix of the frames
  have hgram : ∀ t g q, (pairGram (columnPair (μ (w t g q)))).1 = 2 - (t : ℝ) ^ 2 ∧
      (pairGram (columnPair (μ (w t g q)))).1 ^ 2 - ‖(pairGram (columnPair (μ (w t g q)))).2‖ ^ 2 =
        4 * (1 - (t : ℝ) ^ 2) := fun t g q => by
    have h := trace_det_ramp (t : ℝ) (ν q) (norm_radius_smul_lastVector_le t)
      (M := g.1 * J) (by rw [transpose_mul_self_smul, transpose_frame_mul_frame hn])
    rw [pairGram_columnPair_det, pairGram_columnPair_fst, hμw]
    exact ⟨h.1, congrArg (4 * ·) h.2⟩
  have hgram₁ : ∀ y (h : s.proj y ∈ c.regular), (pairGram (columnPair (μ y))).1 = 2 ∧
      (pairGram (columnPair (μ y))).1 ^ 2 - ‖(pairGram (columnPair (μ y))).2‖ ^ 2 =
        4 := fun y h => by
    rw [pairGram_columnPair_det, pairGram_columnPair_fst, hμ₁ y h, hM₁t]
    simp
  let μ' : C(W, FramePair n) := ⟨fun y => columnPair (μ y), continuous_columnPair.comp hμc⟩
  have hμ's : ∀ (g : orthogonalGroup (Fin n) ℝ) y, μ' (g • y) = g • μ' y := fun g y => by
    change columnPair (μ (g • y)) = g • columnPair (μ y)
    rw [hμs, columnPair_mul]
  -- the Gram matrix descends to `X`
  have hq : Surjective s.proj := s.homeo.surjective.comp Quotient.mk_surjective
  obtain ⟨S, hS⟩ := exists_gram_descend s μ' hμ's
  refine ⟨μ', hμ's, S, hS, fun x => ?_, fun b => ?_, fun x hx => ?_⟩
  · obtain ⟨y, rfl⟩ := hq x
    rw [← hS]
    rcases hcases y with ⟨h, -⟩ | ⟨t, g, q, rfl⟩
    · exact ((hgram₁ y h).1).symm ▸ two_pos
    · rw [show (pairGram (μ' (w t g q))).1 = _ from (hgram t g q).1]
      nlinarith [t.2.1, t.2.2]
  · obtain ⟨y, hy⟩ := hq (c.onI (b, 0))
    rw [← hy, ← hS]
    obtain ⟨t, g, q, h⟩ := hw ⟨y, ⟨_, hy.symm⟩⟩
    change y = w t g q at h
    subst h
    have ht : (t : ℝ) = 1 := by
      have h1 := congrArg Prod.snd (c.injective_onI ((hwp t g q).symm.trans hy))
      change unitInterval.symm t = 0 at h1
      rw [← unitInterval.symm_symm t, h1, unitInterval.symm_zero, Icc.coe_one]
    have h2 := (hgram t g q).2
    rw [ht] at h2
    have h3 : 0 ≤ (pairGram (μ' (w t g q))).1 := (norm_nonneg _).trans (pairGram_mem _)
    exact (pow_left_inj₀ (norm_nonneg _) h3 two_ne_zero).1 (by
      change (pairGram (μ' (w t g q))).1 ^ 2 - ‖(pairGram (μ' (w t g q))).2‖ ^ 2 = _ at h2
      linarith)
  · obtain ⟨y, rfl⟩ := hq x
    rw [← hS]
    have h3 : 0 ≤ (pairGram (μ' y)).1 := (norm_nonneg _).trans (pairGram_mem _)
    refine lt_of_pow_lt_pow_left₀ 2 h3 ?_
    rcases hcases y with ⟨h, -⟩ | ⟨t, g, q, rfl⟩
    · have h2 : (pairGram (μ' y)).1 ^ 2 - ‖(pairGram (μ' y)).2‖ ^ 2 = 4 := (hgram₁ y h).2
      linarith
    · have h2 : (pairGram (μ' (w t g q))).1 ^ 2 - ‖(pairGram (μ' (w t g q))).2‖ ^ 2 =
        4 * (1 - (t : ℝ) ^ 2) := (hgram t g q).2
      have ht : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => hx (pQ q) (by
        rw [hwp, show t = 1 from Subtype.ext h, unitInterval.symm_one])
      nlinarith [t.2.1]

/-- The Gram matrix of a multiple of a pair. -/
theorem pairGram_smul_real (t : ℝ) (M : FramePair n) :
    pairGram (t • M) = (t ^ 2 * (pairGram M).1, ((t ^ 2 : ℝ) : ℂ) * (pairGram M).2) := by
  have h : t • M = frameRight t 0 M := by
    refine Prod.ext ?_ ?_ <;> simp [frameRight]
  rw [h, pairGram_frameRight]
  refine Prod.ext ?_ ?_
  · simp [Complex.normSq_ofReal]
    ring
  · simp
    ring

/-- **Every `O(n)`-space of Section V.10 is the space of a family of Gram matrices** (Bredon,
*Introduction to Compact Transformation Groups*, pp. 283–284). Let `X` be contractible and
metrizable with a collar of its boundary `B`, `A ⊆ B` closed with `B - A` connected, and `n ≥ 2`.
Every `O(n)`-space over `X` with orbit types `O(n)/O(n)` on `A`, `O(n)/O(n - 1)` on `B - A` and
`O(n)/O(n - 2)` off `B` is equivalent over `X` to `W(S)` for a family `S` of Gram matrices. -/
theorem exists_gramSpaceOver_equivalent [MetrizableSpace X] [ContractibleSpace X] (hn : 2 ≤ n)
    (c : BoundaryCollar B X) {A : Set B} (hA : IsClosed A) [ConnectedSpace ↥Aᶜ]
    {W : Type} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] [T2Space W]
    (s : SpaceOver (knotStructure n (range c.bottom) (c.bottom '' A)) W) :
    ∃ (S : C(X, gramCone)) (h : IsGramFamily (range c.bottom) (c.bottom '' A) S),
      s.Equivalent (gramSpaceOver hn S (h.knotStructure_eq (n := n))) := by
  classical
  have : MetrizableSpace B := c.isClosedEmbedding_bottom.isEmbedding.metrizableSpace
  have hA' : IsClosed (c.bottom '' A) := c.isClosedEmbedding_bottom.isClosedMap _ hA
  obtain ⟨δ, hδ⟩ := BoundaryCollar.exists_eq_zero_iff hA
  obtain ⟨α, hα⟩ := BoundaryCollar.exists_eq_zero_iff hA'
  set U : Set X := (c.bottom '' A)ᶜ with hU
  have hUo : IsOpen U := hA'.isOpen_compl
  have : ContractibleSpace U := c.contractibleSpace_compl A
  -- the points of the boundary of `X - A`
  have hbot : ∀ b : ↥Aᶜ, (((c.delete δ hδ).onI (b, 0) : U) : X) = c.bottom b := fun b =>
    c.delete_bottom δ hδ b
  have hbd : ∀ x : U, x.1 ∈ range c.bottom → ∃ b, x = (c.delete δ hδ).onI (b, 0) := by
    rintro ⟨x, hx⟩ ⟨b, rfl⟩
    exact ⟨⟨b, fun hb => hx ⟨b, hb, rfl⟩⟩, Subtype.ext (hbot ⟨b, _⟩).symm⟩
  obtain ⟨μ, hμs, S, hS, hS₀, hS₁, hS₂⟩ := exists_framePair_map hn (c.delete δ hδ)
    (τ := fun x : U => knotStructure n (range c.bottom) (c.bottom '' A) x)
    (fun b => by
      rw [knotStructure, ite_eq_right ((c.delete δ hδ).onI (b, 0)).2, ite_eq_left]
      rw [hbot]
      exact mem_range_self _)
    (fun x hx => by
      rw [knotStructure, ite_eq_right x.2, ite_eq_right]
      intro h
      obtain ⟨b, hb⟩ := hbd x h
      exact hx b hb) (s.restrict U)
  -- the multiple of `μ` by a function vanishing on `A`
  let ψ : U → ℝ := fun x => (α x : ℝ) / (1 + (S x).1.1)
  have hr : Continuous fun x : U => (S x).1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp S.continuous)
  have hψ : Continuous ψ := Continuous.div (by fun_prop) (continuous_const.add hr) fun x =>
    (add_pos one_pos (hS₀ x)).ne'
  have hψ0 : ∀ x : U, 0 < ψ x := fun x => div_pos (lt_of_le_of_ne (α x).2.1 fun h =>
    x.2 ((hα _).1 (Subtype.ext h.symm))) (add_pos one_pos (hS₀ x))
  have hψr : ∀ x : U, ψ x ^ 2 * (S x).1.1 ≤ (α x : ℝ) ^ 2 := fun x => by
    have h0 := hS₀ x
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  let m : W → FramePair n := fun y =>
    if h : y ∈ s.part U then ψ ⟨s.proj y, h⟩ • μ ⟨y, h⟩ else 0
  have hm₁ : ∀ y (h : y ∈ s.part U), m y = ψ ⟨s.proj y, h⟩ • μ ⟨y, h⟩ := fun y h =>
    dite_eq_left h
  have hm₂ : ∀ y, y ∉ s.part U → m y = 0 := fun y h => dite_eq_right h
  have hSp : ∀ y (h : y ∈ s.part U), pairGram (μ ⟨y, h⟩) = S ⟨s.proj y, h⟩ := fun y h =>
    hS ⟨y, h⟩
  have hmr : ∀ y, ‖m y‖ ≤ α (s.proj y) := fun y => by
    by_cases h : y ∈ s.part U
    · have h1 : (pairGram (m y)).1 ≤ (α (s.proj y) : ℝ) ^ 2 := by
        rw [hm₁ y h, pairGram_smul_real, hSp]
        exact hψr ⟨_, h⟩
      have h2 : ‖(m y).1‖ ^ 2 + ‖(m y).2‖ ^ 2 ≤ (α (s.proj y) : ℝ) ^ 2 := h1
      rw [Prod.norm_def]
      exact max_le
        (abs_le_of_sq_le_sq (by linarith [sq_nonneg ‖(m y).2‖]) (α _).2.1 |>.trans' (le_abs_self _))
        (abs_le_of_sq_le_sq (by linarith [sq_nonneg ‖(m y).1‖]) (α _).2.1 |>.trans' (le_abs_self _))
    · rw [hm₂ y h, norm_zero]
      exact (α _).2.1
  have hpU : IsOpen (s.part U : Set W) := hUo.preimage s.continuous_proj
  have hmc : Continuous m := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases h : y ∈ s.part U
    · refine ContinuousOn.continuousAt (s := s.part U) ?_ (hpU.mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      have h₁ : Continuous fun y : s.part U => ψ ⟨s.proj y, y.2⟩ • μ y :=
        (hψ.comp ((s.continuous_proj.comp continuous_subtype_val).subtype_mk _)).smul μ.continuous
      exact h₁.congr fun y => (hm₁ y.1 y.2).symm
    · rw [ContinuousAt, hm₂ y h]
      refine squeeze_zero_norm hmr ?_
      have h1 : Continuous fun y => (α (s.proj y) : ℝ) :=
        continuous_subtype_val.comp (α.continuous.comp s.continuous_proj)
      have h2 := h1.tendsto y
      rwa [(hα _).2 (not_not.1 h), Icc.coe_zero] at h2
  have hms : ∀ (g : orthogonalGroup (Fin n) ℝ) y, m (g • y) = g • m y := fun g y => by
    by_cases h : y ∈ s.part U
    · have h' : g • y ∈ s.part U := (s.part U).smul_mem g h
      rw [hm₁ y h, hm₁ _ h', smul_comm g]
      have h1 : μ ⟨g • y, h'⟩ = g • μ ⟨y, h⟩ := hμs g ⟨y, h⟩
      rw [h1]
      congr 2
      exact Subtype.ext (s.proj_smul g y)
    · have h' : g • y ∉ s.part U := fun h' => h (by
        have h1 := (s.part U).smul_mem g⁻¹ h'
        rwa [inv_smul_smul] at h1)
      rw [hm₂ y h, hm₂ _ h', smul_zero]
  obtain ⟨T, hT⟩ := exists_gram_descend s ⟨m, hmc⟩ hms
  have hq : Surjective s.proj := s.homeo.surjective.comp Quotient.mk_surjective
  have hT₁ : ∀ x : U, (T x : ℝ × ℂ) =
      (ψ x ^ 2 * (S x).1.1, ((ψ x ^ 2 : ℝ) : ℂ) * (S x).1.2) := by
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := hq x
    rw [← hSp y hx, ← pairGram_smul_real, ← hm₁ y hx]
    exact (hT y).symm
  have hT₂ : ∀ x ∉ U, (T x : ℝ × ℂ) = 0 := fun x hx => by
    obtain ⟨y, rfl⟩ := hq x
    refine (hT y).symm.trans ?_
    change pairGram (m y) = 0
    rw [hm₂ y hx]
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [pairGram]
  have hnorm : ∀ x : U, ‖((ψ x ^ 2 : ℝ) : ℂ) * (S x).1.2‖ = ψ x ^ 2 * ‖(S x).1.2‖ := fun x => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have h : IsGramFamily (range c.bottom) (c.bottom '' A) T :=
    { zero := fun x hx => congrArg Prod.fst (hT₂ x (not_not.2 hx))
      pos := fun x hx => by
        rw [hT₁ ⟨x, hx⟩]
        exact mul_pos (pow_pos (hψ0 _) 2) (hS₀ _)
      boundary := fun x hx => by
        by_cases hxA : x ∈ c.bottom '' A
        · rw [hT₂ x (not_not.2 hxA)]
          exact norm_zero
        · obtain ⟨b, hb⟩ := hbd ⟨x, hxA⟩ hx
          rw [hT₁ ⟨x, hxA⟩]
          refine (hnorm _).trans ?_
          rw [hb, hS₁]
      interior := fun x hx => by
        have hxA : x ∉ c.bottom '' A := fun h => hx (image_subset_range _ _ h)
        rw [hT₁ ⟨x, hxA⟩]
        refine (hnorm _).trans_lt (mul_lt_mul_of_pos_left (hS₂ _ fun b hb => hx ?_)
          (pow_pos (hψ0 _) 2))
        have h1 := (congrArg Subtype.val hb).trans (hbot b)
        exact ⟨b, h1.symm⟩ }
  exact ⟨T, h, equivalent_gramSpaceOver hn s T _ hmc hms hT⟩

end Main

end TopComb
