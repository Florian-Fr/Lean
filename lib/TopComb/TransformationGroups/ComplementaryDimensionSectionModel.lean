module

public import TauCeti.Geometry.Manifold.Boundary.Charts
public import TopComb.TransformationGroups.ComplementaryDimensionSectionUniqueness

/-!
# The model of an action with fixed point set of complementary dimension

Let `ρ : G → O(k)` be an orthogonal representation and `φ : X → [0, ∞)` a continuous function. The
space `M = {(w, x) ∈ ℝᵏ × X | ‖w‖ = φ(x)}`, with `G` acting on the first factor, is the model of
Theorem V.2.1 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 230. If `X` is an `(m + 1)`-manifold with boundary and `∂X = φ⁻¹(0)`, then `M` is the
union of `Sᵏ⁻¹ × (X - ∂X)` and `∂X`, that is the space `∂(Dᵏ × X)` of the book.

A chart `c : X ⊇ U → [0, ∞) × ℝᵐ` at any point of `X` gives the chart
`(w, x) ↦ (t w/‖w‖, b)`, `(t, b) = c(x)`, of `M` over `U`. It is an equivariant homeomorphism onto
the open invariant subset `{(w, b) | (‖w‖, b) ∈ c(U)}` of the orthogonal representation `ℝᵏ × ℝᵐ`,
with inverse `(w, b) ↦ (φ(x) w/‖w‖, x)`, `x = c⁻¹(‖w‖, b)`. So `M` is a manifold, and the action is
locally smooth.

## Main results

* `TopComb.normScale`: the vector of norm `r` in the direction of `w`.
* `TopComb.ComplementaryModel`: the space `M` with the action of `G`.
* `TopComb.ComplementaryModel.chartHomeomorph`: the charts.
* `TopComb.ComplementaryModel.isLocallySmooth`,
  `TopComb.ComplementaryModel.isLocallyEuclideanAt`: the action is locally smooth on a manifold.
* `TopComb.ComplementaryModel.exists_quotientHomeomorph`: `M/G ≅ X`.
* `TopComb.ComplementaryModel.exists_orbit_homeomorph`: the nonfixed orbits.
* `TopComb.ComplementaryModel.fixedPointsHomeomorph`: `M^G ≅ φ⁻¹(0)`.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace MulAction Module TauCeti
open scoped Manifold ContDiff NNReal

namespace TopComb

/-! ### Rescaling of vectors -/

section Rescale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vector `r w/‖w‖` of norm `r` in the direction of `w`, and `0` if `w = 0`. -/
def normScale (r : ℝ) (w : E) : E := (r / ‖w‖) • w

theorem normScale_zero_right (r : ℝ) : normScale r (0 : E) = 0 := smul_zero _

theorem normScale_zero_left (w : E) : normScale 0 w = 0 := by simp [normScale]

theorem normScale_norm (w : E) : normScale ‖w‖ w = w := by
  by_cases hw : w = 0
  · rw [hw, normScale_zero_right]
  · rw [normScale, div_self (norm_ne_zero_iff.2 hw), one_smul]

theorem norm_normScale {r : ℝ} {w : E} (hr : 0 ≤ r) (h : w = 0 → r = 0) : ‖normScale r w‖ = r := by
  by_cases hw : w = 0
  · rw [h hw, normScale_zero_left, norm_zero]
  · rw [normScale, norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw),
      Real.norm_of_nonneg hr]

theorem normScale_normScale {r : ℝ} {w : E} (hr : 0 ≤ r) (h : r = 0 → w = 0) (s : ℝ) :
    normScale s (normScale r w) = normScale s w := by
  by_cases hw : w = 0
  · rw [hw, normScale_zero_right, normScale_zero_right]
  · have hr₀ : r ≠ 0 := fun h₀ => hw (h h₀)
    rw [normScale, norm_normScale hr fun h₀ => absurd h₀ hw, normScale, normScale, smul_smul]
    congr 1
    field_simp

/-- Rescaling is continuous where the norm vanishes with the vector. -/
theorem continuous_normScale {P : Type*} [TopologicalSpace P] {r : P → ℝ} {w : P → E}
    (hr : Continuous r) (hw : Continuous w) (h₀ : ∀ p, 0 ≤ r p) (h : ∀ p, w p = 0 → r p = 0) :
    Continuous fun p => normScale (r p) (w p) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : w p = 0
  · rw [ContinuousAt, hp, normScale_zero_right, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [fun p => norm_normScale (h₀ p) (h p)]
    simpa only [h p hp] using hr.tendsto p
  · exact ((hr.continuousAt.div hw.norm.continuousAt (norm_ne_zero_iff.2 hp)).smul
      hw.continuousAt)

theorem orthogonalOp_normScale {G : Type*} [Group G] {k : ℕ}
    (ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ) (g : G) (r : ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    orthogonalOp ρ g (normScale r w) = normScale r (orthogonalOp ρ g w) := by
  rw [normScale, normScale, map_smul, norm_orthogonalOp_apply]

end Rescale

/-! ### The product of an orthogonal representation with a trivial one -/

section Product

variable {G : Type*} [Group G] {k : ℕ} (ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ) (m : ℕ)

/-- The action `g (w, b) = (ρ(g) w, b)` on `ℝᵏ × ℝᵐ`, a definition to be used through `letI`. -/
abbrev orthogonalProdMulAction :
    MulAction G (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) where
  smul g p := (orthogonalOp ρ g p.1, p.2)
  one_smul p := by
    change (orthogonalOp ρ 1 p.1, p.2) = p
    rw [orthogonalOp_one]
    rfl
  mul_smul g h p := by
    change (orthogonalOp ρ (g * h) p.1, p.2) = (orthogonalOp ρ g (orthogonalOp ρ h p.1), p.2)
    rw [orthogonalOp_mul_apply]

/-- **The action on `ℝᵏ × ℝᵐ` is locally smooth.** -/
theorem isLocallySmooth_orthogonalProdMulAction [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hρ : Continuous ρ) :
    letI := orthogonalProdMulAction ρ m
    IsLocallySmooth G (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) := by
  let _ := orthogonalProdMulAction ρ m
  obtain ⟨-, d, cs, hL⟩ := hG
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G := hL
  have : ContMDiffSMul (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) ∞ G
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) := by
    refine ⟨?_⟩
    have h₁ : ContMDiff ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ fun p : G × (EuclideanSpace ℝ (Fin k) ×
          EuclideanSpace ℝ (Fin m)) => orthogonalOp ρ p.1 p.2.1 :=
      ((contMDiff_orthogonalOp (𝓡 d) ρ hρ).comp contMDiff_fst).clm_apply
        (contDiff_fst.contMDiff.comp contMDiff_snd)
    exact h₁.prodMk_space (contDiff_snd.contMDiff.comp contMDiff_snd)
  exact isLocallySmooth_of_contMDiffSMul (𝓡 d)
    𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) G _

end Product

/-! ### The model -/

/-- **The model** `{(w, x) ∈ ℝᵏ × X | ‖w‖ = φ(x)}` of Theorem V.2.1 of Bredon, *Introduction to
Compact Transformation Groups*, p. 230, on which `G` acts by `g (w, x) = (ρ(g) w, x)`. -/
def ComplementaryModel {G : Type*} [Group G] {k : ℕ}
    (_ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ) {X : Type*} (φ : X → ℝ) : Type _ :=
  {p : EuclideanSpace ℝ (Fin k) × X // ‖p.1‖ = φ p.2}

namespace ComplementaryModel

variable {G : Type*} [Group G] {k : ℕ} {ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ} {X : Type*}
  {φ : X → ℝ}

/-- The vector coordinate `w` of `(w, x)`. -/
def vec (p : ComplementaryModel ρ φ) : EuclideanSpace ℝ (Fin k) := p.1.1

/-- The projection `(w, x) ↦ x`. -/
def base (p : ComplementaryModel ρ φ) : X := p.1.2

theorem norm_vec (p : ComplementaryModel ρ φ) : ‖p.vec‖ = φ p.base := p.2

/-- The point `(w, x)` of the model. -/
def mk (w : EuclideanSpace ℝ (Fin k)) (x : X) (h : ‖w‖ = φ x) : ComplementaryModel ρ φ :=
  ⟨(w, x), h⟩

@[simp] theorem vec_mk (w : EuclideanSpace ℝ (Fin k)) (x : X) (h : ‖w‖ = φ x) :
    (mk w x h : ComplementaryModel ρ φ).vec = w := rfl

@[simp] theorem base_mk (w : EuclideanSpace ℝ (Fin k)) (x : X) (h : ‖w‖ = φ x) :
    (mk w x h : ComplementaryModel ρ φ).base = x := rfl

@[ext] theorem ext {p q : ComplementaryModel ρ φ} (h₁ : p.vec = q.vec) (h₂ : p.base = q.base) :
    p = q := Subtype.ext (Prod.ext h₁ h₂)

theorem vec_eq_zero_iff {p : ComplementaryModel ρ φ} : p.vec = 0 ↔ φ p.base = 0 := by
  rw [← norm_vec p, norm_eq_zero]

instance : SMul G (ComplementaryModel ρ φ) where
  smul g p := mk (orthogonalOp ρ g p.vec) p.base ((norm_orthogonalOp_apply ρ g _).trans p.norm_vec)

@[simp] theorem vec_smul (g : G) (p : ComplementaryModel ρ φ) :
    (g • p).vec = orthogonalOp ρ g p.vec := rfl

@[simp] theorem base_smul (g : G) (p : ComplementaryModel ρ φ) : (g • p).base = p.base := rfl

instance : MulAction G (ComplementaryModel ρ φ) where
  one_smul p := ext (by rw [vec_smul, orthogonalOp_one, one_apply_eq_self])
    (base_smul 1 p)
  mul_smul g h p := ext
    (by rw [vec_smul, vec_smul, vec_smul, orthogonalOp_mul_apply])
    (by rw [base_smul, base_smul, base_smul])

variable [TopologicalSpace X]

instance : TopologicalSpace (ComplementaryModel ρ φ) :=
  inferInstanceAs (TopologicalSpace {p : EuclideanSpace ℝ (Fin k) × X // ‖p.1‖ = φ p.2})

instance [T2Space X] : T2Space (ComplementaryModel ρ φ) :=
  inferInstanceAs (T2Space {p : EuclideanSpace ℝ (Fin k) × X // ‖p.1‖ = φ p.2})

instance [SecondCountableTopology X] : SecondCountableTopology (ComplementaryModel ρ φ) :=
  (IsEmbedding.subtypeVal (p := fun p : EuclideanSpace ℝ (Fin k) × X =>
    ‖p.1‖ = φ p.2)).secondCountableTopology

@[fun_prop] theorem continuous_vec : Continuous (vec : ComplementaryModel ρ φ → _) :=
  continuous_fst.comp continuous_subtype_val

@[fun_prop] theorem continuous_base : Continuous (base : ComplementaryModel ρ φ → X) :=
  continuous_snd.comp continuous_subtype_val

theorem continuous_mk {P : Type*} [TopologicalSpace P] {w : P → EuclideanSpace ℝ (Fin k)}
    {x : P → X} (hw : Continuous w) (hx : Continuous x) (h : ∀ p, ‖w p‖ = φ (x p)) :
    Continuous fun p => (mk (w p) (x p) (h p) : ComplementaryModel ρ φ) :=
  (hw.prodMk hx).subtype_mk _

theorem compactSpace [CompactSpace X] (hφ : Continuous φ) :
    CompactSpace (ComplementaryModel ρ φ) := by
  obtain ⟨C, hC⟩ := (isCompact_range hφ).bddAbove
  refine isCompact_iff_compactSpace.1 (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) C).prod
    (isCompact_univ (X := X))).of_isClosed_subset
      (isClosed_eq (continuous_norm.comp continuous_fst) (hφ.comp continuous_snd)) ?_)
  intro p hp
  refine ⟨mem_closedBall_zero_iff.2 ?_, trivial⟩
  rw [show ‖p.1‖ = φ p.2 from hp]
  exact hC (mem_range_self _)

theorem continuousSMul [TopologicalSpace G] (hρ : Continuous ρ) :
    ContinuousSMul G (ComplementaryModel ρ φ) :=
  ⟨continuous_mk (((continuous_orthogonalOp ρ hρ).comp continuous_fst).clm_apply
    (continuous_vec.comp continuous_snd)) (continuous_base.comp continuous_snd) _⟩

/-! ### The charts -/

section Chart

variable {m : ℕ} (c : OpenPartialHomeomorph X (ℝ≥0 × EuclideanSpace ℝ (Fin m)))

variable (ρ φ) in
/-- The part of the model over the domain of the chart `c`. -/
def chartSource : SubMulAction G (ComplementaryModel ρ φ) where
  carrier := {p | p.base ∈ c.source}
  smul_mem' _ _ hp := hp

variable (ρ) in
/-- The subset `{(w, b) | (‖w‖, b) ∈ c(U)}` of `ℝᵏ × ℝᵐ`. -/
def chartTarget : letI := orthogonalProdMulAction ρ m
    SubMulAction G (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) :=
  letI := orthogonalProdMulAction ρ m
  { carrier := {q | (‖q.1‖₊, q.2) ∈ c.target}
    smul_mem' := fun g q hq => by
      change (‖orthogonalOp ρ g q.1‖₊, q.2) ∈ c.target
      rwa [show ‖orthogonalOp ρ g q.1‖₊ = ‖q.1‖₊ from
        NNReal.eq (norm_orthogonalOp_apply ρ g q.1)] }

theorem isOpen_chartSource : IsOpen (chartSource ρ φ c : Set (ComplementaryModel ρ φ)) :=
  c.open_source.preimage continuous_base

theorem isOpen_chartTarget :
    letI := orthogonalProdMulAction ρ m
    IsOpen (chartTarget ρ c : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m))) :=
  c.open_target.preimage ((continuous_nnNorm.comp continuous_fst).prodMk continuous_snd)

variable (hφ : Continuous φ) (hφ₀ : ∀ x, 0 ≤ φ x) (hc : ∀ x ∈ c.source, (c x).1 = 0 ↔ φ x = 0)

variable (ρ) in
/-- **The charts of the model**: `(w, x) ↦ (t w/‖w‖, b)` with `(t, b) = c(x)`, a homeomorphism from
the part of the model over the domain of `c` onto an open subset of `ℝᵏ × ℝᵐ`. -/
def chartHomeomorph :
    letI := orthogonalProdMulAction ρ m
    chartSource ρ φ c ≃ₜ chartTarget ρ c :=
  letI := orthogonalProdMulAction ρ m
  have h₁ : ∀ p : chartSource ρ φ c, p.1.vec = 0 ↔ ((c p.1.base).1 : ℝ) = 0 := fun p => by
    rw [vec_eq_zero_iff, ← hc _ p.2, NNReal.coe_eq_zero]
  have h₂ : ∀ q : chartTarget ρ c, q.1.1 = 0 ↔ φ (c.symm (‖q.1.1‖₊, q.1.2)) = 0 := fun q => by
    rw [← hc _ (c.map_target q.2), c.right_inv q.2, nnNorm_eq_zero]
  have hc₁ : Continuous fun p : chartSource ρ φ c => c p.1.base :=
    c.continuousOn.comp_continuous (continuous_base.comp continuous_subtype_val) fun p => p.2
  have hc₂ : Continuous fun q : chartTarget ρ c => c.symm (‖q.1.1‖₊, q.1.2) :=
    c.symm.continuousOn.comp_continuous (by fun_prop) fun q => q.2
  have h₅ : ∀ p : chartSource ρ φ c, ‖normScale ((c p.1.base).1 : ℝ) p.1.vec‖₊ = (c p.1.base).1 :=
    fun p => NNReal.eq (norm_normScale (NNReal.coe_nonneg _) (h₁ p).1)
  have h₆ : ∀ p : chartSource ρ φ c,
      (‖normScale ((c p.1.base).1 : ℝ) p.1.vec‖₊, (c p.1.base).2) ∈ c.target := fun p => by
    rw [h₅ p]
    exact c.map_source p.2
  { toFun := fun p => ⟨(normScale (c p.1.base).1 p.1.vec, (c p.1.base).2), h₆ p⟩
    invFun := fun q => ⟨mk (normScale (φ (c.symm (‖q.1.1‖₊, q.1.2))) q.1.1)
      (c.symm (‖q.1.1‖₊, q.1.2)) (norm_normScale (hφ₀ _) (h₂ q).1), c.map_target q.2⟩
    left_inv := fun p => by
      have h₄ : c.symm (‖normScale ((c p.1.base).1 : ℝ) p.1.vec‖₊, (c p.1.base).2) = p.1.base := by
        rw [h₅ p]
        exact c.left_inv p.2
      refine Subtype.ext (ext ?_ h₄)
      change normScale (φ (c.symm (‖normScale ((c p.1.base).1 : ℝ) p.1.vec‖₊, (c p.1.base).2)))
        (normScale ((c p.1.base).1 : ℝ) p.1.vec) = p.1.vec
      rw [h₄, normScale_normScale (NNReal.coe_nonneg _) (h₁ p).2, ← norm_vec p.1, normScale_norm]
    right_inv := fun q => by
      have h₃ : c (c.symm (‖q.1.1‖₊, q.1.2)) = (‖q.1.1‖₊, q.1.2) := c.right_inv q.2
      have h₄ : (c (c.symm (‖q.1.1‖₊, q.1.2))).2 = q.1.2 := by rw [h₃]
      refine Subtype.ext (Prod.ext ?_ h₄)
      change normScale ((c (c.symm (‖q.1.1‖₊, q.1.2))).1 : ℝ)
        (normScale (φ (c.symm (‖q.1.1‖₊, q.1.2))) q.1.1) = q.1.1
      rw [h₃, normScale_normScale (hφ₀ _) (h₂ q).2, coe_nnNorm, normScale_norm]
    continuous_toFun := ((continuous_normScale
      (NNReal.continuous_coe.comp (continuous_fst.comp hc₁))
      (continuous_vec.comp continuous_subtype_val) (fun p => NNReal.coe_nonneg _)
        fun p => (h₁ p).1).prodMk (continuous_snd.comp hc₁)).subtype_mk h₆
    continuous_invFun := (continuous_mk (continuous_normScale (hφ.comp hc₂)
      (continuous_fst.comp continuous_subtype_val) (fun _ => hφ₀ _) fun q => (h₂ q).1) hc₂
        fun q => norm_normScale (hφ₀ _) (h₂ q).1).subtype_mk fun q => c.map_target q.2 }

theorem chartHomeomorph_smul (g : G) (p : chartSource ρ φ c) :
    letI := orthogonalProdMulAction ρ m
    chartHomeomorph ρ c hφ hφ₀ hc (g • p) = g • chartHomeomorph ρ c hφ hφ₀ hc p :=
  letI := orthogonalProdMulAction ρ m
  Subtype.ext (Prod.ext (orthogonalOp_normScale ρ g _ _).symm rfl)

end Chart

/-- `X` has charts to `[0, ∞) × ℝᵐ` at all points, in which the zeros of `φ` are the points with
first coordinate `0`. -/
def HasBoundaryCharts (φ : X → ℝ) (m : ℕ) : Prop :=
  ∀ x : X, ∃ c : OpenPartialHomeomorph X (ℝ≥0 × EuclideanSpace ℝ (Fin m)), x ∈ c.source ∧
    ∀ y ∈ c.source, (c y).1 = 0 ↔ φ y = 0

/-- A manifold with boundary the zero set of `φ` has such charts. -/
theorem hasBoundaryCharts_of_isManifoldWithBoundaryOfDim {m : ℕ}
    (hX : IsManifoldWithBoundaryOfDim X m) (hB : ∀ x, φ x = 0 ↔ x ∈ manifoldBoundary X m) :
    HasBoundaryCharts φ m := by
  have key : ∀ j, j = 0 + m → ∀ x, ∃ c : OpenPartialHomeomorph X (EuclideanHalfSpace (j + 1)),
      x ∈ c.source ∧ ∀ y ∈ c.source, (c y).1 0 = 0 ↔ φ y = 0 := by
    intro j hj x
    obtain rfl : j = m := hj.trans (zero_add m)
    obtain ⟨c, hc⟩ := isManifoldWithBoundaryOfDim_iff_forall_exists_chart.1 hX x
    exact ⟨c, hc, fun y hy => by rw [hB, mem_manifoldBoundary_iff_of_chart hX c hy]⟩
  intro x
  obtain ⟨c, hx, hc⟩ := key _ rfl x
  refine ⟨c.trans (halfLineProdHomeomorph m).symm.toOpenPartialHomeomorph, by simpa using hx,
    fun y hy => ?_⟩
  have hy' : y ∈ c.source := by simpa using hy
  rw [← hc y hy', ← NNReal.coe_eq_zero, ← halfLineProdHomeomorph_apply_zero]
  simp

section Smooth

variable [TopologicalSpace G] [CompactSpace G] {m : ℕ} (hφ : Continuous φ) (hφ₀ : ∀ x, 0 ≤ φ x)
  (hX : HasBoundaryCharts φ m)
include hφ hφ₀ hX

/-- **The action on the model is locally smooth.** -/
theorem isLocallySmooth (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hρ : Continuous ρ)
    [T2Space X] : IsLocallySmooth G (ComplementaryModel ρ φ) := by
  intro p
  let _ := orthogonalProdMulAction ρ m
  have := hG.isTopologicalGroup
  have : ContinuousSMul G (ComplementaryModel ρ φ) := continuousSMul hρ
  have : ContinuousSMul G (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) :=
    ⟨(((continuous_orthogonalOp ρ hρ).comp continuous_fst).clm_apply
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)⟩
  obtain ⟨c, hp, hc⟩ := hX p.base
  have h₁ := (isLocallySmooth_orthogonalProdMulAction ρ m hG hρ).subtype (chartTarget ρ c)
    (isOpen_chartTarget c)
  have h₂ : IsLocallySmooth G (chartSource ρ φ c) :=
    (isLocallySmooth_congr (chartHomeomorph ρ c hφ hφ₀ hc)
      (chartHomeomorph_smul c hφ hφ₀ hc)).2 h₁
  obtain ⟨S, hS⟩ := h₂ ⟨p, hp⟩
  exact ⟨_, hS.map (f := Subtype.val) (isOpen_chartSource c).isOpenEmbedding_subtypeVal
    fun _ _ => rfl⟩

omit [TopologicalSpace G] [CompactSpace G] in
/-- **The model is locally Euclidean.** -/
theorem isLocallyEuclideanAt (p : ComplementaryModel ρ φ) : IsLocallyEuclideanAt p (k + m) := by
  let _ := orthogonalProdMulAction ρ m
  obtain ⟨c, hp, hc⟩ := hX p.base
  let e := chartHomeomorph ρ c hφ hφ₀ hc
  have h₁ : IsLocallyEuclideanAt (e ⟨p, hp⟩ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m))
      (k + m) := by
    have := isLocallyEuclideanAt_of_chartedSpace
      (E := EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) (e ⟨p, hp⟩).1
    rwa [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at this
  have h₂ := (h₁.of_map (isOpen_chartTarget c).isOpenEmbedding_subtypeVal).map
    e.symm.isOpenEmbedding
  rw [e.symm_apply_apply] at h₂
  exact h₂.map (isOpen_chartSource c).isOpenEmbedding_subtypeVal

end Smooth

/-! ### Orbits and fixed points -/

section Orbits

variable (hρt : ∀ u v : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → ‖v‖ = 1 → ∃ g, orthogonalOp ρ g u = v)
include hρt

omit [TopologicalSpace X] in
/-- Points over the same point of `X` lie in the same orbit. -/
theorem exists_smul_eq {p q : ComplementaryModel ρ φ} (h : p.base = q.base) :
    ∃ g : G, g • p = q := by
  have hn : ‖p.vec‖ = ‖q.vec‖ := by rw [norm_vec, norm_vec, h]
  by_cases hp : p.vec = 0
  · have hq : q.vec = 0 := by rw [← norm_eq_zero, ← hn, hp, norm_zero]
    exact ⟨1, by rw [one_smul]; exact ext (hp.trans hq.symm) h⟩
  · have hq : q.vec ≠ 0 := by rwa [← norm_ne_zero_iff, ← hn, norm_ne_zero_iff]
    obtain ⟨g, hg⟩ := hρt (normScale 1 p.vec) (normScale 1 q.vec)
      (norm_normScale zero_le_one fun h => absurd h hp)
      (norm_normScale zero_le_one fun h => absurd h hq)
    refine ⟨g, ext ?_ h⟩
    have h₁ := congrArg (normScale ‖p.vec‖) hg
    rwa [← orthogonalOp_normScale, normScale_normScale zero_le_one fun h => absurd h one_ne_zero,
      normScale_normScale zero_le_one fun h => absurd h one_ne_zero, normScale_norm, hn,
      normScale_norm] at h₁

omit [TopologicalSpace X] in
/-- **The fixed points of the model** are the points with `w = 0`. -/
theorem mem_fixedPoints_iff {p : ComplementaryModel ρ φ} :
    p ∈ fixedPoints G (ComplementaryModel ρ φ) ↔ φ p.base = 0 := by
  rw [← vec_eq_zero_iff]
  constructor
  · intro hp
    obtain ⟨g, hg⟩ := exists_smul_eq hρt (p := p)
      (q := mk (-p.vec) p.base ((norm_neg _).trans p.norm_vec)) rfl
    rw [hp g] at hg
    have h₁ : p.vec = -p.vec := congrArg vec hg
    have h₂ : (2 : ℝ) • p.vec = 0 := by
      rw [two_smul]
      nth_rw 2 [h₁]
      exact add_neg_cancel _
    exact (smul_eq_zero.1 h₂).resolve_left two_ne_zero
  · intro hp g
    exact ext (by rw [vec_smul, hp, map_zero]) rfl

/-- **The fixed point set of the model** is `φ⁻¹(0)`. -/
def fixedPointsHomeomorph :
    {x : X // φ x = 0} ≃ₜ fixedPoints G (ComplementaryModel ρ φ) where
  toFun x := ⟨mk 0 x.1 (by rw [norm_zero, x.2]), (mem_fixedPoints_iff hρt).2 x.2⟩
  invFun p := ⟨p.1.base, (mem_fixedPoints_iff hρt).1 p.2⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (ext
    (vec_eq_zero_iff.2 ((mem_fixedPoints_iff hρt).1 p.2)).symm rfl)
  continuous_toFun := (continuous_mk continuous_const continuous_subtype_val
    fun x => by rw [norm_zero, x.2]).subtype_mk fun x => (mem_fixedPoints_iff hρt).2 x.2
  continuous_invFun := (continuous_base.comp continuous_subtype_val).subtype_mk
    fun p => (mem_fixedPoints_iff hρt).1 p.2

/-- **The nonfixed orbits of the model** are equivalent to the unit sphere of `ρ`. -/
theorem exists_orbit_homeomorph [TopologicalSpace G] [CompactSpace G] (hρ : Continuous ρ)
    {p : ComplementaryModel ρ φ} (hp : p ∉ fixedPoints G (ComplementaryModel ρ φ)) :
    ∃ e : orbit G p ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      ∀ (g : G) (y : orbit G p),
        (e (g • y) : EuclideanSpace ℝ (Fin k)) = orthogonalOp ρ g (e y) := by
  have : ContinuousSMul G (ComplementaryModel ρ φ) := continuousSMul hρ
  have hp₀ : φ p.base ≠ 0 := fun h => hp ((mem_fixedPoints_iff hρt).2 h)
  have hb : ∀ y : orbit G p, y.1.base = p.base := by
    rintro ⟨_, g, rfl⟩
    rfl
  have hv : ∀ y : orbit G p, y.1.vec ≠ 0 := fun y h => hp₀ (by
    rw [← hb y]
    exact vec_eq_zero_iff.1 h)
  have : CompactSpace (orbit G p) :=
    isCompact_iff_compactSpace.1 (isCompact_range (continuous_id.smul continuous_const))
  let f : orbit G p → Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := fun y =>
    ⟨normScale 1 y.1.vec, mem_sphere_zero_iff_norm.2
      (norm_normScale zero_le_one fun h => absurd h (hv y))⟩
  have hf : Continuous f := (continuous_normScale continuous_const
    (continuous_vec.comp continuous_subtype_val) (fun _ => zero_le_one)
    fun y h => absurd h (hv y)).subtype_mk _
  have hfr : ∀ y : orbit G p, normScale (φ p.base) (f y : EuclideanSpace ℝ (Fin k)) = y.1.vec := by
    intro y
    change normScale _ (normScale 1 _) = _
    rw [normScale_normScale zero_le_one fun h => absurd h one_ne_zero, ← hb y, ← norm_vec y.1,
      normScale_norm]
  have hbij : Function.Bijective f := by
    constructor
    · intro y z h
      refine Subtype.ext (ext ?_ ((hb y).trans (hb z).symm))
      rw [← hfr y, ← hfr z, h]
    · intro v
      have hv₁ : ‖(v : EuclideanSpace ℝ (Fin k))‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
      obtain ⟨g, hg⟩ := hρt (normScale 1 p.vec) v
        (norm_normScale zero_le_one fun h => absurd h (hv ⟨p, mem_orbit_self p⟩)) hv₁
      refine ⟨⟨g • p, g, rfl⟩, Subtype.ext ?_⟩
      change normScale 1 (orthogonalOp ρ g p.vec) = v
      rw [← orthogonalOp_normScale, hg]
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij), fun g y =>
    (orthogonalOp_normScale ρ g 1 y.1.vec).symm⟩

/-- **The orbit space of the model** is `X`, by `(w, x) ↦ x`, for compact `X`. -/
theorem exists_quotientHomeomorph [NeZero k] [CompactSpace X] [T2Space X] (hφ : Continuous φ)
    (hφ₀ : ∀ x, 0 ≤ φ x) :
    ∃ e : orbitRel.Quotient G (ComplementaryModel ρ φ) ≃ₜ X, ∀ p : ComplementaryModel ρ φ,
      e (Quotient.mk (orbitRel G _) p) = p.base := by
  have := compactSpace (ρ := ρ) hφ
  have : CompactSpace (orbitRel.Quotient G (ComplementaryModel ρ φ)) :=
    inferInstanceAs (CompactSpace (Quotient _))
  let f : orbitRel.Quotient G (ComplementaryModel ρ φ) → X := Quotient.lift base (by
    rintro _ q ⟨g, rfl⟩
    rfl)
  have hf : Continuous f := continuous_base.quotient_lift _
  have hbij : Function.Bijective f := by
    constructor
    · intro q r
      induction q using Quotient.inductionOn with | h p =>
      induction r using Quotient.inductionOn with | h p' =>
      intro h
      obtain ⟨g, hg⟩ := exists_smul_eq hρt (p := p') (q := p) (Eq.symm h)
      exact Quotient.sound ⟨g, hg⟩
    · intro x
      refine ⟨Quotient.mk (orbitRel G _) (mk (EuclideanSpace.single 0 (φ x)) x ?_), rfl⟩
      rw [PiLp.norm_single, Real.norm_of_nonneg (hφ₀ x)]
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij), fun _ => rfl⟩

end Orbits

end ComplementaryModel

end TopComb
