module

public import TopComb.TransformationGroups.NonprincipalTube.Displacement
public import TopComb.TransformationGroups.NonprincipalTube.SymbolBounds
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Data.Finset.Fold

/-!
# The product of the displacements and its normalized gradient

Let `R : W → N` be a smooth equivariant retraction in an orthogonal representation of a finite
group (`InvariantRetraction`), and let `J` be a finite set of group elements. The function

  `f(z) = ∏_{g ∈ J} ‖g R(z) - R(z)‖²` (`displacementProd`)

is smooth on `W` and vanishes where an element of `J` fixes `R(z)`. Off the zero set its
logarithmic derivative is `logForm`. The field `eulerField` is the gradient of `log f`, projected by
`DR` and divided by the square of its length. On `N` it is the gradient of `log f` divided by the
square of its length for the metric on `N` whose cometric is `ξ ↦ ‖DR* ξ‖²`; the derivative of
`log f` along it is `1`.

With the smallest displacement `a` as weight the field has order one near the zero set, with all its
iterated derivatives along itself (`InvariantRetraction.weightedBound_iterField`). The lower bound
for the gradient is `InvariantRetraction.exists_le_norm_logForm`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric
open scoped ContDiff RealInnerProductSpace

namespace TopComb.NonprincipalTube

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : G →* (V ≃L[ℝ] V)) (R : V → V) (J : Finset G)

/-- The displacement of `R z` by the group element `g`. -/
def disp (g : G) (z : V) : V := ρ g (R z) - R z

/-- The product of the squared displacements. -/
def displacementProd (z : V) : ℝ := ∏ g ∈ J, ‖disp ρ R g z‖ ^ 2

/-- The logarithmic derivative of the product of the squared displacements. -/
def logForm (z : V) : V →L[ℝ] ℝ :=
  ∑ g ∈ J, (‖disp ρ R g z‖ ^ 2)⁻¹ • ((2 : ℝ) • (innerSL ℝ (disp ρ R g z)).comp
    (fderiv ℝ (disp ρ R g) z))

/-- The smallest displacement, cut off at `1`. -/
def leastDisp (z : V) : ℝ := J.fold min 1 fun g => ‖disp ρ R g z‖

theorem displacementProd_nonneg (z : V) : 0 ≤ displacementProd ρ R J z :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

theorem displacementProd_eq_zero_iff (z : V) :
    displacementProd ρ R J z = 0 ↔ ∃ g ∈ J, ρ g (R z) = R z := by
  simp [displacementProd, Finset.prod_eq_zero_iff, disp, sub_eq_zero]

theorem displacementProd_pos_iff (z : V) :
    0 < displacementProd ρ R J z ↔ ∀ g ∈ J, disp ρ R g z ≠ 0 := by
  rw [(displacementProd_nonneg ρ R J z).lt_iff_ne', ne_eq, displacementProd_eq_zero_iff]
  push Not
  simp [disp, sub_eq_zero]

theorem leastDisp_le_one (z : V) : leastDisp ρ R J z ≤ 1 :=
  Finset.fold_min_le _ |>.mpr (Or.inl le_rfl)

theorem leastDisp_le {g : G} (hg : g ∈ J) (z : V) : leastDisp ρ R J z ≤ ‖disp ρ R g z‖ :=
  Finset.fold_min_le _ |>.mpr (Or.inr ⟨g, hg, le_rfl⟩)

theorem leastDisp_nonneg (z : V) : 0 ≤ leastDisp ρ R J z :=
  Finset.le_fold_min _ |>.mpr ⟨zero_le_one, fun _ _ => norm_nonneg _⟩

theorem leastDisp_pos {z : V} (hz : ∀ g ∈ J, disp ρ R g z ≠ 0) : 0 < leastDisp ρ R J z :=
  Finset.lt_fold_min _ |>.mpr ⟨one_pos, fun g hg => norm_pos_iff.mpr (hz g hg)⟩

/-- A smallest displacement below `1` is attained. -/
theorem exists_eq_leastDisp {z : V} (hz : leastDisp ρ R J z < 1) :
    ∃ g ∈ J, ‖disp ρ R g z‖ = leastDisp ρ R J z := by
  by_contra! h
  refine lt_irrefl (leastDisp ρ R J z) ?_
  exact Finset.lt_fold_min _ |>.mpr ⟨hz, fun g hg => (leastDisp_le ρ R J hg z).lt_of_ne' (h g hg)⟩

/-- A power of the smallest displacement is at most the product. -/
theorem leastDisp_pow_le (z : V) :
    leastDisp ρ R J z ^ (2 * J.card + 2) ≤ displacementProd ρ R J z := by
  have h0 := leastDisp_nonneg ρ R J z
  refine (pow_le_pow_of_le_one h0 (leastDisp_le_one ρ R J z) (Nat.le_add_right _ 2)).trans ?_
  rw [pow_mul, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun g hg => ?_
  exact pow_le_pow_left₀ h0 (leastDisp_le ρ R J hg z) 2

variable {ρ R J}

/-- Conjugation by an element that normalizes `J` permutes the displacements. -/
theorem disp_conj (n g : G) {z : V} (hn : R (ρ n z) = ρ n (R z)) :
    disp ρ R (n * g * n⁻¹) (ρ n z) = ρ n (disp ρ R g z) := by
  have h1 : ρ (n * g * n⁻¹) (ρ n (R z)) = ρ n (ρ g (R z)) := by
    change (ρ (n * g * n⁻¹) * ρ n) (R z) = (ρ n * ρ g) (R z)
    rw [← map_mul, ← map_mul, inv_mul_cancel_right]
  rw [disp, disp, hn, h1, map_sub]

theorem sum_conj {M : Type*} [AddCommMonoid M] {n : G} (hn : ∀ g, g ∈ J ↔ n * g * n⁻¹ ∈ J)
    (u : G → M) : ∑ g ∈ J, u (n * g * n⁻¹) = ∑ g ∈ J, u g :=
  Finset.sum_equiv (MulAut.conj n).toEquiv (by simpa using hn) fun g _ => by simp

theorem prod_conj {M : Type*} [CommMonoid M] {n : G} (hn : ∀ g, g ∈ J ↔ n * g * n⁻¹ ∈ J)
    (u : G → M) : ∏ g ∈ J, u (n * g * n⁻¹) = ∏ g ∈ J, u g :=
  Finset.prod_equiv (MulAut.conj n).toEquiv (by simpa using hn) fun g _ => by simp

variable (ρ R J) [FiniteDimensional ℝ V]

/-- The Riesz isomorphism of a real space as a linear map. -/
def rieszMap (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    (V →L[ℝ] ℝ) →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (InnerProductSpace.toDual ℝ V).symm u
      map_add' := fun u v => map_add _ u v
      map_smul' := fun r u => by simp }

/-- The gradient of the logarithm of the product of the squared displacements. -/
def logGrad (z : V) : V := (InnerProductSpace.toDual ℝ V).symm (logForm ρ R J z)

/-- The projected gradient of `log f`, divided by the square of the length of the gradient. -/
def eulerField (z : V) : V :=
  (‖logGrad ρ R J z‖ ^ 2)⁻¹ • fderiv ℝ R z (logGrad ρ R J z)

/-- The iterated derivatives of the identity along the field. -/
def iterField : ℕ → V → V
  | 0 => id
  | j + 1 => fun z => fderiv ℝ (iterField j) z (eulerField ρ R J z)

/-- The points of `W` where the product is positive. -/
def positiveSet (W : Set V) : Set V := {z ∈ W | 0 < displacementProd ρ R J z}

/-- The points of `W` where the product is positive and its derivative is not zero. -/
def regularSet (W : Set V) : Set V := {z ∈ positiveSet ρ R J W | logForm ρ R J z ≠ 0}

variable {ρ R J}

theorem inner_logGrad (z v : V) : ⟪logGrad ρ R J z, v⟫ = logForm ρ R J z v := by
  rw [logGrad, InnerProductSpace.toDual_symm_apply]

theorem norm_logGrad (z : V) : ‖logGrad ρ R J z‖ = ‖logForm ρ R J z‖ := by
  rw [logGrad, LinearIsometryEquiv.norm_map]

theorem iterField_one : iterField ρ R J 1 = eulerField ρ R J := by
  funext z
  change fderiv ℝ id z _ = _
  rw [fderiv_id]
  rfl

namespace InvariantRetraction

variable {N W : Set V} (h : InvariantRetraction ρ N W R)

include h

omit [FiniteDimensional ℝ V] in
theorem contDiffOn_disp (g : G) : ContDiffOn ℝ ∞ (disp ρ R g) W :=
  ((ρ g).contDiff.comp_contDiffOn h.smooth).sub h.smooth

omit [FiniteDimensional ℝ V] in
theorem contDiffOn_displacementProd : ContDiffOn ℝ ∞ (displacementProd ρ R J) W :=
  contDiffOn_prod fun g _ => (h.contDiffOn_disp g).norm_sq ℝ

omit [FiniteDimensional ℝ V] in
theorem fderiv_disp (g : G) {z : V} (hz : z ∈ W) (v : V) :
    fderiv ℝ (disp ρ R g) z v = ρ g (fderiv ℝ R z v) - fderiv ℝ R z v := by
  have h1 := (h.differentiableAt hz).hasFDerivAt
  have h2 : HasFDerivAt (disp ρ R g)
      (((ρ g : V →L[ℝ] V).comp (fderiv ℝ R z)) - fderiv ℝ R z) z :=
    ((ρ g).hasFDerivAt.comp z h1).sub h1
  rw [h2.fderiv]
  rfl

omit [FiniteDimensional ℝ V] in
theorem isOpen_positiveSet : IsOpen (positiveSet ρ R J W) :=
  (h.contDiffOn_displacementProd (J := J)).continuousOn.isOpen_inter_preimage h.isOpen isOpen_Ioi

omit h [FiniteDimensional ℝ V] in
theorem disp_ne_zero {z : V} (hz : z ∈ positiveSet ρ R J W) {g : G} (hg : g ∈ J) :
    disp ρ R g z ≠ 0 := (displacementProd_pos_iff ρ R J z).mp hz.2 g hg

omit [FiniteDimensional ℝ V] in
theorem hasFDerivAt_displacementProd {z : V} (hz : z ∈ positiveSet ρ R J W) :
    HasFDerivAt (displacementProd ρ R J) (displacementProd ρ R J z • logForm ρ R J z) z := by
  classical
  have h1 : ∀ g ∈ J, HasFDerivAt (fun w => ‖disp ρ R g w‖ ^ 2)
      ((2 : ℝ) • (innerSL ℝ (disp ρ R g z)).comp (fderiv ℝ (disp ρ R g) z)) z := fun g _ => by
    have h2 := (((h.contDiffOn_disp g).contDiffAt (h.isOpen.mem_nhds hz.1)).differentiableAt
      (by simp)).hasFDerivAt.norm_sq
    refine h2.congr_fderiv ?_
    ext v
    simp [two_mul]
  refine (HasFDerivAt.finsetProd h1).congr_fderiv ?_
  rw [logForm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  have h3 : ‖disp ρ R g z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (disp_ne_zero hz hg))
  rw [displacementProd, ← Finset.mul_prod_erase J _ hg, mul_comm, mul_smul,
    smul_inv_smul₀ h3]

omit [FiniteDimensional ℝ V] in
theorem contDiffOn_logForm : ContDiffOn ℝ ∞ (logForm ρ R J) (positiveSet ρ R J W) := by
  have h0 : positiveSet ρ R J W ⊆ W := fun _ hz => hz.1
  refine ContDiffOn.sum fun g hg => ?_
  have h1 := h.contDiffOn_disp g
  refine ContDiffOn.smul (((h1.norm_sq ℝ).mono h0).inv fun z hz =>
    pow_ne_zero _ (norm_ne_zero_iff.mpr (disp_ne_zero hz hg))) (ContDiffOn.const_smul (2 : ℝ) ?_)
  exact (((innerSL ℝ (E := V)).contDiff.comp_contDiffOn h1).clm_comp
    (h1.fderiv_of_isOpen h.isOpen (by simp))).mono h0

theorem contDiffOn_logGrad : ContDiffOn ℝ ∞ (logGrad ρ R J) (positiveSet ρ R J W) :=
  (rieszMap V).contDiff.comp_contDiffOn h.contDiffOn_logForm

omit [FiniteDimensional ℝ V] in
theorem isOpen_regularSet : IsOpen (regularSet ρ R J W) :=
  h.contDiffOn_logForm.continuousOn.isOpen_inter_preimage h.isOpen_positiveSet
    isOpen_compl_singleton

theorem contDiffOn_eulerField : ContDiffOn ℝ ∞ (eulerField ρ R J) (regularSet ρ R J W) := by
  have h1 := h.contDiffOn_logGrad.mono fun z (hz : z ∈ regularSet ρ R J W) => hz.1
  refine ContDiffOn.smul ((h1.norm_sq ℝ).inv fun z hz => ?_) (ContDiffOn.clm_apply ?_ h1)
  · rw [norm_logGrad]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hz.2)
  · exact (h.smooth.fderiv_of_isOpen h.isOpen (by simp)).mono fun z hz => hz.1.1

theorem contDiffOn_iterField (j : ℕ) :
    ContDiffOn ℝ ∞ (iterField ρ R J j) (regularSet ρ R J W) := by
  induction j with
  | zero => exact contDiffOn_id
  | succ j ih =>
    exact (ih.fderiv_of_isOpen h.isOpen_regularSet (by simp)).clm_apply h.contDiffOn_eulerField

/-! ### Values on the base -/

omit [FiniteDimensional ℝ V] in
theorem disp_of_mem (g : G) {z : V} (hz : z ∈ N) : disp ρ R g z = ρ g z - z := by
  rw [disp, h.fixed z hz]

omit [FiniteDimensional ℝ V] in
/-- On `N` the differential of the retraction is a projection. -/
theorem fderiv_fderiv {z : V} (hz : z ∈ N) (v : V) :
    fderiv ℝ R z (fderiv ℝ R z v) = fderiv ℝ R z v := by
  have hzW := h.subset hz
  have h1 : (fun w => R (R w)) =ᶠ[𝓝 z] R := by
    filter_upwards [h.isOpen.mem_nhds hzW] with w hw using h.fixed _ (h.mapsTo hw)
  have h2 : HasFDerivAt R (fderiv ℝ R z) (R z) := by
    rw [h.fixed z hz]
    exact (h.differentiableAt hzW).hasFDerivAt
  have h3 := (h2.comp z (h.differentiableAt hzW).hasFDerivAt).fderiv
  have h4 := h1.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (R ∘ R) z = _ at h4
  rw [h3] at h4
  exact DFunLike.congr_fun h4 v

omit [FiniteDimensional ℝ V] in
theorem logForm_fderiv {z : V} (hz : z ∈ N) (v : V) :
    logForm ρ R J z (fderiv ℝ R z v) = logForm ρ R J z v := by
  have hzW := h.subset hz
  simp only [logForm, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [h.fderiv_disp g hzW, h.fderiv_disp g hzW, h.fderiv_fderiv hz]

/-- On `N` the derivative of the logarithm of the product along the field is `1`. -/
theorem logForm_eulerField {z : V} (hz : z ∈ N) (h0 : logForm ρ R J z ≠ 0) :
    logForm ρ R J z (eulerField ρ R J z) = 1 := by
  rw [eulerField, map_smul, h.logForm_fderiv hz, ← inner_logGrad, real_inner_self_eq_norm_sq,
    smul_eq_mul, norm_logGrad]
  exact inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr h0))

theorem fderiv_eulerField {z : V} (hz : z ∈ N) :
    fderiv ℝ R z (eulerField ρ R J z) = eulerField ρ R J z := by
  rw [eulerField, map_smul, h.fderiv_fderiv hz]

/-! ### Equivariance -/

omit [FiniteDimensional ℝ V] in
theorem displacementProd_conj {n : G} (hn : ∀ g, g ∈ J ↔ n * g * n⁻¹ ∈ J) {z : V}
    (hz : z ∈ W) : displacementProd ρ R J (ρ n z) = displacementProd ρ R J z := by
  rw [displacementProd, ← prod_conj hn]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [disp_conj n g (h.equivariant n z hz), h.norm_map]

omit [FiniteDimensional ℝ V] in
theorem inner_map_map (g : G) (v w : V) : ⟪ρ g v, ρ g w⟫ = ⟪v, w⟫ :=
  LinearIsometry.inner_map_map (⟨(ρ g).toLinearEquiv.toLinearMap, h.norm_map g⟩ : V →ₗᵢ[ℝ] V) v w

omit [FiniteDimensional ℝ V] in
theorem logForm_conj {n : G} (hn : ∀ g, g ∈ J ↔ n * g * n⁻¹ ∈ J) {z : V} (hz : z ∈ W)
    (v : V) : logForm ρ R J (ρ n z) (ρ n v) = logForm ρ R J z v := by
  simp only [logForm, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply]
  rw [← sum_conj hn]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h1 : ρ (n * g * n⁻¹) (ρ n (fderiv ℝ R z v)) = ρ n (ρ g (fderiv ℝ R z v)) := by
    change (ρ (n * g * n⁻¹) * ρ n) _ = (ρ n * ρ g) _
    rw [← map_mul, ← map_mul, inv_mul_cancel_right]
  rw [disp_conj n g (h.equivariant n z hz), h.norm_map, h.fderiv_disp _ (h.smul_mem n z hz),
    h.fderiv_equivariant n hz, h1, ← map_sub, h.inner_map_map, h.fderiv_disp g hz]

theorem logGrad_conj {n : G} (hn : ∀ g, g ∈ J ↔ n * g * n⁻¹ ∈ J) {z : V} (hz : z ∈ W) :
    logGrad ρ R J (ρ n z) = ρ n (logGrad ρ R J z) := by
  refine ext_inner_right ℝ fun v => ?_
  obtain ⟨w, rfl⟩ := (ρ n).surjective v
  rw [inner_logGrad, h.logForm_conj hn hz, h.inner_map_map, inner_logGrad]

theorem eulerField_conj {n : G} (hn : ∀ g, g ∈ J ↔ n * g * n⁻¹ ∈ J) {z : V} (hz : z ∈ W) :
    eulerField ρ R J (ρ n z) = ρ n (eulerField ρ R J z) := by
  rw [eulerField, h.logGrad_conj hn hz, h.norm_map, h.fderiv_equivariant n hz, ← map_smul]
  rfl

/-! ### Estimates near the zero set -/

/-- **Lower bound for the gradient.** Near the zero set of the product, at the points of `N` fixed
by `H`, the logarithmic derivative is at least a multiple of the inverse of the smallest
displacement. In particular it does not vanish. -/
theorem exists_le_norm_logForm [Finite G] (H : Subgroup G) (J : Finset G) :
    ∃ a₀ > 0, ∃ c > 0, ∀ y ∈ N, (∀ k ∈ H, ρ k y = y) → 0 < displacementProd ρ R J y →
      leastDisp ρ R J y ≤ a₀ → c * (leastDisp ρ R J y)⁻¹ ≤ ‖logForm ρ R J y‖ := by
  obtain ⟨a₀, ha₀, C, hC, hdir⟩ := h.exists_direction H J
  refine ⟨min a₀ (1 / 2), lt_min ha₀ one_half_pos, C⁻¹, inv_pos.mpr hC, ?_⟩
  intro y hy hyH hpos hle
  have hne := (displacementProd_pos_iff ρ R J y).mp hpos
  have ha := leastDisp_pos ρ R J hne
  obtain ⟨g, hg, hga⟩ := exists_eq_leastDisp ρ R J
    ((hle.trans (min_le_right _ _)).trans_lt one_half_lt_one)
  obtain ⟨v, hv, hsum⟩ := hdir y hy hyH _ ha (hle.trans (min_le_left _ _))
    (fun g hg => by
      rw [← h.disp_of_mem g hy]
      exact leastDisp_le ρ R J hg y) ⟨g, hg, by rw [← h.disp_of_mem g hy, hga]⟩
  have h1 : 1 ≤ logForm ρ R J y v := by
    refine hsum.trans_eq ?_
    simp only [logForm, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, h.fderiv_disp _ (h.subset hy), h.disp_of_mem _ hy]
  have h2 : 1 ≤ ‖logForm ρ R J y‖ * (C * leastDisp ρ R J y) :=
    (h1.trans (le_abs_self _)).trans (((logForm ρ R J y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
  rw [← mul_inv, inv_le_iff_one_le_mul₀ (by positivity)]
  exact h2

omit [FiniteDimensional ℝ V] in
/-- The logarithmic derivative has order `-1` for the smallest displacement as weight. -/
theorem weightedBound_logForm (n : ℕ) :
    WeightedBound (N ∩ positiveSet ρ R J W) (leastDisp ρ R J) n (-1) (logForm ρ R J) := by
  set S := N ∩ positiveSet ρ R J W with hS
  have hS0 : S ⊆ positiveSet ρ R J W := inter_subset_right
  have hΩ := h.isOpen_positiveSet (J := J)
  have hW : positiveSet ρ R J W ⊆ W := fun _ hz => hz.1
  have hN : S ⊆ N := inter_subset_left
  have ha : ∀ z ∈ S, 0 < leastDisp ρ R J z := fun z hz =>
    leastDisp_pos ρ R J fun g hg => disp_ne_zero hz.2 hg
  have h4 : ∀ g ∈ J, ContDiffOn ℝ ∞ (fun z => (‖disp ρ R g z‖ ^ 2)⁻¹) (positiveSet ρ R J W) :=
    fun g hg => (((h.contDiffOn_disp g).norm_sq ℝ).mono hW).inv fun z hz =>
      pow_ne_zero _ (norm_ne_zero_iff.mpr (disp_ne_zero hz hg))
  have h5 : ∀ g, ContDiffOn ℝ ∞ (fun z => (2 : ℝ) • (innerSL ℝ (disp ρ R g z)).comp
      (fderiv ℝ (disp ρ R g) z)) W := fun g => ContDiffOn.const_smul (2 : ℝ)
    (((innerSL ℝ (E := V)).contDiff.comp_contDiffOn (h.contDiffOn_disp g)).clm_comp
      ((h.contDiffOn_disp g).fderiv_of_isOpen h.isOpen (by simp)))
  refine WeightedBound.sum (fun g hg => ?_) hΩ hS0 fun g hg => (h4 g hg).smul ((h5 g).mono hW)
  set b : V → ℝ := fun z => ‖disp ρ R g z‖ with hb
  have hb0 : ∀ z ∈ S, 0 < b z := fun z hz => norm_pos_iff.mpr (disp_ne_zero hz.2 hg)
  have hd := h.contDiffOn_disp g
  have hd' := hd.fderiv_of_isOpen (m := ∞) h.isOpen (by simp)
  obtain ⟨A, hA⟩ := h.isCompact.exists_bound_of_continuousOn (hd.continuousOn.mono h.subset)
  -- orders for the single displacement as weight
  have h1 : ∀ m, WeightedBound S b m 1 (disp ρ R g) := fun m =>
    weightedBound_one_of_contDiffOn h.isOpen hd h.isCompact h.subset hN hb0
      (fun z hz => hA z (hN hz)) zero_le_one fun z _ => (one_mul _).ge
  have h2 : WeightedBound S b n 0 (fderiv ℝ (disp ρ R g)) := (h1 (n + 1)).fderiv
  have h3 : WeightedBound S b n 2 (fun z => ‖disp ρ R g z‖ ^ 2) := by
    have h6 := (h1 n).bilinear (innerSL ℝ) (h1 n) h.isOpen (hS0.trans hW) hd hd hb0
    refine h6.congr h.isOpen (hS0.trans hW) fun z _ => ?_
    exact (real_inner_self_eq_norm_sq _).symm
  have h6 : WeightedBound S b n (-2) (fun z => (‖disp ρ R g z‖ ^ 2)⁻¹) :=
    WeightedBound.inv hΩ hS0 ((hd.norm_sq ℝ).mono hW)
      (fun z hz => pow_ne_zero _ (norm_ne_zero_iff.mpr (disp_ne_zero hz hg))) hb0 one_pos
      (fun z _ => by rw [one_mul, abs_of_nonneg (sq_nonneg _)]; exact le_rfl) h3
  have h7 : WeightedBound S b n (1 + 0) (fun z => (innerSL ℝ (disp ρ R g z)).comp
      (fderiv ℝ (disp ρ R g) z)) :=
    ((h1 n).clm_comp (innerSL ℝ) h.isOpen (hS0.trans hW) hd).bilinear
      (ContinuousLinearMap.compL ℝ V V ℝ) h2 h.isOpen (hS0.trans hW)
      ((innerSL ℝ (E := V)).contDiff.comp_contDiffOn hd) hd' hb0
  have h8 := h7.clm_comp ((2 : ℝ) • ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)) h.isOpen
    (hS0.trans hW) (((innerSL ℝ (E := V)).contDiff.comp_contDiffOn hd).clm_comp hd')
  have h9 := h6.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) h8 hΩ hS0 (h4 g hg) ((h5 g).mono hW) hb0
  rw [show (-2 : ℤ) + (1 + 0) = -1 by norm_num] at h9
  exact h9.mono_weight (by norm_num) ha fun z _ => leastDisp_le ρ R J hg z

/-- **The order of the field.** On a set where the lower bound for the gradient holds, the
derivatives of order `k` of the field are bounded by multiples of the `(1 - k)`-th power of the
smallest displacement, and the same holds for the iterated derivatives of the identity along the
field. -/
theorem weightedBound_iterField {S : Set V} (hSN : S ⊆ N) (hS : S ⊆ regularSet ρ R J W)
    {c : ℝ} (hc : 0 < c) (hle : ∀ y ∈ S, c * (leastDisp ρ R J y)⁻¹ ≤ ‖logForm ρ R J y‖)
    (j : ℕ) : ∀ n, WeightedBound S (leastDisp ρ R J) n 1 (iterField ρ R J (j + 1)) := by
  have hΩ := h.isOpen_regularSet (J := J)
  have hS0 : S ⊆ N ∩ positiveSet ρ R J W := fun z hz => ⟨hSN hz, (hS hz).1⟩
  have ha : ∀ z ∈ S, 0 < leastDisp ρ R J z := fun z hz =>
    leastDisp_pos ρ R J fun g hg => disp_ne_zero (hS hz).1 hg
  have hgr := h.contDiffOn_logGrad.mono fun z (hz : z ∈ regularSet ρ R J W) => hz.1
  have hR := (h.smooth.fderiv_of_isOpen (m := ∞) h.isOpen (by simp)).mono
    fun z (hz : z ∈ regularSet ρ R J W) => hz.1.1
  have hne : ∀ z ∈ regularSet ρ R J W, ‖logGrad ρ R J z‖ ^ 2 ≠ 0 := fun z hz => by
    rw [norm_logGrad]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hz.2)
  have h1 : ∀ n, WeightedBound S (leastDisp ρ R J) n (-1) (logGrad ρ R J) := fun n => by
    have h2 : WeightedBound S (leastDisp ρ R J) n (-1) (logForm ρ R J) := fun k hk => by
      obtain ⟨C, hC, h3⟩ := h.weightedBound_logForm (J := J) n k hk
      exact ⟨C, hC, fun z hz => h3 z (hS0 hz)⟩
    exact h2.clm_comp (rieszMap V) hΩ hS (h.contDiffOn_logForm.mono fun z hz => hz.1)
  have h2 : ∀ n, WeightedBound S (leastDisp ρ R J) n (-2) (fun z => ‖logGrad ρ R J z‖ ^ 2) :=
    fun n => ((h1 n).bilinear (innerSL ℝ) (h1 n) hΩ hS hgr hgr ha).congr hΩ hS fun z _ =>
      (real_inner_self_eq_norm_sq _).symm
  have h3 : ∀ n, WeightedBound S (leastDisp ρ R J) n 2 (fun z => (‖logGrad ρ R J z‖ ^ 2)⁻¹) :=
    fun n => WeightedBound.inv (d := -2) hΩ hS (hgr.norm_sq ℝ) hne ha (pow_pos hc 2)
      (fun z hz => by
        rw [norm_logGrad, abs_of_nonneg (sq_nonneg _), zpow_neg]
        have h4 := pow_le_pow_left₀ (mul_nonneg hc.le (inv_nonneg.mpr (ha z hz).le)) (hle z hz) 2
        rw [mul_pow, inv_pow] at h4
        exact_mod_cast h4) (h2 n)
  have h4 : ∀ n, WeightedBound S (leastDisp ρ R J) n 0 (fderiv ℝ R) := fun n =>
    weightedBound_of_contDiffOn h.isOpen (h.smooth.fderiv_of_isOpen (m := ∞) h.isOpen (by simp))
      h.isCompact h.subset hSN ha fun z _ => leastDisp_le_one ρ R J z
  have h5 : ∀ n, WeightedBound S (leastDisp ρ R J) n 1 (eulerField ρ R J) := fun n =>
    (h3 n).bilinear (ContinuousLinearMap.lsmul ℝ ℝ)
      ((h4 n).bilinear (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) (h1 n) hΩ hS hR hgr ha) hΩ hS
      ((hgr.norm_sq ℝ).inv hne) (hR.clm_apply hgr) ha
  induction j with
  | zero => rwa [zero_add, iterField_one]
  | succ j ih =>
    intro n
    have h6 := h.contDiffOn_iterField (J := J) (j + 1)
    exact (ih (n + 1)).fderiv.bilinear (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) (h5 n) hΩ hS
      (h6.fderiv_of_isOpen hΩ (by simp)) h.contDiffOn_eulerField ha

end InvariantRetraction

end TopComb.NonprincipalTube
