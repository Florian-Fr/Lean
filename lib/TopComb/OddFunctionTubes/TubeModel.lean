module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.Hadamard
public import TopComb.OddFunctionTubes.SubsetConstructions

/-!
# Odd functions near their critical points on the fixed set

Let `σ` be an isometric linear involution of a Euclidean space `V`, `R` a smooth map near a set `Y`
with `R ∘ R = R` and `R ∘ σ = σ ∘ R`, for example the retraction of a tube of an invariant
submanifold `W = {R(v) = v}`, and let `g` be a smooth function on `V` with `g ∘ σ = -g`, and
`g ∘ R = g` near `Y`. The set `Y` consists of the points `y ∈ W` with `σ(y) = y` and `dg_y = 0`. The
Hessian of `g` at `y ∈ Y` is not degenerate in the direction of `ν_y`, the `(-1)`-eigenspace of `σ`
in `T_y W` (`TopComb.OddFunctionTubes.TubeModel`). This is transversality of the section `dg|ν` of
the dual of the normal bundle `ν` of the fixed set of `W`.

* `TopComb.OddFunctionTubes.TubeModel.normalProj`: the orthogonal projection onto `ν_y`;
* `TopComb.OddFunctionTubes.TubeModel.exists_isSubsetParam`: `Y` has smooth parametrizations;
* `TopComb.OddFunctionTubes.TubeModel.finrank_eq`: `dim Y + 2 dim ν_y = dim W`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module

open scoped ContDiff InnerProductSpace

namespace TopComb.OddFunctionTubes

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Gradients -/

variable (V) in
/-- The vector that represents a linear form. -/
def sharp : (V →L[ℝ] ℝ) →L[ℝ] V :=
  ∑ i, (ContinuousLinearMap.apply ℝ ℝ (stdOrthonormalBasis ℝ V i)).smulRight
    (stdOrthonormalBasis ℝ V i)

theorem inner_sharp (l : V →L[ℝ] ℝ) (v : V) : ⟪sharp V l, v⟫_ℝ = l v := by
  have h1 : sharp V l = ∑ i, l (stdOrthonormalBasis ℝ V i) • stdOrthonormalBasis ℝ V i := by
    simp [sharp]
  have h2 := congrArg l ((stdOrthonormalBasis ℝ V).sum_repr v)
  rw [h1, sum_inner, ← h2, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, map_smul, smul_eq_mul, mul_comm, OrthonormalBasis.repr_apply_apply]

theorem sharp_eq_zero_iff {l : V →L[ℝ] ℝ} : sharp V l = 0 ↔ l = 0 := by
  refine ⟨fun h => ContinuousLinearMap.ext fun v => ?_, fun h => by rw [h, map_zero]⟩
  rw [← inner_sharp, h, inner_zero_left]
  rfl

/-- The Hessian of `g` as an operator. -/
def hess (g : V → ℝ) (v : V) : V →L[ℝ] V := (sharp V).comp (fderiv ℝ (fderiv ℝ g) v)

theorem inner_hess (g : V → ℝ) (v a b : V) :
    ⟪hess g v a, b⟫_ℝ = fderiv ℝ (fderiv ℝ g) v a b := inner_sharp _ _

omit [FiniteDimensional ℝ V] in
theorem contDiff_fderiv {g : V → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fderiv ℝ g) :=
  hg.fderiv_right (by simp)

theorem contDiff_hess {g : V → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (hess g) :=
  contDiff_const.clm_comp ((contDiff_fderiv hg).fderiv_right (by simp))

theorem inner_hess_comm {g : V → ℝ} (hg : ContDiff ℝ ∞ g) (v a b : V) :
    ⟪hess g v a, b⟫_ℝ = ⟪a, hess g v b⟫_ℝ := by
  rw [inner_hess, real_inner_comm, inner_hess]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq a b

omit [FiniteDimensional ℝ V] in
theorem eq_zero_of_eq_neg {a : V} (h : a = -a) : a = 0 := by
  have h1 : (2 : ℝ) • a = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel a
  exact (smul_eq_zero.1 h1).resolve_left two_ne_zero

/-! ### The model -/

/-- **Odd functions near their critical points on the fixed set**, in a tube of an invariant
submanifold `W = {R(v) = v}` of a Euclidean space `V` with the isometric involution `σ`. -/
structure TubeModel (σ : V →L[ℝ] V) (R : V → V) (g : V → ℝ) (Y : Set V) : Prop where
  invol : ∀ v, σ (σ v) = v
  isometry : ∀ a b, ⟪σ a, σ b⟫_ℝ = ⟪a, b⟫_ℝ
  isCompact : IsCompact Y
  contDiffAt_retr : ∀ y ∈ Y, ∀ᶠ v in 𝓝 y, ContDiffAt ℝ ∞ R v
  retr_retr : ∀ y ∈ Y, ∀ᶠ v in 𝓝 y, R (R v) = R v
  retr_invol : ∀ y ∈ Y, ∀ᶠ v in 𝓝 y, R (σ v) = σ (R v)
  symm : ∀ y ∈ Y, ∀ᶠ v in 𝓝 y, R v = v → ∀ a b,
    ⟪fderiv ℝ R v a, b⟫_ℝ = ⟪a, fderiv ℝ R v b⟫_ℝ
  contDiff : ContDiff ℝ ∞ g
  odd : ∀ v, g (σ v) = -g v
  retr : ∀ y ∈ Y, ∀ᶠ v in 𝓝 y, g (R v) = g v
  mem_iff : ∀ y ∈ Y, ∀ᶠ v in 𝓝 y, v ∈ Y ↔ R v = v ∧ σ v = v ∧ fderiv ℝ g v = 0
  nondegenerate : ∀ y ∈ Y, ∀ a, fderiv ℝ R y a = a → σ a = -a →
    fderiv ℝ (fderiv ℝ g) y a = 0 → a = 0

/-- The projection `dR_v ∘ (1 - σ) / 2`. -/
def normalProj (σ : V →L[ℝ] V) (R : V → V) (v : V) : V →L[ℝ] V :=
  (1 / 2 : ℝ) • (fderiv ℝ R v).comp (.id ℝ V - σ)

omit [FiniteDimensional ℝ V] in
theorem normalProj_apply (σ : V →L[ℝ] V) (R : V → V) (v a : V) :
    normalProj σ R v a = (1 / 2 : ℝ) • (fderiv ℝ R v a - fderiv ℝ R v (σ a)) := by
  simp [normalProj]

omit [FiniteDimensional ℝ V] in
theorem contDiffAt_normalProj (σ : V →L[ℝ] V) {R : V → V} {v : V} (hR : ContDiffAt ℝ ∞ R v) :
    ContDiffAt ℝ ∞ (normalProj σ R) v :=
  ((hR.fderiv_right (by simp)).clm_comp contDiffAt_const).const_smul _

namespace TubeModel

variable {σ : V →L[ℝ] V} {R : V → V} {g : V → ℝ} {Y : Set V}

section

variable (M : TubeModel σ R g Y)

include M

omit [FiniteDimensional ℝ V] in
theorem inner_invol (a b : V) : ⟪σ a, b⟫_ℝ = ⟪a, σ b⟫_ℝ := by
  rw [← M.isometry a (σ b), M.invol]

omit [FiniteDimensional ℝ V] in
theorem retr_eq {y : V} (hy : y ∈ Y) : R y = y := ((M.mem_iff y hy).self_of_nhds.1 hy).1

omit [FiniteDimensional ℝ V] in
theorem invol_eq {y : V} (hy : y ∈ Y) : σ y = y := ((M.mem_iff y hy).self_of_nhds.1 hy).2.1

omit [FiniteDimensional ℝ V] in
theorem fderiv_eq_zero {y : V} (hy : y ∈ Y) : fderiv ℝ g y = 0 :=
  ((M.mem_iff y hy).self_of_nhds.1 hy).2.2

omit [FiniteDimensional ℝ V] in
theorem contDiffAt {y : V} (hy : y ∈ Y) : ContDiffAt ℝ ∞ R y :=
  (M.contDiffAt_retr y hy).self_of_nhds

omit [FiniteDimensional ℝ V] in
/-- `dR` is idempotent at the points of `W` near `Y`. -/
theorem eventually_fderiv_idem {y : V} (hy : y ∈ Y) : ∀ᶠ v in 𝓝 y, R v = v → ∀ a,
    fderiv ℝ R v (fderiv ℝ R v a) = fderiv ℝ R v a := by
  filter_upwards [M.contDiffAt_retr y hy, (M.retr_retr y hy).eventually_nhds] with v h1 h2 h3
  exact fderiv_idempotent (h1.differentiableAt (by simp)) h3 h2

omit [FiniteDimensional ℝ V] in
/-- `dR` commutes with `σ` at the points of `W^σ` near `Y`. -/
theorem eventually_fderiv_invol {y : V} (hy : y ∈ Y) : ∀ᶠ v in 𝓝 y, σ v = v → ∀ a,
    fderiv ℝ R v (σ a) = σ (fderiv ℝ R v a) := by
  filter_upwards [M.contDiffAt_retr y hy, (M.retr_invol y hy).eventually_nhds] with v h1 h2 h3 a
  have h4 := (h1.differentiableAt (by simp)).hasFDerivAt
  have h5 : HasFDerivAt R (fderiv ℝ R v) (σ v) := by rwa [h3]
  exact DFunLike.congr_fun ((h5.comp v σ.hasFDerivAt).unique
    ((σ.hasFDerivAt.comp v h4).congr_of_eventuallyEq h2)) a

omit [FiniteDimensional ℝ V] in
/-- The projection `P_v`, `v ∈ W^σ` near `Y`: it is idempotent, and its image is the
`(-1)`-eigenspace of `σ` in the tangent space of `W`. -/
theorem eventually_normalProj {y : V} (hy : y ∈ Y) : ∀ᶠ v in 𝓝 y, R v = v → σ v = v →
    (∀ a, normalProj σ R v (normalProj σ R v a) = normalProj σ R v a) ∧
      ∀ a, normalProj σ R v a = a ↔ fderiv ℝ R v a = a ∧ σ a = -a := by
  filter_upwards [M.eventually_fderiv_idem hy, M.eventually_fderiv_invol hy] with v h1 h2 h3 h4
  replace h1 := h1 h3
  replace h2 := h2 h4
  have h5 : ∀ a, fderiv ℝ R v a = a → σ a = -a → normalProj σ R v a = a := fun a h6 h7 => by
    rw [normalProj_apply, h2, h6, h7]
    module
  have h6 : ∀ a, fderiv ℝ R v (normalProj σ R v a) = normalProj σ R v a := fun a => by
    rw [normalProj_apply, map_smul, map_sub, h1, h1]
  have h7 : ∀ a, σ (normalProj σ R v a) = -normalProj σ R v a := fun a => by
    rw [normalProj_apply, map_smul, map_sub, ← h2, ← h2, M.invol]
    module
  exact ⟨fun a => h5 _ (h6 a) (h7 a), fun a => ⟨fun h => h ▸ ⟨h6 a, h7 a⟩, fun h => h5 a h.1 h.2⟩⟩

omit [FiniteDimensional ℝ V] in
theorem normalProj_idem {y : V} (hy : y ∈ Y) (a : V) :
    normalProj σ R y (normalProj σ R y a) = normalProj σ R y a :=
  ((M.eventually_normalProj hy).self_of_nhds (M.retr_eq hy) (M.invol_eq hy)).1 a

omit [FiniteDimensional ℝ V] in
theorem normalProj_eq_iff {y : V} (hy : y ∈ Y) {a : V} :
    normalProj σ R y a = a ↔ fderiv ℝ R y a = a ∧ σ a = -a :=
  ((M.eventually_normalProj hy).self_of_nhds (M.retr_eq hy) (M.invol_eq hy)).2 a

omit [FiniteDimensional ℝ V] in
/-- `P_v` is self-adjoint. -/
theorem inner_normalProj {y : V} (hy : y ∈ Y) (a b : V) :
    ⟪normalProj σ R y a, b⟫_ℝ = ⟪a, normalProj σ R y b⟫_ℝ := by
  have h1 := (M.eventually_fderiv_invol hy).self_of_nhds (M.invol_eq hy)
  have h2 := (M.symm y hy).self_of_nhds (M.retr_eq hy)
  rw [normalProj_apply, normalProj_apply, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, h2, h2, M.inner_invol, h1]

/-! ### The derivatives of the odd function -/

omit [FiniteDimensional ℝ V] in
theorem fderiv_invol (v a : V) : fderiv ℝ g (σ v) (σ a) = -fderiv ℝ g v a := by
  have h1 := (M.contDiff.differentiable (by simp) (σ v)).hasFDerivAt.comp v σ.hasFDerivAt
  have h2 := (M.contDiff.differentiable (by simp) v).hasFDerivAt.neg
  exact DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq (.of_forall M.odd))) a

omit [FiniteDimensional ℝ V] in
theorem hessian_invol {v : V} (hv : σ v = v) (a b : V) :
    fderiv ℝ (fderiv ℝ g) v (σ a) (σ b) = -fderiv ℝ (fderiv ℝ g) v a b := by
  have hd := (contDiff_fderiv M.contDiff).differentiable (by simp)
  have h1 : HasFDerivAt (fun w => fderiv ℝ g (σ w) (σ b))
      ((ContinuousLinearMap.apply ℝ ℝ (σ b)).comp ((fderiv ℝ (fderiv ℝ g) v).comp σ)) v := by
    refine (ContinuousLinearMap.apply ℝ ℝ (σ b)).hasFDerivAt.comp v (HasFDerivAt.comp v ?_
      σ.hasFDerivAt)
    rw [hv]
    exact (hd v).hasFDerivAt
  have h2 : HasFDerivAt (fun w => -fderiv ℝ g w b)
      (-((ContinuousLinearMap.apply ℝ ℝ b).comp (fderiv ℝ (fderiv ℝ g) v))) v :=
    ((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp v (hd v).hasFDerivAt).neg
  exact DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq
    (.of_forall fun w => M.fderiv_invol w b))) a

theorem invol_hess {v : V} (hv : σ v = v) (a : V) : σ (hess g v a) = -hess g v (σ a) := by
  refine ext_inner_right ℝ fun b => ?_
  rw [M.inner_invol, inner_neg_left, inner_hess, inner_hess, ← M.hessian_invol hv, M.invol]

omit [FiniteDimensional ℝ V] in
/-- The differential of `g` at the points of `W` near `Y`. -/
theorem eventually_fderiv_retr {y : V} (hy : y ∈ Y) : ∀ᶠ v in 𝓝 y, ∀ a,
    fderiv ℝ g (R v) (fderiv ℝ R v a) = fderiv ℝ g v a := by
  filter_upwards [M.contDiffAt_retr y hy, (M.retr y hy).eventually_nhds] with v h1 h2 a
  have h3 := (M.contDiff.differentiable (by simp) (R v)).hasFDerivAt.comp v
    (h1.differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (h3.unique ((M.contDiff.differentiable (by simp)
    v).hasFDerivAt.congr_of_eventuallyEq h2)) a

omit [FiniteDimensional ℝ V] in
/-- The Hessian of `g` at a critical point is a form on the tangent space of `W`. -/
theorem hessian_retr {y : V} (hy : y ∈ Y) (a b : V) :
    fderiv ℝ (fderiv ℝ g) y (fderiv ℝ R y a) (fderiv ℝ R y b) = fderiv ℝ (fderiv ℝ g) y a b := by
  have hd := (contDiff_fderiv M.contDiff).differentiable (by simp)
  have hR := M.contDiffAt hy
  have h1 : HasFDerivAt (fun v => fderiv ℝ g (R v))
      ((fderiv ℝ (fderiv ℝ g) y).comp (fderiv ℝ R y)) y := by
    refine HasFDerivAt.comp y ?_ (hR.differentiableAt (by simp)).hasFDerivAt
    rw [M.retr_eq hy]
    exact (hd y).hasFDerivAt
  have h2 : HasFDerivAt (fun v => fderiv ℝ R v b)
      ((ContinuousLinearMap.apply ℝ V b).comp (fderiv ℝ (fderiv ℝ R) y)) y :=
    (ContinuousLinearMap.apply ℝ V b).hasFDerivAt.comp y
      ((hR.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h3 := h1.clm_apply h2
  have h4 : HasFDerivAt (fun v => fderiv ℝ g v b)
      ((ContinuousLinearMap.apply ℝ ℝ b).comp (fderiv ℝ (fderiv ℝ g) y)) y :=
    (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp y (hd y).hasFDerivAt
  have h5 := DFunLike.congr_fun (h3.unique (h4.congr_of_eventuallyEq
    ((M.eventually_fderiv_retr hy).mono fun v hv => hv b))) a
  have h6 : fderiv ℝ g (R y) = 0 := by rw [M.retr_eq hy, M.fderiv_eq_zero hy]
  simpa [h6] using h5

theorem hess_retr {y : V} (hy : y ∈ Y) (a : V) : hess g y (fderiv ℝ R y a) = hess g y a := by
  have h1 := (M.eventually_fderiv_idem hy).self_of_nhds (M.retr_eq hy)
  refine ext_inner_right ℝ fun b => ?_
  rw [inner_hess, inner_hess, ← M.hessian_retr hy, h1, M.hessian_retr hy]

theorem retr_hess {y : V} (hy : y ∈ Y) (a : V) : fderiv ℝ R y (hess g y a) = hess g y a := by
  refine ext_inner_right ℝ fun b => ?_
  rw [(M.symm y hy).self_of_nhds (M.retr_eq hy), inner_hess_comm M.contDiff, M.hess_retr hy,
    inner_hess_comm M.contDiff]

/-- **Transversality**: the Hessian is injective on `ν_y`. -/
theorem eq_zero_of_hess {y : V} (hy : y ∈ Y) {a : V} (ha : normalProj σ R y a = a)
    (h : hess g y a = 0) : a = 0 := by
  obtain ⟨h1, h2⟩ := (M.normalProj_eq_iff hy).1 ha
  exact M.nondegenerate y hy a h1 h2 (sharp_eq_zero_iff.1 h)

/-- The square of the Hessian is injective on `ν_y`. -/
theorem eq_zero_of_hess_hess {y : V} (hy : y ∈ Y) {a : V} (ha : normalProj σ R y a = a)
    (h : ⟪hess g y (hess g y a), a⟫_ℝ = 0) : a = 0 := by
  rw [inner_hess_comm M.contDiff] at h
  exact M.eq_zero_of_hess hy ha (inner_self_eq_zero.1 h)

theorem normalProj_hess {y : V} (hy : y ∈ Y) {a : V} (ha : σ a = a) :
    normalProj σ R y (hess g y a) = hess g y a :=
  (M.normalProj_eq_iff hy).2 ⟨M.retr_hess hy a, by rw [M.invol_hess (M.invol_eq hy), ha]⟩

theorem invol_hess_of_mem {y : V} (hy : y ∈ Y) {a : V} (ha : normalProj σ R y a = a) :
    σ (hess g y a) = hess g y a := by
  rw [M.invol_hess (M.invol_eq hy), ((M.normalProj_eq_iff hy).1 ha).2, map_neg, neg_neg]

/-! ### Smooth parametrizations of `Y` -/

omit [FiniteDimensional ℝ V] in
theorem invol_average (v : V) : σ ((1 / 2 : ℝ) • (v + σ v)) = (1 / 2 : ℝ) • (v + σ v) := by
  rw [map_smul, map_add, M.invol, add_comm]

end

/-- The map `v ↦ R((v + σ v) / 2)`. -/
def fixedRetr (σ : V →L[ℝ] V) (R : V → V) (v : V) : V := R ((1 / 2 : ℝ) • (v + σ v))

variable (M : TubeModel σ R g Y)

include M

omit [FiniteDimensional ℝ V] in
theorem tendsto_average {y : V} (hy : y ∈ Y) :
    Tendsto (fun v => (1 / 2 : ℝ) • (v + σ v)) (𝓝 y) (𝓝 y) := by
  have h1 : Continuous fun v => (1 / 2 : ℝ) • (v + σ v) := by fun_prop
  have h2 := h1.tendsto y
  have h3 : (1 / 2 : ℝ) • (y + σ y) = y := by rw [M.invol_eq hy]; module
  rwa [h3] at h2

omit [FiniteDimensional ℝ V] in
theorem fixedVectors_fixedRetr {y : V} (hy : y ∈ Y) {a : V} :
    a ∈ fixedVectors (fderiv ℝ (fixedRetr σ R) y) ↔ fderiv ℝ R y a = a ∧ σ a = a := by
  have h1 : HasFDerivAt (fun v => (1 / 2 : ℝ) • (v + σ v)) ((1 / 2 : ℝ) • (.id ℝ V + σ)) y :=
    ((hasFDerivAt_id y).add σ.hasFDerivAt).const_smul _
  have h2 : (1 / 2 : ℝ) • (y + σ y) = y := by rw [M.invol_eq hy]; module
  have h3 : HasFDerivAt R (fderiv ℝ R y) ((1 / 2 : ℝ) • (y + σ y)) := by
    rw [h2]
    exact ((M.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  have h4 : fderiv ℝ (fixedRetr σ R) y = _ := (h3.comp y h1).fderiv
  have h5 : fderiv ℝ (fixedRetr σ R) y a = fderiv ℝ R y ((1 / 2 : ℝ) • (a + σ a)) := by
    rw [h4]
    rfl
  have h6 := (M.eventually_fderiv_invol hy).self_of_nhds (M.invol_eq hy)
  rw [mem_fixedVectors, h5]
  constructor
  · intro h
    have h7 : σ a = a := by
      conv_lhs => rw [← h, ← h6, M.invol_average]
      exact h
    refine ⟨?_, h7⟩
    rwa [h7, show (1 / 2 : ℝ) • (a + a) = a by module] at h
  · rintro ⟨h7, h8⟩
    rwa [h8, show (1 / 2 : ℝ) • (a + a) = a by module]

/-- The set `W^σ` has smooth parametrizations near the points of `Y`. -/
theorem exists_isSubsetParam_fixed {y : V} (hy : y ∈ Y) :
    ∃ P : OpenPartialHomeomorph (fixedVectors (fderiv ℝ (fixedRetr σ R) y))
        {v : V | R v = v ∧ σ v = v},
      IsSubsetParam {v : V | R v = v ∧ σ v = v} y P ∧
      ∀ a, fderiv ℝ (fun t => (P t : V)) 0 a = a := by
  have hc := M.tendsto_average hy
  have h0 : fixedRetr σ R y = y := by
    rw [fixedRetr, M.invol_eq hy, show (1 / 2 : ℝ) • (y + y) = y by module, M.retr_eq hy]
  have h1 : ∀ᶠ v in 𝓝 y, σ (fixedRetr σ R v) = fixedRetr σ R v :=
    (hc.eventually (M.retr_invol y hy)).mono fun v hv => by
      rw [fixedRetr, ← hv, M.invol_average]
  have h2 : ∀ᶠ v in 𝓝 y, R (fixedRetr σ R v) = fixedRetr σ R v :=
    hc.eventually (M.retr_retr y hy)
  have h3 : ∀ {v : V}, σ v = v → fixedRetr σ R v = R v := fun {v} hv => by
    rw [fixedRetr, hv, show (1 / 2 : ℝ) • (v + v) = v by module]
  refine exists_isSubsetParam_retract ?_ h0 ?_ ?_
  · refine (hc.eventually (M.contDiffAt_retr y hy)).mono fun v hv => ?_
    exact ContDiffAt.comp v hv
      ((contDiff_id.add σ.contDiff).const_smul (1 / 2 : ℝ)).contDiffAt
  · filter_upwards [h1, h2] with v h4 h5
    rw [h3 h4, h5]
  · filter_upwards [h1, h2] with v h4 h5
    constructor
    · rintro ⟨h6, h7⟩
      rw [h3 h7, h6]
    · intro h6
      rw [h6] at h4 h5
      exact ⟨h5, h4⟩

/-- The function `P_y grad g`, with values in `ν_y`. -/
def normalGrad {y : V} (hy : y ∈ Y) (v : V) : fixedVectors (normalProj σ R y) :=
  toFixedVectors (normalProj σ R y) (M.normalProj_idem hy) (sharp V (fderiv ℝ g v))

theorem contDiff_normalGrad {y : V} (hy : y ∈ Y) : ContDiff ℝ ∞ (M.normalGrad hy) :=
  (ContinuousLinearMap.contDiff _).comp ((sharp V).contDiff.comp (contDiff_fderiv M.contDiff))

theorem fderiv_normalGrad {y : V} (hy : y ∈ Y) (a : V) :
    (fderiv ℝ (M.normalGrad hy) y a : V) = normalProj σ R y (hess g y a) := by
  have h1 := ((contDiff_fderiv M.contDiff).differentiable (by simp) y).hasFDerivAt
  have h2 : HasFDerivAt (M.normalGrad hy) _ y :=
    (toFixedVectors (normalProj σ R y) (M.normalProj_idem hy)).hasFDerivAt.comp y
      ((sharp V).hasFDerivAt.comp y h1)
  rw [h2.fderiv]
  rfl

/-- Near `y ∈ Y` the set `Y` is the set of the zeros of `P_y grad g` in `W^σ`. -/
theorem eventually_mem_iff {y : V} (hy : y ∈ Y) : ∀ᶠ v in 𝓝 y,
    v ∈ Y ↔ v ∈ {v : V | R v = v ∧ σ v = v} ∧ M.normalGrad hy v = 0 := by
  have h1 : ∀ᶠ v in 𝓝 y, ‖normalProj σ R v - normalProj σ R y‖ < 1 := by
    have h2 : ContinuousAt (fun v => ‖normalProj σ R v - normalProj σ R y‖) y :=
      ((contDiffAt_normalProj σ (M.contDiffAt hy)).continuousAt.sub continuousAt_const).norm
    refine h2.eventually_lt continuousAt_const ?_
    rw [sub_self, norm_zero]
    exact one_pos
  filter_upwards [h1, M.mem_iff y hy, M.eventually_normalProj hy, M.eventually_fderiv_retr hy,
    M.symm y hy] with v h2 h3 h4 h5 hsymm
  rw [h3]
  constructor
  · rintro ⟨h6, h7, h8⟩
    refine ⟨⟨h6, h7⟩, ?_⟩
    rw [normalGrad, h8, map_zero, map_zero]
  · rintro ⟨⟨h6, h7⟩, h8⟩
    refine ⟨h6, h7, ?_⟩
    let u := sharp V (fderiv ℝ g v)
    have h9 : fderiv ℝ R v u = u := ext_inner_right ℝ fun b => by
      rw [hsymm h6, inner_sharp, inner_sharp, ← h5 b, h6]
    have h10 : σ u = -u := ext_inner_right ℝ fun b => by
      have h11 := M.fderiv_invol v b
      rw [h7] at h11
      rw [M.inner_invol, inner_neg_left, inner_sharp, inner_sharp, h11]
    have h12 : normalProj σ R v u = u := ((h4 h6 h7).2 u).2 ⟨h9, h10⟩
    have h13 : normalProj σ R y u = 0 := congrArg Subtype.val h8
    have h14 : ‖u‖ ≤ ‖normalProj σ R v - normalProj σ R y‖ * ‖u‖ := by
      refine le_trans (le_of_eq ?_) (ContinuousLinearMap.le_opNorm _ _)
      rw [_root_.sub_apply, h12, h13, sub_zero]
    have h15 : u = 0 := by
      by_contra h16
      have h17 := norm_pos_iff.2 h16
      nlinarith
    exact sharp_eq_zero_iff.1 h15

/-- **Smooth parametrizations of `Y`.** They have values in `W^σ`, the tangent space of `Y` at `y`
consists of fixed vectors of `σ` in the kernel of the Hessian, and
`dim Y + 2 dim ν_y = dim W`. -/
theorem exists_isSubsetParam {y : V} (hy : y ∈ Y) :
    ∃ (T : Submodule ℝ (fixedVectors (fderiv ℝ (fixedRetr σ R) y)))
      (P : OpenPartialHomeomorph T Y), IsSubsetParam Y y P ∧
      (∀ a, fderiv ℝ (fun t => (P t : V)) 0 a = (a.1 : V)) ∧
      (∀ a : T, hess g y (a.1 : V) = 0) ∧
      finrank ℝ T + 2 * finrank ℝ (fixedVectors (normalProj σ R y)) =
        finrank ℝ (fixedVectors (fderiv ℝ R y)) := by
  obtain ⟨P, hP, hPd⟩ := M.exists_isSubsetParam_fixed hy
  let F := fixedVectors (fderiv ℝ (fixedRetr σ R) y)
  let N := fixedVectors (normalProj σ R y)
  let D := (fderiv ℝ (M.normalGrad hy) y).comp (fderiv ℝ (fun t => (P t : V)) 0)
  have hF : ∀ a : F, fderiv ℝ R y a = a ∧ σ a = a := fun a => (M.fixedVectors_fixedRetr hy).1 a.2
  have hD : ∀ a : F, (D a : V) = hess g y a := fun a => by
    change (fderiv ℝ (M.normalGrad hy) y (fderiv ℝ (fun t => (P t : V)) 0 a) : V) = _
    rw [hPd, M.fderiv_normalGrad hy, M.normalProj_hess hy (hF a).2]
  have hs : Function.Surjective D := by
    have h1 : (LinearMap.range (D : F →ₗ[ℝ] N))ᗮ = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun c hc => ?_
      have h2 : hess g y c ∈ F := (M.fixedVectors_fixedRetr hy).2
        ⟨M.retr_hess hy _, M.invol_hess_of_mem hy c.2⟩
      have h3 := (Submodule.mem_orthogonal _ _).1 hc (D ⟨_, h2⟩) ⟨_, rfl⟩
      rw [Submodule.coe_inner, hD] at h3
      exact Subtype.ext (M.eq_zero_of_hess_hess hy c.2 h3)
    exact LinearMap.range_eq_top.1 (Submodule.orthogonal_eq_bot_iff.1 h1)
  have h0 : M.normalGrad hy y = 0 := by rw [normalGrad, M.fderiv_eq_zero hy, map_zero, map_zero]
  obtain ⟨P', hP', hPd'⟩ := hP.exists_zeroSet
    (.of_forall fun v => (M.contDiff_normalGrad hy).contDiffAt) h0 hs (M.eventually_mem_iff hy)
  refine ⟨_, P', hP', fun a => ?_, fun a => ?_, ?_⟩
  · rw [hPd']
    exact hPd a
  · exact (hD a).symm.trans (congrArg Subtype.val a.2)
  · have h1 := (D : F →ₗ[ℝ] N).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hs, finrank_top] at h1
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq F N
    have h3 : F ⊓ N = ⊥ := (Submodule.eq_bot_iff _).2 fun a ha => by
      have h4 := ((M.normalProj_eq_iff hy).1 ha.2).2
      rw [(hF ⟨a, ha.1⟩).2] at h4
      exact eq_zero_of_eq_neg h4
    have h4 : F ⊔ N = fixedVectors (fderiv ℝ R y) := by
      refine le_antisymm (sup_le (fun a ha => (hF ⟨a, ha⟩).1)
        fun a ha => ((M.normalProj_eq_iff hy).1 ha).1) fun a ha => ?_
      have h5 : fderiv ℝ R y a = a := ha
      have h6 := (M.eventually_fderiv_invol hy).self_of_nhds (M.invol_eq hy) a
      have h7 : a = (1 / 2 : ℝ) • (a + σ a) + (1 / 2 : ℝ) • (a - σ a) := by module
      rw [h7]
      refine Submodule.add_mem_sup ((M.fixedVectors_fixedRetr hy).2 ⟨?_, M.invol_average a⟩)
        ((M.normalProj_eq_iff hy).2 ⟨?_, ?_⟩)
      · rw [map_smul, map_add, h6, h5]
      · rw [map_smul, map_sub, h6, h5]
      · rw [map_smul, map_sub, M.invol]
        module
    rw [h3, h4, finrank_bot, add_zero] at h2
    change finrank ℝ N + finrank ℝ (LinearMap.ker (D : F →ₗ[ℝ] N)) = finrank ℝ F at h1
    change finrank ℝ (LinearMap.ker (D : F →ₗ[ℝ] N)) + 2 * finrank ℝ N = _
    omega

end TubeModel

end TopComb.OddFunctionTubes
