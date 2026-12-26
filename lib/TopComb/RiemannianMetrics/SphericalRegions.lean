module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Regions of a sphere are not isometric to planar regions

An elementary proof that no region of a sphere in the three-dimensional Euclidean space is isometric
to a region of the plane. If `X` and `Y` are the coordinate vectors of a parametrization `r` of a
region of the sphere of radius `R` by a planar region that preserves the metric, then `X_y = Y_x`
vanishes and `X_x = Y_y = - r / R²`, whereas the derivative of `⟪X_x, Y⟫ = 0` in the direction of
`y` gives `⟪X_x, Y_y⟫ = 0`.

## Main results

* `not_forall_inner_fderiv_eq_of_norm_eq`: a map into a sphere and a map into the plane do not
  induce the same Riemannian metric.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Exercise 5.1.11.
-/

public section

open Filter Metric Set
open scoped ContDiff Topology

namespace TopComb.RiemannianMetrics

section Calculus

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]

/-- The mixed second derivatives agree. -/
private theorem fderiv_fderiv_apply_comm [NormedSpace ℝ V] {f : P → V} {x : P}
    (hf : ContDiffAt ℝ 2 f x) (a b : P) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y a) x b = fderiv ℝ (fun y ↦ fderiv ℝ f y b) x a := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 (c : P) : fderiv ℝ (fun y ↦ fderiv ℝ f y c) x = (fderiv ℝ (fderiv ℝ f) x).flip c := by
    ext d
    rw [fderiv_clm_apply h1 (differentiableAt_const c)]
    simp
  rw [h2, h2, ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
  exact (hf.isSymmSndFDerivAt (by simp)) b a

variable [InnerProductSpace ℝ V]

/-- The product rule for two vector fields with a constant scalar product. -/
private theorem inner_fderiv_add_inner_fderiv {f g : P → V} {x : P} {c : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h : ∀ᶠ y in 𝓝 x, (inner ℝ (f y) (g y) : ℝ) = c) (a : P) :
    (inner ℝ (f x) (fderiv ℝ g x a) : ℝ) + inner ℝ (fderiv ℝ f x a) (g x) = 0 := by
  rw [← fderiv_inner_apply ℝ hf hg a, Filter.EventuallyEq.fderiv_eq (f := fun _ : P ↦ c) h]
  simp

end Calculus

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- In dimension three, a vector orthogonal to `X` and `Y` is a multiple of the normal `N`. -/
private theorem inner_eq_of_orthogonal (hdim : Module.finrank ℝ V = 3) {X Y N u : V}
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hXY : (inner ℝ X Y : ℝ) = 0) (hNX : (inner ℝ N X : ℝ) = 0)
    (hNY : (inner ℝ N Y : ℝ) = 0) (huX : (inner ℝ u X : ℝ) = 0) (huY : (inner ℝ u Y : ℝ) = 0)
    (hN : N ≠ 0) (w : V) :
    ‖N‖ ^ 2 * (inner ℝ u w : ℝ) = inner ℝ u N * inner ℝ N w := by
  have hN' : ‖N‖ ≠ 0 := norm_ne_zero_iff.2 hN
  have hon : Orthonormal ℝ ![X, Y, ‖N‖⁻¹ • N] := by
    have h1 : (inner ℝ Y X : ℝ) = 0 := by rw [real_inner_comm, hXY]
    have h2 : (inner ℝ X N : ℝ) = 0 := by rw [real_inner_comm, hNX]
    have h3 : (inner ℝ Y N : ℝ) = 0 := by rw [real_inner_comm, hNY]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simp [hX, hY, norm_smul, hN']
    · fin_cases i <;> fin_cases j <;>
        simp_all [real_inner_smul_left, real_inner_smul_right]
  let b := basisOfOrthonormalOfCardEqFinrank hon (by rw [Fintype.card_fin, hdim])
  have hb : ⇑b = ![X, Y, ‖N‖⁻¹ • N] := coe_basisOfOrthonormalOfCardEqFinrank hon _
  let e : OrthonormalBasis (Fin 3) ℝ V := b.toOrthonormalBasis (by rw [hb]; exact hon)
  have he : ⇑e = ![X, Y, ‖N‖⁻¹ • N] := by rw [Module.Basis.coe_toOrthonormalBasis, hb]
  have h := e.sum_inner_mul_inner u w
  rw [Fin.sum_univ_three, he] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, huX, huY, zero_mul, zero_add, real_inner_smul_left,
    real_inner_smul_right] at h
  rw [← h]
  field_simp

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- No map from an open set of a Euclidean space of dimension at least two into a sphere of the
three-dimensional Euclidean space preserves the scalar products of tangent vectors. -/
private theorem false_of_inner_fderiv_eq (hdim : Module.finrank ℝ V = 3) {ρ : P → V} {W : Set P}
    (hW : IsOpen W) (hρ : ContDiffOn ℝ 3 ρ W) {p e₁ e₂ : P} (hp : p ∈ W) (h1 : ‖e₁‖ = 1)
    (h2 : ‖e₂‖ = 1) (h12 : (inner ℝ e₁ e₂ : ℝ) = 0) {R : ℝ} (hR : ∀ x ∈ W, ‖ρ x‖ = R)
    (h : ∀ x ∈ W, ∀ a b, (inner ℝ (fderiv ℝ ρ x a) (fderiv ℝ ρ x b) : ℝ) = inner ℝ a b) :
    False := by
  have hev (x : P) (hx : x ∈ W) : ∀ᶠ y in 𝓝 x, y ∈ W := hW.mem_nhds hx
  have hρ3 (x : P) (hx : x ∈ W) : ContDiffAt ℝ 3 ρ x := hρ.contDiffAt (hW.mem_nhds hx)
  have hρ1 (x : P) (hx : x ∈ W) : DifferentiableAt ℝ ρ x :=
    (hρ3 x hx).differentiableAt (by norm_num)
  -- the coordinate vectors
  let D (a x : P) : V := fderiv ℝ ρ x a
  have hD (a x : P) (hx : x ∈ W) : ContDiffAt ℝ 2 (D a) x :=
    ((hρ3 x hx).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hD1 (a x : P) (hx : x ∈ W) : DifferentiableAt ℝ (D a) x :=
    (hD a x hx).differentiableAt two_ne_zero
  have hDD (a b x : P) (hx : x ∈ W) : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (D a) y b) x :=
    (((hD a x hx).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have hsymm (a b x : P) (hx : x ∈ W) : fderiv ℝ (D a) x b = fderiv ℝ (D b) x a :=
    fderiv_fderiv_apply_comm ((hρ3 x hx).of_le (by norm_num)) a b
  -- the products of the first and second derivatives
  have hin (a b c x : P) (hx : x ∈ W) :
      (inner ℝ (D a x) (fderiv ℝ (D b) x c) : ℝ) + inner ℝ (fderiv ℝ (D a) x c) (D b x) = 0 :=
    inner_fderiv_add_inner_fderiv (hD1 a x hx) (hD1 b x hx)
      ((hev x hx).mono fun y hy ↦ h y hy a b) c
  have hzero (a b c x : P) (hx : x ∈ W) : (inner ℝ (fderiv ℝ (D a) x b) (D c x) : ℝ) = 0 := by
    have e1 := hin a b c x hx
    have e2 := hin b c a x hx
    have e3 := hin c a b x hx
    rw [hsymm b c x hx, real_inner_comm] at e1
    rw [hsymm c a x hx, real_inner_comm] at e2
    rw [hsymm a b x hx, real_inner_comm] at e3
    rw [hsymm a b x hx]
    linarith
  have hnorm (a x : P) (hx : x ∈ W) : (inner ℝ (ρ x) (D a x) : ℝ) = 0 := by
    have := inner_fderiv_add_inner_fderiv (hρ1 x hx) (hρ1 x hx) (c := R ^ 2)
      ((hev x hx).mono fun y hy ↦ by rw [real_inner_self_eq_norm_sq, hR y hy]) a
    rw [real_inner_comm (ρ x)] at this
    change (inner ℝ (ρ x) (fderiv ℝ ρ x a) : ℝ) = 0
    linarith
  have hsecond (a b x : P) (hx : x ∈ W) :
      (inner ℝ (fderiv ℝ (D a) x b) (ρ x) : ℝ) = -inner ℝ a b := by
    have := inner_fderiv_add_inner_fderiv (hρ1 x hx) (hD1 a x hx)
      ((hev x hx).mono fun y hy ↦ hnorm a y hy) b
    rw [real_inner_comm]
    have e1 : (inner ℝ (fderiv ℝ ρ x b) (D a x) : ℝ) = inner ℝ a b := by
      rw [real_inner_comm]; exact h x hx a b
    linarith
  have hDn (a x : P) (hx : x ∈ W) (ha : ‖a‖ = 1) : ‖D a x‖ = 1 := by
    have := h x hx a a
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha] at this
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 this
  have hρ0 (x : P) (hx : x ∈ W) : ρ x ≠ 0 := fun h0 ↦ by
    have := hsecond e₁ e₁ x hx
    rw [h0, inner_zero_right, real_inner_self_eq_norm_sq, h1] at this
    norm_num at this
  -- all second derivatives are normal
  have key (a b x : P) (hx : x ∈ W) (w : V) : ‖ρ x‖ ^ 2 * (inner ℝ (fderiv ℝ (D a) x b) w : ℝ) =
      -inner ℝ a b * inner ℝ (ρ x) w := by
    rw [inner_eq_of_orthogonal hdim (hDn e₁ x hx h1) (hDn e₂ x hx h2)
      ((h x hx e₁ e₂).trans h12) (hnorm e₁ x hx) (hnorm e₂ x hx) (hzero a b e₁ x hx)
      (hzero a b e₂ x hx) (hρ0 x hx) w, hsecond a b x hx]
  -- the mixed derivative of `X = D e₁` vanishes
  have hmixed (x : P) (hx : x ∈ W) : fderiv ℝ (D e₁) x e₂ = 0 := by
    have := key e₁ e₂ x hx (fderiv ℝ (D e₁) x e₂)
    rw [h12, neg_zero, zero_mul, real_inner_self_eq_norm_sq] at this
    simpa [hρ0 x hx] using this
  have hthird : fderiv ℝ (fun y ↦ fderiv ℝ (D e₁) y e₁) p e₂ = 0 := by
    rw [fderiv_fderiv_apply_comm (hD e₁ p hp),
      Filter.EventuallyEq.fderiv_eq (f := fun _ ↦ (0 : V)) ((hev p hp).mono hmixed)]
    simp
  -- the derivative of `⟪X_x, Y⟫ = 0` in the direction of `y`
  have h3 := inner_fderiv_add_inner_fderiv (hDD e₁ e₁ p hp) (hD1 e₂ p hp)
    ((hev p hp).mono fun y hy ↦ hzero e₁ e₁ e₂ y hy) e₂
  rw [hthird, inner_zero_left, add_zero] at h3
  have h4 := key e₁ e₁ p hp (fderiv ℝ (D e₂) p e₂)
  rw [h3, mul_zero, real_inner_comm _ (ρ p), hsecond e₂ e₂ p hp, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, h1, h2] at h4
  norm_num at h4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Regions of a sphere are not isometric to planar regions.** Let `r` be a map of an open set `Ω`
with injective derivatives into a sphere of the three-dimensional Euclidean space, and let `f` be a
map from `Ω` into the plane. Then `r` and `f` do not induce the same Riemannian metric on `Ω`. -/
theorem not_forall_inner_fderiv_eq_of_norm_eq (hdimV : Module.finrank ℝ V = 3)
    (hdimP : Module.finrank ℝ P = 2) (hdimE : Module.finrank ℝ E = 2) {r : E → V} {f : E → P}
    {Ω : Set E} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hr : ContDiffOn ℝ 3 r Ω)
    (hf : ContDiffOn ℝ 3 f Ω) (hinj : ∀ x ∈ Ω, Function.Injective (fderiv ℝ r x)) {c : V} {R : ℝ}
    (hR : ∀ x ∈ Ω, ‖r x - c‖ = R) :
    ¬∀ x ∈ Ω, ∀ a b, (inner ℝ (fderiv ℝ f x a) (fderiv ℝ f x b) : ℝ) =
      inner ℝ (fderiv ℝ r x a) (fderiv ℝ r x b) := by
  intro h
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [hdimE]; norm_num)
  have : FiniteDimensional ℝ P := .of_finrank_pos (by rw [hdimP]; norm_num)
  obtain ⟨p, hp⟩ := hne
  have hf3 (x : E) (hx : x ∈ Ω) : ContDiffAt ℝ 3 f x := hf.contDiffAt (hΩ.mem_nhds hx)
  have hequiv (x : E) (hx : x ∈ Ω) : ∃ B : E ≃L[ℝ] P, HasFDerivAt f (B : E →L[ℝ] P) x := by
    have hB : Function.Injective (fderiv ℝ f x) := (injective_iff_map_eq_zero _).2 fun a ha ↦ by
      refine hinj x hx ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_ |>.trans (map_zero _).symm)
      rw [← h x hx, ha, inner_zero_left]
    exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ f x).toLinearMap hB
      (by rw [hdimE, hdimP])).toContinuousLinearEquiv,
      ((hf3 x hx).differentiableAt (by norm_num)).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)⟩
  obtain ⟨B₀, hB₀⟩ := hequiv p hp
  have hstrict := (hf3 p hp).hasStrictFDerivAt hB₀ (by norm_num)
  let e := (hstrict.toOpenPartialHomeomorph f).restrOpen Ω hΩ
  have hpe : p ∈ e.source := ⟨hstrict.mem_toOpenPartialHomeomorph_source, hp⟩
  have hsymm (y : P) (hy : y ∈ e.target) : e.symm y ∈ Ω ∧ ContDiffAt ℝ 3 e.symm y ∧
      ∃ B : E ≃L[ℝ] P, HasFDerivAt f (B : E →L[ℝ] P) (e.symm y) ∧
        HasFDerivAt e.symm (B.symm : P →L[ℝ] E) y := by
    have h2 : e.symm y ∈ Ω := (e.map_target hy).2
    obtain ⟨B, hB⟩ := hequiv _ h2
    exact ⟨h2, e.contDiffAt_symm hy hB (hf3 _ h2), B, hB, e.hasFDerivAt_symm hy hB⟩
  let b := (stdOrthonormalBasis ℝ P).reindex (finCongr hdimP)
  refine false_of_inner_fderiv_eq hdimV (ρ := fun y ↦ r (e.symm y) - c) e.open_target
    (fun y hy ↦ ?_) (e.map_source hpe) (b.norm_eq_one 0) (b.norm_eq_one 1)
    (b.inner_eq_zero (by decide)) (fun y hy ↦ hR _ (hsymm y hy).1) fun y hy u v ↦ ?_
  · obtain ⟨h2, h3, -⟩ := hsymm y hy
    exact ((((hr.contDiffAt (hΩ.mem_nhds h2)).comp y h3).sub contDiffAt_const)).contDiffWithinAt
  · obtain ⟨h2, -, B, hB, hB'⟩ := hsymm y hy
    have h3 : HasFDerivAt (fun y ↦ r (e.symm y) - c)
        (fderiv ℝ r (e.symm y) ∘L (B.symm : P →L[ℝ] E)) y :=
      (((hr.contDiffAt (hΩ.mem_nhds h2)).differentiableAt (by norm_num)).hasFDerivAt.comp y
        hB').sub_const c
    rw [h3.fderiv]
    refine (h _ h2 (B.symm u) (B.symm v)).symm.trans ?_
    rw [hB.fderiv]
    simp

end TopComb.RiemannianMetrics
