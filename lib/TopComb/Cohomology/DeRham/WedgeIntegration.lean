module

public import TopComb.Cohomology.DeRham.SimplexForms
public import TopComb.Cohomology.DeRham.CochainValues
public import TauCeti.Geometry.Manifold.SmoothSingular.Integral
public import TauCeti.Geometry.Manifold.SmoothSingular.Stokes
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TopComb.Cohomology.DeRham.AcyclicModels

public section

/-!
# Integration of wedge products over simplices

Smooth singular simplices pull closed forms back to the standard simplex. There, the model of
`TopComb.Cohomology.DeRham.SimplexForms` measures how far the integral of a wedge product over a
simplex is from the product of the integrals over its front and back faces: the difference is the
coboundary of an explicit cochain `hom`, built by acyclic models.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/WedgeIntegration.lean`.
-/

noncomputable section
open TauCeti Set CategoryTheory MeasureTheory Bundle
open scoped ContDiff Simplicial Manifold

namespace TopComb.SimplexForms

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The pullback of a smooth form along a smooth simplex, as a form on the standard simplex. -/
def pbσ {n k : ℕ} (σ : SmoothSimplex I M n) (α : SmoothForm I M ℝ k) : A n k :=
  ⟨cut (mpullbackWithin 𝓘(ℝ, 𝔼 n) I σ.extension (Δ n) α.1),
    cut_mem (σ.contDiffOn_mpullbackWithin (n := ⊤) α.isSmoothForm σ.extension_coe)⟩

theorem pbσ_apply {n k : ℕ} (σ : SmoothSimplex I M n) (α : SmoothForm I M ℝ k) {y : 𝔼 n}
    (hy : y ∈ Δ n) :
    (pbσ σ α : Form n k) y = mpullbackWithin 𝓘(ℝ, 𝔼 n) I σ.extension (Δ n) α.1 y :=
  cut_of_mem _ hy

theorem pb_pbσ {m n k : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : SmoothSimplex I M n) (α : SmoothForm I M ℝ k) :
    pb f (pbσ σ α) = pbσ ((smoothSingularSubcomplex I M : SSet).map f.op σ) α :=
  A_ext fun y hy ↦ by
    let L := simplexMapAmbient f.toOrderHom
    rw [pb_apply _ _ hy, pbσ_apply _ _ (mapsTo_simplexMapAmbient _ hy), pbσ_apply _ _ hy,
      mpullbackWithin_congr (g := σ.extension ∘ L) (fun z hz ↦ by
        rw [Function.comp_apply, SmoothSimplex.extension_coe _ ⟨z, hz⟩,
          SmoothSimplex.toContinuousMap_map_apply,
          ← σ.extension_coe ⟨L z, mapsTo_simplexMapAmbient _ hz⟩]) hy,
      mpullbackWithin_comp_simplexMapAmbient f.toOrderHom hy
        ((σ.contMDiffOn_extension (L y) (mapsTo_simplexMapAmbient _ hy)).mdifferentiableWithinAt
          (by simp)) α.1]
    rfl

theorem d_pbσ [IsManifold I 2 M] {n k : ℕ} (σ : SmoothSimplex I M n) {α : SmoothForm I M ℝ k}
    (hα : α ∈ closedForms I M k) : d (pbσ σ α) = 0 :=
  A_ext fun y hy ↦ by
    rw [d_apply _ hy]
    refine (extDerivWithin_congr' (ω₂ := fun z ↦ mpullbackWithin 𝓘(ℝ, 𝔼 n) I σ.extension (Δ n) α.1 z)
      (fun z hz ↦ pbσ_apply σ α hz) hy).trans ?_
    have hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
        (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) x (α.1 x)) (σ.extension y) :=
      ((isSmoothForm_def _ _).mp α.isSmoothForm (σ.extension y)).mdifferentiableAt (by simp)
    rw [extDerivWithin_mpullbackWithin ((σ.contMDiffOn_extension y hy).of_le (by simp))
      (uniqueDiffOn_fullSimplex n) (by rw [closure_interior_fullSimplex]; exact hy) hy hφ,
      (mem_closedForms I α).mp hα, mpullbackWithin_zero]
    rfl

theorem ev_pbσ {n : ℕ} (σ : SmoothSimplex I M n) (α : SmoothForm I M ℝ n) :
    ev (pbσ σ α) = σ.integral α.1 := by
  rw [ev_apply, SmoothSimplex.integral_def]
  exact setIntegral_congr_fun (isClosed_fullSimplex n).measurableSet fun y hy ↦ by
    rw [pbσ_apply _ _ hy]; rfl

theorem faceInt_pbσ {k n : ℕ} (τ : ⦋k⦌ ⟶ ⦋n⦌) (σ : SmoothSimplex I M n) (α : SmoothForm I M ℝ k) :
    faceInt τ (pbσ σ α) =
      SmoothSimplex.integral ((smoothSingularSubcomplex I M : SSet).map τ.op σ) α.1 := by
  simp only [faceInt, LinearMap.comp_apply, pb_pbσ, ev_pbσ]

omit [IsManifold I ∞ M] in
theorem mpullbackWithin_eq_comp {n k : ℕ} (g : 𝔼 n → M) (s : Set (𝔼 n))
    (χ : RoughForm I M ℝ k) (y : 𝔼 n) :
    @Eq (𝔼 n [⋀^Fin k]→L[ℝ] ℝ) (mpullbackWithin 𝓘(ℝ, 𝔼 n) I g s χ y)
      ((χ (g y)).compContinuousLinearMap (mfderivWithin 𝓘(ℝ, 𝔼 n) I g s y)) := by
  ext v; simp [mpullbackWithin_apply]; rfl

omit [IsManifold I ∞ M] in
theorem mpullbackWithin_wedge_apply {n k l : ℕ} (g : 𝔼 n → M) (s : Set (𝔼 n))
    (φ : RoughForm I M ℝ k) (ψ : RoughForm I M ℝ l) (y : 𝔼 n) :
    @Eq (𝔼 n [⋀^Fin (k + l)]→L[ℝ] ℝ) (mpullbackWithin 𝓘(ℝ, 𝔼 n) I g s (RoughForm.wedge φ ψ) y)
      (ContinuousAlternatingMap.wedge
        (mpullbackWithin 𝓘(ℝ, 𝔼 n) I g s φ y : 𝔼 n [⋀^Fin k]→L[ℝ] ℝ)
        (mpullbackWithin 𝓘(ℝ, 𝔼 n) I g s ψ y : 𝔼 n [⋀^Fin l]→L[ℝ] ℝ)) := by
  rw [mpullbackWithin_eq_comp, mpullbackWithin_eq_comp, mpullbackWithin_eq_comp,
    RoughForm.wedge_def, RoughForm.wedgeWith_apply']
  have := ContinuousAlternatingMap.wedge_compContinuousLinearMap (E := E) (E' := 𝔼 n)
    (mfderivWithin 𝓘(ℝ, 𝔼 n) I g s y : 𝔼 n →L[ℝ] E) (φ (g y)) (ψ (g y))
  rw [ContinuousAlternatingMap.wedge_def (E := E) (φ (g y)) (ψ (g y)),
    ContinuousAlternatingMap.wedge_def] at this
  rw [ContinuousAlternatingMap.wedge_def]
  exact this.symm

theorem W_pbσ {p q : ℕ} (σ : SmoothSimplex I M (p + q)) (α : SmoothForm I M ℝ p)
    (β : SmoothForm I M ℝ q) :
    W rfl (pbσ σ α) (pbσ σ β) = σ.integral (SmoothForm.wedge α β).1 := by
  rw [W_apply, SmoothSimplex.integral_def, SmoothForm.coe_wedge]
  refine setIntegral_congr_fun (isClosed_fullSimplex _).measurableSet fun y hy ↦ ?_
  rw [pbσ_apply _ _ hy, pbσ_apply _ _ hy, mpullbackWithin_wedge_apply]
  simp only [Fin.cast_eq_self]
  rfl

/-- The homotopy cochain built from acyclic models. -/
def hom {p q : ℕ} (α : SmoothForm I M ℝ p) (β : SmoothForm I M ℝ q) (n : ℕ)
    (τ : SmoothSimplex I M n) : ℝ :=
  AcyclicModels.h model n p q (pbσ τ α) (pbσ τ β)

/-- On a smooth `(n + 1)`-simplex, the integral of the wedge product of two closed forms minus the
product of their integrals over the front and back faces is the coboundary of the homotopy
cochain `hom`. -/
theorem defect [IsManifold I 2 M] {n p q : ℕ} (h : p + q = n + 1) {α : SmoothForm I M ℝ p}
    {β : SmoothForm I M ℝ q} (hα : α ∈ closedForms I M p) (hβ : β ∈ closedForms I M q)
    (σ : SmoothSimplex I M (n + 1)) :
    W h (pbσ σ α) (pbσ σ β) -
        SmoothSimplex.integral ((smoothSingularSubcomplex I M : SSet).map
          (SimplexCategory.subinterval 0 p (by omega)).op σ) α.1 *
        SmoothSimplex.integral ((smoothSingularSubcomplex I M : SSet).map
          (SimplexCategory.subinterval p q (by omega)).op σ) β.1 =
      ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) *
        hom α β n ((smoothSingularSubcomplex I M : SSet).δ i σ) := by
  have := AcyclicModels.defect_eq model n p q (pbσ σ α) (pbσ σ β) h (d_pbσ σ hα) (d_pbσ σ hβ)
  change D (pbσ σ α) (pbσ σ β) = ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) *
    AcyclicModels.h model n p q (pb (SimplexCategory.δ i) (pbσ σ α))
      (pb (SimplexCategory.δ i) (pbσ σ β)) at this
  rw [D_of h, C_apply, faceInt_pbσ, faceInt_pbσ] at this
  rw [this]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hom, pb_pbσ, SimplicialObject.δ_def]

section Values

open CochainValues

/-- Integration of a form over smooth simplices, as a function on simplices. -/
@[expose] def intV {p : ℕ} (α : SmoothForm I M ℝ p) (σ : (smoothSingularSubcomplex I M : SSet) _⦋p⦌) : ℝ :=
  SmoothSimplex.integral σ α.1

theorem wedge_defect [IsManifold I 2 M] {p q n : ℕ} (h : p + q = n) {α : SmoothForm I M ℝ p}
    {β : SmoothForm I M ℝ q} (hα : α ∈ closedForms I M p) (hβ : β ∈ closedForms I M q) :
    Bd _ n (cupV _ h (intV α) (intV β) - fun σ ↦ W h (pbσ σ α) (pbσ σ β)) := by
  cases n with
  | zero =>
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    funext σ
    have h0 := model.D_zero (pbσ σ α) (pbσ σ β)
    change D (pbσ σ α) (pbσ σ β) = 0 at h0
    rw [D_of h, C_apply, faceInt_pbσ, faceInt_pbσ, sub_eq_zero] at h0
    simp only [Pi.sub_apply, Pi.zero_apply, cupV, intV, h0, sub_self]
  | succ m =>
    refine ⟨fun τ ↦ -hom α β m τ, ?_⟩
    funext σ
    have := defect h hα hβ σ
    simp only [Pi.sub_apply, cupV, intV, δV, mul_neg, Finset.sum_neg_distrib]
    linarith

/-- Integration takes wedge products of closed forms to cup products, up to a coboundary. -/
theorem cupV_sub_wedge [IsManifold I 2 M] {p q n : ℕ} (h : p + q = n) {α : SmoothForm I M ℝ p}
    {β : SmoothForm I M ℝ q} (hα : α ∈ closedForms I M p) (hβ : β ∈ closedForms I M q)
    (vx : (smoothSingularSubcomplex I M : SSet) _⦋p⦌ → ℝ)
    (vy : (smoothSingularSubcomplex I M : SSet) _⦋q⦌ → ℝ)
    (hx : Bd _ p (vx - intV α)) (hy : Bd _ q (vy - intV β)) (hvy : δV _ vy = 0)
    (hα' : δV _ (intV α) = 0) :
    Bd _ n (cupV _ h vx vy - fun σ ↦ W h (pbσ σ α) (pbσ σ β)) := by
  have split : cupV _ h vx vy - (fun σ ↦ W h (pbσ σ α) (pbσ σ β)) =
      (cupV _ h (intV α) (intV β) - fun σ ↦ W h (pbσ σ α) (pbσ σ β)) +
        cupV _ h (vx - intV α) vy + cupV _ h (intV α) (vy - intV β) := by
    rw [cupV_sub_left, cupV_sub_right]; abel
  rw [split]
  refine Bd_add (Bd_add (wedge_defect h hα hβ) ?_) ?_
  · cases p with
    | zero =>
      change vx - intV α = 0 at hx
      rw [hx, cupV_zero_left]; exact Bd_zero n
    | succ p =>
      obtain ⟨u, hu⟩ := hx
      obtain rfl : n = p + q + 1 := by omega
      refine ⟨cupV _ rfl u vy, ?_⟩
      rw [hu, δV_cupV, hvy, cupV_zero_right, smul_zero, add_zero]
  · cases q with
    | zero =>
      change vy - intV β = 0 at hy
      rw [hy, cupV_zero_right]; exact Bd_zero n
    | succ q =>
      obtain ⟨w, hw⟩ := hy
      obtain rfl : n = p + q + 1 := by omega
      refine ⟨(-1 : ℝ) ^ p • cupV _ rfl (intV α) w, ?_⟩
      rw [hw, δV_smul, δV_cupV, hα', cupV_zero_left, zero_add, smul_smul, ← pow_add,
        ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

end Values

end TopComb.SimplexForms
