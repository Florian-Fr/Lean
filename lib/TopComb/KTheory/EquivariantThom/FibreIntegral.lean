module

public import TopComb.BurnsideRing.CartanContinuousMatrix
public import TopComb.KTheory.EquivariantPeriodicity.FibreIntegral
public import TopComb.KTheory.EquivariantThom.Projections

/-!
# Fibre integrals and vanishing kernels for a quantization

Let `P` be a space with a quantization and let `H` be a finite-dimensional complex vector space; no
norm is chosen on `H`.

* `TopComb.Quantization.fibreIntegral f` is the integral of a function on `P` with values in `H`. It
  commutes with linear maps, and the fibre integral of a continuous function on `X × P` is
  continuous on `X`.
* `TopComb.Quantization.KernelNull D` means that the kernels `D n x s t` with values in `H`, a
  sequence of functions of `(x, s, t)`, converge to zero in the sense that for each linear form `l`
  the integrals `∫ |l (D n x s t)| dt` converge to zero uniformly in `(x, s)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped Classical
open TopComb.BurnsideRing (MatrixContinuous)
open TopComb.SphereKernel (ext_linearForm)

namespace TopComb.Quantization

variable {P S : Type} [TopologicalSpace P] [MeasureSpace P] [TopologicalSpace S]
  [Quantization P S] [CompactProbabilitySpace P]
  {X : Type*} [TopologicalSpace X] {H H' : Type*} [AddCommGroup H] [Module ℂ H]
  [Module.Finite ℂ H] [AddCommGroup H'] [Module ℂ H'] [Module.Finite ℂ H']

/-! ### Fibre integrals -/

/-- The integral over the space `P` of a function with values in a finite-dimensional
complex vector space. -/
def fibreIntegral (f : P → H) : H :=
  ∑ j, (∫ s, (Module.finBasis ℂ H).repr (f s) j) • Module.finBasis ℂ H j

theorem apply_fibreIntegral {f : P → H} (hf : MatrixContinuous f) (l : H →ₗ[ℂ] ℂ) :
    l (fibreIntegral f) = ∫ s, l (f s) := by
  let b := Module.finBasis ℂ H
  have h (s : P) : l (f s) = ∑ j, b.repr (f s) j * l (b j) := by
    conv_lhs => rw [← b.sum_repr (f s), map_sum]
    simp only [map_smul, smul_eq_mul]
  simp only [h]
  rw [integral_finsetSum (f := fun j s ↦ b.repr (f s) j * l (b j)) _ fun j _ ↦
    integrable_of_continuous (((MatrixContinuous.coordinates b).1 hf j).mul continuous_const)]
  rw [fibreIntegral, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, integral_mul_const]

theorem map_fibreIntegral {f : P → H} (hf : MatrixContinuous f) (L : H →ₗ[ℂ] H') :
    L (fibreIntegral f) = fibreIntegral fun s ↦ L (f s) := by
  refine ext_linearForm fun l ↦ ?_
  rw [apply_fibreIntegral (hf.linear L)]
  exact apply_fibreIntegral hf (l ∘ₗ L)

theorem fibreIntegral_add {f g : P → H} (hf : MatrixContinuous f) (hg : MatrixContinuous g) :
    fibreIntegral (fun s ↦ f s + g s) = fibreIntegral f + fibreIntegral g := by
  refine ext_linearForm fun l ↦ ?_
  rw [map_add, apply_fibreIntegral hf, apply_fibreIntegral hg, apply_fibreIntegral (hf.add hg)]
  simp only [map_add]
  exact integral_add (f := fun s ↦ l (f s)) (g := fun s ↦ l (g s))
    (integrable_of_continuous (hf l)) (integrable_of_continuous (hg l))

theorem fibreIntegral_const (v : H) : fibreIntegral (fun _ : P ↦ v) = v := by
  refine ext_linearForm fun l ↦ ?_
  rw [apply_fibreIntegral (MatrixContinuous.const v)]
  simp

theorem continuous_integral_param {g : X × P → ℂ} (hg : Continuous g) :
    Continuous fun x ↦ ∫ s, g (x, s) := by
  have h := (integralSmul (V := ℂ) (1 : C(P, ℂ))).continuous.comp
    (ContinuousMap.curry ⟨g, hg⟩).continuous
  refine h.congr fun x ↦ ?_
  change ∫ s, (1 : ℂ) • g (x, s) = _
  simp only [one_smul]

theorem matrixContinuous_fibreIntegral {f : X → P → H}
    (hf : MatrixContinuous fun p : X × P ↦ f p.1 p.2) :
    MatrixContinuous fun x ↦ fibreIntegral (f x) := by
  intro l
  have h (x : X) : l (fibreIntegral (f x)) = ∫ s, l (f x s) :=
    apply_fibreIntegral (hf.pull (h := fun s ↦ (x, s)) (by fun_prop)) l
  simp only [h]
  exact continuous_integral_param (hf l)

/-! ### Vanishing kernels -/

omit [Module.Finite ℂ H] [CompactProbabilitySpace P] in
theorem matrixContinuous_kernel_smul (n : ℕ) {B : X → P → P → H}
    (hB : MatrixContinuous fun p : X × P × P ↦ B p.1 p.2.1 p.2.2) :
    MatrixContinuous fun p : X × P × P ↦ kernel n p.2.1 p.2.2 • B p.1 p.2.1 p.2.2 := by
  intro l
  simp only [map_smul]
  exact ((continuous_kernel n).comp continuous_snd).smul (hB l)

omit [Module.Finite ℂ H] in
theorem exists_bound_of_matrixContinuous [CompactSpace X] {B : X → P → P → H}
    (hB : MatrixContinuous fun p : X × P × P ↦ B p.1 p.2.1 p.2.2) (l : H →ₗ[ℂ] ℂ) :
    ∃ C, ∀ x s t, ‖l (B x s t)‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hB l).continuousOn
  exact ⟨C, fun x s t ↦ hC (x, s, t) (Set.mem_univ _)⟩

/-- The kernels `D n x s t` with values in `H` are continuous in `t` and converge to zero: for each
linear form `l` the integrals `∫ |l (D n x s t)| dt` converge to zero, uniformly in `(x, s)`. -/
structure KernelNull (D : ℕ → X → P → P → H) : Prop where
  continuous : ∀ n x s, MatrixContinuous (D n x s)
  null : ∀ l : H →ₗ[ℂ] ℂ, ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ x s, ∫ t, ‖l (D n x s t)‖ ≤ ε

namespace KernelNull

variable {D D' : ℕ → X → P → P → H}

omit [TopologicalSpace X] [Module.Finite ℂ H] [Module.Finite ℂ H'] [CompactProbabilitySpace P] in
theorem linear (h : KernelNull D) (L : H →ₗ[ℂ] H') : KernelNull fun n x s t ↦ L (D n x s t) where
  continuous n x s := (h.continuous n x s).linear L
  null l := h.null (l ∘ₗ L)

omit [TopologicalSpace X] [Module.Finite ℂ H] in
theorem add (h : KernelNull D) (h' : KernelNull D') :
    KernelNull fun n x s t ↦ D n x s t + D' n x s t := by
  refine ⟨fun n x s ↦ (h.continuous n x s).add (h'.continuous n x s), fun l ε hε ↦ ?_⟩
  filter_upwards [h.null l (ε / 2) (half_pos hε), h'.null l (ε / 2) (half_pos hε)] with n h1 h2 x s
  have i1 := integrable_of_continuous (h.continuous n x s l).norm
  have i2 := integrable_of_continuous (h'.continuous n x s l).norm
  calc ∫ t, ‖l (D n x s t + D' n x s t)‖ ≤ ∫ t, (‖l (D n x s t)‖ + ‖l (D' n x s t)‖) :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (i1.add i2)
          (.of_forall fun t ↦ by simpa only [map_add] using norm_add_le _ _)
    _ = (∫ t, ‖l (D n x s t)‖) + ∫ t, ‖l (D' n x s t)‖ := integral_add i1 i2
    _ ≤ ε := by linarith [h1 x s, h2 x s]

omit [TopologicalSpace X] [Module.Finite ℂ H] [CompactProbabilitySpace P] in
theorem neg (h : KernelNull D) : KernelNull fun n x s t ↦ -D n x s t :=
  h.linear (-LinearMap.id)

omit [TopologicalSpace X] [Module.Finite ℂ H] [CompactProbabilitySpace P] in
theorem congr (h : KernelNull D) (h' : ∀ n x s t, D' n x s t = D n x s t) : KernelNull D' := by
  rwa [show D' = D from funext fun n ↦ funext fun x ↦ funext fun s ↦ funext fun t ↦ h' n x s t]

omit [TopologicalSpace X] [Module.Finite ℂ H] [CompactProbabilitySpace P] in
/-- Reindexing of the first variable. -/
theorem pull (h : KernelNull D) {X' : Type*} (f : X' → X) :
    KernelNull fun n x s t ↦ D n (f x) s t where
  continuous n x := h.continuous n (f x)
  null l ε hε := (h.null l ε hε).mono fun _ hn x ↦ hn (f x)

omit [Module.Finite ℂ H'] in
/-- Vanishing kernels are preserved by continuous families of linear maps. -/
theorem family [CompactSpace X] (h : KernelNull D) (L : X → P → P → H →ₗ[ℂ] H')
    (hL : ∀ v, MatrixContinuous fun p : X × P × P ↦ L p.1 p.2.1 p.2.2 v) :
    KernelNull fun n x s t ↦ L x s t (D n x s t) := by
  let b := Module.finBasis ℂ H
  have e (l : H' →ₗ[ℂ] ℂ) (n : ℕ) (x : X) (s t : P) : l (L x s t (D n x s t)) =
      ∑ j, b.coord j (D n x s t) * l (L x s t (b j)) := by
    conv_lhs => rw [← b.sum_repr (D n x s t), map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply]
  refine ⟨fun n x s l ↦ ?_, fun l ε hε ↦ ?_⟩
  · simp only [e]
    exact continuous_finsetSum _ fun j _ ↦ (h.continuous n x s (b.coord j)).mul
      ((hL (b j) l).comp (f := fun t ↦ (x, s, t)) (by fun_prop))
  choose C hC using fun j ↦ exists_bound_of_matrixContinuous
    (B := fun x s t ↦ L x s t (b j)) (hL (b j)) l
  have hC' (j) (x : X) (s t : P) : ‖l (L x s t (b j))‖ ≤ |C j| + 1 :=
    (hC j x s t).trans ((le_abs_self _).trans (by linarith))
  have hpos (j) : 0 < |C j| + 1 := by positivity
  let N := (Fintype.card (Fin (Module.finrank ℂ H)) : ℝ) + 1
  have hN : 0 < N := by positivity
  have h1 (j) := h.null (b.coord j) (ε / (N * (|C j| + 1))) (div_pos hε (mul_pos hN (hpos j)))
  filter_upwards [Filter.eventually_all.2 h1] with n h2 x s
  have hi (j) : Integrable fun t ↦ ‖b.coord j (D n x s t)‖ * (|C j| + 1) :=
    integrable_of_continuous ((h.continuous n x s (b.coord j)).norm.mul continuous_const)
  calc ∫ t, ‖l (L x s t (D n x s t))‖
      ≤ ∫ t, ∑ j, ‖b.coord j (D n x s t)‖ * (|C j| + 1) := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (integrable_finsetSum _ fun j _ ↦ hi j) (.of_forall fun t ↦ ?_)
        simp only [e]
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
        rw [norm_mul]
        gcongr
        exact hC' j x s t
    _ = ∑ j, (∫ t, ‖b.coord j (D n x s t)‖) * (|C j| + 1) := by
        rw [integral_finsetSum _ fun j _ ↦ hi j]
        exact sum_congr rfl fun j _ ↦ integral_mul_const _ _
    _ ≤ ∑ j : Fin (Module.finrank ℂ H), ε / N := by
        refine sum_le_sum fun j _ ↦ ?_
        refine (mul_le_mul_of_nonneg_right (h2 j x s) (hpos j).le).trans (le_of_eq ?_)
        have := (hpos j).ne'
        field_simp
    _ ≤ ε := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ hN]
        simp only [N]
        nlinarith

omit [Module.Finite ℂ H] in
/-- The product of the kernels `Kₙ` with a continuous function which vanishes on the pairs of points
with the same image. -/
theorem kernel_smul [CompactSpace X] {B : X → P → P → H}
    (hB : MatrixContinuous fun p : X × P × P ↦ B p.1 p.2.1 p.2.2)
    (h0 : ∀ x (s t : P), proj s = proj t → B x s t = 0) :
    KernelNull fun n x s t ↦ kernel n s t • B x s t := by
  refine ⟨fun n x s ↦ (matrixContinuous_kernel_smul n hB).pull (h := fun t ↦ (x, s, t))
    (by fun_prop), fun l ε hε ↦ ?_⟩
  filter_upwards [eventually_integral_kernel_mul_le (F := fun x s t ↦ ‖l (B x s t)‖) (hB l).norm
    (fun _ _ _ ↦ norm_nonneg _) (fun x s t h ↦ by rw [h0 x s t h, map_zero, norm_zero]) hε]
    with n hn x s
  simpa only [map_smul, norm_smul] using hn x s

end KernelNull

end TopComb.Quantization
