module

public import AdmissiblePrescribable.Por.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

/-!
# Generic sequences are dense

For points `x i ∈ ℝ^d` (`i < M`), the lifted vectors `lift x i = (1, x i)` are in general
position (`GP p (lift x)` for every `p ≤ d + 1`) for a dense set of configurations `x`.

Each condition `det (prefMat (lift x) s) ≠ 0` defines an open set. It is dense because the
determinant is a polynomial function of `x`: restricted to a line it is a univariate polynomial,
so if it vanished on a nonempty open set it would vanish everywhere, which a Vandermonde
configuration rules out. A countable (in fact finite) intersection of open dense sets is dense.
-/

noncomputable section

open Finset Polynomial

namespace AdmissiblePrescribable

variable {M d : ℕ}

/-- `lift` is affine along lines. -/
theorem lift_line (x₀ x₁ : Fin M → Fin d → ℝ) (τ : ℝ) (i : Fin M) (t : ℕ) :
    lift (x₀ + τ • (x₁ - x₀)) i t = lift x₀ i t + τ * (lift x₁ i t - lift x₀ i t) := by
  unfold lift
  split_ifs <;> simp

/-- The determinant `det (prefMat (lift x) s)` along the line through `x₀` and `x₁`, as a
polynomial in the line parameter. -/
def linePoly {p : ℕ} (s : Fin p → Fin M) (x₀ x₁ : Fin M → Fin d → ℝ) : ℝ[X] :=
  (Matrix.of fun a t : Fin p =>
    C (lift x₀ (s a) t) + X * C (lift x₁ (s a) t - lift x₀ (s a) t)).det

theorem eval_linePoly {p : ℕ} (s : Fin p → Fin M) (x₀ x₁ : Fin M → Fin d → ℝ) (τ : ℝ) :
    (linePoly s x₀ x₁).eval τ = (prefMat (lift (x₀ + τ • (x₁ - x₀))) s).det := by
  rw [linePoly, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext a t
  simp [prefMat, lift_line]

/-- The determinant is continuous in the points. -/
theorem continuous_det_prefMat_lift {p : ℕ} (s : Fin p → Fin M) :
    Continuous fun x : Fin M → Fin d → ℝ => (prefMat (lift x) s).det := by
  refine Continuous.matrix_det (continuous_pi fun a => continuous_pi fun t => ?_)
  simp only [prefMat, lift]
  split_ifs
  · exact continuous_const
  · exact (continuous_apply _).comp (continuous_apply _)
  · exact continuous_const

/-- The Vandermonde configuration `x i j = i ^ (j + 1)`. -/
def vdmPts (M d : ℕ) : Fin M → Fin d → ℝ := fun i j => ((i : ℕ) : ℝ) ^ ((j : ℕ) + 1)

theorem det_prefMat_lift_vdmPts_ne_zero {p : ℕ} (hp : p ≤ d + 1) (s : Fin p → Fin M)
    (hs : Function.Injective s) : (prefMat (lift (vdmPts M d)) s).det ≠ 0 := by
  have h : prefMat (lift (vdmPts M d)) s = Matrix.vandermonde fun a => ((s a : ℕ) : ℝ) := by
    ext a t
    rw [Matrix.vandermonde_apply, prefMat]
    obtain ⟨t, ht⟩ := t
    rcases t with _ | t
    · simp [lift]
    · have : t < d := by omega
      simp [lift, this, vdmPts]
  rw [h, Matrix.det_vandermonde_ne_zero_iff]
  intro a b hab
  exact hs (Fin.ext (by simpa using hab))

/-- A determinant `x ↦ det (prefMat (lift x) s)` vanishing on a nonempty open set vanishes
everywhere. -/
theorem det_prefMat_lift_eq_zero_of_isOpen {p : ℕ} (s : Fin p → Fin M)
    {V : Set (Fin M → Fin d → ℝ)} (hV : IsOpen V) {x₀ : Fin M → Fin d → ℝ} (hx₀ : x₀ ∈ V)
    (h0 : ∀ x ∈ V, (prefMat (lift x) s).det = 0) (x₁ : Fin M → Fin d → ℝ) :
    (prefMat (lift x₁) s).det = 0 := by
  have hc : Continuous fun τ : ℝ => x₀ + τ • (x₁ - x₀) := by fun_prop
  have hmem : (fun τ : ℝ => x₀ + τ • (x₁ - x₀)) ⁻¹' V ∈ nhds (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hx₀)
  have hP : linePoly s x₀ x₁ = 0 := by
    refine eq_zero_of_infinite_isRoot _ ((infinite_of_mem_nhds _ hmem).mono fun τ hτ => ?_)
    simp only [Set.mem_ofPred_eq, IsRoot.def, eval_linePoly]
    exact h0 _ hτ
  simpa [eval_linePoly] using congrArg (eval 1) hP

/-- For `p ≤ d + 1` and injective `s`, the set of configurations with
`det (prefMat (lift x) s) ≠ 0` is dense. -/
theorem dense_det_prefMat_lift_ne_zero {p : ℕ} (hp : p ≤ d + 1) (s : Fin p → Fin M)
    (hs : Function.Injective s) :
    Dense {x : Fin M → Fin d → ℝ | (prefMat (lift x) s).det ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro V hV ⟨x₀, hx₀⟩
  by_contra hne
  refine det_prefMat_lift_vdmPts_ne_zero hp s hs
    (det_prefMat_lift_eq_zero_of_isOpen s hV hx₀ (fun x hx => ?_) _)
  by_contra hdet
  exact hne ⟨x, hx, hdet⟩

/-- Generic configurations of points (whose lifts are in general position) are dense. -/
theorem dense_generic (M d : ℕ) :
    Dense {x : Fin M → Fin d → ℝ | ∀ p ≤ d + 1, GP p (lift x)} := by
  let W : (Σ p : ℕ, Fin p → Fin M) → Set (Fin M → Fin d → ℝ) := fun i =>
    {x | i.1 ≤ d + 1 → Function.Injective i.2 → (prefMat (lift x) i.2).det ≠ 0}
  have hW : {x : Fin M → Fin d → ℝ | ∀ p ≤ d + 1, GP p (lift x)} = ⋂ i, W i := by
    ext x
    simp only [GP, Set.mem_ofPred_eq, Set.mem_iInter, W, Sigma.forall]
    exact ⟨fun h p s hp hs => h p hp s hs, fun h p hp s hs => h p s hp hs⟩
  rw [hW]
  refine dense_iInter_of_isOpen (fun i => ?_) (fun i => ?_)
  · by_cases h : i.1 ≤ d + 1 ∧ Function.Injective i.2
    · simpa [W, h.1, h.2] using
        (isOpen_ne_fun (continuous_det_prefMat_lift i.2) continuous_const)
    · rw [not_and_or] at h
      rcases h with h | h <;> simp [W, h]
  · by_cases h : i.1 ≤ d + 1 ∧ Function.Injective i.2
    · simpa [W, h.1, h.2] using dense_det_prefMat_lift_ne_zero h.1 i.2 h.2
    · rw [not_and_or] at h
      rcases h with h | h <;> simp [W, h]

end AdmissiblePrescribable
