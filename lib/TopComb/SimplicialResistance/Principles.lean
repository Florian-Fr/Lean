module

public import TopComb.SimplicialResistance.Operator
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Thomson's principle and Foster's theorem

Theorems 7.2 and 9.2 of arXiv:2511.10749 for a linear boundary map between arbitrary
finite-dimensional real inner product spaces. The voltage and potential are linear
functionals. The spectral sum counts eigenvalues with multiplicity.
-/

@[expose] public section

noncomputable section

open LinearMap Module

namespace TopComb.SimplicialResistance

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Electric power, Definition 7.1 of arXiv:2511.10749. -/
def power (x : E) : ℝ := inner ℝ x x

/-- Equation (25) of arXiv:2511.10749. The potential `φ` produces voltage `f`, the
current `x` has boundary `b`, and Ohm's law identifies the voltage with the flat of `x`. -/
def Solves (d : E →ₗ[ℝ] F) (x : E) (b : F) : Prop :=
  ∃ (f : Dual ℝ E) (φ : Dual ℝ F), d.dualMap φ = f ∧ d x = b ∧ innerₗ E x = f

variable {d : E →ₗ[ℝ] F} {x : E} {b : F}

theorem Solves.boundary (h : Solves d x b) : d x = b := by
  obtain ⟨_, _, _, hx, _⟩ := h
  exact hx

theorem Solves.orthogonal (h : Solves d x b) {z : E} (hz : d z = 0) : inner ℝ x z = 0 := by
  obtain ⟨f, φ, hv, _, ho⟩ := h
  rw [← innerₗ_apply_apply, ho, ← hv, dualMap_apply, hz, map_zero]

/-- The power difference is the squared norm of the cycle relating two currents with
the same boundary, as in the proof of Theorem 7.2 of arXiv:2511.10749. -/
theorem Solves.power_eq_add (h : Solves d x b) {y : E} (hy : d y = b) :
    power y = power x + power (y - x) := by
  have hz := h.orthogonal (z := y - x) (by rw [map_sub, h.boundary, hy, sub_self])
  have hz' := (real_inner_comm x (y - x)).trans hz
  calc
    power y = power (x + (y - x)) := by rw [add_sub_cancel]
    _ = _ := by simp only [power, inner_add_left, inner_add_right, hz, hz', add_zero, zero_add]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Equation (25) requires the prescribed boundary and membership in the image of
the adjoint, the orthogonal complement of the cycle space. -/
theorem solves_iff : Solves d x b ↔ d x = b ∧ x ∈ range d.adjoint := by
  constructor
  · intro h
    refine ⟨h.boundary, ?_⟩
    rw [← orthogonal_ker]
    exact fun z hz => (real_inner_comm x z).trans (h.orthogonal (mem_ker.mp hz))
  · rintro ⟨hx, y, rfl⟩
    refine ⟨innerₗ E (d.adjoint y), innerₗ F y, ?_, hx, rfl⟩
    ext z
    exact (adjoint_inner_left d z y).symm

/-- Theorem 7.2 of arXiv:2511.10749. A current satisfying the circuit laws attains
the minimum power at its boundary, and its resistance equals that power. -/
theorem thomson (h : Solves d x b) :
    resistance d x = power x ∧ IsLeast (power '' {y | d y = b}) (power x) := by
  constructor
  · change inner ℝ (resistanceOperator d x) x = inner ℝ x x
    rw [(isProj_resistanceOperator d).map_id x (solves_iff.mp h).2]
  · refine ⟨⟨x, h.boundary, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [h.power_eq_add hy]
    exact le_add_of_nonneg_right real_inner_self_nonneg

variable (d)

theorem rank_adjoint_eq :
    finrank ℝ (range d.adjoint) = finrank ℝ F - finrank ℝ (ker d.adjoint) := by
  rw [← d.adjoint.finrank_range_add_finrank_ker, Nat.add_sub_cancel]

/-- Eigenvalues of the effective resistance operator, counted with multiplicities. -/
def resistanceEigenvalues : Fin (finrank ℝ E) → ℝ :=
  (isSymmetric_resistanceOperator d).eigenvalues rfl

/-- Theorem 9.2, Equation (46) of arXiv:2511.10749. Eigenvalues with multiplicities
sum to the rank of the adjoint, equivalently the dimension minus its nullity. -/
theorem foster_eigenvalues :
    (∑ i, resistanceEigenvalues d i) =
      (finrank ℝ (range d.adjoint) : ℝ) ∧
    finrank ℝ (range d.adjoint) = finrank ℝ F - finrank ℝ (ker d.adjoint) := by
  refine ⟨?_, rank_adjoint_eq d⟩
  have he := (isSymmetric_resistanceOperator d).trace_eq_sum_eigenvalues rfl
  exact he.symm.trans (isProj_resistanceOperator d).trace

/-- Theorem 9.2, Equation (47) of arXiv:2511.10749. The same rank is the sum of
the effective resistances over any orthonormal basis. -/
theorem foster_basis {ι : Type*} [Fintype ι] (a : OrthonormalBasis ι ℝ E) :
    (∑ i, inner ℝ (resistanceOperator d (a i)) (a i)) = (finrank ℝ (range d.adjoint) : ℝ) ∧
    finrank ℝ (range d.adjoint) = finrank ℝ F - finrank ℝ (ker d.adjoint) := by
  refine ⟨?_, rank_adjoint_eq d⟩
  calc
    _ = ∑ i, inner ℝ (a i) (resistanceOperator d (a i)) :=
      Finset.sum_congr rfl (fun _ _ => real_inner_comm _ _)
    _ = trace ℝ E (resistanceOperator d) := (trace_eq_sum_inner _ a).symm
    _ = _ := (isProj_resistanceOperator d).trace

end TopComb.SimplicialResistance
