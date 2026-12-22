module

public import TopComb.MetricThickening.Complex
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

/-!
# Barycenters in the first Wasserstein metric

For a Lipschitz function with values in a real normed space, integration
against finitely supported probability measures preserves the Lipschitz
bound. In particular the barycenter map is 1-Lipschitz on the laws supported
in any subset of the space, including unbounded subsets.
-/

noncomputable section

namespace TopComb.FiniteProbability

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integral of a vector-valued function against a finite probability law. -/
def linearExtVec (f : X → E) (μ : FiniteProbability X) : E :=
  μ.weights.sum fun x t => t • f x

@[simp] theorem linearExtVec_dirac (f : X → E) (x : X) :
    linearExtVec f (dirac x) = f x := by
  simp [linearExtVec]

variable [MetricSpace X]

/-- A coupling bounds the distance between vector integrals by its cost
times the Lipschitz constant of the integrand. -/
theorem Coupling.dist_linearExtVec_le_mul_cost {μ ν : FiniteProbability X}
    {c : NNReal} {f : X → E} (hf : LipschitzWith c f) (π : Coupling μ ν) :
    dist (linearExtVec f μ) (linearExtVec f ν) ≤ c * π.cost := by
  have hμ : linearExtVec f μ = π.weights.sum fun p t => t • f p.1 := by
    rw [linearExtVec, ← π.fst_eq]
    simp [Finsupp.sum_mapDomain_index, add_smul]
  have hν : linearExtVec f ν = π.weights.sum fun p t => t • f p.2 := by
    rw [linearExtVec, ← π.snd_eq]
    simp [Finsupp.sum_mapDomain_index, add_smul]
  rw [dist_eq_norm, hμ, hν, ← Finsupp.sum_sub, Coupling.cost, Finsupp.sum,
    Finsupp.sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (π.nonneg p),
    ← dist_eq_norm, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf.dist_le_mul p.1 p.2) (π.nonneg p)

/-- Integration preserves the Lipschitz bound on the space of finite laws
with its first Wasserstein metric. -/
theorem lipschitzWith_linearExtVec {c : NNReal} {f : X → E} (hf : LipschitzWith c f) :
    LipschitzWith c (linearExtVec f) :=
  LipschitzWith.of_dist_le_mul fun _ _ => le_mul_dist_of_forall_coupling c.2
    fun π => π.dist_linearExtVec_le_mul_cost hf

/-- Taking the ambient barycenter is 1-Lipschitz. -/
theorem lipschitzWith_barycenter (X : Set E) :
    LipschitzWith 1 (linearExtVec (fun x : X => (x : E))) :=
  lipschitzWith_linearExtVec (LipschitzWith.mk_one fun _ _ => le_rfl)

/-- The ambient barycenter of a finite law is continuous without a bound
on the support of the family of laws. -/
theorem continuous_barycenter (X : Set E) :
    Continuous (fun μ : FiniteProbability X => ∑ x ∈ μ.weights.support, μ.weights x • (x : E)) :=
  (lipschitzWith_barycenter X).continuous

end TopComb.FiniteProbability
