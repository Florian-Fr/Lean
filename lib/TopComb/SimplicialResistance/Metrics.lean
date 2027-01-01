module

public import TopComb.SimplicialResistance.Simplices
public import TopComb.MetricEmbeddings.Distortion

/-!
# Square roots of effective resistance

Theorem 8.1 of arXiv:2511.10749v2. Pullback of the norm metric along the
resistance operator gives a pseudometric on the domain of a boundary map.
On a coset in the target the Moore–Penrose inverse gives the metric.
-/

@[expose] public section

noncomputable section

open LinearMap TopComb.MetricEmbeddings TopComb.Laplacian
open scoped ENNReal Classical

namespace TopComb.SimplicialResistance

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (d : E →ₗ[ℝ] F)

/-- Equation (36), expressed using the projection. -/
def chainDist (x y : E) : ℝ := ‖resistanceOperator d (x - y)‖

theorem chainDist_eq_sqrt (x y : E) :
    chainDist d x y = Real.sqrt (resistance d (x - y)) := by
  rw [resistance_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rfl

/-- Theorem 8.1(1), the pseudometric. -/
theorem chainDist_pseudo : IsPseudometric (chainDist d) := by
  unfold chainDist
  simpa only [dist_eq_norm, map_sub] using
    (isPseudometric_dist E).comap (resistanceOperator d)

theorem chainDist_eq_zero (x y : E) : chainDist d x y = 0 ↔ d x = d y := by
  rw [chainDist, norm_eq_zero, ← mem_ker, ker_resistanceOperator, mem_ker, map_sub,
    sub_eq_zero]

/-- Theorem 8.1(1), the separation criterion. -/
theorem chainDist_metric_iff : IsMetric (chainDist d) ↔ ker d = ⊥ := by
  rw [ker_eq_bot]
  exact ⟨fun h _ _ he => h.eq_of_eq_zero ((chainDist_eq_zero d _ _).mpr he),
    fun h => ⟨chainDist_pseudo d, fun he => h ((chainDist_eq_zero d _ _).mp he)⟩⟩

/-- The affine translate of the boundary space by `a`. -/
def coset (a : F) : Set F := {x | x - a ∈ range d}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem sub_mem_range {a x y : F} (hx : x ∈ coset d a) (hy : y ∈ coset d a) :
    x - y ∈ range d := by
  rw [← sub_sub_sub_cancel_right x y a]
  exact (range d).sub_mem hx hy

/-- The boundary resistance form of Definition 6.3. -/
def boundaryForm (x y : F) : ℝ := inner ℝ (pseudoInverse (upLaplacian d) x) y

theorem pseudoInverse_apply (x : E) :
    pseudoInverse d (d x) = resistanceOperator d x := by
  change (pseudoInverse d ∘ₗ d) x = _
  rw [pseudoInverse_comp, resistanceOperator_eq_projection]
  exact LinearMap.congr_fun (congrArg (fun p : Submodule ℝ E => p.starProjection.toLinearMap)
    (orthogonal_ker d)) x

theorem boundaryForm_eq {x y : F} (hx : x ∈ range d) (hy : y ∈ range d) :
    boundaryForm d x y = inner ℝ (pseudoInverse d x) (pseudoInverse d y) := by
  obtain ⟨z,rfl⟩ := hx
  rw [boundaryForm, pseudoInverse_apply]
  change _ = inner ℝ (d.adjoint (pseudoInverse (upLaplacian d) (d z))) _
  rw [adjoint_inner_left, apply_pseudoInverse_of_mem d hy]

/-- The finite branch of Equation (37), evaluated on pairs in one coset. -/
def boundaryDist (x y : F) : ℝ := ‖pseudoInverse d (x - y)‖

/-- Equation (37), including the case of different cosets. -/
def extendedDist (x y : F) : ℝ≥0∞ :=
  if x - y ∈ range d then ENNReal.ofReal (boundaryDist d x y) else ⊤

theorem extendedDist_of_boundary {x y : F} {z : E} (hz : d z = x - y) :
    extendedDist d x y = ENNReal.ofReal ‖resistanceOperator d z‖ := by
  rw [extendedDist, ite_eq_left (show x - y ∈ range d from ⟨z,hz⟩), boundaryDist,
    ← hz, pseudoInverse_apply]

theorem boundaryDist_sq {x y : F} (h : x - y ∈ range d) :
    boundaryDist d x y ^ 2 = boundaryForm d (x - y) (x - y) := by
  rw [boundaryForm_eq d h h, real_inner_self_eq_norm_sq]
  rfl

omit [FiniteDimensional ℝ F] in
theorem boundaryDist_separates {x y : F} (h : x - y ∈ range d)
    (hz : boundaryDist d x y = 0) : x = y := by
  have he := apply_pseudoInverse_of_mem d h
  rw [norm_eq_zero.mp hz, map_zero] at he
  exact sub_eq_zero.mp he.symm

omit [FiniteDimensional ℝ F] in
/-- Theorem 8.1(2). The finite branch is a metric on each affine coset. -/
theorem boundaryDist_metric (a : F) :
    IsMetric (fun x y : coset d a => boundaryDist d x y) := by
  refine ⟨?_, fun {x y} h => Subtype.ext
    (boundaryDist_separates d (sub_mem_range d x.property y.property) h)⟩
  simpa only [boundaryDist, dist_eq_norm, map_sub] using
    (isPseudometric_dist E).comap (fun x : coset d a => pseudoInverse d x)

/-- Theorem 8.1 for the simplicial boundary in degree `p` and the next boundary. -/
theorem metrics_chains {V : Type*} [Fintype V] [LinearOrder V] {K : Set (Finset V)}
    (W : FaceWeight K) (p : ℕ) :
    IsPseudometric (chainDist (boundary W p)) ∧
    (IsMetric (chainDist (boundary W p)) ↔ ker (boundary W p) = ⊥) ∧
    ∀ a : Chains K (p + 1), IsMetric (fun x y : coset (boundary W (p+1)) a =>
      boundaryDist (boundary W (p+1)) x y) :=
  ⟨chainDist_pseudo _,chainDist_metric_iff _,boundaryDist_metric _⟩

end TopComb.SimplicialResistance
