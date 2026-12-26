module

public import TopComb.CarnotCaratheodory.ControlNorm
public import TopComb.CarnotCaratheodory.FinslerOn

/-!
# Carnot–Carathéodory distances

Let `V i` be finitely many vector fields on a subset `Ω` of a normed space `E`. An admissible path
is a piecewise continuously differentiable path `γ` in `Ω` with `γ' = Σ uᵢ Vᵢ(γ)` for real functions
`uᵢ`, the controls. The *Carnot–Carathéodory distance* is the infimum of the integrals of the
Euclidean norm of the controls (`controlDistance V Ω`). The vectors `V i x` may be linearly
dependent; the length of a velocity vector `v` at `x` is then the smallest norm of a control
(`controlNorm V x v`), and it is `∞` if `v` is not a linear combination of the vectors `V i x`.

For a family `H x` of linear subspaces, a *distribution*, the admissible paths are the paths with
`γ'(t) ∈ H (γ t)`, and their length is the length for the norm (`horizontalDistance H Ω`).

Both are the distances of length structures (`controlStructure`, `horizontalStructure`), which are
of the form `finslerOn F hF Ω`. The type `(controlStructure V Ω).Space` is `Ω` with the
Carnot–Carathéodory distance.

## Main results

* `controlDistance_ne_top`, `controlHomeomorph`: **the theorem of Chow and Rashevsky** for fields.
  If the iterated brackets of the fields of class `C²` span `E` at each point of the connected open
  set `Ω`, then the distances are finite and induce the topology of `Ω`.
* `horizontalDistance_ne_top`, `horizontalHomeomorph`: the theorem for distributions. Here the
  brackets are those of all fields with values in the distribution.
* `edist_le_mul_controlDistance`, `edist_le_horizontalDistance`: comparison with the norm.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 5.4.
-/

@[expose] public section

open Set Filter MeasureTheory TopComb.LengthStructures
open scoped Topology ENNReal

namespace TopComb.CarnotCaratheodory

open LengthStructure

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The length of a velocity vector for a distribution -/

open scoped Classical in
/-- The length of a velocity vector for a distribution `H`: the norm on the subspace `H x`, and `∞`
outside. -/
noncomputable def horizontalNorm (H : E → Submodule ℝ E) (x v : E) : ℝ≥0∞ :=
  if v ∈ H x then ‖v‖ₑ else ∞

theorem horizontalNorm_of_mem {H : E → Submodule ℝ E} {x v : E} (h : v ∈ H x) :
    horizontalNorm H x v = ‖v‖ₑ := ite_eq_left h

theorem horizontalNorm_of_notMem {H : E → Submodule ℝ E} {x v : E} (h : v ∉ H x) :
    horizontalNorm H x v = ∞ := ite_eq_right h

theorem enorm_le_horizontalNorm (H : E → Submodule ℝ E) (x v : E) :
    ‖v‖ₑ ≤ horizontalNorm H x v := by
  by_cases h : v ∈ H x
  · rw [horizontalNorm_of_mem h]
  · rw [horizontalNorm_of_notMem h]
    exact le_top

theorem horizontalNorm_smul (H : E → Submodule ℝ E) (x : E) (k : ℝ) (v : E) :
    horizontalNorm H x (k • v) = ‖k‖ₑ * horizontalNorm H x v := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [horizontalNorm_of_mem (H x).zero_mem]
  · by_cases h : v ∈ H x
    · rw [horizontalNorm_of_mem h, horizontalNorm_of_mem ((H x).smul_mem k h), eNorm_smul]
    · rw [horizontalNorm_of_notMem h, horizontalNorm_of_notMem fun h' => h (by
        simpa [smul_smul, inv_mul_cancel₀ hk] using (H x).smul_mem k⁻¹ h'),
        ENNReal.mul_top (by simpa using hk)]

/-! ### The distances -/

section Fields

variable [Fintype ι]

/-- **The Carnot–Carathéodory length structure** of the fields `V i` on `Ω`: the paths are the
piecewise continuously differentiable paths `γ` in `Ω`, and the length is the integral of the
Euclidean norm of the smallest control with `γ' = Σ uᵢ Vᵢ(γ)`. It is `∞` if there is no such control
for the times `t` of a set of positive measure. -/
noncomputable def controlStructure (V : ι → E → E) (Ω : Set E) : LengthStructure Ω :=
  finslerOn (controlNorm V) (controlNorm_smul V) Ω

/-- **The Carnot–Carathéodory distance** of the fields `V i` on `Ω`, with values in `[0, ∞]`. The
type `(controlStructure V Ω).Space` is `Ω` with this distance. -/
noncomputable def controlDistance (V : ι → E → E) (Ω : Set E) (x y : Ω) : ℝ≥0∞ :=
  (controlStructure V Ω).pathEDist x y

variable {V : ι → E → E} {Ω : Set E}

/-- **Comparison with the norm.** If `Σ ‖Vᵢ‖ ≤ C` on `Ω`, then the norm distance is at most `C`
times the Carnot–Carathéodory distance. -/
theorem edist_le_mul_controlDistance {C : ℝ≥0∞} (hC : C ≠ ∞) (hC0 : C ≠ 0)
    (h : ∀ x ∈ Ω, ∑ i, ‖V i x‖ₑ ≤ C) (x y : Ω) : edist x y ≤ C * controlDistance V Ω x y :=
  edist_le_mul_pathEDist_finslerOn hC (fun x hx => enorm_le_mul_controlNorm_of_le hC0 (h x hx)) x y

/-- The Carnot–Carathéodory length structure of continuous fields is compatible with the topology.
In other words, the topology of the Carnot–Carathéodory distance is finer than that of `Ω`. -/
theorem isCompatible_controlStructure (hΩ : IsOpen Ω) (hV : ∀ i, ContinuousOn (V i) Ω) :
    (controlStructure V Ω).IsCompatible := by
  refine isCompatible_finslerOn fun x hx => ?_
  have hc : ContinuousAt (fun y => ∑ i, ‖V i y‖ₑ) x :=
    tendsto_finsetSum _ fun i _ => ((hV i).continuousAt (hΩ.mem_nhds hx)).eNorm
  have hfin : ∑ i, ‖V i x‖ₑ ≠ ∞ := by simp
  have hC0 : ∑ i, ‖V i x‖ₑ + 1 ≠ 0 := by simp
  have hC : ∑ i, ‖V i x‖ₑ + 1 ≠ ∞ := by simp
  refine ⟨(∑ i, ‖V i x‖ₑ + 1)⁻¹, by simp, ?_⟩
  filter_upwards [hc.eventually_lt_const (ENNReal.lt_add_right hfin one_ne_zero)] with y hy v
  rw [ENNReal.inv_mul_le_iff hC0 hC]
  exact enorm_le_mul_controlNorm_of_le hC0 hy.le v

/-- Different points have positive distance. -/
theorem controlDistance_eq_zero_iff (hΩ : IsOpen Ω) (hV : ∀ i, ContinuousOn (V i) Ω) {x y : Ω} :
    controlDistance V Ω x y = 0 ↔ x = y :=
  ⟨(isCompatible_controlStructure hΩ hV).eq_of_pathEDist_eq_zero, fun h =>
    h ▸ pathEDist_self _ x⟩

variable [FiniteDimensional ℝ E]

/-- **The theorem of Chow and Rashevsky**, continuity of the distance. Let the iterated brackets of
the fields `V i` of class `C²` span the space at each point of the open set `Ω`. Then the
Carnot–Carathéodory distance is continuous for the topology of `Ω`. -/
theorem continuous_toSpace_controlStructure (hΩ : IsOpen Ω) (hV : ∀ i, ContDiffOn ℝ 2 (V i) Ω)
    (hspan : IsBracketGenerating V Ω) : Continuous (controlStructure V Ω).toSpace :=
  continuous_toSpace_finslerOn hΩ hV hspan fun i _ _ =>
    ⟨1, ENNReal.one_ne_top, .of_forall fun x => controlNorm_self_le V x i⟩

/-- **The theorem of Chow and Rashevsky**, finiteness of the distance (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 5.4.6 and Exercise 5.4.9). Let the iterated
brackets of the fields `V i` of class `C²` span the space at each point of the connected open
set `Ω`. Then the Carnot–Carathéodory distances are finite. -/
theorem controlDistance_ne_top (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hV : ∀ i, ContDiffOn ℝ 2 (V i) Ω) (hspan : IsBracketGenerating V Ω) (x y : Ω) :
    controlDistance V Ω x y ≠ ∞ :=
  pathEDist_finslerOn_ne_top hΩ hconn hV hspan (fun i _ _ =>
    ⟨1, ENNReal.one_ne_top, .of_forall fun x => controlNorm_self_le V x i⟩) x y

/-- **The theorem of Chow and Rashevsky**, topology of the distance: the Carnot–Carathéodory
distance of a bracket generating family of fields of class `C²` induces the topology of `Ω`. -/
noncomputable def controlHomeomorph (hΩ : IsOpen Ω) (hV : ∀ i, ContDiffOn ℝ 2 (V i) Ω)
    (hspan : IsBracketGenerating V Ω) : Ω ≃ₜ (controlStructure V Ω).Space :=
  LengthStructure.homeomorph
    (isCompatible_controlStructure hΩ fun i => (hV i).continuousOn)
    (continuous_toSpace_controlStructure hΩ hV hspan)

end Fields

/-! ### Distributions -/

section Distributions

/-- **The sub-Riemannian length structure** of the distribution `H` on `Ω`: the paths are the
piecewise continuously differentiable paths `γ` in `Ω`, and the length is the length for the norm if
`γ'(t) ∈ H (γ t)` for almost all `t`, and `∞` otherwise. -/
noncomputable def horizontalStructure (H : E → Submodule ℝ E) (Ω : Set E) : LengthStructure Ω :=
  finslerOn (horizontalNorm H) (horizontalNorm_smul H) Ω

/-- **The Carnot–Carathéodory distance** of the distribution `H` on `Ω`, with values in `[0, ∞]`. -/
noncomputable def horizontalDistance (H : E → Submodule ℝ E) (Ω : Set E) (x y : Ω) : ℝ≥0∞ :=
  (horizontalStructure H Ω).pathEDist x y

/-- The fields of class `C^∞` on `Ω` with values in the distribution `H`. -/
def horizontalFields (H : E → Submodule ℝ E) (Ω : Set E) : Set (E → E) :=
  {X | ContDiffOn ℝ (⊤ : ℕ∞) X Ω ∧ ∀ x ∈ Ω, X x ∈ H x}

variable {H : E → Submodule ℝ E} {Ω : Set E}

/-- **Comparison with the norm**: the norm distance is at most the Carnot–Carathéodory distance. -/
theorem edist_le_horizontalDistance (x y : Ω) : edist x y ≤ horizontalDistance H Ω x y := by
  have := edist_le_mul_pathEDist_finslerOn (hF := horizontalNorm_smul H) (Ω := Ω)
    ENNReal.one_ne_top (fun x _ v => by rw [one_mul]; exact enorm_le_horizontalNorm H x v) x y
  rwa [one_mul] at this

theorem isCompatible_horizontalStructure : (horizontalStructure H Ω).IsCompatible :=
  isCompatible_finslerOn fun x _ => ⟨1, one_pos, .of_forall fun y v => by
    rw [one_mul]; exact enorm_le_horizontalNorm H y v⟩

variable [FiniteDimensional ℝ E]

theorem continuous_toSpace_horizontalStructure (hΩ : IsOpen Ω)
    (hspan : IsBracketGenerating (fun X : horizontalFields H Ω => (X : E → E)) Ω) :
    Continuous (horizontalStructure H Ω).toSpace := by
  refine continuous_toSpace_finslerOn hΩ (fun X => X.2.1.of_le (by simp)) hspan
    fun X a ha => ⟨‖(X : E → E) a‖ₑ + 1, by simp, ?_⟩
  have hc : ContinuousAt (fun y => ‖(X : E → E) y‖ₑ) a :=
    (X.2.1.continuousOn.continuousAt (hΩ.mem_nhds ha)).eNorm
  filter_upwards [hc.eventually_lt_const (ENNReal.lt_add_right (by simp) one_ne_zero),
    hΩ.mem_nhds ha] with y hy hyΩ
  rw [horizontalNorm_of_mem (X.2.2 y hyΩ)]
  exact hy.le

/-- **The theorem of Chow and Rashevsky for distributions** (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Section 5.4.2). Let the iterated brackets of the smooth fields
with values in the distribution `H` span the space at each point of the connected open set `Ω`. Then
the Carnot–Carathéodory distances of `H` are finite. -/
theorem horizontalDistance_ne_top (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hspan : IsBracketGenerating (fun X : horizontalFields H Ω => (X : E → E)) Ω) (x y : Ω) :
    horizontalDistance H Ω x y ≠ ∞ :=
  have := isPreconnected_iff_preconnectedSpace.1 hconn
  pathEDist_ne_top_of_continuous_toSpace (continuous_toSpace_horizontalStructure hΩ hspan) x y

/-- The Carnot–Carathéodory distance of a bracket generating distribution induces the topology
of `Ω`. -/
noncomputable def horizontalHomeomorph (hΩ : IsOpen Ω)
    (hspan : IsBracketGenerating (fun X : horizontalFields H Ω => (X : E → E)) Ω) :
    Ω ≃ₜ (horizontalStructure H Ω).Space :=
  LengthStructure.homeomorph isCompatible_horizontalStructure
    (continuous_toSpace_horizontalStructure hΩ hspan)

end Distributions

end TopComb.CarnotCaratheodory
