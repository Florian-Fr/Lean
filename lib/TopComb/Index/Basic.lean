module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-!
# The Z/2-index of a space with an involution

`IndexLE τ d`: there is an equivariant map to the antipodal `d`-sphere; ways to produce one from
coordinates (`indexLE_of_coordinates`, `indexLE_of_closed_tests`). `index τ`, the least such `d`, in
the reals extended by `⊤`; the empty space has index `-1`.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/Index.lean`,
`TopologicalFLM/Bounds.lean` (general part).
-/

/-!
# Sphere witnesses for upper bounds on the involution index

The target is the unit sphere of Euclidean (d+1)-space. We represent a map to
the sphere by its ambient continuous map together with the unit norm equation.
-/

noncomputable section
open Set
namespace TopComb

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- There is an equivariant map to the antipodal d-sphere. -/
def IndexLE (τ : X → X) (d : ℕ) : Prop :=
  ∃ u : C(X, EuclideanSpace ℝ (Fin (d + 1))),
    (∀ x, ‖u x‖ = 1) ∧ ∀ x, u (τ x) = -u x

theorem IndexLE.pullback {τ : X → X} {σ : Y → Y} {d : ℕ} (h : IndexLE σ d)
    (f : C(X, Y)) (hf : ∀ x, f (τ x) = σ (f x)) : IndexLE τ d := by
  obtain ⟨u, hu, ho⟩ := h
  exact ⟨u.comp f, fun x => hu (f x), fun x => by simp [hf, ho]⟩

theorem indexLE_of_nonzero {τ : X → X} {d : ℕ} (u : C(X, EuclideanSpace ℝ (Fin (d + 1))))
    (hn : ∀ x, u x ≠ 0) (ho : ∀ x, u (τ x) = -u x) : IndexLE τ d := by
  refine ⟨⟨fun x => NormedSpace.normalize (u x), ?_⟩, ?_, ?_⟩
  · exact (u.continuous.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))).smul u.continuous
  · exact fun x => NormedSpace.norm_normalize_eq_one_iff.mpr (hn x)
  · intro x
    change NormedSpace.normalize (u (τ x)) = -NormedSpace.normalize (u x)
    simp [ho, NormedSpace.normalize]

theorem indexLE_of_coordinates {τ : X → X} {d : ℕ} (u : Fin (d + 1) → X → ℝ)
    (hc : ∀ i, Continuous (u i)) (ho : ∀ i x, u i (τ x) = -u i x)
    (hn : ∀ x, ∃ i, u i x ≠ 0) : IndexLE τ d := by
  let f : C(X, EuclideanSpace ℝ (Fin (d + 1))) :=
    ⟨fun x => WithLp.toLp 2 (fun i => u i x), by fun_prop⟩
  apply indexLE_of_nonzero f
  · intro x h
    obtain ⟨i, hi⟩ := hn x
    exact hi (congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) => z i) h)
  · intro x
    ext i
    exact ho i x

/-- A family of d+1 closed tests distinguishing the two points of each
orbit gives an odd map by taking differences of distance functions. -/
theorem indexLE_of_closed_tests {E : Type*} [MetricSpace E] {d : ℕ}
    (τ : C(E, E)) (hi : Function.Involutive τ) (S : Fin (d + 1) → Set E)
    (hc : ∀ i, IsClosed (S i))
    (hs : ∀ x, ∃ i, (x ∈ S i ∧ τ x ∉ S i) ∨ (τ x ∈ S i ∧ x ∉ S i)) :
    IndexLE τ d := by
  apply indexLE_of_coordinates (fun i x => Metric.infDist x (S i) - Metric.infDist (τ x) (S i))
  · intro i
    exact (Metric.continuous_infDist_pt _).sub ((Metric.continuous_infDist_pt _).comp τ.continuous)
  · intro i x
    rw [hi x, neg_sub]
  · intro x
    obtain ⟨i, h⟩ := hs x
    refine ⟨i, sub_ne_zero.mpr ?_⟩
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · intro he
      exact h' (((hc i).mem_iff_infDist_zero ⟨x, h⟩).mpr (he.symm.trans (Metric.infDist_zero_of_mem h)))
    · intro he
      exact h' (((hc i).mem_iff_infDist_zero ⟨τ x, h⟩).mpr (he.trans (Metric.infDist_zero_of_mem h)))

end TopComb

end

/-!
## The index

The values lie in the reals with a top element, so there is a direct
comparison with a logarithmic upper bound. Finite values are integral.
-/

@[expose] public section

noncomputable section
open Set Topology
namespace TopComb

variable {X : Type*} [TopologicalSpace X]

/-- The least sphere dimension admitting a continuous equivariant map.
The empty space has index −1 and absence of any such map gives index +∞. -/
def index (τ : X → X) : WithTop ℝ := by
  classical
  exact if Nonempty X then
    if h : ∃ d, IndexLE τ d then ↑(Nat.find h : ℝ) else ⊤
  else ↑(-1 : ℝ)

theorem index_empty [IsEmpty X] (τ : X → X) : index τ = ↑(-1 : ℝ) := by
  simp [index, not_nonempty_iff.mpr inferInstance]

theorem IndexLE.index_le {τ : X → X} {d : ℕ} (h : IndexLE τ d) {r : ℝ} (hr : (d : ℝ) ≤ r) :
    index τ ≤ (r : WithTop ℝ) := by
  classical
  have he : ∃ k, IndexLE τ k := ⟨d, h⟩
  by_cases hx : Nonempty X
  · rw [index, ite_eq_left hx, dite_eq_left he, WithTop.coe_le_coe]
    exact le_trans (by exact_mod_cast Nat.find_min' he h) hr
  · rw [index, ite_eq_right hx, WithTop.coe_le_coe]
    exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) d]) hr

end TopComb

end

end
