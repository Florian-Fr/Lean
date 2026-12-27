module

public import TopComb.MetricEmbeddings.Distortion
public import TopComb.MetricEmbeddings.FiniteSubsetsOfLp
public import TauCeti.Analysis.Convex.Polyhedron.Basic
import Mathlib.Data.Sym.Card

/-!
# The metric cone

A pseudometric on a set `V` with `n` elements is determined by its values on the `N = n (n - 1) / 2`
pairs of different points, and so the pseudometrics on `V` correspond to a subset of `ℝ^N`, the
metric cone. It is a convex polyhedron given by the inequalities `x ≥ 0` and the triangle
inequalities, and it has interior points, for example the metric with all distances `1`.

## Main definitions

* `metricCone V`: the vectors `(ρ(u, v))` of the pseudometrics `ρ` on `V`, in the space of the
  functions on the pairs of different points.

## Main results

* `mem_metricCone_iff`: the description by inequalities.
* `isConvexPolyhedron_metricCone`, `interior_metricCone_nonempty`: the metric cone is a convex
  polyhedron of full dimension.
* `exists_isMetric_iff`: the metrics correspond to the points with positive coordinates.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 15.5.
-/

@[expose] public section

open Finset Topology

namespace TopComb.MetricEmbeddings

variable {V : Type*}

/-- The number of pairs of different points of a set with `n` elements is `n (n - 1) / 2`. -/
theorem card_offDiag [Fintype V] [DecidableEq V] :
    Fintype.card (OffDiag V) = (Fintype.card V).choose 2 :=
  Sym2.card_subtype_not_diag

/-- The value of a function on the pairs of different points, extended by `0` to the diagonal. -/
noncomputable def pairValue (x : OffDiag V → ℝ) (u v : V) : ℝ :=
  open scoped Classical in if h : u ≠ v then x ⟨s(u, v), by simpa using h⟩ else 0

theorem pairValue_of_ne (x : OffDiag V → ℝ) {u v : V} (h : u ≠ v) :
    pairValue x u v = x ⟨s(u, v), by simpa using h⟩ := dite_eq_left h

theorem pairValue_self (x : OffDiag V → ℝ) (u : V) : pairValue x u u = 0 :=
  dite_eq_right (not_not.2 rfl)

theorem pairValue_comm (x : OffDiag V → ℝ) (u v : V) : pairValue x u v = pairValue x v u := by
  rcases eq_or_ne u v with rfl | h
  · rfl
  · rw [pairValue_of_ne x h, pairValue_of_ne x h.symm]
    congr 2
    exact Sym2.eq_swap

variable (V) in
/-- **The metric cone**: the points `(ρ(u, v))` of the space of the functions on the pairs of
different points of `V`, for all pseudometrics `ρ` on `V`
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5). -/
def metricCone : Set (OffDiag V → ℝ) :=
  {x | ∃ ρ : V → V → ℝ, IsPseudometric ρ ∧ ∀ u v (h : u ≠ v), x ⟨s(u, v), by simpa using h⟩ = ρ u v}

/-- The metric cone is given by the inequalities `x ≥ 0` and by the triangle inequalities for the
triples of different points. -/
theorem mem_metricCone_iff {x : OffDiag V → ℝ} : x ∈ metricCone V ↔ (∀ p, 0 ≤ x p) ∧
    ∀ u v w, u ≠ v → v ≠ w → u ≠ w → pairValue x u w ≤ pairValue x u v + pairValue x v w := by
  constructor
  · rintro ⟨ρ, hρ, h⟩
    have h1 : ∀ u v, u ≠ v → pairValue x u v = ρ u v := fun u v huv => by
      rw [pairValue_of_ne x huv, h u v huv]
    refine ⟨fun ⟨s, hs⟩ => ?_, fun u v w huv hvw huw => ?_⟩
    · induction s with | _ u v
      have huv : u ≠ v := by simpa using hs
      rw [h u v huv]
      exact hρ.nonneg u v
    · rw [h1 u w huw, h1 u v huv, h1 v w hvw]
      exact hρ.triangle u v w
  · rintro ⟨h1, h2⟩
    have h3 : ∀ u v, 0 ≤ pairValue x u v := fun u v => by
      rcases eq_or_ne u v with rfl | huv
      · rw [pairValue_self]
      · rw [pairValue_of_ne x huv]
        exact h1 _
    refine ⟨pairValue x, ⟨pairValue_self x, pairValue_comm x, fun u v w => ?_⟩,
      fun u v huv => (pairValue_of_ne x huv).symm⟩
    rcases eq_or_ne u v with rfl | huv
    · rw [pairValue_self, zero_add]
    rcases eq_or_ne v w with rfl | hvw
    · rw [pairValue_self, add_zero]
    rcases eq_or_ne u w with rfl | huw
    · rw [pairValue_self]
      exact add_nonneg (h3 _ _) (h3 _ _)
    exact h2 u v w huv hvw huw

/-- The points of the metric cone with positive coordinates are those of the metrics. -/
theorem exists_isMetric_iff {x : OffDiag V → ℝ} : (∃ ρ : V → V → ℝ, IsMetric ρ ∧
    ∀ u v (h : u ≠ v), x ⟨s(u, v), by simpa using h⟩ = ρ u v) ↔
      x ∈ metricCone V ∧ ∀ p, 0 < x p := by
  constructor
  · rintro ⟨ρ, hρ, h⟩
    refine ⟨⟨ρ, hρ.toIsPseudometric, h⟩, fun ⟨s, hs⟩ => ?_⟩
    induction s with | _ u v
    have huv : u ≠ v := by simpa using hs
    rw [h u v huv]
    exact hρ.pos huv
  · rintro ⟨⟨ρ, hρ, h⟩, hpos⟩
    refine ⟨ρ, IsMetric.of_ne hρ.self (fun u v huv => ?_) hρ.comm
      fun u v w _ _ _ => hρ.triangle u v w, h⟩
    rw [← h u v huv]
    exact hpos _

/-- **The metric cone is a convex polyhedron** (J. Matoušek, *Lectures on Discrete Geometry*,
Section 15.5). -/
theorem isConvexPolyhedron_metricCone [Finite V] : TauCeti.IsConvexPolyhedron (metricCone V) := by
  have := Fintype.ofFinite V
  let c : V → V → (OffDiag V → ℝ) →L[ℝ] ℝ := fun u v =>
    open scoped Classical in
      if h : u ≠ v then ContinuousLinearMap.proj ⟨s(u, v), by simpa using h⟩ else 0
  have hc : ∀ u v x, c u v x = pairValue x u v := fun u v x => by
    by_cases h : u ≠ v
    · rw [pairValue_of_ne x h]
      simp only [c, dite_eq_left h]
      rfl
    · rw [not_not] at h
      subst h
      rw [pairValue_self]
      simp [c]
  let T := {t : V × V × V // t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2}
  have h1 := TauCeti.isConvexPolyhedron_setOf_forall (E := OffDiag V → ℝ)
    (Sum.elim (fun p : OffDiag V => (-ContinuousLinearMap.proj p :
        (OffDiag V → ℝ) →L[ℝ] ℝ).toContinuousAffineMap)
      fun t : T => (c t.1.1 t.1.2.2 - (c t.1.1 t.1.2.1 + c t.1.2.1 t.1.2.2)).toContinuousAffineMap)
  convert h1 using 1
  ext x
  rw [mem_metricCone_iff]
  simp only [Set.mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    ContinuousLinearMap.coe_toContinuousAffineMap, _root_.sub_apply, _root_.add_apply,
    _root_.neg_apply, hc, sub_nonpos]
  refine and_congr (forall_congr' fun p => ?_) ⟨fun h t => h _ _ _ t.2.1 t.2.2.1 t.2.2.2,
    fun h u v w h2 h3 h4 => h ⟨(u, v, w), h2, h3, h4⟩⟩
  exact (neg_nonpos (a := x p)).symm

/-- **The metric cone has full dimension**: the metric with all distances `1` is an interior
point. -/
theorem one_mem_interior_metricCone [Finite V] :
    (fun _ => 1 : OffDiag V → ℝ) ∈ interior (metricCone V) := by
  have := Fintype.ofFinite V
  have h1 : Set.pi Set.univ (fun _ : OffDiag V => Set.Ioo (3 / 4 : ℝ) (5 / 4)) ⊆ metricCone V := by
    intro x hx
    rw [mem_metricCone_iff]
    refine ⟨fun p => ?_, fun u v w huv hvw huw => ?_⟩
    · have := (hx p trivial).1
      linarith
    · rw [pairValue_of_ne x huv, pairValue_of_ne x hvw, pairValue_of_ne x huw]
      have h1 := (hx ⟨s(u, v), by simpa using huv⟩ trivial).1
      have h2 := (hx ⟨s(v, w), by simpa using hvw⟩ trivial).1
      have h3 := (hx ⟨s(u, w), by simpa using huw⟩ trivial).2
      linarith
  exact interior_maximal h1 (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo)
    fun _ _ => ⟨by norm_num, by norm_num⟩

theorem interior_metricCone_nonempty [Finite V] : (interior (metricCone V)).Nonempty :=
  ⟨_, one_mem_interior_metricCone⟩

end TopComb.MetricEmbeddings
