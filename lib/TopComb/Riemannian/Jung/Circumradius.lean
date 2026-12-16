module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Circumradius and circumcenters in metric spaces

Section 7 of arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi, N. McBride) defines the
*circumradius* of a compact subset `A` of a metric space `M` as
`R(A) = inf_{m ∈ M} max_{a ∈ A} d(a, m)`, and calls a point `c` with
`max_{a ∈ A} d(a, c) = R(A)` a *circumcenter* of `A`.

Here `max_{a ∈ A} d(a, m)` is `TopComb.radiusAt A m`, the supremum of `dist a m` over `a ∈ A`
(it is attained when `A` is compact and nonempty), `R(A)` is `TopComb.circumradius A`, and
`TopComb.IsCircumcenter A c` says that `c` realizes the infimum.

## Main results

* `TopComb.exists_isCircumcenter`: in a compact metric space every set has a circumcenter, and
  `TopComb.exists_isCircumcenter_of_proper`: so does every bounded set in a proper space.
* `TopComb.circumradius_le_diam`: `R(A) ≤ diam A` for nonempty bounded `A`.
* `TopComb.exists_finite_lt_circumradius`: in a compact metric space the circumradius of `A` is
  approximated from below by circumradii of finite subsets of `A`;
  `TopComb.le_of_forall_finite_circumradius_le`: hence a bound `f(R(A')) ≤ b` for the finite
  subsets `A'` of `A`, with `f` continuous and monotone, passes to `A`.
-/

@[expose] public section

open Bornology Metric Set

namespace TopComb

variable {X : Type*} [PseudoMetricSpace X]

/-- `max_{a ∈ A} d(a, m)`, written as a supremum (it is `0` for empty `A`). -/
noncomputable def radiusAt (A : Set X) (m : X) : ℝ :=
  sSup ((fun a ↦ dist a m) '' A)

/-- The **circumradius** `R(A) = inf_{m} max_{a ∈ A} d(a, m)` (arXiv:2309.16648, Section 7). -/
noncomputable def circumradius (A : Set X) : ℝ :=
  ⨅ m : X, radiusAt A m

/-- A **circumcenter** of `A`: a point `c` with `max_{a ∈ A} d(a, c) = R(A)`. -/
def IsCircumcenter (A : Set X) (c : X) : Prop :=
  radiusAt A c = circumradius A

theorem bddAbove_image_dist {A : Set X} (hA : IsBounded A) (m : X) :
    BddAbove ((fun a ↦ dist a m) '' A) := by
  obtain ⟨C, hC⟩ := hA.subset_closedBall m
  exact ⟨C, by rintro _ ⟨a, ha, rfl⟩; exact hC ha⟩

theorem radiusAt_nonneg (A : Set X) (m : X) : 0 ≤ radiusAt A m :=
  Real.sSup_nonneg (by rintro _ ⟨a, -, rfl⟩; exact dist_nonneg)

theorem dist_le_radiusAt {A : Set X} (hA : IsBounded A) {a : X} (ha : a ∈ A) (m : X) :
    dist a m ≤ radiusAt A m :=
  le_csSup (bddAbove_image_dist hA m) ⟨a, ha, rfl⟩

theorem radiusAt_le {A : Set X} {m : X} {r : ℝ} (hr : 0 ≤ r) (h : ∀ a ∈ A, dist a m ≤ r) :
    radiusAt A m ≤ r := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp [radiusAt, hr]
  exact csSup_le (hne.image _) (by rintro _ ⟨a, ha, rfl⟩; exact h a ha)

theorem radiusAt_lt {A : Set X} (hA : IsCompact A) {m : X} {r : ℝ} (hr : 0 < r)
    (h : ∀ a ∈ A, dist a m < r) : radiusAt A m < r := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp [radiusAt, hr]
  obtain ⟨a, ha, hmax⟩ := hA.exists_isMaxOn hne (continuous_id.dist continuous_const).continuousOn
  exact (radiusAt_le dist_nonneg fun b hb ↦ hmax hb).trans_lt (h a ha)

/-- For compact nonempty `A` the supremum `max_{a ∈ A} d(a, m)` is attained. -/
theorem exists_dist_eq_radiusAt {A : Set X} (hA : IsCompact A) (hne : A.Nonempty) (m : X) :
    ∃ a ∈ A, dist a m = radiusAt A m := by
  obtain ⟨a, ha, hmax⟩ := hA.exists_isMaxOn hne (continuous_id.dist continuous_const).continuousOn
  exact ⟨a, ha, le_antisymm (dist_le_radiusAt hA.isBounded ha m)
    (radiusAt_le dist_nonneg fun b hb ↦ hmax hb)⟩

/-- `m ↦ max_{a ∈ A} d(a, m)` is `1`-Lipschitz. -/
theorem radiusAt_le_radiusAt_add {A : Set X} (hA : IsBounded A) (m m' : X) :
    radiusAt A m ≤ radiusAt A m' + dist m m' :=
  radiusAt_le (add_nonneg (radiusAt_nonneg _ _) dist_nonneg) fun a ha ↦
    (dist_triangle a m' m).trans (by
      rw [dist_comm m' m]; exact add_le_add_left (dist_le_radiusAt hA ha m') _)

theorem continuous_radiusAt {A : Set X} (hA : IsBounded A) : Continuous (radiusAt A) :=
  (LipschitzWith.of_le_add fun m m' ↦ radiusAt_le_radiusAt_add hA m m').continuous

theorem circumradius_le_radiusAt (A : Set X) (m : X) : circumradius A ≤ radiusAt A m :=
  ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact radiusAt_nonneg A m⟩ m

theorem circumradius_nonneg (A : Set X) : 0 ≤ circumradius A := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [circumradius]
  · exact le_ciInf fun m ↦ radiusAt_nonneg A m

theorem IsCircumcenter.of_isMinOn {A : Set X} {c : X} (h : ∀ m, radiusAt A c ≤ radiusAt A m) :
    IsCircumcenter A c :=
  haveI : Nonempty X := ⟨c⟩
  le_antisymm (le_ciInf h) (circumradius_le_radiusAt A c)

theorem IsCircumcenter.radiusAt_le {A : Set X} {c : X} (h : IsCircumcenter A c) (m : X) :
    radiusAt A c ≤ radiusAt A m :=
  h ▸ circumradius_le_radiusAt A m

/-- **Existence of a circumcenter** in a compact metric space, for any bounded set. -/
theorem exists_isCircumcenter [CompactSpace X] [Nonempty X] {A : Set X} (hA : IsBounded A) :
    ∃ c, IsCircumcenter A c := by
  obtain ⟨c, -, hc⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_radiusAt hA).continuousOn
  exact ⟨c, .of_isMinOn fun m ↦ hc (mem_univ m)⟩

/-- **Existence of a circumcenter** of a bounded nonempty set in a proper metric space. -/
theorem exists_isCircumcenter_of_proper [ProperSpace X] {A : Set X} (hA : IsBounded A)
    (hne : A.Nonempty) : ∃ c, IsCircumcenter A c := by
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall a₀ (radiusAt A a₀)).exists_isMinOn
    (nonempty_closedBall.2 (radiusAt_nonneg A a₀)) (continuous_radiusAt hA).continuousOn
  refine ⟨c, .of_isMinOn fun m ↦ ?_⟩
  by_cases hm : m ∈ closedBall a₀ (radiusAt A a₀)
  · exact hc hm
  · refine (hc (mem_closedBall_self (radiusAt_nonneg A a₀))).trans ?_
    rw [mem_closedBall, not_le, dist_comm] at hm
    exact hm.le.trans (dist_le_radiusAt hA ha₀ m)

theorem radiusAt_le_diam {A : Set X} (hA : IsBounded A) {a : X} (ha : a ∈ A) :
    radiusAt A a ≤ diam A :=
  radiusAt_le diam_nonneg fun _ hb ↦ dist_le_diam_of_mem hA hb ha

/-- `R(A) ≤ diam A` for a nonempty bounded set. -/
theorem circumradius_le_diam {A : Set X} (hA : IsBounded A) (hne : A.Nonempty) :
    circumradius A ≤ diam A :=
  let ⟨_, ha⟩ := hne
  (circumradius_le_radiusAt A _).trans (radiusAt_le_diam hA ha)

theorem radiusAt_mono {A B : Set X} (hAB : A ⊆ B) (hB : IsBounded B) (m : X) :
    radiusAt A m ≤ radiusAt B m :=
  radiusAt_le (radiusAt_nonneg B m) fun _ ha ↦ dist_le_radiusAt hB (hAB ha) m

theorem circumradius_mono {A B : Set X} (hAB : A ⊆ B) (hB : IsBounded B) :
    circumradius A ≤ circumradius B := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [circumradius]
  · exact le_ciInf fun m ↦ (circumradius_le_radiusAt A m).trans (radiusAt_mono hAB hB m)

/-- In a compact metric space the circumradius of `A` is approximated from below by the
circumradii of finite subsets of `A`. -/
theorem exists_finite_lt_circumradius [CompactSpace X] [Nonempty X] {A : Set X}
    (hA : IsBounded A) {r : ℝ} (hr : r < circumradius A) :
    ∃ A' ⊆ A, A'.Finite ∧ r < circumradius A' := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, subset_rfl, finite_empty, hr⟩
  -- The open sets `{m | r < dist a m}`, `a ∈ A`, cover `X`.
  have hcover : (univ : Set X) ⊆ ⋃ a ∈ A, {m | r < dist a m} := by
    intro m _
    have hm : r < radiusAt A m := hr.trans_le (circumradius_le_radiusAt A m)
    obtain ⟨a, ha, hlt⟩ := exists_lt_of_lt_csSup (hne.image _) hm
    obtain ⟨a, ha', rfl⟩ := ha
    exact mem_biUnion ha' hlt
  obtain ⟨t, htA, htfin, hsub⟩ := isCompact_univ.elim_finite_subcover_image
    (fun a _ ↦ isOpen_lt continuous_const (continuous_const.dist continuous_id)) hcover
  refine ⟨t, htA, htfin, ?_⟩
  have htb : IsBounded t := htfin.isBounded
  -- `m ↦ max_{a ∈ t} d(a, m)` exceeds `r` everywhere and attains its minimum.
  obtain ⟨c, -, hc⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_radiusAt htb).continuousOn
  have hcirc : IsCircumcenter t c := .of_isMinOn fun m ↦ hc (mem_univ m)
  rw [← hcirc]
  obtain ⟨a, ha, hlt⟩ := mem_iUnion₂.1 (hsub (mem_univ c))
  exact hlt.trans_le (dist_le_radiusAt htb ha c)

/-- **Circumradius bounds from finite subsets.** In a compact metric space, let `A` be bounded with
`R(A) > 0`, and `f` continuous and monotone on `[0, R(A)]`. If `f(R(A')) ≤ b` for every finite
nonempty `A' ⊆ A`, then `f(R(A)) ≤ b`. -/
theorem le_of_forall_finite_circumradius_le [CompactSpace X] {A : Set X} (hA : IsBounded A)
    (hR : 0 < circumradius A) {f : ℝ → ℝ} {b : ℝ} (hf : Continuous f)
    (hmono : MonotoneOn f (Icc 0 (circumradius A)))
    (hfin : ∀ A' ⊆ A, A'.Finite → A'.Nonempty → f (circumradius A') ≤ b) :
    f (circumradius A) ≤ b := by
  have hne (B : Set X) (hB : 0 < circumradius B) : B.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst h
    simp [circumradius, radiusAt] at hB
  have : Nonempty X := (hne A hR).to_subtype.map Subtype.val
  refine le_of_tendsto ((hf.tendsto _).mono_left
    (nhdsWithin_le_nhds (s := Iio (circumradius A)))) ?_
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr
  obtain ⟨A', hA'A, hA'f, hrA'⟩ := exists_finite_lt_circumradius hA hr.2
  exact (hmono ⟨hr.1.le, hr.2.le⟩ ⟨hr.1.le.trans hrA'.le, circumradius_mono hA'A hA⟩ hrA'.le).trans
    (hfin A' hA'A hA'f (hne A' (hr.1.trans hrA')))

end TopComb
