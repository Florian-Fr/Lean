module

public import TopComb.AlexandrovLimits.Limits
public import TopComb.Strainers.Dimension

/-!
# The dimension of limits of Alexandrov spaces

**The Hausdorff dimension of Alexandrov spaces is lower semicontinuous**: a limit of Alexandrov
spaces of curvature at least `κ` and dimension at most `n` has dimension at most `n` (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Corollary 10.8.25). The dimension is the
strainer number, and the finitely many points of a strainer have counterparts in all spaces that are
near the limit. The dimension can become smaller in the limit, see
`TopComb.AlexandrovLimits.Collapse`.

## Main results

* `ApproximatesFiniteSets.eventually_exists_isStrained`: strained points go over to near spaces.
* `ApproximatesFiniteSets.eventually_le_dimH`, `ApproximatesFiniteSets.dimH_le`: semicontinuity for
  every kind of limit that approximates finite sets.
* `isAlexandrov_and_dimH_le_of_tendsto`, `isAlexandrov_and_dimH_le_of_tendstoPointed`:
  Gromov–Hausdorff limits and limits of pointed spaces.
* `isClosed_setOf_isAlexandrov_and_dimH_le`: a closed subset of the Gromov–Hausdorff space.
-/

@[expose] public section

open Real Set Filter Metric TauCeti GromovHausdorff TopComb.LengthSpaces TopComb.AlexandrovSpaces
  TopComb.MetricConvergence TopComb.PointedConvergence TopComb.Strainers
open scoped Topology ENNReal

namespace TopComb.AlexandrovLimits

universe u

variable {ι : Type*} {l : Filter ι} {X : ι → Type u} [∀ i, MetricSpace (X i)] {κ : ℝ} {n : ℕ}

section Approximation

variable {Y : Type*} [MetricSpace Y]

/-- **Strained points go over to near spaces**: if `Y` contains an `(m, ε)`-strained point, then so
do almost all spaces of a family that approximates the finite subsets of `Y`. No curvature bound is
needed. -/
theorem ApproximatesFiniteSets.eventually_exists_isStrained (h : ApproximatesFiniteSets X l Y)
    {m : ℕ} {ε : ℝ} {q : Y} (hq : IsStrained κ m ε q) :
    ∀ᶠ i in l, ∃ p : X i, IsStrained κ m ε p := by
  obtain ⟨a, b, hab⟩ := hq
  obtain ⟨δ, hδ, H⟩ := hab.exists_forall_abs_sub_lt
  refine (h (Option (Fin m ⊕ Fin m)) (fun o => o.elim q (Sum.elim a b)) (δ / 2)
    (half_pos hδ)).mono fun i ⟨x, hx⟩ => ?_
  have hlt (s t : Option (Fin m ⊕ Fin m)) := (hx s t).trans_lt (half_lt_self hδ)
  exact ⟨x none, fun j => x (some (.inl j)), fun j => x (some (.inr j)),
    H (X i) _ _ _ (fun j => hlt none (some (.inl j))) (fun j => hlt none (some (.inr j)))
      (fun j k => hlt (some (.inl j)) (some (.inl k)))
      (fun j k => hlt (some (.inl j)) (some (.inr k)))
      fun j k => hlt (some (.inr j)) (some (.inr k))⟩

/-- **The dimension is lower semicontinuous**: if the dimension of the Alexandrov space `Y` is at
least `m`, then so is the dimension of almost all Alexandrov spaces of curvature at least `κ` in a
family that approximates the finite subsets of `Y`. -/
theorem ApproximatesFiniteSets.eventually_le_dimH [H : IsAlexandrov κ Y]
    (h : ApproximatesFiniteSets X l Y) {m : ℕ} (hm : (m : ℝ≥0∞) ≤ dimH (univ : Set Y)) :
    ∀ᶠ i in l, IsAlexandrov κ (X i) → (m : ℝ≥0∞) ≤ dimH (univ : Set (X i)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  rcases isEmpty_or_nonempty Y with hY | hY
  · rw [univ_eq_empty_iff.2 hY, dimH_empty] at hm
    exact absurd hm (not_le.2 (by exact_mod_cast hm0))
  have hs : (m : ℕ∞) ≤ strainerNumber κ Y := by
    rw [← H.strainerNumber_eq_dimH] at hm
    exact_mod_cast hm
  obtain ⟨q, hq⟩ := exists_isStrainedPoint_of_le hs
  refine (h.eventually_exists_isStrained hq).mono fun i ⟨p, hp⟩ hi => ?_
  exact IsStrainedPoint.le_dimH (κ := κ) hp univ_mem

/-- **Limits of `n`-dimensional Alexandrov spaces have dimension at most `n`**, for every kind of
limit that approximates finite sets. -/
theorem ApproximatesFiniteSets.dimH_le [H : IsAlexandrov κ Y] (h : ApproximatesFiniteSets X l Y)
    (hX : ∃ᶠ i in l, IsAlexandrov κ (X i) ∧ dimH (univ : Set (X i)) ≤ n) :
    dimH (univ : Set Y) ≤ n := by
  by_contra! hn
  have h1 : ((n + 1 : ℕ) : ℝ≥0∞) ≤ dimH (univ : Set Y) := by
    rcases H.exists_dimH_eq Y κ with h0 | ⟨m, hm⟩
    · rw [h0]; exact le_top
    · rw [hm] at hn ⊢
      exact_mod_cast hn
  obtain ⟨i, ⟨hi, hd⟩, hi'⟩ := (hX.and_eventually (h.eventually_le_dimH (κ := κ) h1)).exists
  have h2 := (hi' hi).trans hd
  exact absurd (by exact_mod_cast h2 : n + 1 ≤ n) (by omega)

end Approximation

/-! ### Limits -/

variable {Y : Type*} [MetricSpace Y] [CompleteSpace Y] {k : ι → ℝ}

/-- A lower bound for the curvature of the spaces near the limit. -/
private theorem frequently_isAlexandrov_sub_one (hk : Tendsto k l (𝓝 κ))
    (hX : ∃ᶠ i in l, IsAlexandrov (k i) (X i) ∧ dimH (univ : Set (X i)) ≤ n) :
    ∃ᶠ i in l, IsAlexandrov (κ - 1) (X i) ∧ dimH (univ : Set (X i)) ≤ n :=
  (hX.and_eventually (hk.eventually_const_lt (sub_one_lt κ))).mono fun _ ⟨⟨h, hn⟩, hi⟩ =>
    ⟨h.anti_curvature hi.le, hn⟩

/-- **Gromov–Hausdorff limits of finite-dimensional Alexandrov spaces** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Corollary 10.8.25): let `Y` be a complete limit of
Alexandrov spaces `X i` of curvature at least `k i` and dimension at most `n`, and let `k i`
converge to `κ`. Then `Y` is a proper Alexandrov space of curvature at least `κ` and dimension at
most `n`. If the `X i` are compact, then so is `Y`, see `compactSpace_of_tendsto`. -/
theorem isAlexandrov_and_dimH_le_of_tendsto
    (h : Tendsto (fun i => correspondenceEGHDist (X i) Y) l (𝓝 0)) (hk : Tendsto k l (𝓝 κ))
    (hX : ∃ᶠ i in l, IsAlexandrov (k i) (X i) ∧ dimH (univ : Set (X i)) ≤ n) :
    ProperSpace Y ∧ IsAlexandrov κ Y ∧ dimH (univ : Set Y) ≤ n := by
  have hp : ProperSpace Y := properSpace_of_tendsto h (hX.mono fun i ⟨hi, hn⟩ =>
    hi.properSpace_of_dimH_ne_top (X i) (k i) (hn.trans_lt (ENNReal.natCast_lt_top n)).ne)
  have : IsAlexandrov κ Y := isAlexandrov_of_tendsto h hk (hX.mono fun _ => And.left)
  have h' : IsAlexandrov (κ - 1) Y := this.anti_curvature (sub_one_lt κ).le
  exact ⟨hp, this, (approximatesFiniteSets_of_tendsto h).dimH_le (κ := κ - 1)
    (frequently_isAlexandrov_sub_one hk hX)⟩

/-- **Limits of pointed finite-dimensional Alexandrov spaces** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Corollary 10.8.25): let the pointed Alexandrov spaces
`(X i, p i)` of curvature at least `k i` and dimension at most `n` converge to the complete pointed
space `(Y, q)`, and let `k i` converge to `κ`. Then `Y` is a proper Alexandrov space of curvature at
least `κ` and dimension at most `n`. -/
theorem isAlexandrov_and_dimH_le_of_tendstoPointed {p : ∀ i, X i} {q : Y}
    (h : TendstoPointed p l q) (hk : Tendsto k l (𝓝 κ))
    (hX : ∃ᶠ i in l, IsAlexandrov (k i) (X i) ∧ dimH (univ : Set (X i)) ≤ n) :
    ProperSpace Y ∧ IsAlexandrov κ Y ∧ dimH (univ : Set Y) ≤ n := by
  obtain ⟨hp, hA⟩ := isAlexandrov_of_tendstoPointed h hk (hX.mono fun i ⟨hi, hn⟩ =>
    ⟨hi.properSpace_of_dimH_ne_top (X i) (k i) (hn.trans_lt (ENNReal.natCast_lt_top n)).ne, hi⟩)
  have h' : IsAlexandrov (κ - 1) Y := hA.anti_curvature (sub_one_lt κ).le
  exact ⟨hp, hA, (approximatesFiniteSets_of_tendstoPointed h).dimH_le (κ := κ - 1)
    (frequently_isAlexandrov_sub_one hk hX)⟩

/-! ### The Gromov–Hausdorff space -/

/-- The Hausdorff dimension of the space that Mathlib chooses in the isometry class of `X`. -/
theorem dimH_rep_toGHSpace (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    dimH (univ : Set (toGHSpace X).Rep) = dimH (univ : Set X) := by
  obtain ⟨e⟩ := toGHSpace_eq_toGHSpace_iff_isometryEquiv.1 (toGHSpace X).toGHSpace_rep
  rw [← e.dimH_image, image_univ, e.range_eq_univ]

/-- **The compact Alexandrov spaces of curvature at least `κ` and dimension at most `n` form a
closed subset of the Gromov–Hausdorff space.** -/
theorem isClosed_setOf_isAlexandrov_and_dimH_le (κ : ℝ) (n : ℕ) :
    IsClosed {p : GHSpace | IsAlexandrov κ p.Rep ∧ dimH (univ : Set p.Rep) ≤ n} := by
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.1 hp
  refine (isAlexandrov_and_dimH_le_of_tendsto (l := atTop) (X := fun n => (q n).Rep)
    (k := fun _ => κ) ?_ tendsto_const_nhds (.of_forall hq)).2
  rw [← tendsto_toGHSpace_iff]
  simpa only [GHSpace.toGHSpace_rep] using hlim

end TopComb.AlexandrovLimits
