module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Basic.Real.Basic

/-!
# Increasing edge paths and active constraints

Let `P` be the set of the solutions of finitely many inequalities `g i x ≤ 0` in an affine subspace,
and let `c` be a linear functional. The inequality `i` is *active* for a vertex `v` if `g i x = 0`
at some point `x` of `P` with `c v < c x`. The number of steps of an increasing edge path that leads
from `v` to the top of `P` is bounded in `TopComb.Polytopes.KalaiKleitman` in terms of the dimension
and the number of active inequalities. This file contains the tools. The top is a point at which `c`
is maximal, or an edge that is a ray on which `c` is not bounded.

* `TopComb.Polytopes.rowPolyhedron A g I`: the solutions in `A` of the inequalities with index in
  `I`.
* `TopComb.Polytopes.IncreasingPath P c k u v`: there is an increasing edge path with at most `k`
  steps from `u` to `v`.
* `TopComb.Polytopes.ReachesTop P c k u`: there is an increasing edge path with at most `k` steps
  from `u` to the top; a ray counts as a step.
* `TopComb.Polytopes.exists_first_row`: a segment leaves the polyhedron at a point at which one of
  the inequalities is an equation.
* `TopComb.Polytopes.ReachesTop.of_subset`: **a path to the top of the polyhedron without some of
  the inequalities** gives a path to the top or to a point at which one of them is an equation.

## References

* G. Kalai, D. J. Kleitman, *A quasi-polynomial bound for the diameter of graphs of polyhedra*,
  Bull. Amer. Math. Soc. 26 (1992), 315–316.
* G. Kalai, *A subexponential randomized simplex algorithm*, Proc. 24th ACM Symposium on the Theory
  of Computing (1992), 475–482.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Theorem 3.10.
-/

@[expose] public section

open Set Module

namespace TopComb.Polytopes

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Increasing edge paths -/

/-- There is an increasing path of edges with at most `k` steps from `u` to `v`: in every step `c`
increases strictly, and the segment is an extreme subset of `P`. -/
inductive IncreasingPath (P : Set E) (c : E →ₗ[ℝ] ℝ) : ℕ → E → E → Prop
  /-- The path without steps. -/
  | refl (k : ℕ) (u : E) : IncreasingPath P c k u u
  /-- A first step and a path. -/
  | step {k : ℕ} {u v w : E} (hc : c u < c v) (he : IsExtreme ℝ P (segment ℝ u v))
      (h : IncreasingPath P c k v w) : IncreasingPath P c (k + 1) u w

/-- There is an increasing path of edges with at most `k` steps from `u` to the top of `P`: it ends
in a point at which `c` is maximal on `P`, or its last step is an unbounded edge on which `c`
increases. -/
inductive ReachesTop (P : Set E) (c : E →ₗ[ℝ] ℝ) : ℕ → E → Prop
  /-- The functional is maximal at `u`. -/
  | top (k : ℕ) {u : E} (h : ∀ x ∈ P, c x ≤ c u) : ReachesTop P c k u
  /-- The last step is an unbounded edge. -/
  | ray (k : ℕ) {u w : E} (hc : 0 < c w)
      (he : IsExtreme ℝ P ((fun t : ℝ => u + t • w) '' Ici 0)) : ReachesTop P c (k + 1) u
  /-- A first step and a path to the top. -/
  | step {k : ℕ} {u v : E} (hc : c u < c v) (he : IsExtreme ℝ P (segment ℝ u v))
      (h : ReachesTop P c k v) : ReachesTop P c (k + 1) u

variable {P F : Set E} {c : E →ₗ[ℝ] ℝ} {k l : ℕ} {u v w : E}

theorem IncreasingPath.mono (h : IncreasingPath P c k u v) (hkl : k ≤ l) :
    IncreasingPath P c l u v := by
  induction h generalizing l with
  | refl => exact .refl _ _
  | step hc he _ ih =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hkl)
    exact .step hc he (ih (by omega))

theorem ReachesTop.mono (h : ReachesTop P c k u) (hkl : k ≤ l) : ReachesTop P c l u := by
  induction h generalizing l with
  | top _ h => exact .top _ h
  | ray _ hc he =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hkl)
    exact .ray _ hc he
  | step hc he _ ih =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hkl)
    exact .step hc he (ih (by omega))

theorem IncreasingPath.le (h : IncreasingPath P c k u v) : c u ≤ c v := by
  induction h with
  | refl => exact le_rfl
  | step hc _ _ ih => exact hc.le.trans ih

theorem IncreasingPath.trans (h : IncreasingPath P c k u v) (h' : IncreasingPath P c l v w) :
    IncreasingPath P c (k + l) u w := by
  induction h with
  | refl => exact h'.mono (Nat.le_add_left _ _)
  | step hc he _ ih =>
    rw [Nat.add_right_comm]
    exact .step hc he (ih h')

theorem IncreasingPath.reachesTop (h : IncreasingPath P c k u v) (h' : ReachesTop P c l v) :
    ReachesTop P c (k + l) u := by
  induction h with
  | refl => exact h'.mono (Nat.le_add_left _ _)
  | step hc he _ ih =>
    rw [Nat.add_right_comm]
    exact .step hc he (ih h')

/-- Increasing paths in an extreme subset are increasing paths in the whole set. -/
theorem IncreasingPath.of_isExtreme (hF : IsExtreme ℝ P F) (h : IncreasingPath F c k u v) :
    IncreasingPath P c k u v := by
  induction h with
  | refl => exact .refl _ _
  | step hc he _ ih => exact .step hc (hF.trans he) ih

/-- A path to the top of an extreme subset ends in an unbounded edge, or at a point of the subset at
which the functional is maximal on the subset. -/
theorem ReachesTop.of_isExtreme (hF : IsExtreme ℝ P F) (hu : u ∈ F) (h : ReachesTop F c k u) :
    ReachesTop P c k u ∨ ∃ w ∈ F, IncreasingPath P c k u w ∧ ∀ x ∈ F, c x ≤ c w := by
  induction h with
  | top k h => exact Or.inr ⟨_, hu, .refl _ _, h⟩
  | ray k hc he => exact Or.inl (.ray k hc (hF.trans he))
  | step hc he _ ih =>
    rcases ih (he.subset (right_mem_segment ℝ _ _)) with h | ⟨w, hw, h, hmax⟩
    · exact Or.inl (.step hc (hF.trans he) h)
    · exact Or.inr ⟨w, hw, .step hc (hF.trans he) h, hmax⟩

/-- An end point of an edge is a vertex. -/
theorem mem_extremePoints_of_isExtreme_segment (he : IsExtreme ℝ P (segment ℝ u v)) :
    v ∈ P.extremePoints ℝ := by
  refine he.extremePoints_subset_extremePoints ⟨right_mem_segment ℝ u v, ?_⟩
  rintro _ hx _ hy ⟨a, b, ha, hb, hab, h⟩
  rw [segment_symm, segment_eq_image'] at hx hy
  obtain ⟨s, ⟨hs, -⟩, rfl⟩ := hx
  obtain ⟨t, ⟨ht, -⟩, rfl⟩ := hy
  dsimp only at h ⊢
  have h1 : (a * s + b * t) • (u - v) = 0 := by
    have h2 : a • (v + s • (u - v)) + b • (v + t • (u - v)) =
        (a + b) • v + (a * s + b * t) • (u - v) := by module
    rw [h2, hab, one_smul] at h
    exact add_eq_left.1 h
  rcases smul_eq_zero.1 h1 with h1 | h1
  · have : a * s = 0 := by nlinarith [mul_nonneg ha.le hs, mul_nonneg hb.le ht]
    rw [(mul_eq_zero.1 this).resolve_left ha.ne', zero_smul, add_zero]
  · rw [h1, smul_zero, add_zero]

theorem IncreasingPath.mem_extremePoints (h : IncreasingPath P c k u v)
    (hu : u ∈ P.extremePoints ℝ) : v ∈ P.extremePoints ℝ := by
  induction h with
  | refl => exact hu
  | step hc he _ ih => exact ih (mem_extremePoints_of_isExtreme_segment he)

/-! ### Systems of inequalities -/

variable {ι : Type*} {A : AffineSubspace ℝ E} {g : ι → (E →ᵃ[ℝ] ℝ)} {I J : Finset ι} {x y z : E}

/-- The set of the points of `A` that satisfy the inequalities `g i x ≤ 0` for `i ∈ I`. -/
def rowPolyhedron (A : AffineSubspace ℝ E) (g : ι → (E →ᵃ[ℝ] ℝ)) (I : Finset ι) : Set E :=
  {x | x ∈ A ∧ ∀ i ∈ I, g i x ≤ 0}

/-- The inequality `i` is active for `v`: at some point `x` of `P` with `c v < c x` it is an
equation. -/
def IsActive (P : Set E) (g : ι → (E →ᵃ[ℝ] ℝ)) (c : E →ₗ[ℝ] ℝ) (v : E) (i : ι) : Prop :=
  ∃ x ∈ P, c v < c x ∧ g i x = 0

theorem rowPolyhedron_anti (h : J ⊆ I) : rowPolyhedron A g I ⊆ rowPolyhedron A g J :=
  fun _ hx => ⟨hx.1, fun i hi => hx.2 i (h hi)⟩

theorem convex_rowPolyhedron : Convex ℝ (rowPolyhedron A g I) := by
  intro x hx y hy a b ha hb hab
  refine ⟨A.convex hx.1 hy.1 ha hb hab, fun i hi => ?_⟩
  rw [Convex.combo_affine_apply hab]
  exact add_nonpos (smul_nonpos_of_nonneg_of_nonpos ha (hx.2 i hi))
    (smul_nonpos_of_nonneg_of_nonpos hb (hy.2 i hi))

theorem affineMap_add_smul_sub (f : E →ᵃ[ℝ] ℝ) (x y : E) (t : ℝ) :
    f (x + t • (y - x)) = f x + t * (f y - f x) := by
  have h : f (t • (y - x) +ᵥ x) = f.linear (t • (y - x)) +ᵥ f x := f.map_vadd _ _
  have h' : f.linear (y -ᵥ x) = f y -ᵥ f x := f.linear_apply_vsub y x
  rw [vadd_eq_add, vadd_eq_add, map_smul, smul_eq_mul] at h
  rw [vsub_eq_sub, vsub_eq_sub] at h'
  rw [add_comm x, h, h', add_comm]

/-- **The first inequality on a segment**: if `x` satisfies the inequalities and `y ∈ A` does not,
then the segment from `x` to `y` leaves the polyhedron at a point `z` at which one of the
inequalities that `y` violates is an equation. -/
theorem exists_first_row (hx : x ∈ rowPolyhedron A g I) (hyA : y ∈ A)
    (hy : y ∉ rowPolyhedron A g I) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x + t • (y - x) ∈ rowPolyhedron A g I ∧
      ∃ i ∈ I, 0 < g i y ∧ g i (x + t • (y - x)) = 0 := by
  classical
  have hne : (I.filter fun i => 0 < g i y).Nonempty := by
    by_contra h
    refine hy ⟨hyA, fun i hi => ?_⟩
    by_contra h'
    exact h ⟨i, Finset.mem_filter.2 ⟨hi, not_le.1 h'⟩⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ (fun i => -g i x / (g i y - g i x)) hne
  obtain ⟨hjI, hjy⟩ := Finset.mem_filter.1 hj
  have hjx := hx.2 j hjI
  have hpos : 0 < g j y - g j x := by linarith
  have ht0 : 0 ≤ -g j x / (g j y - g j x) := div_nonneg (by linarith) hpos.le
  have ht1 : -g j x / (g j y - g j x) ≤ 1 := (div_le_one hpos).2 (by linarith)
  refine ⟨_, ht0, ht1, ⟨?_, fun i hi => ?_⟩, j, hjI, hjy, ?_⟩
  · have := AffineMap.lineMap_mem (-g j x / (g j y - g j x)) hx.1 hyA
    rwa [AffineMap.lineMap_apply_module', add_comm] at this
  · rw [affineMap_add_smul_sub]
    have hix := hx.2 i hi
    by_cases hiy : 0 < g i y
    · have h1 := hmin i (Finset.mem_filter.2 ⟨hi, hiy⟩)
      have h2 : 0 < g i y - g i x := by linarith
      have h3 := mul_le_mul_of_nonneg_right h1 h2.le
      rw [div_mul_cancel₀ _ h2.ne'] at h3
      linarith
    · nlinarith
  · rw [affineMap_add_smul_sub, div_mul_cancel₀ _ hpos.ne']
    ring

/-- The part of a polyhedron on a ray that starts at `x` and leaves the polyhedron is a segment, if
the inequalities that are violated on the ray are strict at `x`. -/
theorem exists_segment (hx : x ∈ rowPolyhedron A g I) (hyA : y ∈ A)
    (hy : y ∉ rowPolyhedron A g I) (hs : ∀ i ∈ I, 0 < g i y → g i x < 0) :
    ∃ t : ℝ, 0 < t ∧ x + t • (y - x) ∈ rowPolyhedron A g I ∧
      (∃ i ∈ I, 0 < g i y ∧ g i (x + t • (y - x)) = 0) ∧
      ∀ s : ℝ, 0 ≤ s → x + s • (y - x) ∈ rowPolyhedron A g I →
        x + s • (y - x) ∈ segment ℝ x (x + t • (y - x)) := by
  obtain ⟨t, ht0, -, hz, i, hi, hiy, hiz⟩ := exists_first_row hx hyA hy
  have hix := hs i hi hiy
  rw [affineMap_add_smul_sub] at hiz
  have ht : 0 < t := ht0.lt_of_ne fun h => by
    rw [← h] at hiz
    linarith
  refine ⟨t, ht, hz, ⟨i, hi, hiy, by rwa [affineMap_add_smul_sub]⟩, fun s hs0 hs' => ?_⟩
  have h1 := hs'.2 i hi
  rw [affineMap_add_smul_sub] at h1
  have hst : s ≤ t := by
    by_contra! h
    nlinarith
  rw [segment_eq_image']
  refine ⟨s / t, ⟨div_nonneg hs0 ht.le, (div_le_one ht).2 hst⟩, ?_⟩
  dsimp only
  rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht.ne']

/-- **Cutting an edge**: let `e` be an extreme subset of a polyhedron that is contained in a ray
from `x` to `y`. If more inequalities are imposed that are strict at `x`, and if `y` violates one of
them, then the part of `e` in the smaller polyhedron is an edge that ends at a point at which one of
the added inequalities is an equation. -/
theorem exists_cut (hJ : J ⊆ I) (hx : x ∈ rowPolyhedron A g I)
    (hs : ∀ i ∈ I, i ∉ J → g i x < 0) {e : Set E} (he : IsExtreme ℝ (rowPolyhedron A g J) e)
    (hsub : segment ℝ x y ⊆ e) (hray : ∀ q ∈ e, ∃ s : ℝ, 0 ≤ s ∧ q = x + s • (y - x))
    (hy : y ∉ rowPolyhedron A g I) (hc : c x < c y)
    (hseg : ∀ t : ℝ, 0 ≤ t → x + t • (y - x) ∈ rowPolyhedron A g I →
      x + t • (y - x) ∈ e) :
    ∃ z ∈ rowPolyhedron A g I, c x < c z ∧ IsExtreme ℝ (rowPolyhedron A g I) (segment ℝ x z) ∧
      ∃ i ∈ I, i ∉ J ∧ g i z = 0 := by
  have hyJ : y ∈ rowPolyhedron A g J := he.subset (hsub (right_mem_segment ℝ x y))
  have hiJ : ∀ i, 0 < g i y → i ∉ J := fun i hi h => (hyJ.2 i h).not_gt hi
  obtain ⟨t, ht, hz, ⟨i, hi, hiy, hiz⟩, hts⟩ :=
    exists_segment hx hyJ.1 hy fun i hi hiy => hs i hi (hiJ i hiy)
  refine ⟨_, hz, ?_, ?_, i, hi, hiJ i hiy, hiz⟩
  · rw [map_add, map_smul, map_sub, smul_eq_mul]
    nlinarith
  · have heq : segment ℝ x (x + t • (y - x)) = rowPolyhedron A g I ∩ e := by
      refine Subset.antisymm (fun q hq => ?_) fun q hq => ?_
      · have hq' := convex_rowPolyhedron.segment_subset hx hz hq
        refine ⟨hq', ?_⟩
        rw [segment_eq_image'] at hq
        obtain ⟨r, ⟨hr, -⟩, rfl⟩ := hq
        dsimp only at hq' ⊢
        rw [add_sub_cancel_left, smul_smul] at hq' ⊢
        exact hseg _ (mul_nonneg hr ht.le) hq'
      · obtain ⟨s, hs0, rfl⟩ := hray q hq.2
        exact hts s hs0 hq.1
    rw [heq]
    exact ⟨inter_subset_left, fun a ha b hb q hq hqab =>
      ⟨ha, he.left_mem_of_mem_openSegment (rowPolyhedron_anti hJ ha) (rowPolyhedron_anti hJ hb)
        hq.2 hqab⟩⟩

/-- **Omitting inequalities**: a path to the top of the polyhedron without the inequalities in
`I \ J` gives a path in the polyhedron itself to the top, or to a point at which one of the omitted
inequalities is an equation. The set `K` contains the omitted inequalities that can occur. -/
theorem ReachesTop.of_subset (hJ : J ⊆ I) {K : Set ι} (hu : u ∈ rowPolyhedron A g I)
    (hK : ∀ i ∈ I, i ∉ J → IsActive (rowPolyhedron A g I) g c u i → i ∈ K)
    (hKu : ∀ i ∈ I, i ∉ J → g i u = 0 → i ∈ K) (h : ReachesTop (rowPolyhedron A g J) c k u) :
    ReachesTop (rowPolyhedron A g I) c k u ∨
      ∃ i ∈ K, ∃ z ∈ rowPolyhedron A g I, IncreasingPath (rowPolyhedron A g I) c k u z ∧
        g i z = 0 := by
  induction h with
  | top k h => exact Or.inl (.top k fun x hx => h x (rowPolyhedron_anti hJ hx))
  | @ray k u w hc he =>
    by_cases hs : ∀ i ∈ I, i ∉ J → g i u < 0
    swap
    · push Not at hs
      obtain ⟨i, hi, hiJ, h0⟩ := hs
      have h0' := (hu.2 i hi).antisymm h0
      exact Or.inr ⟨i, hKu i hi hiJ h0', u, hu, .refl _ _, h0'⟩
    by_cases hall : ∀ t : ℝ, 0 ≤ t → u + t • w ∈ rowPolyhedron A g I
    · refine Or.inl (.ray k hc ⟨?_, fun a ha b hb => ?_⟩)
      · rintro _ ⟨t, ht, rfl⟩
        exact hall t ht
      · exact he.left_mem_of_mem_openSegment (rowPolyhedron_anti hJ ha) (rowPolyhedron_anti hJ hb)
    · push Not at hall
      obtain ⟨t, ht, hy⟩ := hall
      have ht' : 0 < t := ht.lt_of_ne fun h => hy (by rwa [← h, zero_smul, add_zero])
      obtain ⟨z, hz, hcz, hez, i, hi, hiJ, hiz⟩ := exists_cut (c := c) (y := u + t • w) hJ hu hs he
        (by
          rw [segment_eq_image']
          rintro _ ⟨s, ⟨hs, -⟩, rfl⟩
          exact ⟨s * t, mul_nonneg hs ht, by simp only [add_sub_cancel_left, smul_smul]⟩)
        (by
          rintro _ ⟨s, hs, rfl⟩
          refine ⟨s / t, div_nonneg hs ht, ?_⟩
          rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht'.ne'])
        hy (by rw [map_add, map_smul, smul_eq_mul]; nlinarith)
        fun s hs _ => ⟨s * t, mul_nonneg hs ht, by simp only [add_sub_cancel_left, smul_smul]⟩
      exact Or.inr ⟨i, hK i hi hiJ ⟨z, hz, hcz, hiz⟩, z, hz, .step hcz hez (.refl _ _), hiz⟩
  | @step k u v hc he _ ih =>
    by_cases hs : ∀ i ∈ I, i ∉ J → g i u < 0
    swap
    · push Not at hs
      obtain ⟨i, hi, hiJ, h0⟩ := hs
      have h0' := (hu.2 i hi).antisymm h0
      exact Or.inr ⟨i, hKu i hi hiJ h0', u, hu, .refl _ _, h0'⟩
    by_cases hv : v ∈ rowPolyhedron A g I
    · have he' : IsExtreme ℝ (rowPolyhedron A g I) (segment ℝ u v) :=
        ⟨convex_rowPolyhedron.segment_subset hu hv, fun a ha b hb =>
          he.left_mem_of_mem_openSegment (rowPolyhedron_anti hJ ha) (rowPolyhedron_anti hJ hb)⟩
      rcases ih hv (fun i hi hiJ ⟨x, hx, hcx, h0⟩ => hK i hi hiJ ⟨x, hx, hc.trans hcx, h0⟩)
        fun i hi hiJ h0 => hK i hi hiJ ⟨v, hv, hc, h0⟩ with h | ⟨i, hi, z, hz, hp, h0⟩
      · exact Or.inl (.step hc he' h)
      · exact Or.inr ⟨i, hi, z, hz, .step hc he' hp, h0⟩
    · obtain ⟨z, hz, hcz, hez, i, hi, hiJ, hiz⟩ := exists_cut (c := c) hJ hu hs
        (e := segment ℝ u v) he Subset.rfl
        (by
          rw [segment_eq_image']
          rintro _ ⟨s, hs, rfl⟩
          exact ⟨s, hs.1, rfl⟩) hv hc (fun t ht hmem => by
          rw [segment_eq_image']
          refine ⟨t, ⟨ht, ?_⟩, rfl⟩
          by_contra! h1
          refine hv ?_
          have := convex_rowPolyhedron.segment_subset hu hmem
          refine this ?_
          rw [segment_eq_image']
          refine ⟨t⁻¹, ⟨inv_nonneg.2 ht, inv_le_one_of_one_le₀ h1.le⟩, ?_⟩
          simp only [add_sub_cancel_left, smul_smul]
          rw [inv_mul_cancel₀ (by linarith), one_smul, add_sub_cancel])
      exact Or.inr ⟨i, hK i hi hiJ ⟨z, hz, hcz, hiz⟩, z, hz, .step hcz hez (.refl _ _), hiz⟩

end TopComb.Polytopes
