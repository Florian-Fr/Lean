module

public import TopComb.TverbergNumbers.CocycleSequences
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Barycentric subdivision of cochains on sequences of points

The barycentric subdivision of affine simplices `x 0, …, x k` of a vector space is defined by the
cone construction: the subdivision of `x` is the cone, with the barycenter of `x` as apex, over the
subdivision of the boundary of `x`. In this module the dual operators on cochains are used, for
functions of sequences `ℕ → E`.

* `subdivide k`, `subdivideHomotopy k`: the subdivision of cochains of degree `k` and the operator
  of the chain homotopy;
* `subdivide_alternatingSum`: the subdivision commutes with the coboundary;
* `sub_subdivide_eq`: a cocycle `β` of degree `k + 1` differs from its subdivision by the coboundary
  of `subdivideHomotopy k β`;
* `subdivide_congr`, `subdivideHomotopy_congr`: both operators are compatible with linear maps and
  depend only on the values of the cochain on the points of a convex set;
* `iterate_subdivide_eq_zero`: if a cochain is zero on all sequences of points of small mutual
  distance in a simplex, then an iterated subdivision of the cochain is zero on this simplex.
-/

@[expose] public section

noncomputable section

namespace TopComb.TverbergNumbers

open Finset

variable {E R : Type*} [CommRing R]

section Operators

variable [AddCommGroup E] [Module ℝ E]

/-- The barycenter of the points `x 0, …, x k`. -/
def bary (k : ℕ) (x : ℕ → E) : E := ((k : ℝ) + 1)⁻¹ • ∑ i ∈ range (k + 1), x i

/-- The barycentric subdivision of cochains of degree `k`. -/
def subdivide : ℕ → ((ℕ → E) → R) → (ℕ → E) → R
  | 0, β, x => β x
  | k + 1, β, x => alternatingSum (k + 2) (subdivide k fun y => β (push (bary (k + 1) x) y)) x

/-- The chain homotopy between the identity and the barycentric subdivision, as an operator from
cochains of degree `k + 1` to cochains of degree `k`. -/
def subdivideHomotopy : ℕ → ((ℕ → E) → R) → (ℕ → E) → R
  | 0, _, _ => 0
  | k + 1, γ, x => γ (push (bary (k + 1) x) x) -
      alternatingSum (k + 2) (subdivideHomotopy k fun y => γ (push (bary (k + 1) x) y)) x

theorem subdivide_zero (β : (ℕ → E) → R) : subdivide 0 β = β := rfl

theorem subdivide_succ (k : ℕ) (β : (ℕ → E) → R) (x : ℕ → E) : subdivide (k + 1) β x =
    alternatingSum (k + 2) (subdivide k fun y => β (push (bary (k + 1) x) y)) x := rfl

theorem subdivideHomotopy_succ (k : ℕ) (γ : (ℕ → E) → R) (x : ℕ → E) :
    subdivideHomotopy (k + 1) γ x = γ (push (bary (k + 1) x) x) -
      alternatingSum (k + 2) (subdivideHomotopy k fun y => γ (push (bary (k + 1) x) y)) x := rfl

theorem subdivide_sub (k : ℕ) (β γ : (ℕ → E) → R) :
    subdivide k (fun x => β x - γ x) = fun x => subdivide k β x - subdivide k γ x := by
  induction k generalizing β γ with
  | zero => rfl
  | succ k ih => funext x; simp only [subdivide_succ, ih, alternatingSum_sub]

theorem subdivideHomotopy_sub (k : ℕ) (β γ : (ℕ → E) → R) :
    subdivideHomotopy k (fun x => β x - γ x) =
      fun x => subdivideHomotopy k β x - subdivideHomotopy k γ x := by
  induction k generalizing β γ with
  | zero => funext x; simp [subdivideHomotopy]
  | succ k ih => funext x; simp only [subdivideHomotopy_succ, ih, alternatingSum_sub]; ring

theorem subdivideHomotopy_zero (k : ℕ) :
    subdivideHomotopy k (fun _ : ℕ → E => (0 : R)) = fun _ => 0 := by
  have := subdivideHomotopy_sub k (fun _ : ℕ → E => (0 : R)) fun _ => 0
  simpa using this

/-- The subdivision commutes with the coboundary. -/
theorem subdivide_alternatingSum (k : ℕ) (β : (ℕ → E) → R) :
    subdivide (k + 1) (alternatingSum (k + 2) β) = alternatingSum (k + 2) (subdivide k β) := by
  induction k generalizing β with
  | zero =>
    funext x
    rw [subdivide_succ, alternatingSum_cone]
    simp only [subdivide_zero]
    rw [alternatingSum_sub, alternatingSum_alternatingSum]
    simp
  | succ k ih =>
    funext x
    rw [subdivide_succ, alternatingSum_cone, subdivide_sub, alternatingSum_sub, ih,
      alternatingSum_alternatingSum]
    simp

/-- The identity of the chain homotopy in degree `0`. -/
theorem subdivideHomotopy_alternatingSum_zero (β : (ℕ → E) → R) (x : ℕ → E) :
    subdivideHomotopy 0 (alternatingSum 2 β) x = β x - subdivide 0 β x := by
  simp [subdivideHomotopy, subdivide_zero]

/-- The identity of the chain homotopy in positive degrees. -/
theorem subdivideHomotopy_alternatingSum (k : ℕ) (β : (ℕ → E) → R) (x : ℕ → E) :
    subdivideHomotopy (k + 1) (alternatingSum (k + 3) β) x =
      β x - subdivide (k + 1) β x - alternatingSum (k + 2) (subdivideHomotopy k β) x := by
  induction k generalizing β x with
  | zero =>
    rw [subdivideHomotopy_succ, alternatingSum_push, alternatingSum_cone, subdivideHomotopy_sub,
      alternatingSum_sub, subdivide_succ]
    have h : subdivideHomotopy 0 (alternatingSum 2 fun y => β (push (bary 1 x) y)) =
        fun _ => 0 := rfl
    simp only [zero_add, h, alternatingSum_zero, subdivide_zero]
    ring
  | succ k ih =>
    rw [subdivideHomotopy_succ, alternatingSum_push, alternatingSum_cone, subdivideHomotopy_sub,
      alternatingSum_sub, subdivide_succ]
    have h : subdivideHomotopy (k + 1) (alternatingSum (k + 3)
        fun y => β (push (bary (k + 1 + 1) x) y)) = fun z =>
        (fun y => β (push (bary (k + 1 + 1) x) y) -
          subdivide (k + 1) (fun y => β (push (bary (k + 1 + 1) x) y)) y) z -
          alternatingSum (k + 2)
            (subdivideHomotopy k fun y => β (push (bary (k + 1 + 1) x) y)) z :=
      funext fun z => ih _ z
    simp only [show k + 1 + 2 = k + 3 from rfl]
    rw [h, alternatingSum_sub, alternatingSum_alternatingSum, alternatingSum_sub]
    ring

/-- A cocycle of degree `k + 1` differs from its subdivision by a coboundary. -/
theorem sub_subdivide_eq (k : ℕ) (β : (ℕ → E) → R)
    (hβ : alternatingSum (k + 3) β = fun _ => 0) (x : ℕ → E) :
    β x - subdivide (k + 1) β x = alternatingSum (k + 2) (subdivideHomotopy k β) x := by
  have h := subdivideHomotopy_alternatingSum k β x
  rw [hβ, subdivideHomotopy_zero] at h
  linear_combination -h

end Operators

section Locality

variable [AddCommGroup E] [Module ℝ E] {C : Set E}

theorem bary_mem (hC : Convex ℝ C) {k : ℕ} {x : ℕ → E} (hx : ∀ i ≤ k, x i ∈ C) :
    bary k x ∈ C := by
  rw [bary, smul_sum]
  refine hC.sum_mem (fun _ _ => by positivity) ?_
    fun i hi => hx i (Nat.lt_succ_iff.mp (mem_range.mp hi))
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

theorem bary_map (A : E →ₗ[ℝ] E) {k : ℕ} {x x' : ℕ → E} (h : ∀ i ≤ k, x' i = A (x i)) :
    bary k x' = A (bary k x) := by
  rw [bary, bary, map_smul, map_sum]
  congr 1
  exact sum_congr rfl fun i hi => h i (Nat.lt_succ_iff.mp (mem_range.mp hi))

/-- The sequences `x`, `x'` such that `x i` lies in `C` and `x' i = A (x i)` for `i ≤ k`. -/
def MapsOn (A : E →ₗ[ℝ] E) (C : Set E) (k : ℕ) (x x' : ℕ → E) : Prop :=
  ∀ i ≤ k, x i ∈ C ∧ x' i = A (x i)

variable {A : E →ₗ[ℝ] E}

theorem MapsOn.skip {k i : ℕ} {x x' : ℕ → E} (h : MapsOn A C (k + 1) x x') :
    MapsOn A C k (skip i x) (TverbergNumbers.skip i x') := by
  intro j hj
  by_cases hji : j < i
  · rw [skip_of_lt hji, skip_of_lt hji]
    exact h j (by omega)
  · rw [skip_of_le (by omega), skip_of_le (by omega)]
    exact h (j + 1) (by omega)

theorem MapsOn.push {k : ℕ} {x x' : ℕ → E} (h : MapsOn A C k x x') {b : E} (hb : b ∈ C) :
    MapsOn A C (k + 1) (push b x) (TverbergNumbers.push (A b) x') := by
  intro j hj
  cases j with
  | zero => exact ⟨hb, rfl⟩
  | succ j => exact h j (by omega)

theorem MapsOn.bary (hC : Convex ℝ C) {k : ℕ} {x x' : ℕ → E} (h : MapsOn A C k x x') :
    TverbergNumbers.bary k x ∈ C ∧ TverbergNumbers.bary k x' = A (TverbergNumbers.bary k x) :=
  ⟨bary_mem hC fun i hi => (h i hi).1, bary_map A fun i hi => (h i hi).2⟩

theorem alternatingSum_congr {k : ℕ} {β β' : (ℕ → E) → R}
    (h : ∀ x x', MapsOn A C k x x' → β' x' = β x) {x x' : ℕ → E} (m : ℕ)
    (hx : MapsOn A C (k + 1) x x') : alternatingSum m β' x' = alternatingSum m β x :=
  sum_congr rfl fun _ _ => by rw [h _ _ hx.skip]

/-- The subdivision is compatible with linear maps, and depends only on the values of the cochain
on the points of a convex set. -/
theorem subdivide_congr (hC : Convex ℝ C) (k : ℕ) {β β' : (ℕ → E) → R}
    (h : ∀ x x', MapsOn A C k x x' → β' x' = β x) {x x' : ℕ → E} (hx : MapsOn A C k x x') :
    subdivide k β' x' = subdivide k β x := by
  induction k generalizing β β' x x' with
  | zero => exact h _ _ hx
  | succ k ih =>
    obtain ⟨hb, hb'⟩ := hx.bary hC
    rw [subdivide_succ, subdivide_succ, hb']
    exact alternatingSum_congr (fun y y' hy => ih (fun z z' hz => h _ _ (hz.push hb)) hy) _ hx

/-- The homotopy is compatible with linear maps, and depends only on the values of the cochain on
the points of a convex set. -/
theorem subdivideHomotopy_congr (hC : Convex ℝ C) (k : ℕ) {β β' : (ℕ → E) → R}
    (h : ∀ x x', MapsOn A C (k + 1) x x' → β' x' = β x) {x x' : ℕ → E}
    (hx : MapsOn A C k x x') : subdivideHomotopy k β' x' = subdivideHomotopy k β x := by
  induction k generalizing β β' x x' with
  | zero => rfl
  | succ k ih =>
    obtain ⟨hb, hb'⟩ := hx.bary hC
    rw [subdivideHomotopy_succ, subdivideHomotopy_succ, hb', h _ _ (hx.push hb)]
    congr 1
    exact alternatingSum_congr (fun y y' hy => ih (fun z z' hz => h _ _ (hz.push hb)) hy) _ hx

end Locality

section Mesh

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The simplex with the vertices `x 0, …, x k`. -/
def hull (k : ℕ) (x : ℕ → E) : Set E := convexHull ℝ (x '' Set.Iic k)

theorem mem_hull {k i : ℕ} (hi : i ≤ k) (x : ℕ → E) : x i ∈ hull k x :=
  subset_convexHull ℝ _ ⟨i, hi, rfl⟩

theorem hull_subset {C : Set E} (hC : Convex ℝ C) {k : ℕ} {x : ℕ → E} (hx : ∀ i ≤ k, x i ∈ C) :
    hull k x ⊆ C :=
  convexHull_min (by rintro _ ⟨i, hi, rfl⟩; exact hx i hi) hC

theorem skip_mem_hull {k i j : ℕ} (hj : j ≤ k) (x : ℕ → E) : skip i x j ∈ hull (k + 1) x := by
  by_cases hji : j < i
  · rw [skip_of_lt hji]
    exact mem_hull (by omega) x
  · rw [skip_of_le (by omega)]
    exact mem_hull (by omega) x

/-- The distance of the barycenter of `x 0, …, x k` to a point of the simplex. -/
theorem dist_bary_le {k : ℕ} {x : ℕ → E} {D : ℝ} (hD : ∀ i ≤ k, ∀ j ≤ k, dist (x i) (x j) ≤ D)
    {y : E} (hy : y ∈ hull k x) : dist (bary k x) y ≤ k / (k + 1) * D := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h1 : hull k x ⊆ Metric.closedBall (bary k x) (k / (k + 1) * D) := by
    refine hull_subset (convex_closedBall _ _) fun j hj => ?_
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    have h2 : bary k x - x j = ((k : ℝ) + 1)⁻¹ • ∑ i ∈ range (k + 1), (x i - x j) := by
      rw [sum_sub_distrib, sum_const, card_range, smul_sub, bary, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul]
      push_cast
      rw [inv_mul_cancel₀ hk.ne', one_smul]
    have h3 : ‖∑ i ∈ range (k + 1), (x i - x j)‖ ≤ k * D := by
      rw [← add_sum_erase _ _ (mem_range.mpr (Nat.lt_succ_of_le hj)), sub_self, zero_add]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i ∈ (range (k + 1)).erase j, ‖x i - x j‖
          ≤ ∑ _i ∈ (range (k + 1)).erase j, D := sum_le_sum fun i hi => by
            rw [← dist_eq_norm]
            exact hD i (Nat.lt_succ_iff.mp (mem_range.mp (mem_of_mem_erase hi))) j hj
        _ = k * D := by
          rw [sum_const, card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le hj)), card_range,
            Nat.succ_sub_one, nsmul_eq_mul]
    rw [h2, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ((k : ℝ) + 1)⁻¹ * ‖∑ i ∈ range (k + 1), (x i - x j)‖
        ≤ ((k : ℝ) + 1)⁻¹ * (k * D) := by gcongr
      _ = k / (k + 1) * D := by ring
  have := h1 hy
  rwa [Metric.mem_closedBall, dist_comm] at this

/-- If a cochain is zero on all sequences of points of the simplex `x` with mutual distances at most
`k / (k + 1) * D`, where `D` bounds the diameter of `x`, its subdivision is zero on `x`. -/
theorem subdivide_eq_zero (k : ℕ) {β : (ℕ → E) → R} {x : ℕ → E} {D : ℝ}
    (hD : ∀ i ≤ k, ∀ j ≤ k, dist (x i) (x j) ≤ D)
    (hβ : ∀ y : ℕ → E, (∀ i ≤ k, y i ∈ hull k x) →
      (∀ i ≤ k, ∀ j ≤ k, dist (y i) (y j) ≤ k / (k + 1) * D) → β y = 0) :
    subdivide k β x = 0 := by
  induction k generalizing β x with
  | zero =>
    refine hβ x (fun i hi => mem_hull hi x) fun i hi j hj => ?_
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    simp
  | succ k ih =>
    have hD0 : 0 ≤ D := dist_nonneg.trans (hD 0 (by omega) 0 (by omega))
    rw [subdivide_succ]
    refine sum_eq_zero fun i _ => ?_
    have hskip : ∀ j ≤ k, skip i x j ∈ hull (k + 1) x := fun j hj => skip_mem_hull hj x
    have hb : bary (k + 1) x ∈ hull (k + 1) x :=
      bary_mem (convex_convexHull ℝ _) fun i hi => mem_hull hi x
    rw [ih (x := skip i x), mul_zero]
    · intro a ha b hb
      unfold skip
      split_ifs <;> exact hD _ (by omega) _ (by omega)
    · intro y hy hyD
      have hy' : ∀ j ≤ k, y j ∈ hull (k + 1) x := fun j hj =>
        hull_subset (convex_convexHull ℝ _) hskip (hy j hj)
      have hr : (k : ℝ) / (k + 1) * D ≤ ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1) * D := by
        refine mul_le_mul_of_nonneg_right ?_ hD0
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      refine hβ _ ?_ ?_
      · rintro (_ | j) hj
        · exact hb
        · exact hy' j (by omega)
      · rintro (_ | a) ha (_ | b) hb
        · rw [dist_self]
          positivity
        · exact dist_bary_le hD (hy' b (by omega))
        · rw [dist_comm]
          exact dist_bary_le hD (hy' a (by omega))
        · exact (hyD a (by omega) b (by omega)).trans hr

/-- The iterated subdivision of a cochain that is zero on the sequences of points of the simplex `x`
with small mutual distances. -/
theorem iterate_subdivide_eq_zero (k m : ℕ) {β : (ℕ → E) → R} {x : ℕ → E} {D : ℝ}
    (hD : ∀ i ≤ k, ∀ j ≤ k, dist (x i) (x j) ≤ D)
    (hβ : ∀ y : ℕ → E, (∀ i ≤ k, y i ∈ hull k x) →
      (∀ i ≤ k, ∀ j ≤ k, dist (y i) (y j) ≤ (k / (k + 1) : ℝ) ^ m * D) → β y = 0) :
    (subdivide k)^[m] β x = 0 := by
  induction m generalizing x D with
  | zero => exact hβ x (fun i hi => mem_hull hi x) (by simpa using hD)
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    refine subdivide_eq_zero k hD fun y hy hyD => ih hyD fun z hz hzD => hβ z (fun i hi =>
      hull_subset (convex_convexHull ℝ _) hy (hz i hi)) fun i hi j hj => ?_
    rw [pow_succ, mul_assoc]
    exact hzD i hi j hj

end Mesh

end TopComb.TverbergNumbers
