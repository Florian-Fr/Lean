module

public import TopComb.GeometryOfNumbers.AntiBlockingBodies

/-!
# Simplices with vertices on the coordinate axes

The simplex `{x ≥ 0 | ∑ i, x i / a i ≤ 1}` in `ℝ^ι` with the vertices `0` and `a_i e_i`, `a_i > 0`.

* `axialSimplex a`, `convexHull_eq_axialSimplex`: the simplex and its vertices;
* `isAntiBlocking_axialSimplex`, `intercept_axialSimplex`: it is an anti-blocking body with the
  intercepts `a_i`;
* `IsAntiBlocking.axialSimplex_subset`: an anti-blocking body contains the simplex of its
  intercepts.
-/

@[expose] public section

open Finset Function

namespace TopComb.GeometryOfNumbers

variable {ι : Type*} [Fintype ι] {a : ι → ℝ}

/-- The simplex `{x ≥ 0 | ∑ i, x i / a i ≤ 1}`. -/
def axialSimplex (a : ι → ℝ) : Set (ι → ℝ) := {x | 0 ≤ x ∧ ∑ i, x i / a i ≤ 1}

theorem single_mem_axialSimplex [DecidableEq ι] (ha : ∀ i, 0 < a i) (i : ι) :
    Pi.single i (a i) ∈ axialSimplex a := by
  refine ⟨by simpa using (ha i).le, ?_⟩
  rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp [(ha i).ne']

theorem isAntiBlocking_axialSimplex (ha : ∀ i, 0 < a i) : IsAntiBlocking (axialSimplex a) := by
  have hsum : Continuous fun x : ι → ℝ => ∑ i, x i / a i := by fun_prop
  have hle (x : ι → ℝ) (hx : x ∈ axialSimplex a) (i : ι) : x i ≤ a i := by
    have h1 := (single_le_sum (f := fun j => x j / a j)
      (fun j _ => div_nonneg (hx.1 j) (ha j).le) (mem_univ i)).trans hx.2
    exact (div_le_one (ha i)).1 h1
  refine ⟨?_, ?_, ?_, fun x hx => hx.1, fun x hx y hy hyx => ⟨hy, le_trans ?_ hx.2⟩⟩
  · intro x hx y hy b c hb hc hbc
    have hx' : ∑ i, x i / a i ≤ 1 := hx.2
    have hy' : ∑ i, y i / a i ≤ 1 := hy.2
    refine ⟨fun i => add_nonneg (mul_nonneg hb (hx.1 i)) (mul_nonneg hc (hy.1 i)), ?_⟩
    change ∑ i, (b * x i + c * y i) / a i ≤ 1
    have h1 (i : ι) : (b * x i + c * y i) / a i = b * (x i / a i) + c * (y i / a i) := by ring
    rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib, ← mul_sum, ← mul_sum]
    calc _ ≤ b * 1 + c * 1 := by gcongr
      _ = 1 := by rw [mul_one, mul_one, hbc]
  · have hcl : IsClosed (axialSimplex a) :=
      (isClosed_Ici (a := (0 : ι → ℝ))).inter (isClosed_le hsum continuous_const)
    exact (isCompact_Icc (a := (0 : ι → ℝ)) (b := a)).of_isClosed_subset hcl
      fun x hx => ⟨hx.1, hle x hx⟩
  · let N : ℝ := Fintype.card ι + 1
    have hN : 0 < N := by positivity
    have hpos (i : ι) : 0 < a i / N := div_pos (ha i) hN
    refine ⟨fun i => a i / N / 2, mem_interior.2 ⟨Set.univ.pi fun i => Set.Ioo 0 (a i / N),
      fun x hx => ⟨fun i => (hx i trivial).1.le, ?_⟩,
      isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo,
      fun i _ => ⟨half_pos (hpos i), half_lt_self (hpos i)⟩⟩⟩
    calc ∑ i, x i / a i ≤ ∑ _i : ι, 1 / N := by
          refine sum_le_sum fun i _ => ?_
          rw [div_le_iff₀ (ha i)]
          exact (hx i trivial).2.le.trans_eq (by ring)
      _ = Fintype.card ι / N := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div]
      _ ≤ 1 := by rw [div_le_one hN]; simp only [N]; linarith
  · refine sum_le_sum fun i _ => ?_
    have := ha i
    gcongr
    exact hyx i

theorem intercept_axialSimplex [DecidableEq ι] (ha : ∀ i, 0 < a i) (i : ι) :
    intercept (axialSimplex a) i = a i := by
  have h := isAntiBlocking_axialSimplex ha
  refine le_antisymm ?_ ((h.single_mem_iff (ha i).le).1 (single_mem_axialSimplex ha i))
  have h1 := (h.isGreatest_intercept i).1.2.2
  rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same,
    div_le_one (ha i)] at h1
  exact h1

/-- The simplex is the convex hull of `0` and the points `a_i e_i`. -/
theorem convexHull_eq_axialSimplex [DecidableEq ι] (ha : ∀ i, 0 < a i) :
    convexHull ℝ (insert 0 (Set.range fun i : ι => Pi.single i (a i))) = axialSimplex a := by
  have h := isAntiBlocking_axialSimplex ha
  refine (convexHull_min ?_ h.convex).antisymm fun x hx => ?_
  · rintro _ (rfl | ⟨i, rfl⟩)
    · exact h.zero_mem
    · exact single_mem_axialSimplex ha i
  · exact mem_of_sum_div_le_one (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (Set.mem_insert _ _)) ha
      (fun i => subset_convexHull ℝ _ (.inr ⟨i, rfl⟩)) hx.1 hx.2

/-- An anti-blocking body contains the simplex with the same intercepts. -/
theorem IsAntiBlocking.axialSimplex_subset [DecidableEq ι] {B : Set (ι → ℝ)}
    (hB : IsAntiBlocking B) : axialSimplex (intercept B) ⊆ B :=
  fun _ hx => hB.mem_of_sum_div_le_one hx.1 hx.2

end TopComb.GeometryOfNumbers
