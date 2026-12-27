module

public import TopComb.Polytopes.TriangulationVectors

/-!
# Piecewise linear maps on the polygon on the parabola

A triangulation of the polygon with the vertices `(i, i ^ 2)`, `0 ≤ i ≤ n`, and points `p i` of a
vector space give a continuous map on the polygon that is affine on each triangle and has the value
`p i` at `(i, i ^ 2)`. Its integral, multiplied by three, is the vector of the triangulation.

* `TopComb.Polytopes.exists_piecewiseLinear_integral_eq_treeVector`: this map and its integral.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Example 9.14 and Theorem 9.15.
-/

@[expose] public section

namespace TopComb.Polytopes

open MeasureTheory Finset Convex TopComb.Subdivisions
open Set (range)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}

private theorem sum_three_weights {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W]
    [Module ℝ W] (i j k : ι) (a b c : ℝ) (q : ι → W) :
    ∑ l, (a • Pi.single i 1 + b • Pi.single j 1 + c • Pi.single k 1 : ι → ℝ) l • q l =
      a • q i + b • q j + c • q k := by
  simp [add_smul, sum_add_distrib, Pi.single_apply, ite_smul]

/-- **The vector of a triangulation as an integral**: there is a continuous map `γ` on the polygon
with the vertices `(i, i ^ 2)` that interpolates the points `p i` linearly on the triangles of the
tree `t`, and three times its integral is `treeVector p t 0`. Its values are convex combinations of
the points `p i`. If `π` is a linear map with
`π (p i) = (i, i ^ 2)`, then `γ` is a section of `π`. -/
theorem exists_piecewiseLinear_integral_eq_treeVector (hn : 2 ≤ n) (p : ℕ → V)
    {t : BinaryTree Unit} (ht : t.numNodes + 1 = n) :
    ∃ γ : Plane → V, ContinuousOn γ (convexHull ℝ (range (parabolaPoints n))) ∧
      (∀ i j k : ℕ, (i, j, k) ∈ triangles t 0 → ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
        γ (a • parabola i + b • parabola j + c • parabola k) = a • p i + b • p j + c • p k) ∧
      (∀ π : V →ₗ[ℝ] Plane, (∀ i ≤ n, π (p i) = parabola i) →
        ∀ x ∈ convexHull ℝ (range (parabolaPoints n)), π (γ x) = x) ∧
      (∀ x ∈ convexHull ℝ (range (parabolaPoints n)), γ x ∈ convexHull ℝ (p '' Set.Iic n)) ∧
      (3 : ℝ) • ∫ x in convexHull ℝ (range (parabolaPoints n)), γ x = treeVector p t 0 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have ht' : t.numNodes = m := by omega
  have ha := isConvexPolygon_parabolaPoints m
  set T := treeSubdivision (parabolaPoints (m + 1)) t with hTdef
  have hT : T.IsTriangulation := isTriangulation_treeSubdivision ha hm ht'
  refine ⟨fun x => ∑ i, T.coords x i • p i, ?_, fun i j k hx a b c h1 h2 h3 h4 => ?_,
    fun π hπ x hx => ?_, fun x hx => ?_, ?_⟩
  · have := Subdivision.continuousOn_coords hT
    fun_prop
  · have h5 := le_of_mem_triangles hx
    simp only at h5
    let i' : Fin (m + 2) := ⟨i, by omega⟩
    let j' : Fin (m + 2) := ⟨j, by omega⟩
    let k' : Fin (m + 2) := ⟨k, by omega⟩
    have hij : i' < j' := h5.2.1
    have hjk : j' < k' := h5.2.2.1
    have hC := (mem_treeSubdivision_iff ha hm ht' hij hjk).2 hx
    let w : Fin (m + 2) → ℝ := a • Pi.single i' 1 + b • Pi.single j' 1 + c • Pi.single k' 1
    have hrep : IsRep (parabolaPoints (m + 1)) w
        (a • parabola i + b • parabola j + c • parabola k) := by
      refine ⟨fun l => ?_, ?_, sum_three_weights i' j' k' a b c _⟩
      · have h6 (r : Fin (m + 2)) : (0 : ℝ) ≤ (Pi.single r 1 : Fin (m + 2) → ℝ) l := by
          rw [Pi.single_apply]
          split_ifs <;> simp
        exact add_nonneg (add_nonneg (mul_nonneg h1 (h6 _)) (mul_nonneg h2 (h6 _)))
          (mul_nonneg h3 (h6 _))
      · have := sum_three_weights i' j' k' a b c fun _ => (1 : ℝ)
        simp only [smul_eq_mul, mul_one, h4] at this
        exact this
    have h7 := Subdivision.coords_eq hT hC hrep fun l hl => by
      by_contra hcon
      simp only [mem_insert, mem_singleton, not_or] at hcon
      exact hl (by simp [w, hcon.1, hcon.2.1, hcon.2.2])
    simp only [h7]
    exact sum_three_weights i' j' k' a b c fun l : Fin (m + 2) => p l
  · simp_rw [map_sum, map_smul]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (T.isRep_coords hx).sum_smul
    rw [hπ i (Nat.lt_succ_iff.1 i.2)]
    rfl
  · have h := T.isRep_coords hx
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => h.nonneg i) h.sum_eq fun i _ =>
      subset_convexHull ℝ _ ⟨i, Nat.lt_succ_iff.1 i.2, rfl⟩
  · have hint := integrable_pi_iff.1 (integrableOn_coords volume hT)
    have h1 (i : Fin (m + 2)) : ∫ x in convexHull ℝ (range (parabolaPoints (m + 1))),
        T.coords x i = 3⁻¹ * gkzVector volume T i := by
      rw [← eval_integral hint, integral_coords volume hT, Pi.smul_apply, smul_eq_mul,
        finrank_euclideanSpace_fin]
      norm_num
    rw [integral_finsetSum _ fun i _ => (hint i).smul_const (p i)]
    simp_rw [integral_smul_const, h1, mul_smul]
    rw [← smul_sum, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul,
      ← gkzPoint_treeSubdivision hm p ht']
    rfl

end TopComb.Polytopes
