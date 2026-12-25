module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact

/-!
# The probability simplex

`simplex K`, for a finite type `K`: the set of the points of `K → ℝ` with nonnegative coordinates of
sum `1`, with

* `closed_simplex`, `compact_simplex`, `convex_simplex`, `coord_le_one`;
* `single_mem_simplex`: the vertices `Pi.single i 1`;
* `convexHull_range_single_eq_simplex`: the simplex is the convex hull of its vertices;
* `simplexEquivStdSimplex`: the comparison with Mathlib's type `Convexity.StdSimplex ℝ K`, and
  `range_weights_eq_simplex`: `simplex K` is the set of the weight functions of `StdSimplex ℝ K`.

Mathlib's set `stdSimplex ℝ K` has the same definition; Mathlib has deprecated it in favor of the type
`Convexity.StdSimplex`.
-/

@[expose] public section

noncomputable section
open Finset Set
namespace TopComb

variable {J K : Type*} [Fintype J] [Fintype K]

/-- The closed probability simplex as a subset of the coordinate space. -/
def simplex (K : Type*) [Fintype K] : Set (K → ℝ) :=
  {p | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1}

theorem coord_le_one {p : J → ℝ} (h : p ∈ simplex J) (j : J) : p j ≤ 1 :=
  (Finset.single_le_sum (fun k _ => h.1 k) (Finset.mem_univ j)).trans_eq h.2

theorem closed_simplex (K : Type*) [Fintype K] : IsClosed (simplex K) := by
  have he : simplex K = Set.Ici 0 ∩ {p | ∑ j, p j = 1} := rfl
  rw [he]
  exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)

theorem compact_simplex (K : Type*) [Fintype K] : IsCompact (simplex K) :=
  (isCompact_Icc (a := (0 : K → ℝ)) (b := 1)).of_isClosed_subset (closed_simplex K)
    (fun _ hp => ⟨hp.1, coord_le_one hp⟩)

instance compactSpace_simplex (K : Type*) [Fintype K] : CompactSpace (simplex K) :=
  isCompact_iff_compactSpace.1 (compact_simplex K)

/-- The probability simplex is convex. -/
theorem convex_simplex (K : Type*) [Fintype K] : Convex ℝ (simplex K) := by
  refine fun f hf g hg a b ha hb hab => ⟨fun x => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hf.1 x)) (mul_nonneg hb (hg.1 x))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hf.2, hg.2, mul_one, mul_one, hab]

/-- The vertices of the probability simplex. -/
theorem single_mem_simplex [DecidableEq K] (i : K) : (Pi.single i 1 : K → ℝ) ∈ simplex K :=
  ⟨fun j => (Pi.single_nonneg.2 zero_le_one : (0 : K → ℝ) ≤ Pi.single i 1) j, by simp⟩

/-- The probability simplex is the convex hull of its vertices. -/
theorem convexHull_range_single_eq_simplex (K : Type*) [Fintype K] [DecidableEq K] :
    convexHull ℝ (Set.range fun i : K => (Pi.single i 1 : K → ℝ)) = simplex K := by
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_simplex K)) fun w hw => ?_
  · rintro _ ⟨i, rfl⟩
    exact single_mem_simplex i
  · have h := Finset.univ.centerMass_mem_convexHull (R := ℝ) (w := w)
      (z := fun i : K => (Pi.single i 1 : K → ℝ)) (fun i _ => hw.1 i) (hw.2.symm ▸ zero_lt_one)
      fun i _ => Set.mem_range_self i
    rw [Finset.univ.centerMass_eq_of_sum_1 _ hw.2] at h
    convert h using 1
    ext j
    simp [Finset.sum_apply, Pi.single_apply]

/-- The probability simplex and Mathlib's type `Convexity.StdSimplex ℝ K` of finitely supported
weights: a point of the simplex corresponds to the weights given by its coordinates. -/
def simplexEquivStdSimplex (K : Type*) [Fintype K] : simplex K ≃ Convexity.StdSimplex ℝ K where
  toFun p :=
    { weights := Finsupp.equivFunOnFinite.symm p.1
      nonneg := fun j => p.2.1 j
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        exact p.2.2 }
  invFun w := ⟨w.weights, fun j => w.nonneg j, by
    rw [← Finsupp.sum_fintype w.weights (fun _ r => r) fun _ => rfl]
    exact w.total⟩
  left_inv _ := rfl
  right_inv w := by
    ext j
    rfl

@[simp] theorem simplexEquivStdSimplex_weights_apply (p : simplex K) (j : K) :
    (simplexEquivStdSimplex K p).weights j = p.1 j :=
  rfl

@[simp] theorem coe_simplexEquivStdSimplex_symm_apply (w : Convexity.StdSimplex ℝ K) (j : K) :
    ((simplexEquivStdSimplex K).symm w).1 j = w.weights j :=
  rfl

/-- The probability simplex is the set of the weight functions of `Convexity.StdSimplex ℝ K`. -/
theorem range_weights_eq_simplex (K : Type*) [Fintype K] :
    (Set.range fun (w : Convexity.StdSimplex ℝ K) (j : K) => w.weights j) = simplex K := by
  refine Set.Subset.antisymm ?_ fun p hp => ⟨simplexEquivStdSimplex K ⟨p, hp⟩, rfl⟩
  rintro _ ⟨w, rfl⟩
  exact ((simplexEquivStdSimplex K).symm w).2

end TopComb

end
