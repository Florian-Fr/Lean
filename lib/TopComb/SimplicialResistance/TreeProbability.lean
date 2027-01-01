module

public import TopComb.SimplicialResistance.ReducedResistance

/-!
# Inclusion probabilities in weighted spanning trees

Theorem 10.26 and Corollary 10.28 of arXiv:2511.10749v2. Doubling the
weight of a simplex increases the tree sum by exactly the contribution
of the trees containing it. On the matrix side this is a rank-one update.
-/

@[expose] public section

noncomputable section

open Finset Matrix TopComb.Laplacian
open TopComb.SetChain (RedHom facesFin mem_facesFin bdFace)

namespace TopComb.SimplicialResistance

variable {V : Type*} [Fintype V] [LinearOrder V] {K : Set (Finset V)}
  (W : FaceWeight K) {k : ℕ} {U : Finset (Finset V)}

/-- The weighted tree sum restricted to trees containing `s`. -/
def containing (k : ℕ) (s : Finset V) : ℝ :=
  ∑ T ∈ spanningTrees K k with s ∈ T, treeWeight W k T

/-- Double the weight of one face. -/
def doubled (s t : Finset V) : ℝ := W t * (if t = s then 2 else 1)

theorem sum_doubled (k : ℕ) (s : Finset V) :
    (∑ T ∈ spanningTrees K k, (∏ t ∈ T, doubled W s t) *
      (Nat.card (RedHom ℤ (skeletonWith K T k) k) : ℝ) ^ 2) =
      weightedTrees W (k+1) + containing W k s := by
  rw [weightedTrees,containing,sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  unfold doubled treeWeight
  rw [prod_mul_distrib,prod_ite_eq' T s (fun _ => (2 : ℝ))]
  split <;> ring

theorem reduced_doubled (U : Finset (Finset V)) (s : faces K (k+2)) :
    reducedLaplacian ℝ K U k (doubled W s.val) =
      reducedLaplacian ℝ K U k W +
        vecMulVec ((cutBoundary W k U).col s) ((cutBoundary W k U).col s) := by
  ext i j
  let f := fun t => W t * (bdFace ℝ t i.val * bdFace ℝ t j.val)
  have hs : s.val ∈ facesFin K (k+2) := by
    rw [← faces_eq_facesFin K (k+1)]
    exact s.property
  have he (t : Finset V) :
      doubled W s.val t * (bdFace ℝ t i.val * bdFace ℝ t j.val) =
        f t + if t = s.val then f t else 0 := by
    unfold doubled f
    split <;> ring
  simp only [reducedLaplacian, Matrix.add_apply, of_apply, he, Finset.sum_add_distrib,
    sum_ite_eq', ite_eq_left hs, vecMulVec_apply, col_apply, cutBoundary]
  change _ + f s.val = _ + _
  unfold f
  linear_combination -bdFace ℝ s.val i.val * bdFace ℝ s.val j.val *
    Real.sq_sqrt (weight_pos W s).le

/-- The fraction of the total tree weight contributed by trees containing a
simplex equals its weight times its effective resistance. -/
theorem Root.containing_eq (h : Root K U k) (ht : Finite (RedHom ℤ K k))
    (s : faces K (k+2)) :
    containing W k s.val = weightedTrees W (k+1) *
      (W s.val * resistance (boundary W (k+1)) (simplex W s)) := by
  have he := det_reducedLaplacian ℝ W.isLowerSet h.subset h.independent (doubled W s.val)
  rw [sum_doubled, reduced_doubled W U s, det_add_outer
    (isUnit_iff_ne_zero.mpr (h.det_pos W ht).ne'), ← h.reduced_resistance W ht s,
    h.det_reduced W] at he
  have hc : (relTorsion K U k : ℝ) ^ 2 ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (h.torsion_ne W.isLowerSet))
  rw [mul_assoc] at he
  have hh := mul_left_cancel₀ hc he
  rw [mul_add,mul_one] at hh
  exact (add_left_cancel hh).symm

/-- **Theorem 10.26**, Equation (67), for `d = k+1`. -/
theorem tree_ratio (hl : LowerFinite K k) (ht : Finite (RedHom ℤ K k))
    (s : faces K (k+2)) :
    containing W k s.val / weightedTrees W (k+1) =
      W s.val * resistance (boundary W (k+1)) (simplex W s) := by
  obtain ⟨U,h⟩ := hl.exists_root
  rw [h.containing_eq W ht s,div_eq_iff (weightedTrees_pos W ht).ne',mul_comm]

/-- Probability mass of a single tree in Equation (73). -/
def treeMass (k : ℕ) (T : Finset (Finset V)) : ℝ :=
  treeWeight W k T / weightedTrees W (k+1)

/-- The distribution in Equation (73) has positive mass on each tree and total one. -/
theorem tree_distribution (ht : Finite (RedHom ℤ K k)) :
    (∀ T ∈ spanningTrees K k, 0 < treeMass W k T) ∧
      ∑ T ∈ spanningTrees K k, treeMass W k T = 1 := by
  have hp := weightedTrees_pos W ht
  refine ⟨fun T h => div_pos (treeWeight_pos W (mem_spanningTrees.mp h)) hp,?_⟩
  unfold treeMass
  rw [← Finset.sum_div]
  exact div_self hp.ne'

/-- **Corollary 10.28.** The probability of inclusion of a simplex under
the distribution in Equation (73). -/
theorem inclusion_probability (hl : LowerFinite K k) (ht : Finite (RedHom ℤ K k))
    (s : faces K (k+2)) :
    (∑ T ∈ spanningTrees K k with s.val ∈ T, treeMass W k T) =
      W s.val * resistance (boundary W (k+1)) (simplex W s) := by
  unfold treeMass
  rw [← Finset.sum_div]
  exact tree_ratio W hl ht s

end TopComb.SimplicialResistance
