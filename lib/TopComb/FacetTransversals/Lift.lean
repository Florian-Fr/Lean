module

public import TopComb.NearlyNeighborly.PolytopalPoints
public import TopComb.Polytope.Cyclic
public import TopComb.FacetTransversals.Basic

/-!
# Facets of lifted points on a moment curve

For a point of the moment curve in dimension `d`, append an arbitrary height.
The divided differences of order `d + 1` determine the orientation of the
resulting point configuration. This gives constructions for transversal bounds
in Sections 4 and 5 of arXiv:2407.19693.
-/

@[expose] public section

open Finset Polynomial TopComb.Polytope TopComb.NearlyNeighborly

namespace TopComb.FacetTransversals

noncomputable section

variable {ι : Type*} [DecidableEq ι] {d : ℕ} {x z : ι → ℝ} {U F : Finset ι}

/-- The leading coefficient of the interpolating polynomial at the selected nodes. -/
def difference (x z : ι → ℝ) (U : Finset ι) : ℝ :=
  ∑ i ∈ U, z i / ∏ j ∈ U.erase i, (x i - x j)

theorem coeff_interpolate (hx : Function.Injective x) (z : ι → ℝ) (U : Finset ι) :
    (Lagrange.interpolate U x z).coeff (#U - 1) = difference x z U := by
  rw [Lagrange.coeff_eq_sum hx.injOn (Lagrange.degree_interpolate_lt _ hx.injOn)]
  exact sum_congr rfl fun i hi => by rw [Lagrange.eval_interpolate_at_node _ hx.injOn hi]

theorem difference_add (x z w : ι → ℝ) (U : Finset ι) :
    difference x (fun i => z i + w i) U = difference x z U + difference x w U := by
  simp only [difference, add_div, sum_add_distrib]

theorem difference_sub_mul (x z w : ι → ℝ) (U : Finset ι) (a : ℝ) :
    difference x (fun i => z i - a * w i) U =
      difference x z U - a * difference x w U := by
  simp only [difference, sub_div, sum_sub_distrib, mul_sum, mul_div_assoc]

theorem difference_monomial (hx : Function.Injective x) (hu : #U = d + 1) :
    difference x (fun i => x i ^ d) U = 1 := by
  have h := Lagrange.coeff_eq_sum (s := U) hx.injOn (P := (Polynomial.X : ℝ[X]) ^ d)
    (by rw [hu, degree_X_pow]; exact_mod_cast Nat.lt_succ_self _)
  simpa [difference, hu] using h.symm

/-- The error of interpolation is the next divided difference times the nodal
polynomial. -/
theorem interpolation_residual (hx : Function.Injective x) (z : ι → ℝ) {i : ι} (hi : i ∉ F) :
    z i - (Lagrange.interpolate F x z).eval (x i) =
      difference x z (insert i F) * ∏ j ∈ F, (x i - x j) := by
  let p := Lagrange.interpolate F x z
  let w := fun j => z j - p.eval (x j)
  have hz : difference x (fun j => p.eval (x j)) (insert i F) = 0 := by
    have hp : p.degree < #F := Lagrange.degree_interpolate_lt _ hx.injOn
    have hp' : p.degree < #(insert i F) := by
      rw [card_insert_of_notMem hi]
      exact hp.trans (by exact_mod_cast Nat.lt_succ_self _)
    rw [difference, ← Lagrange.coeff_eq_sum hx.injOn hp',
      card_insert_of_notMem hi,
      Nat.add_sub_cancel]
    exact coeff_eq_zero_of_degree_lt hp
  have hw : difference x w (insert i F) = difference x z (insert i F) := by
    simpa [w, hz] using difference_sub_mul x z (fun j => p.eval (x j)) (insert i F) 1
  rw [← hw, difference, sum_insert hi, sum_eq_zero (s := F) (by
    intro j hj
    simp only [w, p, Lagrange.eval_interpolate_at_node z hx.injOn hj, sub_self, zero_div]),
    add_zero, erase_insert hi]
  have hn : ∏ j ∈ F, (x i - x j) ≠ 0 :=
    prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun h => hi ((hx h).symm ▸ hj)
  exact (div_mul_cancel₀ _ hn).symm

/-- A lifted moment curve point. The height is coordinate zero. -/
def liftPoint (d : ℕ) (x z : ι → ℝ) (i : ι) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.cons (z i) (fun j : Fin d => x i ^ (j.val + 1)))

private def functional (d : ℕ) (p : ℝ[X]) (a : ℝ) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
  a • EuclideanSpace.proj 0 +
    ∑ j : Fin d, p.coeff (j.val + 1) • EuclideanSpace.proj j.succ

omit [DecidableEq ι] in
private theorem evaluate {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (a : ℝ) (x z : ι → ℝ) (i : ι) :
    functional d p a (liftPoint d x z i) + p.coeff 0 = p.eval (x i) + a * z i := by
  rw [eval_eq_coeff_zero_add hp]
  simp [functional, liftPoint, polyFunctional_apply, add_comm, add_left_comm]

private theorem interpolate_lift (hx : Function.Injective x)
    (hg : ∀ U : Finset ι, #U = d + 2 → difference x z U ≠ 0)
    (hc : #U ≤ d + 2) (w : ι → ℝ) :
    ∃ (l : StrongDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))) (c : ℝ),
      ∀ i ∈ U, l (liftPoint d x z i) + c = w i := by
  let a := difference x w U / difference x z U
  let g := fun i => w i - a * z i
  let p := Lagrange.interpolate U x g
  have hp : p.natDegree ≤ #U - 1 :=
    natDegree_le_of_degree_le (Lagrange.degree_interpolate_le _ hx.injOn)
  have hp' : p.natDegree ≤ d := by
    by_contra! hn
    have hu : #U = d + 2 := by omega
    have hne := leadingCoeff_ne_zero.mpr (show p ≠ 0 from
      fun h => by simp [h] at hn)
    change p.coeff p.natDegree ≠ 0 at hne
    rw [show p.natDegree = #U - 1 by omega, coeff_interpolate hx] at hne
    rw [show difference x g U = difference x w U - a * difference x z U from
      difference_sub_mul x w z U a, div_mul_cancel₀ _ (hg _ hu), sub_self] at hne
    contradiction
  refine ⟨functional d p a, p.coeff 0, fun i hi => ?_⟩
  rw [evaluate hp', show p.eval (x i) = g i from
    Lagrange.eval_interpolate_at_node _ hx.injOn hi]
  exact sub_add_cancel _ _

/-- Nonvanishing of all divided differences of order `d+1` gives general position. -/
theorem liftPoint_generic (hx : Function.Injective x)
    (hg : ∀ U : Finset ι, #U = d + 2 → difference x z U ≠ 0) (S : Finset ι) :
    IsGenericOn (liftPoint d x z) S := by
  intro U _ hc
  rw [finrank_euclideanSpace_fin] at hc
  rw [affineIndependent_iff_of_fintype]
  intro w hw hdep i
  obtain ⟨l, c, hl⟩ := interpolate_lift hx hg hc (fun j => if j = i.val then 1 else 0)
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw 0,
    Finset.weightedVSubOfPoint_apply] at hdep
  have hh : ∑ j : U, w j • liftPoint d x z j = 0 := by simpa using hdep
  have h : ∑ j : U, w j * (l (liftPoint d x z j) + c) = 0 := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, hw, zero_mul, add_zero]
    simpa [map_sum, map_smul] using congrArg l hh
  simpa [hl _ (Subtype.property _), Subtype.val_inj] using h

omit [DecidableEq ι] in
/-- Each node is exposed by the negative squared distance on the parameter line. -/
theorem liftPoint_vertex (hd : 2 ≤ d) (hx : Function.Injective x)
    (z : ι → ℝ) {S : Finset ι} {i : ι} (hi : i ∈ S) :
    IsExactOn (liftPoint d x z) S {i} := by
  let p : ℝ[X] := (Polynomial.X - C (x i)) ^ 2
  have hp : p.natDegree ≤ d := by simpa [p] using hd
  refine ⟨singleton_subset_iff.2 hi, -functional d p 0, p.coeff 0, ?_, ?_⟩
  · intro j hj
    rw [mem_singleton.1 hj, neg_apply]
    have h := evaluate hp 0 x z i
    simp [p] at h ⊢
    linarith
  · intro j _ hj
    rw [neg_apply]
    have h := evaluate hp 0 x z j
    have hne : x j - x i ≠ 0 := sub_ne_zero.2 fun he => hj (mem_singleton.2 (hx he))
    rw [show p.eval (x j) = (x j - x i) ^ 2 by simp [p]] at h
    linarith [sq_pos_of_ne_zero hne]

/-- A facet test for a lift, in terms of the signs of divided differences. -/
theorem exactOn_of_sign_on {S : Finset ι} (hx : Function.Injective x)
    (hc : #F = d + 1) (hf : F ⊆ S) {a : ℝ}
    (hs : ∀ i ∈ S, i ∉ F → 0 < a * (difference x z (insert i F) * ∏ j ∈ F, (x i - x j))) :
    IsExactOn (liftPoint d x z) S F := by
  let p := Lagrange.interpolate F x z
  have hp : p.natDegree ≤ d :=
    (natDegree_le_of_degree_le (Lagrange.degree_interpolate_le _ hx.injOn)).trans
      (by rw [hc, Nat.add_sub_cancel])
  refine ⟨hf, a • functional d p (-1), -(a * p.coeff 0), ?_, ?_⟩
  · intro i hi
    simp only [smul_apply, smul_eq_mul]
    have h := evaluate hp (-1) x z i
    rw [show p.eval (x i) = z i from Lagrange.eval_interpolate_at_node _ hx.injOn hi] at h
    linear_combination a * h
  · intro i his hi
    simp only [smul_apply, smul_eq_mul]
    have h := hs i his hi
    rw [← interpolation_residual hx z hi] at h
    linear_combination h + a * evaluate hp (-1) x z i

/-- The facet test for a lift on the whole set of indices. -/
theorem exactOn_of_sign [Fintype ι] (hx : Function.Injective x)
    (hc : #F = d + 1) {a : ℝ}
    (hs : ∀ i ∉ F, 0 < a * (difference x z (insert i F) * ∏ j ∈ F, (x i - x j))) :
    IsExactOn (liftPoint d x z) univ F :=
  exactOn_of_sign_on hx hc (subset_univ _) (fun i _ hi => hs i hi)

/-- Necessity of the sign test. A functional on the lifted points splits as
a polynomial of degree at most `d` and a multiple of the height. -/
theorem sign_of_exactOn {S : Finset ι} (hx : Function.Injective x)
    (hc : #F = d + 1) (he : IsExactOn (liftPoint d x z) S F) :
    ∃ a : ℝ, ∀ i ∈ S, i ∉ F →
      0 < a * (difference x z (insert i F) * ∏ j ∈ F, (x i - x j)) := by
  obtain ⟨_, l, c, hl, hl'⟩ := he
  let a := l (EuclideanSpace.single 0 1)
  let p := ∑ i : Fin d, C (l (EuclideanSpace.single i.succ 1)) *
    Polynomial.X ^ (i.val + 1) - C c
  have hp : p.natDegree ≤ d := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans i.isLt
  let w := fun i => p.eval (x i) - (-a) * z i
  have hw (i : ι) : w i = l (liftPoint d x z i) - c := by
    rw [map_eq_sum_single l, Fin.sum_univ_succ]
    simp only [w, p, a, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_X, eval_pow,
      liftPoint, WithLp.ofLp_toLp, Fin.cons_zero, Fin.cons_succ]
    simp_rw [mul_comm (l _) (x i ^ _)]
    ring
  refine ⟨-a, fun i his hi => ?_⟩
  have hu : #(insert i F) = d + 2 := by rw [card_insert_of_notMem hi, hc]
  have hz : difference x (fun j => p.eval (x j)) (insert i F) = 0 := by
    have hp' : p.degree < ↑(#(insert i F) - 1) :=
      degree_le_natDegree.trans_lt (by rw [hu]; exact_mod_cast (by omega : p.natDegree < d + 1))
    rw [difference, ← Lagrange.coeff_eq_sum hx.injOn (hp'.trans
      (by exact_mod_cast (by omega : #(insert i F) - 1 < #(insert i F))))]
    exact coeff_eq_zero_of_degree_lt hp'
  have hd : difference x w (insert i F) = a * difference x z (insert i F) := by
    simpa [w, hz] using difference_sub_mul x (fun j => p.eval (x j)) z (insert i F) (-a)
  have hn : ∏ j ∈ F, (x i - x j) ≠ 0 :=
    prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun h => hi ((hx h).symm ▸ hj)
  rw [neg_mul, ← mul_assoc, ← hd, difference, sum_insert hi, sum_eq_zero (s := F) (by
    intro j hj
    rw [hw, hl _ hj, sub_self, zero_div]), add_zero, erase_insert hi,
    div_mul_cancel₀ _ hn, hw]
  exact neg_pos.2 (sub_neg.2 (hl' _ his hi))

end

end TopComb.FacetTransversals
