module

public import TopComb.Cohomology.Flags.OrthogonalFlags
public import TopComb.Cohomology.Flags.Presentation
public import TopComb.Cohomology.Integral.Polarization
public import TopComb.Cohomology.Flags.OrthogonalCuts
public import TopComb.Cohomology.Flags.Staircase
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Grassmann.Defs
public import TopComb.Cohomology.Integral.Monomials
public import TopComb.Cohomology.Integral.Operators
public import TopComb.Cohomology.Projective.ProductClasses

public section

/-!
# A nonzero top product of degree-two classes on full flag manifolds

The staircase of orthogonal lines gives a product of `n(n-1)/2` integral degree-two classes on the
full flag manifold that is nonzero in every nonzero multiple (`Geometry.full_flag_staircase`,
`Geometry.full_flag_top_power`). In [2609.10402] this gives the full-dimensional vertex bounds
for full complex flags (`TopologicalFLM.Geometry.flags_vertices_verified`).

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/FlagManifoldBound.lean` (general part).
-/

noncomputable section
namespace TopComb.Geometry
open CategoryTheory TauCeti ContinuousMap Postnikov LineConfigurations IntegralCup

/-- Total cohomological degree of the orthogonal-line staircase. -/
theorem staircase_degree (D m : ℕ) (hm : m ≤ D+1) :
    2*(indices (fun i : Fin m => D-(m-1-i.val))).length = m*(2*(D+1)-m-1) := by
  rw [indices_length]
  have hi (i : Fin m) : D-(m-1-i.val) = (D+1-m)+i.val := by have := i.isLt; omega
  simp_rw [hi]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Fin.sum_univ_eq_sum_range (fun i => i), Nat.mul_add, Nat.mul_comm 2 (∑ i ∈ Finset.range m,i),
    Finset.sum_range_id_mul_two]
  cases m with
  | zero => simp
  | succ k =>
    have h : D = (D-k)+k := by omega
    have h₁ : D+1-(k+1) = D-k := by omega
    have h₂ : 2*(D+1)-(k+1)-1 = 2*(D-k)+k := by omega
    rw [h₁,h₂,Nat.add_sub_cancel]
    ring

/-- The full flag manifold has a nonzero integral cup product of `n(n−1)/2`
degree-two classes. The powers in the staircase are those of the successive
orthogonal lines of the flag. -/
theorem full_flag_staircase (n : ℕ) :
    ∃ (a : Fin (n-1) → IH (Flags n) 2) (w : List (Fin (n-1))),
      w.length = n*(n-1)/2 ∧ ∀ c : ℤ, c ≠ 0 → c • word a w ≠ 0 := by
  cases n with
  | zero =>
    let f := (flags_nonempty 0).some
    have hu := singularCohomologyZeroEval_singularCohomologyZeroOne (k := ℤ) (X := _root_.TopCat.of (Flags 0)) f
    refine ⟨Fin.elim0,[],rfl,fun c hc hz => ?_⟩
    change c • (_root_.TopCat.of (Flags 0)).singularCohomologyZeroOne (k := ℤ) = 0 at hz
    have eq := congrArg (fun b => singularCohomologyZeroEval (X := _root_.TopCat.of (Flags 0)) (k := ℤ) f b) hz
    rw [map_zsmul,hu,map_zero] at eq
    exact hc (by simpa using eq)
  | succ m =>
    let f := (orthogonalLinesFlags m).symm.toHomotopyEquiv
    obtain ⟨x,hx⟩ := staircase_infinite_order m m (Nat.le_succ m)
    let b := cls (fun i j : Fin m => i<j) x
    let w := indices fun i : Fin m => m-(m-1-i.val)
    refine ⟨fun i => pull f.toFun integers 2 (b i),w,?_,?_⟩
    · have eq := staircase_degree m m (Nat.le_succ m)
      have side : 2*(m+1)-m-1 = m+1 := by omega
      rw [side,Nat.mul_comm m (m+1)] at eq
      change w.length = (m+1)*m/2
      change 2*w.length = (m+1)*m at eq
      omega
    · intro c hc
      rw [← word_map, ←map_zsmul]
      exact pull_ne f (hx c hc)

theorem full_flag_top_product (n : ℕ) :
    ∃ (a : Fin (n-1) → IH (Flags n) 2) (w : List (Fin (n-1))),
      w.length = n*(n-1)/2 ∧ word a w ≠ 0 := by
  obtain ⟨a,w,hw,h⟩ := full_flag_staircase n
  exact ⟨a,w,hw,by simpa only [one_zsmul] using h 1 one_ne_zero⟩

/-- A single integral class on the full flag manifold has top cup power
of infinite additive order. -/
theorem full_flag_top_power (n : ℕ) :
    ∃ b : IH (Flags n) 2, ¬ IsOfFinAddOrder (powerClass b (n*(n-1)/2)) := by
  obtain ⟨a,w,hw,h⟩ := full_flag_staircase n
  rw [← hw]
  exact pure_power_of_word a w h

end TopComb.Geometry
