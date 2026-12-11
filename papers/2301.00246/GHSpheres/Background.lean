module

public import TopComb.Index.Sphere
public import TopComb.Index.FlagComplex

@[expose] public section

/-! # The Borsuk–Ulam and topological Radon theorems cited in Section 3 -/

noncomputable section

namespace GHSpheres
open TopComb TopComb.Examples

/-- Theorem 3.2. An odd continuous map from the round n-sphere to ℝⁿ has a zero. -/
theorem thm32 {n : ℕ} (g : C(Sphere n, EuclideanSpace ℝ (Fin n))) (odd : ∀ x, g (-x) = -g x) :
    ∃ x, g x = 0 := by
  cases n with
  | zero =>
    obtain ⟨x⟩ := sphere_nonempty 0
    exact ⟨x, Subsingleton.elim _ _⟩
  | succ n =>
    by_contra! hn
    have := sphere_obstruction (indexLE_of_nonzero (τ := antipode (n+1)) g hn odd)
    omega

/-- Theorem 3.1. Every continuous map from the n-sphere to ℝⁿ takes the same value on an antipodal pair. -/
theorem thm31 {n : ℕ} (f : C(Sphere n, EuclideanSpace ℝ (Fin n))) : ∃ x, f x = f (-x) := by
  let g : C(Sphere n, EuclideanSpace ℝ (Fin n)) := ⟨fun x => f x - f (-x),
    f.continuous.sub (f.continuous.comp continuous_neg)⟩
  obtain ⟨x,hx⟩ := thm32 g (fun x => by simp [g])
  exact ⟨x, sub_eq_zero.mp hx⟩

/-- Theorem 3.3. There is no odd continuous map from the (n+1)-sphere to the n-sphere. -/
theorem thm33 (n : ℕ) : ¬ ∃ h : C(Sphere (n+1), Sphere n), ∀ x, h (-x) = -h x := by
  rintro ⟨h,odd⟩
  have lower : IndexLE (antipode (n+1)) n :=
    ⟨⟨fun x => (h x).val, continuous_subtype_val.comp h.continuous⟩,
      fun x => mem_sphere_zero_iff_norm.mp (h x).property, fun x => congrArg Subtype.val (odd x)⟩
  exact (Nat.not_succ_le_self n) (sphere_obstruction lower)

private def radonVector {n : ℕ} (x : Sphere n) : Fin ((n+1)+1) → ℝ :=
  Fin.snoc (fun i => x.val i) (-∑ i, x.val i)

private theorem radon_sum {n : ℕ} (x : Sphere n) : ∑ v, radonVector x v = 0 := by
  simp [radonVector, Fin.sum_univ_castSucc]

private theorem radon_ne_zero {n : ℕ} (x : Sphere n) : radonVector x ≠ 0 := by
  intro h
  have hx : x.val = 0 := by
    ext i
    simpa [radonVector] using congrFun h i.castSucc
  have hu := mem_sphere_zero_iff_norm.mp x.property
  simp [hx] at hu

private theorem radon_pos {n : ℕ} (x : Sphere n) : 0 < ∑ i, max (radonVector x i) 0 := by
  apply Finset.sum_pos' fun _ _ => le_max_right _ _
  by_contra! h
  apply radon_ne_zero x
  funext i
  have nonpos (j) : radonVector x j ≤ 0 := (le_max_left _ _).trans (h j (Finset.mem_univ j))
  exact (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => nonpos j)).mp (radon_sum x) i (Finset.mem_univ i)

private def radonPoint {n : ℕ} (x : Sphere n) : simplex (Fin (n+2)) :=
  ⟨fun i => max (radonVector x i) 0 / ∑ j, max (radonVector x j) 0,
    (fun i => div_nonneg (le_max_right _ _) (radon_pos x).le),
    by rw [← Finset.sum_div]; exact div_self (radon_pos x).ne'⟩

private theorem continuous_radonPoint (n : ℕ) : Continuous (@radonPoint n) := by
  have hc (i : Fin ((n+1)+1)) : Continuous (fun x : Sphere n => radonVector x i) := by
    induction i using Fin.lastCases with
    | cast i =>
      simp only [radonVector, Fin.snoc_castSucc]
      fun_prop
    | last =>
      simp only [radonVector, Fin.snoc_last]
      exact (continuous_finsetSum _ fun i _ => (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).neg
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact ((hc i).max continuous_const).div (continuous_finsetSum _ fun j _ => (hc j).max continuous_const)
    fun x => (radon_pos x).ne'

private theorem disjoint_radonPoints {n : ℕ} (x : Sphere n) : Disjoint (Function.support (radonPoint x).val) (Function.support (radonPoint (-x)).val) := by
  have flip (i : Fin ((n+1)+1)) : radonVector (-x) i = -radonVector x i := by
    induction i using Fin.lastCases <;> simp [radonVector]
  rw [Set.disjoint_left]
  intro i hi hj
  have pos {y : Sphere n} (hy : i ∈ Function.support (radonPoint y).val) : 0 < radonVector y i := by
    have hn : (radonPoint y).val i ≠ 0 := hy
    by_contra! h
    exact hn (by simp [radonPoint, max_eq_right h])
  have hx := pos hj
  rw [flip] at hx
  exact (not_lt_of_ge (pos hi).le) (neg_pos.mp hx)

/-- Theorem 3.4 (Bajmóczy–Bárány). Two points on disjoint simplex faces share an image. -/
theorem thm34 {n : ℕ} (f : C(simplex (Fin (n+2)), Fin n → ℝ)) :
    ∃ x y : simplex (Fin (n+2)), Disjoint (Function.support x.val) (Function.support y.val) ∧ f x = f y := by
  let g : C(Sphere n, EuclideanSpace ℝ (Fin n)) := ⟨fun x => WithLp.toLp 2 (f (radonPoint x)),
    PiLp.continuous_toLp 2 _ |>.comp (f.continuous.comp (continuous_radonPoint n))⟩
  obtain ⟨x,hx⟩ := thm31 g
  exact ⟨radonPoint x, radonPoint (-x), disjoint_radonPoints x, congrArg WithLp.ofLp hx⟩

end GHSpheres
