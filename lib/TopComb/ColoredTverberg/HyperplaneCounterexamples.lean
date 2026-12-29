module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Instances.Matrix

/-!
# Colorful Tverberg partitions of hyperplanes need not exist

Any `d + 1` hyperplanes of `ℝ^d` in general position span a simplex, the convex hull of the
`d + 1` points in which `d` of the hyperplanes meet. For all `r, d ≥ 2` there are `d + 1` classes of
`r` hyperplanes each, all in general position, such that for every partition of the hyperplanes into
`r` sets with one hyperplane of every class two of the `r` simplices are disjoint:
`TopComb.ColorfulHyperplanes.exists_hyperplanes_disjoint_simplices`.

This is the main theorem of J. P. Carvalho and P. Soberón, *Counterexamples to the Colorful Tverberg
Conjecture for Hyperplanes*, arXiv:2108.07680. The configuration consists of the hyperplanes
`x_i = 1` (`r - 1` times) and `x_i = -1` (once) for every coordinate `i`, and of the hyperplanes
`x_1 + x_2 + ε (x_3 + ⋯ + x_d) = 0` (`r - 1` times) and `x_1 - x_2 + ε (x_3 + ⋯ + x_d) = 0` (once),
where `ε > 0` and `ε (d - 2) < 1` (`exists_disjoint_simplices_diagonal`; for `d = 2` see
`exists_disjoint_triangles`). It is moved into general position along a line in the space of
configurations.
-/

@[expose] public section

open Finset Matrix Polynomial Topology Filter

namespace TopComb.ColorfulHyperplanes

variable {d r : ℕ}

/-- The hyperplane `{x | a · x = b}` of `ℝ^d`. -/
def hyperplane (a : Fin d → ℝ) (b : ℝ) : Set (Fin d → ℝ) := {x | a ⬝ᵥ x = b}

@[simp] theorem mem_hyperplane {a : Fin d → ℝ} {b : ℝ} {x : Fin d → ℝ} :
    x ∈ hyperplane a b ↔ a ⬝ᵥ x = b := Iff.rfl

/-- The simplex spanned by `d + 1` hyperplanes of `ℝ^d`: the convex hull of the points in which all
but one of the hyperplanes meet. For concurrent hyperplanes any `d` of which are independent, it is
their common point. -/
def simplex (H : Fin (d + 1) → Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  convexHull ℝ (⋃ i, ⋂ k, ⋂ (_ : k ≠ i), H k)

/-- The hyperplanes `{x | a_i · x = b_i}` are in general position: the normal vectors of any `d` of
them are linearly independent, and no `d + 1` of them have a common point. -/
def InGeneralPosition {ι : Type*} (a : ι → Fin d → ℝ) (b : ι → ℝ) : Prop :=
  (∀ f : Fin d ↪ ι, LinearIndependent ℝ fun k => a (f k)) ∧
    ∀ f : Fin (d + 1) ↪ ι, ⋂ k, hyperplane (a (f k)) (b (f k)) = ∅

/-- If two halfspaces with disjoint interiors contain the vertices of two simplices strictly, the
simplices are disjoint. -/
theorem disjoint_simplex_of_separated {H H' : Fin (d + 1) → Set (Fin d → ℝ)} (l : Fin d → ℝ) (c : ℝ)
    (h : ∀ i x, (∀ k ≠ i, x ∈ H k) → l ⬝ᵥ x < c)
    (h' : ∀ i x, (∀ k ≠ i, x ∈ H' k) → c < l ⬝ᵥ x) : Disjoint (simplex H) (simplex H') := by
  have hl : IsLinearMap ℝ fun x : Fin d → ℝ => l ⬝ᵥ x :=
    ⟨fun x y => dotProduct_add _ _ _, fun t x => dotProduct_smul _ _ _⟩
  refine Set.disjoint_of_subset (convexHull_min ?_ (convex_halfSpace_lt hl c))
    (convexHull_min ?_ (convex_halfSpace_gt hl c))
    (Set.disjoint_left.2 fun x (hx : l ⬝ᵥ x < c) (hx' : c < l ⬝ᵥ x) => lt_asymm hx hx')
  · intro x hx
    simp only [Set.mem_iUnion, Set.mem_iInter] at hx
    exact h _ x hx.choose_spec
  · intro x hx
    simp only [Set.mem_iUnion, Set.mem_iInter] at hx
    exact h' _ x hx.choose_spec

/-! ### The configuration in weak general position -/

section Diagonal

variable {m : ℕ} [NeZero r]

/-- The sign `-1` of the special hyperplane of a class, with index `0`, and the sign `1` of the
other `r - 1` hyperplanes. -/
noncomputable def sgn (k : Fin r) : ℝ := if k = 0 then -1 else 1

theorem sgn_zero : sgn (0 : Fin r) = -1 := ite_eq_left rfl

theorem sgn_of_ne {k : Fin r} (h : k ≠ 0) : sgn k = 1 := ite_eq_right h

theorem abs_sgn (k : Fin r) : |sgn k| = 1 := by unfold sgn; split_ifs <;> simp

/-- The normal vector `(1, s, ε, …, ε)`. -/
def diagonalNormal (ε s : ℝ) : Fin (m + 2) → ℝ := vecCons 1 (vecCons s fun _ => ε)

theorem diagonalNormal_dotProduct (ε s : ℝ) (x : Fin (m + 2) → ℝ) :
    diagonalNormal ε s ⬝ᵥ x = x 0 + s * x 1 + ε * ∑ i : Fin m, x i.succ.succ := by
  simp [diagonalNormal, dotProduct, Fin.sum_univ_succ, Finset.mul_sum, add_assoc]

/-- The normal vectors of the configuration: `e_i` for the first `d` classes and `(1, ±1, ε, …, ε)`
for the last class. -/
noncomputable def baseNormal (r m : ℕ) [NeZero r] (ε : ℝ) (i : Fin (m + 3)) (k : Fin r) :
    Fin (m + 2) → ℝ :=
  Fin.lastCases (diagonalNormal ε (sgn k)) (fun i => Pi.single i 1) i

/-- The right-hand sides of the configuration: `±1` for the first `d` classes and `0` for the last
class. -/
noncomputable def baseOffset (r m : ℕ) [NeZero r] (i : Fin (m + 3)) (k : Fin r) : ℝ :=
  Fin.lastCases 0 (fun _ => sgn k) i

theorem baseNormal_castSucc_dotProduct (ε : ℝ) (i : Fin (m + 2)) (k : Fin r) (x : Fin (m + 2) → ℝ) :
    baseNormal r m ε i.castSucc k ⬝ᵥ x = x i := by
  simp [baseNormal]

theorem baseNormal_last_dotProduct (ε : ℝ) (k : Fin r) (x : Fin (m + 2) → ℝ) :
    baseNormal r m ε (Fin.last _) k ⬝ᵥ x = x 0 + sgn k * x 1 + ε * ∑ i : Fin m, x i.succ.succ := by
  simp [baseNormal, diagonalNormal_dotProduct]

theorem mem_hyperplane_base_castSucc (ε : ℝ) (i : Fin (m + 2)) (k : Fin r) (x : Fin (m + 2) → ℝ) :
    x ∈ hyperplane (baseNormal r m ε i.castSucc k) (baseOffset r m i.castSucc k) ↔
      x i = sgn k := by
  simp [baseNormal_castSucc_dotProduct, baseOffset]

theorem mem_hyperplane_base_last (ε : ℝ) (k : Fin r) (x : Fin (m + 2) → ℝ) :
    x ∈ hyperplane (baseNormal r m ε (Fin.last _) k) (baseOffset r m (Fin.last _) k) ↔
      x 0 + sgn k * x 1 + ε * ∑ i : Fin m, x i.succ.succ = 0 := by
  simp [baseNormal_last_dotProduct, baseOffset]

/-- Choose one hyperplane of every class. If `d` of these `d + 1` hyperplanes meet in a point, its
first two coordinates are close to a vertex of the triangle that belongs to the choice. -/
theorem vertex_cases {ε : ℝ} (hε : 0 ≤ ε) (k : Fin (m + 3) → Fin r) (i : Fin (m + 3))
    (x : Fin (m + 2) → ℝ)
    (hx : ∀ j ≠ i, x ∈ hyperplane (baseNormal r m ε j (k j)) (baseOffset r m j (k j))) :
    (x 0 = sgn (k 0) ∧ x 1 = sgn (k 1)) ∨
      (x 1 = sgn (k 1) ∧ |x 0 + sgn (k (Fin.last _)) * x 1| ≤ ε * m) ∨
      (x 0 = sgn (k 0) ∧ |x 0 + sgn (k (Fin.last _)) * x 1| ≤ ε * m) := by
  have hc : ∀ j : Fin (m + 2), j.castSucc ≠ i → x j = sgn (k j.castSucc) := fun j hj =>
    (mem_hyperplane_base_castSucc _ _ _ _).1 (hx _ hj)
  have hl : Fin.last _ ≠ i → (∀ j : Fin m, j.succ.succ.castSucc ≠ i) →
      |x 0 + sgn (k (Fin.last _)) * x 1| ≤ ε * m := fun hi hj => by
    have h1 := (mem_hyperplane_base_last _ _ _).1 (hx _ hi)
    have h2 : |∑ j : Fin m, x j.succ.succ| ≤ m := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp [fun j => hc _ (hj j), abs_sgn]
    rw [show x 0 + sgn (k (Fin.last _)) * x 1 = -(ε * ∑ j : Fin m, x j.succ.succ) by linarith,
      abs_neg, abs_mul, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left h2 hε
  by_cases h0 : i = 0
  · subst h0
    refine Or.inr (Or.inl ⟨hc 1 (by simp), hl (by simp) fun j => ?_⟩)
    simp
  by_cases h1 : i = 1
  · subst h1
    refine Or.inr (Or.inr ⟨hc 0 (by simp), hl (by simp [Fin.ext_iff]) fun j => ?_⟩)
    simp [Fin.ext_iff]
  · exact Or.inl ⟨hc 0 (Ne.symm h0), hc 1 (Ne.symm h1)⟩

/-- For every choice of one hyperplane per class and every partition two of the simplices of the
configuration are separated strictly by a hyperplane. -/
theorem exists_separated {ε : ℝ} (hr : 2 ≤ r) (hε : 0 ≤ ε) (hεm : ε * m < 1)
    (σ : Fin (m + 3) → Equiv.Perm (Fin r)) :
    ∃ (j j' : Fin r) (l : Fin (m + 2) → ℝ) (c : ℝ),
      (∀ i x, (∀ k ≠ i, x ∈ hyperplane (baseNormal r m ε k (σ k j)) (baseOffset r m k (σ k j))) →
        l ⬝ᵥ x < c) ∧
      ∀ i x, (∀ k ≠ i, x ∈ hyperplane (baseNormal r m ε k (σ k j')) (baseOffset r m k (σ k j'))) →
        c < l ⬝ᵥ x := by
  have hdot : ∀ (s : ℝ) (x : Fin (m + 2) → ℝ), diagonalNormal 0 s ⬝ᵥ x = x 0 + s * x 1 :=
    fun s x => by simp [diagonalNormal_dotProduct]
  have hne : ∀ i j t, t = (σ i).symm 0 → j ≠ t → sgn (σ i j) = 1 := fun i j t ht h =>
    sgn_of_ne fun h' => h (by rw [ht, ← h', Equiv.symm_apply_apply])
  have heq : ∀ i j, j = (σ i).symm 0 → sgn (σ i j) = -1 := fun i j h => by
    rw [h, Equiv.apply_symm_apply, sgn_zero]
  have key : ∀ (j : Fin r) (A B C : ℝ), sgn (σ 0 j) = A → sgn (σ 1 j) = B →
      sgn (σ (Fin.last _) j) = C → ∀ i x,
      (∀ k ≠ i, x ∈ hyperplane (baseNormal r m ε k (σ k j)) (baseOffset r m k (σ k j))) →
      (x 0 = A ∧ x 1 = B) ∨ (x 1 = B ∧ -(ε * m) ≤ x 0 + C * x 1 ∧ x 0 + C * x 1 ≤ ε * m) ∨
        (x 0 = A ∧ -(ε * m) ≤ x 0 + C * x 1 ∧ x 0 + C * x 1 ≤ ε * m) := by
    rintro j _ _ _ rfl rfl rfl i x hx
    simpa only [abs_le] using vertex_cases hε (fun i => σ i j) i x hx
  have hη : 0 ≤ ε * m := by positivity
  set p := (σ 0).symm 0 with hp
  set q := (σ 1).symm 0 with hq
  set b := (σ (Fin.last _)).symm 0 with hb
  by_cases hpq : p = q
  · -- the special hyperplanes of the first two classes belong to the same set
    by_cases hbp : p = b
    · have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 hr
      obtain ⟨j', h⟩ := exists_ne p
      refine ⟨p, j', diagonalNormal 0 1, -1, fun i x hx => ?_, fun i x hx => ?_⟩ <;> rw [hdot]
      · rcases key p _ _ _ (heq _ _ hp) (heq _ _ hpq) (heq _ _ hbp) i x hx with h | h | h <;>
          linarith [h.1, h.2]
      · rcases key j' _ _ _ (hne _ _ p hp h) (hne _ _ p hpq h) (hne _ _ p hbp h) i x hx
          with h | h | h <;> linarith [h.1, h.2]
    · refine ⟨p, b, diagonalNormal 0 1, 1, fun i x hx => ?_, fun i x hx => ?_⟩ <;> rw [hdot]
      · rcases key p _ _ _ (heq _ _ hp) (heq _ _ hpq) (hne _ _ b hb hbp) i x hx
          with h | h | h <;>
          linarith [h.1, h.2]
      · rcases key b _ _ _ (hne _ _ p hp (Ne.symm hbp)) (hne _ _ p hpq (Ne.symm hbp)) (heq _ _ hb)
          i x hx with h | h | h <;> linarith [h.1, h.2]
  · by_cases hbp : p = b
    · refine ⟨p, q, diagonalNormal 0 (-1), 1, fun i x hx => ?_, fun i x hx => ?_⟩ <;> rw [hdot]
      · rcases key p _ _ _ (heq _ _ hp) (hne _ _ q hq hpq) (heq _ _ hbp) i x hx with h | h | h <;>
          linarith [h.1, h.2]
      · rcases key q _ _ _ (hne _ _ p hp (Ne.symm hpq)) (heq _ _ hq) (hne _ _ p hbp (Ne.symm hpq))
          i x hx with h | h | h <;> linarith [h.1, h.2]
    · refine ⟨p, q, diagonalNormal 0 (-1), -1, fun i x hx => ?_, fun i x hx => ?_⟩ <;> rw [hdot]
      · rcases key p _ _ _ (heq _ _ hp) (hne _ _ q hq hpq) (hne _ _ b hb hbp) i x hx
          with h | h | h <;>
          linarith [h.1, h.2]
      · by_cases hqb : q = b
        · rcases key q _ _ _ (hne _ _ p hp (Ne.symm hpq)) (heq _ _ hq) (heq _ _ hqb) i x hx with
            h | h | h <;> linarith [h.1, h.2]
        · rcases key q _ _ _ (hne _ _ p hp (Ne.symm hpq)) (heq _ _ hq) (hne _ _ b hb hqb) i x hx
            with h | h | h <;> linarith [h.1, h.2]

/-- **A configuration without colorful Tverberg partitions**: Theorem 2.2 of Carvalho and Soberón
(arXiv:2108.07680), and for `m = 0` their Theorem 2.1. The class `i ≤ d` consists of `r - 1` copies
of `x_i = 1` and one copy of `x_i = -1`, the last class of `r - 1` copies of
`x_1 + x_2 + ε (x_3 + ⋯ + x_d) = 0` and one copy of `x_1 - x_2 + ε (x_3 + ⋯ + x_d) = 0`, where
`d = m + 2`. For every colorful partition two of the simplices are disjoint. The
condition is `ε (d - 2) < 1`; the theorem in the paper is stated for all `ε > 0`, and its proof uses
`ε < 1 / (2 √2 (d - 2))`. -/
theorem exists_disjoint_simplices_diagonal {ε : ℝ} (hr : 2 ≤ r) (hε : 0 ≤ ε) (hεm : ε * m < 1)
    (σ : Fin (m + 3) → Equiv.Perm (Fin r)) :
    ∃ j j' : Fin r,
      Disjoint (simplex fun i => hyperplane (baseNormal r m ε i (σ i j)) (baseOffset r m i (σ i j)))
        (simplex fun i =>
          hyperplane (baseNormal r m ε i (σ i j')) (baseOffset r m i (σ i j'))) := by
  obtain ⟨j, j', l, c, h, h'⟩ := exists_separated hr hε hεm σ
  exact ⟨j, j', disjoint_simplex_of_separated l c h h'⟩

/-- **The planar configuration**: Theorem 2.1 of Carvalho and Soberón (arXiv:2108.07680). The red
class consists of `r - 1` copies of `x = 1` and one copy of `x = -1`, the green class of `r - 1`
copies of `y = 1` and one copy of `y = -1`, the blue class of `r - 1` copies of `x + y = 0` and one
copy of `x - y = 0`. For every partition into `r` triples with one line of every color two of the
triangles are disjoint. The signs of the green class are those of the proof and of Theorem 2.2 of
the paper. -/
theorem exists_disjoint_triangles (hr : 2 ≤ r) (σ₁ σ₂ σ₃ : Equiv.Perm (Fin r)) :
    ∃ j j' : Fin r,
      Disjoint
        (simplex (d := 2) ![{x | x 0 = sgn (σ₁ j)}, {x | x 1 = sgn (σ₂ j)},
          {x | x 0 + sgn (σ₃ j) * x 1 = 0}])
        (simplex (d := 2) ![{x | x 0 = sgn (σ₁ j')}, {x | x 1 = sgn (σ₂ j')},
          {x | x 0 + sgn (σ₃ j') * x 1 = 0}]) := by
  obtain ⟨j, j', h⟩ := exists_disjoint_simplices_diagonal (m := 0) (ε := 0) hr le_rfl (by simp)
    ![σ₁, σ₂, σ₃]
  have key : ∀ j, (fun i : Fin 3 => hyperplane (baseNormal r 0 0 i (![σ₁, σ₂, σ₃] i j))
      (baseOffset r 0 i (![σ₁, σ₂, σ₃] i j))) = ![{x | x 0 = sgn (σ₁ j)}, {x | x 1 = sgn (σ₂ j)},
        {x | x 0 + sgn (σ₃ j) * x 1 = 0}] := fun j => by
    funext i
    fin_cases i
    · exact Set.ext fun x => mem_hyperplane_base_castSucc (m := 0) 0 0 _ x
    · exact Set.ext fun x => mem_hyperplane_base_castSucc (m := 0) 0 1 _ x
    · exact Set.ext fun x => (mem_hyperplane_base_last (m := 0) 0 _ x).trans (by simp)
  refine ⟨j, j', ?_⟩
  rw [← key, ← key]
  exact h

/-- The configuration is in weak general position: the normal vectors of any `d` hyperplanes from
different classes are linearly independent. -/
theorem det_baseNormal_ne_zero {ε : ℝ} (hε : 0 < ε) (k : Fin (m + 3) → Fin r) (i : Fin (m + 3)) :
    (Matrix.of fun j => baseNormal r m ε (i.succAbove j) (k (i.succAbove j))).det ≠ 0 := by
  intro h
  obtain ⟨x, hx, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have h' : ∀ j ≠ i, baseNormal r m ε j (k j) ⬝ᵥ x = 0 := fun j hj => by
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun h j
  have hc : ∀ j : Fin (m + 2), j.castSucc ≠ i → x j = 0 := fun j hj => by
    simpa [baseNormal_castSucc_dotProduct] using h' _ hj
  refine hx (funext fun i₀ => ?_)
  by_cases hi : i₀.castSucc = i
  · subst hi
    have h1 := h' (Fin.last _) (Fin.castSucc_ne_last _).symm
    have h2 : diagonalNormal ε (sgn (k (Fin.last _))) i₀ * x i₀ = 0 := by
      rw [← h1, baseNormal, Fin.lastCases_last, dotProduct, Finset.sum_eq_single i₀]
      · intro j _ hj
        rw [hc j (by simpa using hj), mul_zero]
      · simp
    refine (mul_eq_zero.1 h2).resolve_left ?_
    refine Fin.cases (by simp [diagonalNormal]) (fun j => ?_) i₀
    refine Fin.cases ?_ (fun j => ?_) j
    · have := abs_sgn (k (Fin.last (m + 2)))
      intro h0
      simp only [diagonalNormal, cons_val_succ, cons_val_zero] at h0
      simp [h0] at this
    · simpa [diagonalNormal] using hε.ne'
  · exact hc i₀ hi

end Diagonal

/-! ### Perturbation -/

/-- If `d` hyperplanes with independent normal vectors move continuously, the side of a fixed
hyperplane on which their common point lies is locally constant. -/
theorem eventually_vertex_lt {M : ℝ → Matrix (Fin d) (Fin d) ℝ} {β : ℝ → Fin d → ℝ}
    (hM : Continuous M) (hβ : Continuous β) (h0 : (M 0).det ≠ 0) {l : Fin d → ℝ} {c : ℝ}
    (h : ∀ x, M 0 *ᵥ x = β 0 → l ⬝ᵥ x < c) :
    ∀ᶠ t in 𝓝 0, ∀ x, M t *ᵥ x = β t → l ⬝ᵥ x < c := by
  have hd : ContinuousAt (fun t => (M t).det) 0 := hM.matrix_det.continuousAt
  have hc : ContinuousAt (fun t => l ⬝ᵥ ((M t).det⁻¹ • ((M t).adjugate *ᵥ β t))) 0 := by
    have h1 : ContinuousAt (fun t => (M t).adjugate *ᵥ β t) 0 :=
      (hM.matrix_adjugate.matrix_mulVec hβ).continuousAt
    have h2 := (hd.inv₀ h0).smul h1
    exact (continuous_const.dotProduct continuous_id).continuousAt.comp h2
  have hsol : ∀ t, (M t).det ≠ 0 → ∀ x, M t *ᵥ x = β t →
      x = (M t).det⁻¹ • ((M t).adjugate *ᵥ β t) := fun t ht x hx => by
    rw [← hx, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, inv_smul_smul₀ ht]
  have h00 : l ⬝ᵥ ((M 0).det⁻¹ • ((M 0).adjugate *ᵥ β 0)) < c := by
    refine h _ ?_
    rw [mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, inv_smul_smul₀ h0]
  filter_upwards [hd.eventually_ne h0, hc.eventually_lt continuousAt_const h00] with t ht hlt x hx
  rwa [hsol t ht x hx]

/-- A matrix `A + t B` with `B` invertible is invertible for all `t ≠ 0` close to `0`. -/
theorem eventually_det_ne_zero {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, (A + t • B).det ≠ 0 := by
  set P : ℝ[X] := ((X : ℝ[X]) • B.map C + A.map C).det with hP
  have hP0 : P ≠ 0 := fun h => hB (by
    rw [← coeff_det_X_add_C_card B A, ← hP, h, coeff_zero])
  have he : ∀ t, P.eval t = (A + t • B).det := fun t => by
    rw [hP, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [add_comm (A i j), mul_comm t]
  have hf : {t | P.eval t = 0}.Finite := by
    refine (P.roots.toFinset.finite_toSet).subset fun t ht => ?_
    simpa [hP0] using ht
  have : ({t | P.eval t = 0} \ {0})ᶜ ∈ 𝓝 (0 : ℝ) :=
    (hf.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with t ht ht0
  rw [← he]
  exact fun h => ht ⟨h, ht0⟩

/-- Every finite family of hyperplanes becomes a family in general position when it is moved a
little in the direction of hyperplanes with normal vectors on the moment curve. -/
theorem eventually_inGeneralPosition {ι : Type*} [Finite ι] (a : ι → Fin d → ℝ) (b : ι → ℝ)
    {s : ι → ℝ} (hs : Function.Injective s) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, InGeneralPosition (fun i => a i + t • fun k : Fin d => s i ^ (k : ℕ))
      (fun i => b i + t * s i ^ d) := by
  have h1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ f : Fin d ↪ ι,
      (Matrix.of (fun k => a (f k)) + t • vandermonde fun k => s (f k)).det ≠ 0 :=
    eventually_all.2 fun f => eventually_det_ne_zero _ _
      (det_vandermonde_ne_zero_iff.2 (hs.comp f.injective))
  have h2 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ f : Fin (d + 1) ↪ ι,
      (Matrix.of (fun k => Fin.snoc (α := fun _ => ℝ) (a (f k)) (b (f k))) +
        t • vandermonde fun k => s (f k)).det ≠ 0 :=
    eventually_all.2 fun f => eventually_det_ne_zero _ _
      (det_vandermonde_ne_zero_iff.2 (hs.comp f.injective))
  filter_upwards [h1, h2] with t h1 h2
  refine ⟨fun f => ?_, fun f => Set.eq_empty_of_forall_notMem fun x hx => ?_⟩
  · have := Matrix.linearIndependent_rows_of_det_ne_zero (h1 f)
    exact this
  · refine h2 f (Matrix.exists_mulVec_eq_zero_iff.1
      ⟨Fin.snoc (α := fun _ => ℝ) x (-1), fun h => ?_, funext fun k => ?_⟩)
    · simpa using congrFun h (Fin.last d)
    · have := Set.mem_iInter.1 hx k
      simp only [mem_hyperplane, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, Matrix.add_apply, Matrix.smul_apply,
        of_apply, Fin.snoc_castSucc, Fin.snoc_last, vandermonde_apply, smul_eq_mul,
        Fin.val_castSucc, Fin.val_last, Pi.zero_apply]
      rw [this]
      ring

/-- Hyperplanes in general position in `ℝ^d`, `d ≥ 2`, are pairwise different. -/
theorem InGeneralPosition.injective {ι : Type*} [Finite ι] {a : ι → Fin d → ℝ} {b : ι → ℝ}
    (h : InGeneralPosition a b) (hd : 2 ≤ d) (hι : d ≤ Nat.card ι) :
    Function.Injective fun i => hyperplane (a i) (b i) := by
  classical
  have := Fintype.ofFinite ι
  intro i j hij
  by_contra hne
  obtain ⟨S, hS, -, hSc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ {i, j})
    ((Finset.card_le_two).trans hd) (by rwa [Finset.card_univ, ← Nat.card_eq_fintype_card])
  let e : Fin d ↪ ι := (S.equivFinOfCardEq hSc).symm.toEmbedding.trans (.subtype _)
  have he : ∀ i ∈ S, ∃ k, e k = i := fun i hi =>
    ⟨S.equivFinOfCardEq hSc ⟨i, hi⟩, by simp [e]⟩
  obtain ⟨p, hp⟩ := he i (hS (by simp))
  obtain ⟨q, hq⟩ := he j (hS (by simp))
  have hu : IsUnit (Matrix.of fun k => a (e k)) :=
    Matrix.linearIndependent_row_iff_isUnit.1 (h.1 e)
  obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hu
    fun k => if k = p then b i else b j + 1
  have h1 : a i ⬝ᵥ x = b i := by simpa [mulVec, hp] using congrFun hx p
  have hqp : q ≠ p := fun h => hne (by rw [← hp, ← hq, h])
  have h2 : a j ⬝ᵥ x = b j + 1 := by simpa [mulVec, hq, hqp] using congrFun hx q
  have h3 : x ∈ hyperplane (a j) (b j) :=
    (Set.ext_iff.1 (show hyperplane (a i) (b i) = _ from hij) x).1 h1
  rw [mem_hyperplane, h2] at h3
  linarith

/-- **Karasev's conjecture on colorful partitions of hyperplanes has a negative answer for all
`r, d ≥ 2`**: there are `d + 1` classes of `r` hyperplanes of `ℝ^d`, all of them in general
position, such that for every partition into `r` sets with one hyperplane of every class two of the
sets span disjoint simplices. The partition is given by a permutation `σ i` for every class `i`;
its sets are `{H_{i, σ i j} | i}` for `j < r`. Theorem 1.4 of J. P. Carvalho and P. Soberón,
*Counterexamples to the Colorful Tverberg Conjecture for Hyperplanes*, arXiv:2108.07680. -/
theorem exists_hyperplanes_disjoint_simplices (hr : 2 ≤ r) (hd : 2 ≤ d) :
    ∃ (a : Fin (d + 1) → Fin r → Fin d → ℝ) (b : Fin (d + 1) → Fin r → ℝ),
      InGeneralPosition (fun p : Fin (d + 1) × Fin r => a p.1 p.2) (fun p => b p.1 p.2) ∧
      ∀ σ : Fin (d + 1) → Equiv.Perm (Fin r), ∃ j j' : Fin r,
        Disjoint (simplex fun i => hyperplane (a i (σ i j)) (b i (σ i j)))
          (simplex fun i => hyperplane (a i (σ i j')) (b i (σ i j'))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have : NeZero r := ⟨by omega⟩
  obtain ⟨ε, hε, hεm⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * m < 1 :=
    ⟨1 / (m + 1), by positivity, by rw [one_div_mul_eq_div, div_lt_one (by positivity)]; linarith⟩
  let s : Fin (m + 3) × Fin r → ℝ := fun p => (Fintype.equivFin _ p : ℕ)
  have hs : Function.Injective s := fun p q h =>
    (Fintype.equivFin _).injective (Fin.ext (Nat.cast_injective h))
  let a : ℝ → Fin (m + 3) → Fin r → Fin (m + 2) → ℝ := fun t i k =>
    baseNormal r m ε i k + t • fun n : Fin (m + 2) => s (i, k) ^ (n : ℕ)
  let b : ℝ → Fin (m + 3) → Fin r → ℝ := fun t i k => baseOffset r m i k + t * s (i, k) ^ (m + 2)
  have ha : ∀ i k, Continuous fun t => a t i k := fun i k => by fun_prop
  have hb : ∀ i k, Continuous fun t => b t i k := fun i k => by fun_prop
  have ha0 : ∀ i k, a 0 i k = baseNormal r m ε i k := fun i k => by simp [a]
  have hb0 : ∀ i k, b 0 i k = baseOffset r m i k := fun i k => by simp [b]
  -- the sides of the vertices do not change for small `t`
  have side : ∀ (k : Fin (m + 3) → Fin r) (l : Fin (m + 2) → ℝ) (c : ℝ),
      (∀ i x, (∀ j ≠ i, x ∈ hyperplane (baseNormal r m ε j (k j)) (baseOffset r m j (k j))) →
        l ⬝ᵥ x < c) →
      ∀ᶠ t in 𝓝 0, ∀ i x, (∀ j ≠ i, x ∈ hyperplane (a t j (k j)) (b t j (k j))) →
        l ⬝ᵥ x < c := by
    intro k l c h
    refine eventually_all.2 fun i => ?_
    have := eventually_vertex_lt (M := fun t => Matrix.of fun j =>
      a t (i.succAbove j) (k (i.succAbove j)))
      (β := fun t j => b t (i.succAbove j) (k (i.succAbove j)))
      (continuous_pi fun j => ha _ _) (continuous_pi fun j => hb _ _)
      (by simpa only [ha0] using det_baseNormal_ne_zero hε k i) (l := l) (c := c)
      (fun x hx => h i x fun j hj => by
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
        have h1 := congrFun hx j
        simp only [ha0, hb0] at h1
        exact h1)
    filter_upwards [this] with t ht x hx
    exact ht x (funext fun j => hx _ (Fin.succAbove_ne i j))
  have hsep : ∀ᶠ t in 𝓝 0, ∀ σ : Fin (m + 3) → Equiv.Perm (Fin r), ∃ j j' : Fin r,
      Disjoint (simplex fun i => hyperplane (a t i (σ i j)) (b t i (σ i j)))
        (simplex fun i => hyperplane (a t i (σ i j')) (b t i (σ i j'))) := by
    refine eventually_all.2 fun σ => ?_
    obtain ⟨j, j', l, c, h, h'⟩ := exists_separated hr hε.le hεm σ
    filter_upwards [side (fun i => σ i j) l c h, side (fun i => σ i j') (-l) (-c)
      fun i x hx => by rw [neg_dotProduct]; exact neg_lt_neg (h' i x hx)] with t h1 h2
    refine ⟨j, j', disjoint_simplex_of_separated l c h1 fun i x hx => ?_⟩
    have := h2 i x hx
    rw [neg_dotProduct] at this
    exact neg_lt_neg_iff.1 this
  obtain ⟨t, h1, h2⟩ := ((eventually_inGeneralPosition
    (fun p : Fin (m + 3) × Fin r => baseNormal r m ε p.1 p.2) (fun p => baseOffset r m p.1 p.2)
    hs).and (hsep.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨a t, b t, h1, h2⟩

end TopComb.ColorfulHyperplanes
