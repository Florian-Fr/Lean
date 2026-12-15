module

public import TopComb.BorsukUlamBall
public import TopComb.BorsukUlamLyusternikShnirelman

/-!
# Chapter 2: The Borsuk–Ulam theorem

Theorem 2.1.1 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, 2003; corrected 2nd
printing 2008) in its six forms. `Sⁿ` is the unit sphere of `ℝⁿ⁺¹` (`TopComb.Examples.Sphere n`),
`Bⁿ` and `Sⁿ⁻¹` are the unit ball and the unit sphere of `ℝⁿ`; for `n = 0` the sphere `S⁻¹` is
empty. Tucker's lemma (Theorems 2.3.1 and 2.3.2) is in `UsingBorsukUlam.Tucker`.
-/

@[expose] public section

noncomputable section

open Metric Set TopComb TopComb.Examples

namespace UsingBorsukUlam

/-- **Theorem 2.1.1 (BU1a)** (Borsuk), J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 23. For
every continuous map `f : Sⁿ → ℝⁿ` there is a point `x ∈ Sⁿ` with `f x = f (-x)`. -/
theorem theorem_2_1_1_bu1a (n : ℕ) (f : C(Sphere n, EuclideanSpace ℝ (Fin n))) :
    ∃ x, f x = f (-x) :=
  BorsukUlam.exists_antipodal_eq_euclidean le_rfl f.continuous

/-- **Theorem 2.1.1 (BU1b)**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 23. Every antipodal
map `f : Sⁿ → ℝⁿ` (continuous, with `f (-x) = -f x`) has a zero. -/
theorem theorem_2_1_1_bu1b (n : ℕ) (f : C(Sphere n, EuclideanSpace ℝ (Fin n)))
    (hf : ∀ x, f (-x) = -f x) : ∃ x, f x = 0 :=
  BorsukUlam.exists_zero_of_odd_euclidean le_rfl f.continuous hf

/-- **Theorem 2.1.1 (BU2a)**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 23. There is no
antipodal map `Sⁿ → Sⁿ⁻¹`. -/
theorem theorem_2_1_1_bu2a (n : ℕ) :
    ¬ ∃ f : C(Sphere n, sphere (0 : EuclideanSpace ℝ (Fin n)) 1), ∀ x, f (-x) = -f x := by
  rintro ⟨f, hf⟩
  cases n with
  | zero =>
    obtain ⟨y, hy⟩ := f ⟨EuclideanSpace.single 0 1, by simp⟩
    simp [Subsingleton.elim y 0] at hy
  | succ k => exact BorsukUlam.no_odd_map (Nat.lt_succ_self k) f.continuous hf

/-- **Theorem 2.1.1 (BU2b)**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 23. There is no
continuous map `f : Bⁿ → Sⁿ⁻¹` that is antipodal on the boundary `Sⁿ⁻¹ = ∂Bⁿ`. -/
theorem theorem_2_1_1_bu2b (n : ℕ) :
    ¬ ∃ f : C(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 → f (-x) = -f x :=
  fun ⟨f, hf⟩ => BorsukUlam.not_exists_odd_on_boundary n ⟨f, f.continuous, hf⟩

/-- **Theorem 2.1.1 (LS-c)** (Lyusternik–Shnirel'man, Borsuk), J. Matoušek, *Using the Borsuk–Ulam
Theorem*, p. 23. For any cover of `Sⁿ` by `n + 1` closed sets `F₁, …, Fₙ₊₁`, at least one set
contains a pair of antipodal points. -/
theorem theorem_2_1_1_lsc (n : ℕ) (F : Fin (n + 1) → Set (Sphere n)) (hF : ∀ i, IsClosed (F i))
    (hcov : ⋃ i, F i = univ) : ∃ i x, x ∈ F i ∧ -x ∈ F i :=
  BorsukUlam.exists_antipodal_mem_of_closed_cover F hF hcov

/-- **Theorem 2.1.1 (LS-o)**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 23. For any cover of
`Sⁿ` by `n + 1` open sets `U₁, …, Uₙ₊₁`, at least one set contains a pair of antipodal points. -/
theorem theorem_2_1_1_lso (n : ℕ) (U : Fin (n + 1) → Set (Sphere n)) (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = univ) : ∃ i x, x ∈ U i ∧ -x ∈ U i :=
  BorsukUlam.exists_antipodal_mem_of_open_cover U hU hcov

/-- **Theorem 2.1.1** (Borsuk–Ulam theorem), J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 23:
for every `n ≥ 0` the six statements (BU1a), (BU1b), (BU2a), (BU2b), (LS-c), (LS-o) hold. -/
theorem theorem_2_1_1 (n : ℕ) :
    (∀ f : C(Sphere n, EuclideanSpace ℝ (Fin n)), ∃ x, f x = f (-x)) ∧
    (∀ f : C(Sphere n, EuclideanSpace ℝ (Fin n)), (∀ x, f (-x) = -f x) → ∃ x, f x = 0) ∧
    (¬ ∃ f : C(Sphere n, sphere (0 : EuclideanSpace ℝ (Fin n)) 1), ∀ x, f (-x) = -f x) ∧
    (¬ ∃ f : C(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 → f (-x) = -f x) ∧
    (∀ F : Fin (n + 1) → Set (Sphere n), (∀ i, IsClosed (F i)) → ⋃ i, F i = univ →
      ∃ i x, x ∈ F i ∧ -x ∈ F i) ∧
    (∀ U : Fin (n + 1) → Set (Sphere n), (∀ i, IsOpen (U i)) → ⋃ i, U i = univ →
      ∃ i x, x ∈ U i ∧ -x ∈ U i) :=
  ⟨theorem_2_1_1_bu1a n, theorem_2_1_1_bu1b n, theorem_2_1_1_bu2a n, theorem_2_1_1_bu2b n,
    theorem_2_1_1_lsc n, theorem_2_1_1_lso n⟩

end UsingBorsukUlam
