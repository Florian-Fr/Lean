module

public import TopComb.BorsukUlam

/-!
# The ball form of the Borsuk–Ulam theorem

There is no continuous map `Bⁿ → Sⁿ⁻¹` that is antipodal on the boundary sphere: the form
(BU2b) of Theorem 2.1.1 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, 2003).
As in the book, such a map would give an odd map `Sⁿ → Sⁿ⁻¹`: on the upper hemisphere take the
map at the vertical projection, on the lower hemisphere its negative at the projection of the
antipode; the two agree on the equator because the map is antipodal there. For `n = 0` the
target `S⁻¹` is empty, while the ball `B⁰` is a point.
-/

@[expose] public section

noncomputable section

open Metric TopComb.Examples

namespace TopComb.BorsukUlam

/-- The projection `ℝⁿ⁺¹ → ℝⁿ` forgetting the last coordinate. -/
def dropLast (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  { toFun := fun x => WithLp.toLp 2 fun i => x (Fin.castSucc i)
    map_add' := fun x y => by ext i; simp
    map_smul' := fun c x => by ext i; simp
    cont := by fun_prop }

theorem norm_sq_dropLast {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖dropLast n x‖ ^ 2 = ‖x‖ ^ 2 - x (Fin.last n) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [dropLast]


theorem norm_dropLast_le {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) : ‖dropLast n x‖ ≤ ‖x‖ := by
  have h := norm_sq_dropLast x
  nlinarith [sq_nonneg (x (Fin.last n)), norm_nonneg (dropLast n x), norm_nonneg x]

/-- The vertical projection of a point of `Sⁿ` into the ball `Bⁿ`. -/
def sphereToBall (n : ℕ) (x : Sphere n) : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨dropLast n x, by
    rw [mem_closedBall_zero_iff]
    exact (norm_dropLast_le _).trans (by simp)⟩

theorem continuous_sphereToBall (n : ℕ) : Continuous (sphereToBall n) :=
  Continuous.subtype_mk ((dropLast n).continuous.comp continuous_subtype_val) _

theorem sphereToBall_neg (n : ℕ) (x : Sphere n) : sphereToBall n (-x) = -sphereToBall n x := by
  apply Subtype.ext
  simp [sphereToBall]

/-- On the equator, the projection lands on the boundary sphere. -/
theorem norm_sphereToBall {n : ℕ} (x : Sphere n) (hx : (x : EuclideanSpace ℝ _) (Fin.last n) = 0) :
    ‖(sphereToBall n x : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  have h := norm_sq_dropLast (x : EuclideanSpace ℝ (Fin (n + 1)))
  have h1 : ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simp
  rw [hx, h1] at h
  have h0 := norm_nonneg (dropLast n x)
  change ‖dropLast n x‖ = 1
  nlinarith

/-- **Borsuk–Ulam, ball form (BU2b)** (Theorem 2.1.1 of J. Matoušek, *Using the Borsuk–Ulam
Theorem*): there is no continuous map `Bⁿ → Sⁿ⁻¹` that is antipodal on the boundary sphere
`Sⁿ⁻¹ = ∂Bⁿ`. Here `Bⁿ` and `Sⁿ⁻¹` are the unit ball and sphere of `ℝⁿ`; for `n = 0` the sphere
is empty. -/
theorem not_exists_odd_on_boundary (n : ℕ) :
    ¬ ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Continuous f ∧ ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 → f (-x) = -f x := by
  rintro ⟨f, hf, hodd⟩
  cases n with
  | zero =>
    obtain ⟨y, hy⟩ := f ⟨0, by simp⟩
    simp [Subsingleton.elim y 0] at hy
  | succ k =>
    let g : Sphere (k + 1) → Sphere k := fun x =>
      if 0 ≤ (x : EuclideanSpace ℝ (Fin (k + 2))) (Fin.last (k + 1)) then
        f (sphereToBall (k + 1) x) else -f (sphereToBall (k + 1) (-x))
    have hlast : Continuous fun x : Sphere (k + 1) =>
        (x : EuclideanSpace ℝ (Fin (k + 2))) (Fin.last (k + 1)) := by fun_prop
    have hg : Continuous g := by
      refine Continuous.if_le (hf.comp (continuous_sphereToBall _))
        ((hf.comp ((continuous_sphereToBall _).comp continuous_neg)).neg) continuous_const hlast ?_
      intro x hx
      have hb := norm_sphereToBall x hx.symm
      rw [sphereToBall_neg, hodd _ hb, neg_neg]
    refine no_odd_map (Nat.lt_succ_self k) hg fun x => ?_
    have hneg : ((-x : Sphere (k + 1)) : EuclideanSpace ℝ (Fin (k + 2))) (Fin.last (k + 1)) =
        -(x : EuclideanSpace ℝ (Fin (k + 2))) (Fin.last (k + 1)) := by simp
    rcases lt_trichotomy ((x : EuclideanSpace ℝ (Fin (k + 2))) (Fin.last (k + 1))) 0 with
      h | h | h
    · simp only [g, hneg, neg_neg]
      have h1 : ¬ (0 : ℝ) ≤ (x : EuclideanSpace ℝ (Fin (k + 2))) (Fin.last (k + 1)) := by linarith
      have h2 : (0 : ℝ) ≤ -(x : EuclideanSpace ℝ (Fin (k + 2))) (Fin.last (k + 1)) := by linarith
      simp [h1, h2]
    · have hb := norm_sphereToBall x h
      simp only [g, hneg, h, neg_zero, le_refl, ite_true]
      rw [sphereToBall_neg, hodd _ hb]
    · simp only [g, hneg, neg_neg]
      have h1 : (0 : ℝ) ≤ (x : EuclideanSpace ℝ (Fin (k + 2))) (Fin.last (k + 1)) := by linarith
      have h2 : ¬ (0 : ℝ) ≤ -(x : EuclideanSpace ℝ (Fin (k + 2))) (Fin.last (k + 1)) := by linarith
      simp [h1, h2]

end TopComb.BorsukUlam
