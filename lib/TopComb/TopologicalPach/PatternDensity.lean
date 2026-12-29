module

public import TopComb.TopologicalPach.PatternCounting
import Mathlib.Tactic.FieldSimp

/-! # Logarithmic density bound for every pattern
Mubayi, arXiv:2611.33108, inequality (12). -/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open Finset Real

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
variable {s : ℕ}

/-- The logarithm of the density of arrays satisfying all requirements of a pattern. -/
def patternLogDensity (A : Finset (ι → V)) (J : Finset (ι → Fin s)) : ℝ :=
  log (#(patternArrays A J):ℝ) - log (Fintype.card (ι → Fin s → V))

private theorem logDensity_copy_le {A : Finset (ι → V)} (hA : A.Nonempty)
    (hs : 0 < s) (J : Finset (ι → Fin s)) (i : ι) :
    (s:ℝ) * patternLogDensity A J ≤ ∑ u : Fin s, patternLogDensity A (copyPattern J i u) := by
  unfold patternLogDensity
  rw [mul_sub, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact sub_le_sub_right (log_pattern_copy_le hA hs J i) _

private def partialPattern (J : Finset (ι → Fin s)) (S : Finset ι) (g : ι → Fin s) :
    Finset (ι → Fin s) := univ.filter fun a => (fun i => if i ∈ S then g i else a i) ∈ J

private theorem partial_copy (J : Finset (ι → Fin s)) {S : Finset ι} {i : ι}
    (hi : i ∉ S) (g : ι → Fin s) (u : Fin s) :
    copyPattern (partialPattern J S g) i u =
      partialPattern J (insert i S) (Function.update g i u) := by
  ext a
  simp only [copyPattern, partialPattern, mem_filter, mem_univ, true_and]
  apply Iff.of_eq
  congr 1
  ext j
  by_cases hj : j = i
  · subst j
    simp [hi]
  · simp [hj, Function.update_of_ne]

/-- Averaging over all assignments and over a coordinate replacement multiplies the sum by
the number of possible replacement values. -/
private theorem sum_update (i : ι) (f : (ι → Fin s) → ℝ) :
    ∑ g : ι → Fin s, ∑ u : Fin s, f (Function.update g i u) =
      (s:ℝ) * ∑ g : ι → Fin s, f g := by
  let e : ((ι → Fin s) × Fin s) ≃ ((ι → Fin s) × Fin s) :=
    { toFun := fun p => (Function.update p.1 i p.2, p.1 i)
      invFun := fun p => (Function.update p.1 i p.2, p.1 i)
      left_inv := by
        intro p
        simp [Function.update_idem, Function.update_eq_self]
      right_inv := by
        intro p
        simp [Function.update_idem, Function.update_eq_self] }
  rw [← Fintype.sum_prod_type']
  calc
    _ = ∑ p : (ι → Fin s) × Fin s, f p.1 :=
      Fintype.sum_equiv e _ _ fun p => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [← mul_sum]

private theorem average_partial_le {A : Finset (ι → V)} (hA : A.Nonempty) (hs : 0 < s)
    (J : Finset (ι → Fin s)) (S : Finset ι) :
    ∑ _g : ι → Fin s, patternLogDensity A J ≤
        ∑ g : ι → Fin s, patternLogDensity A (partialPattern J S g) := by
  induction S using Finset.induction_on with
  | empty =>
    have he (g : ι → Fin s) : partialPattern J ∅ g = J := by
      ext a; simp [partialPattern]
    simp_rw [he]
    exact le_refl _
  | @insert i S hi ih =>
    refine ih.trans ?_
    have hp : (0:ℝ) < s := by exact_mod_cast hs
    refine le_of_mul_le_mul_left ?_ hp
    calc
      _ = ∑ g : ι → Fin s, (s:ℝ) * patternLogDensity A (partialPattern J S g) := mul_sum _ _ _
      _ ≤ ∑ g : ι → Fin s, ∑ u : Fin s,
          patternLogDensity A (copyPattern (partialPattern J S g) i u) :=
        sum_le_sum fun g _ => logDensity_copy_le hA hs _ _
      _ = _ := by
        simp_rw [partial_copy J hi]
        exact sum_update i (fun g => patternLogDensity A (partialPattern J (insert i S) g))

private theorem logDensity_empty (A : Finset (ι → V)) :
    patternLogDensity (s := s) A ∅ = 0 := by
  simp [patternLogDensity, patternArrays]

/-- The logarithmic density of a prescribed pattern is at most its size, divided by the number
of transversals, times the logarithmic density of the full pattern. -/
theorem logDensity_pattern_le {A : Finset (ι → V)} (hA : A.Nonempty)
    (hs : 0 < s) (J : Finset (ι → Fin s)) :
    (Fintype.card (ι → Fin s):ℝ) * patternLogDensity A J ≤
      (#J:ℝ) * patternLogDensity A (univ : Finset (ι → Fin s)) := by
  have h := average_partial_le hA hs J univ
  have he (g : ι → Fin s) :
      partialPattern J univ g = if g ∈ J then univ else ∅ := by
    ext a
    by_cases hg : g ∈ J <;> simp [partialPattern, hg]
  simp_rw [he] at h
  have hsum :
      ∑ g : ι → Fin s, patternLogDensity (s := s) A (if g ∈ J then univ else ∅) =
        (#J:ℝ) * patternLogDensity A (univ : Finset (ι → Fin s)) := by
    simp_rw [apply_ite (patternLogDensity A), logDensity_empty]
    rw [← sum_filter]
    simp
  rwa [sum_const, card_univ, nsmul_eq_mul, hsum] at h

end TopComb.TopologicalPach
