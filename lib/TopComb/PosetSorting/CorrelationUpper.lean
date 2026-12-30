module

public import TopComb.PosetSorting.CorrelationLower
public import TopComb.PosetSorting.CorrelationVolume
import TopComb.Convex.ConcaveMoment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The correlation inequality for linear extensions

For two distinct minimal elements of a finite poset, the ratio of deletion counts
lies between `n / (n - 1)` and `2`. For the upper bound we integrate out the two
minimal elements and apply a mixed moment bound to the lengths of the two intervals.

## References

* S. H. Chan and I. Pak, *Correlation inequalities for linear extensions*, Theorem 1.1.
-/

@[expose] public section

open Finset MeasureTheory

namespace TopComb

section Mixed

variable {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} {f g : (ι → ℝ) → ℝ}

private theorem mixed_of_square (hKc : IsCompact K) (hf : Continuous f) (hg : Continuous g)
    {p q : ℝ} (hp : 0 ≤ p)
    (h₁ : 0 < (∫ x in K, f x) ∧ p * (∫ x in K, (f x) ^ 2) ≤ q * (∫ x in K, f x) ^ 2)
    (h₂ : 0 < (∫ x in K, g x) ∧ p * (∫ x in K, (g x) ^ 2) ≤ q * (∫ x in K, g x) ^ 2) :
    p * (∫ x in K, f x * g x) ≤ q * (∫ x in K, f x) * (∫ x in K, g x) := by
  let a := ∫ x in K, f x
  let b := ∫ x in K, g x
  have hvar : 2 * a * b * (∫ x in K, f x * g x) ≤
      b ^ 2 * (∫ x in K, (f x) ^ 2) + a ^ 2 * (∫ x in K, (g x) ^ 2) := by
    have h : 0 ≤ ∫ x in K, (b * f x - a * g x) ^ 2 :=
      integral_nonneg (fun _ => sq_nonneg _)
    have he (x) : (b * f x - a * g x) ^ 2 =
        b ^ 2 * (f x) ^ 2 + a ^ 2 * (g x) ^ 2 - 2 * a * b * (f x * g x) := by ring
    have hi : IntegrableOn (fun x => b ^ 2 * (f x) ^ 2) K :=
      ((hf.pow 2).continuousOn.integrableOn_compact (μ := volume) hKc).const_mul (b ^ 2)
    have hj : IntegrableOn (fun x => a ^ 2 * (g x) ^ 2) K :=
      ((hg.pow 2).continuousOn.integrableOn_compact (μ := volume) hKc).const_mul (a ^ 2)
    have hk : IntegrableOn (fun x => 2 * a * b * (f x * g x)) K :=
      ((hf.mul hg).continuousOn.integrableOn_compact (μ := volume) hKc).const_mul (2 * a * b)
    have hs : IntegrableOn (fun x => b ^ 2 * (f x) ^ 2 + a ^ 2 * (g x) ^ 2) K := hi.add hj
    simp_rw [he] at h
    rw [integral_sub hs hk, integral_add hi hj, integral_const_mul,
      integral_const_mul, integral_const_mul] at h
    exact sub_nonneg.mp h
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) h₁.1) h₂.1)
  calc
    _ = p * (2 * a * b * (∫ x in K, f x * g x)) := by unfold a b; ring
    _ ≤ p * (b ^ 2 * (∫ x in K, (f x) ^ 2) + a ^ 2 * (∫ x in K, (g x) ^ 2)) :=
      mul_le_mul_of_nonneg_left hvar hp
    _ = b ^ 2 * (p * (∫ x in K, (f x) ^ 2)) + a ^ 2 * (p * (∫ x in K, (g x) ^ 2)) := by ring
    _ ≤ b ^ 2 * (q * a ^ 2) + a ^ 2 * (q * b ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁.2 (sq_nonneg _))
        (mul_le_mul_of_nonneg_left h₂.2 (sq_nonneg _))
    _ = _ := by unfold a b; ring

/-- Mixed moment bound for concave functions on a compact convex set, obtained from
the corresponding bounds on their second moments by integrating a square. -/
theorem concave_mixed_moment [Nonempty ι] (hK : Convex ℝ K) (hKc : IsCompact K)
    (hv : 0 < volume.real K)
    (hf : Continuous f) (hfc : ConcaveOn ℝ K f) (hf0 : ∀ x ∈ K, 0 ≤ f x)
    (hf1 : ∀ x ∈ K, f x ≤ 1) (hfe : ∃ x ∈ K, f x = 1)
    (hg : Continuous g) (hgc : ConcaveOn ℝ K g) (hg0 : ∀ x ∈ K, 0 ≤ g x)
    (hg1 : ∀ x ∈ K, g x ≤ 1) (hge : ∃ x ∈ K, g x = 1) :
    ((Fintype.card ι : ℝ) + 2) * volume.real K * (∫ x in K, f x * g x) ≤
      2 * ((Fintype.card ι : ℝ) + 1) * (∫ x in K, f x) * (∫ x in K, g x) :=
  mixed_of_square hKc hf hg (by positivity)
    (concave_moment hK hKc hv hf hfc hf0 hf1 hfe)
    (concave_moment hK hKc hv hg hgc hg0 hg1 hge)

end Mixed

namespace PosetSorting

variable {Y : Type*} [Fintype Y] [DecidableEq Y] (r : Y → Y → Prop) [IsPartialOrder Y r]
  {x y : Y}

/-- Chan and Pak, Theorem 1.1, upper bound with denominators cleared. -/
theorem correlation_upper (hn : 2 < Fintype.card Y)
    (hx : ∀ z, r z x → z = x) (hy : ∀ z, r z y → z = y) (hxy : x ≠ y) :
    #(linearExtensions r) * deletedCount r {x, y} ≤
      2 * deletedCount r {x} * deletedCount r {y} := by
  have : Nonempty {z // z ∉ ({x, y} : Finset Y)} := by
    apply Fintype.card_pos_iff.mp
    rw [Fintype.card_subtype_compl (· ∈ ({x, y} : Finset Y)), Fintype.card_coe, card_pair hxy]
    exact Nat.sub_pos_of_lt hn
  apply (correlation_upper_iff_moment r hx hy hxy).mpr
  let s := deleteSet r {x, y}
  exact concave_mixed_moment (convex_orderPolytope s) (isCompact_orderPolytope s)
    (volume_orderPolytope_pos s)
    (continuous_minCoord _) (concaveOn_minCoord _ (convex_orderPolytope s))
    (fun _ h => minCoord_nonneg _ h) (fun z _ => minCoord_le_one _ z)
    ⟨1, one_mem_orderPolytope s, minCoord_one _⟩
    (continuous_minCoord _) (concaveOn_minCoord _ (convex_orderPolytope s))
    (fun _ h => minCoord_nonneg _ h) (fun z _ => minCoord_le_one _ z)
    ⟨1, one_mem_orderPolytope s, minCoord_one _⟩

/-- Chan and Pak, Theorem 1.1. Both bounds for the correlation ratio of two
distinct minimal elements of a poset with more than two elements. -/
theorem correlation_ratio (hn : 2 < Fintype.card Y)
    (hx : ∀ z, r z x → z = x) (hy : ∀ z, r z y → z = y) (hxy : x ≠ y) :
    (Fintype.card Y : ℝ) / (Fintype.card Y - 1 : ℝ) ≤
      (#(linearExtensions r) : ℝ) * deletedCount r {x, y} /
        ((deletedCount r {x} : ℝ) * deletedCount r {y}) ∧
    (#(linearExtensions r) : ℝ) * deletedCount r {x, y} /
        ((deletedCount r {x} : ℝ) * deletedCount r {y}) ≤ 2 := by
  refine ⟨correlation_lower_ratio r hx hy hxy, ?_⟩
  have hx' : (0 : ℝ) < deletedCount r {x} := Nat.cast_pos.mpr (deletedCount_pos r _)
  have hy' : (0 : ℝ) < deletedCount r {y} := Nat.cast_pos.mpr (deletedCount_pos r _)
  rw [div_le_iff₀ (mul_pos hx' hy'), ← mul_assoc]
  exact_mod_cast correlation_upper r hn hx hy hxy

end PosetSorting

end TopComb
