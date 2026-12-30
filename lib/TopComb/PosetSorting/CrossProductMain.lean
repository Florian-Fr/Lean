module

public import TopComb.PosetSorting.CrossProductEquality
public import TopComb.PosetSorting.GapInequalities
public import TopComb.PosetSorting.CrossProductQuantitative
public import TopComb.PosetSorting.CrossProductFlatStrict

/-!
# Quantitative cross-product inequalities for linear extensions

For three marked elements let F(k,l) count extensions in which the gaps
between successive marks are k and l. The two outer entries F(k+2,l) and
F(k,l+2) determine which improvement over the half bound applies.

The mixed degree of a system of difference constraints satisfies
Alexandrov–Fenchel by induction on the dimension of a face. Merging two
consecutive ranks in a linear extension gives the same recurrence as
expanding the degree over facets. Thus the six counts satisfy the
quadratic inequality in `hasGapForm`.

To estimate the ratios, we use injections that shorten, lengthen or
transfer a gap. The displacement bound in `signedGapCount_transfer_factor`
replaces the estimate in Lemma 5.3. For the convention in the incidence
examples of Theorem 1.3, see `crossProduct_flat_strict`.

## Reference

* S. H. Chan, I. Pak and G. Panova, *On the cross-product conjecture
  for the number of linear extensions*, Theorems 1.2, 1.3, 1.7 and 3.1.
-/

@[expose] public section

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] (r : X → X → Prop) [IsPartialOrder X r]
    (x y z : X) {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
include hk hl

/-- **Theorem 1.2**, all four cases (1.1)–(1.4) in order. -/
theorem crossProduct_quantitative :
    (0 < signedGapCount r x y z k (l+2) * signedGapCount r x y z (k+2) l →
      (1/2 + 1/(4*(Fintype.card X : ℝ)*Real.sqrt ((k : ℝ)*l))) *
        signedGapCount r x y z k l * signedGapCount r x y z (k+1) (l+1) ≤
      (signedGapCount r x y z (k+1) l : ℝ) * signedGapCount r x y z k (l+1)) ∧
    (signedGapCount r x y z k (l+2) = 0 → 0 < signedGapCount r x y z (k+2) l →
      (1/2 + 1/(16*(Fintype.card X : ℝ)*k*l^2)) *
        signedGapCount r x y z k l * signedGapCount r x y z (k+1) (l+1) ≤
      (signedGapCount r x y z (k+1) l : ℝ) * signedGapCount r x y z k (l+1)) ∧
    (signedGapCount r x y z (k+2) l = 0 → 0 < signedGapCount r x y z k (l+2) →
      (1/2 + 1/(16*(Fintype.card X : ℝ)*k^2*l)) *
        signedGapCount r x y z k l * signedGapCount r x y z (k+1) (l+1) ≤
      (signedGapCount r x y z (k+1) l : ℝ) * signedGapCount r x y z k (l+1)) ∧
    (signedGapCount r x y z k (l+2) = 0 → signedGapCount r x y z (k+2) l = 0 →
      0 < signedGapCount r x y z k l * signedGapCount r x y z (k+1) (l+1) →
      signedGapCount r x y z (k+1) l * signedGapCount r x y z k (l+1) =
        signedGapCount r x y z k l * signedGapCount r x y z (k+1) (l+1)) := by
  have h := hasGapForm r x y z hk hl
  refine ⟨fun hp => ?_,fun _ => h.left hk hl,fun _ => h.right hk hl,
    crossProduct_eq_of_zero r x y z (by exact_mod_cast hk) (by exact_mod_cast hl)⟩
  exact h.both hk hl (Nat.pos_of_mul_pos_left hp) (Nat.pos_of_mul_pos_right hp)

/-- The transfer bounds improve the coefficient in (1.1) by a factor of two
in the term beyond one half. -/
theorem crossProduct_both_strong
    (ha : 0 < signedGapCount r x y z (k+2) l) (hb : 0 < signedGapCount r x y z k (l+2)) :
    (1/2 + 1/(2*(Fintype.card X : ℝ)*Real.sqrt ((k : ℝ)*l))) *
        signedGapCount r x y z k l * signedGapCount r x y z (k+1) (l+1) ≤
      (signedGapCount r x y z (k+1) l : ℝ) * signedGapCount r x y z k (l+1) :=
  (hasGapForm r x y z hk hl).both_strong hk hl ha hb

/-- **Theorem 1.3.** For flatness we count comparable points as in §4.1,
including the marked point itself. -/
theorem crossProduct_thin_flat {t : ℕ} (ht : 0 < t)
    (hs : GapThin r x y z t ∨ GapFlat r x y z t) :
    (1/2 + 1/(16*(t:ℝ)*(t+1)^3)) * signedGapCount r x y z k l *
      signedGapCount r x y z (k+1) (l+1) ≤
        (signedGapCount r x y z (k+1) l : ℝ) * signedGapCount r x y z k (l+1) :=
  (hasGapForm r x y z hk hl).thin_flat hk hl ht hs

/-- **Theorem 1.7.** At least two of the three adjacent inequalities hold. -/
theorem crossProduct_two_of_three :
    (CrossProductInequality r x y z k l ∧ CrossProductOne r x y z k l) ∨
    (CrossProductInequality r x y z k l ∧ CrossProductTwo r x y z k l) ∨
    (CrossProductOne r x y z k l ∧ CrossProductTwo r x y z k l) :=
  (hasGapForm r x y z hk hl).variants

/-- **Theorem 3.1.** The half cross-product inequality. -/
theorem crossProduct_half :
    signedGapCount r x y z k l * signedGapCount r x y z (k+1) (l+1) ≤
      2 * (signedGapCount r x y z (k+1) l * signedGapCount r x y z k (l+1)) := by
  rcases Nat.eq_zero_or_pos (signedGapCount r x y z (k+1) l *
      signedGapCount r x y z k (l+1)) with hz|hp
  · rw [signedGapCount_mul_eq_zero r x y z (by exact_mod_cast hk) (by exact_mod_cast hl) hz]
    exact Nat.zero_le _
  have h := hasGapForm r x y z hk hl
  unfold HasGapForm at h
  exact_mod_cast h.half (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast hp)

end TopComb.PosetSorting
