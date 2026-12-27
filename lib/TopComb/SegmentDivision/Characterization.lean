module

public import TopComb.SegmentDivision.EnvyFree
public import TopComb.SegmentDivision.NoDivision

/-!
# Envy-free divisions of a segment exist for all preferences exactly for prime powers

A segment is divided into `n ≥ 2` parts for `n` persons, who may prefer empty parts. The results of
S. Avvakumov, R. Karasev, *Envy-free division using mapping degree*, arXiv:1907.11183, for prime
powers and for the other numbers are combined.

* `forall_hasEnvyFreeDivision_iff_isPrimePow`: an envy-free division exists for all preferences if
  and only if `n` is a prime power.
* `forall_exists_apply_eq_barycenter_iff_isPrimePow`: every continuous pseudo-equivariant self-map
  of the simplex takes the barycenter as a value if and only if `n` is a prime power.
-/

@[expose] public section

namespace TopComb.SegmentDivision

variable {n : ℕ}

/-- **Envy-free division with empty parts** (S. Avvakumov, R. Karasev, *Envy-free division using
mapping degree*, arXiv:1907.11183). Let `n ≥ 2`. An envy-free division of a segment into `n` parts
exists for all preferences of `n` persons, where empty parts may be preferred, if and only if `n` is
a prime power. -/
theorem forall_hasEnvyFreeDivision_iff_isPrimePow (hn : 2 ≤ n) :
    (∀ A : Fin n → Fin n → Set (Fin n → ℝ), (∀ j, IsSegmentPreference (A j)) →
      HasEnvyFreeDivision A) ↔ IsPrimePow n := by
  refine ⟨fun h => ?_, fun h A hA => hasEnvyFreeDivision_of_isPrimePow h hA⟩
  by_contra hnp
  obtain ⟨A, hA, hA'⟩ := exists_isSegmentPreference_not_hasEnvyFreeDivision hn hnp
  exact hA' (h _ fun _ => hA)

/-- **Theorems 4.1 and 4.3 of arXiv:1907.11183.** Let `n ≥ 2`. Every continuous pseudo-equivariant
map of the simplex with `n` vertices to itself takes the barycenter as a value if and only if `n` is
a prime power. -/
theorem forall_exists_apply_eq_barycenter_iff_isPrimePow (hn : 2 ≤ n) :
    (∀ f : (Fin n → ℝ) → Fin n → ℝ, ContinuousOn f (simplex (Fin n)) →
      Set.MapsTo f (simplex (Fin n)) (simplex (Fin n)) →
      IsPseudoEquivariantOn f (simplex (Fin n)) →
      ∃ x ∈ simplex (Fin n), f x = FairDivision.barycenter (Fin n)) ↔ IsPrimePow n := by
  refine ⟨fun h => ?_, fun h f hc hm hf =>
    exists_apply_eq_barycenter_of_isPseudoEquivariantOn h hc hm hf⟩
  by_contra hnp
  obtain ⟨f, hc, hm, hf, hne⟩ := exists_isPseudoEquivariantOn_ne_barycenter hn hnp
  obtain ⟨x, hx, hfx⟩ := h f hc hm hf
  exact hne x hx hfx

end TopComb.SegmentDivision
