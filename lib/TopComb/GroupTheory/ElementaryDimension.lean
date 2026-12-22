module

public import TopComb.GroupTheory.CyclicExpansion

/-!
# Borel's formula on elementary abelian groups

The elementary abelian case of the cyclic-quotient expansion has only the
trivial quotient and the hyperplanes. Thus the Borel formula of tom Dieck,
*Transformation Groups*, III.(4.40), holds in every rank and on every fixed
subspace of a real representation sphere. The same identity holds for all
Borel–Smith tables, including virtual dimension functions.
-/

@[expose] public section

noncomputable section

open scoped Classical
open TauCeti Subgroup

namespace TopComb.BorelSmith

variable {p : ℕ} [Fact p.Prime] {G : Type*} [CommGroup G] [Fintype G]

omit [Fintype G] in
/-- A nontrivial cyclic quotient of an elementary abelian group has order `p`. -/
theorem index_of_cyclic_quotient (hexp : ∀ x : G, x ^ p = 1) (H : Subgroup G)
    (hne : H ≠ ⊤) (h : IsCyclic (G ⧸ H)) : H.index = p := by
  obtain ⟨q, hq⟩ := isCyclic_iff_exists_zpowers_eq_top.mp h
  have hd : H.index ∣ p := by
    change Nat.card (G ⧸ H) ∣ p
    rw [← orderOf_eq_card_of_zpowers_eq_top hq]
    apply orderOf_dvd_of_pow_eq_one
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H q
    rw [← map_pow, hexp, map_one]
  exact ((Fact.out : p.Prime).eq_one_or_self_of_dvd _ hd).resolve_left
    (fun he => hne (index_eq_one.mp he))

/-- Sum over the hyperplanes containing `K`. In particular `K = ⊥` gives
the full dimension formula. -/
theorem hyperplane_formula (hexp : ∀ x : G, x ^ p = 1) {f : Subgroup G → ℤ}
    (hf : IsBorelSmith f) (K : Subgroup G) :
    f K - f ⊤ = ∑ H ∈ Finset.univ.filter (fun H : Subgroup G => K ≤ H ∧ H.index = p),
      (f H - f ⊤) := by
  obtain ⟨w, rfl, hc, -⟩ := exists_expansion f hf
  rw [Finset.sum_filter, expand_top]
  have hs : expand w K = w ⊤ + ∑ H ∈ Finset.univ.erase (⊤ : Subgroup G),
      if K ≤ H then w H else 0 := by
    unfold expand
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⊤), ite_eq_left le_top]
  rw [hs, add_sub_cancel_left, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⊤ : Subgroup G))]
  have hp := (Fact.out : p.Prime).one_lt.ne
  rw [ite_eq_right (fun h => hp (index_top.symm.trans h.2)), zero_add]
  refine Finset.sum_congr rfl fun H hH => ?_
  by_cases h : K ≤ H
  · rw [ite_eq_left h]
    by_cases he : H.index = p
    · rw [ite_eq_left ⟨h, he⟩, ← expand_top w]
      have hc' := isCoatom_of_index_prime (H := H) (he.symm ▸ (Fact.out : p.Prime))
      exact (expand_sub w (lt_top_iff_ne_top.mpr hc'.1)
        fun L hL => (hc'.2 L hL).ge).symm
    · rw [ite_eq_right (fun hk => he hk.2)]
      exact by_contra fun hn => he (index_of_cyclic_quotient hexp H
        (Finset.mem_erase.mp hH).1 (hc H hn))
  · simp [h]

/-- Dimension of the unit sphere of the `H`-fixed subrepresentation, including
the value `-1` when the subspace is zero. -/
def linearSphereDim (V : FDRep ℝ G) (H : Subgroup G) : ℤ :=
  (Module.finrank ℝ (Representation.invariants (V.ρ.comp H.subtype)) : ℤ) - 1

/-- The Borel dimension formula for every real representation sphere. -/
theorem linearSphere_formula (hexp : ∀ x : G, x ^ p = 1) (V : FDRep ℝ G) (K : Subgroup G) :
    linearSphereDim V K - linearSphereDim V ⊤ =
      ∑ H ∈ Finset.univ.filter (fun H : Subgroup G => K ≤ H ∧ H.index = p),
        (linearSphereDim V H - linearSphereDim V ⊤) := by
  have h := hyperplane_formula hexp (dim_of_mem V) K
  simpa only [dim_of, linearSphereDim, sub_sub_sub_cancel_right] using h

end TopComb.BorelSmith
