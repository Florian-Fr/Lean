module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import SmallCoverColoring.MainTheorem

/-!
# Polytopes with `2ⁿ - 1` pairwise intersecting facets

This file contains the necessary condition of Section 6 of arXiv:2611.31219 for a simple polytope of
dimension `n` that has exactly `N = 2ⁿ - 1` facets, any two of which intersect: every characteristic
map over `ℤ/2` labels the facets bijectively by the nonzero vectors, and the three facets with
labels `a`, `b`, `a + b` have no common point. There are `N (N - 1) / 6` such triples.

## Main results

* `SmallCoverColoring.labelTriples`: the triples of facets with labels of sum zero.
* `SmallCoverColoring.labelTriples_of_pairwise_intersecting`: the necessary condition.

## References

* Dj. Baralić, R. Škrekovski, *Upper bound 2ⁿ − 1 for chromatic number of orbit polytope of a small
  cover is attained for every n ≥ 4*, arXiv:2611.31219.
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.Polytope TopComb.QuasitoricManifolds

namespace SmallCoverColoring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The triples of facets of `P` with the labels `a`, `b`, `a + b`, that is, with labels of sum zero
over `ℤ/2`. -/
def labelTriples (P : Set E) (ν : Set E → Fin n → ZMod 2) : Set (Finset (Set E)) :=
  {T | T.card = 3 ∧ (∀ F ∈ T, IsFacet P F) ∧ ∑ F ∈ T, ν F = 0}

/-- **The necessary condition** of Section 6 of arXiv:2611.31219. Let `P` be a polytope with
`N = 2ⁿ - 1` facets, any two of which intersect, and let `ν` be a characteristic map over `ℤ/2`.
Then `ν` is a bijection of the facets onto the nonzero vectors. Every triple of facets with labels
`a`, `b`, `a + b` is a missing triangle of the dual boundary: any two of the facets intersect, and
the three facets have no common point. There are `N (N - 1) / 6` such triples. -/
theorem labelTriples_of_pairwise_intersecting [FiniteDimensional ℝ E] {P : Set E}
    (hP : IsPolytope P) {ν : Set E → Fin n → ZMod 2} (hν : IsNonsingularLabelling (ZMod 2) P ν)
    (hN : {F | IsFacet P F}.ncard = 2 ^ n - 1)
    (hpair : ∀ F G, IsFacet P F → IsFacet P G → (F ∩ G).Nonempty) :
    BijOn ν {F | IsFacet P F} {x | x ≠ 0} ∧
      (∀ T ∈ labelTriples P ν, (∀ F ∈ T, ∀ G ∈ T, (F ∩ G).Nonempty) ∧ ⋂ F ∈ T, F = ∅) ∧
      6 * (labelTriples P ν).ncard = (2 ^ n - 1) * (2 ^ n - 2) := by
  classical
  have hfin : {F | IsFacet P F}.Finite := finite_facets hP
  have hmaps : MapsTo ν {F | IsFacet P F} {x | x ≠ 0} := fun F hF => hν.ne_zero hP hF
  have h2 : ∀ x : Fin n → ZMod 2, x + x = 0 := fun x => funext fun i => CharTwo.add_self_eq_zero _
  have hinj : InjOn ν {F | IsFacet P F} := by
    intro F hF G hG h
    by_contra hne
    have h1 := hν.linearIndepOn_pair hP hF hG (hpair F G hF hG)
    rw [LinearIndepOn.pair_iff _ hne] at h1
    have h3 := (h1 1 1 (by rw [one_smul, one_smul, h, h2])).1
    exact one_ne_zero h3
  have himg : ν '' {F | IsFacet P F} = {x | x ≠ 0} :=
    eq_of_subset_of_ncard_le hmaps.image_subset
      (by rw [hinj.ncard_image, hN, ncard_ne_zero]) (toFinite _)
  have hthird {F G : Set E} (hF : IsFacet P F) (hG : IsFacet P G) (hne : F ≠ G) :
      ∃ H, IsFacet P H ∧ ν H = ν F + ν G ∧ H ≠ F ∧ H ≠ G := by
    have h3 : ν F + ν G ≠ 0 := fun h => hne (hinj hF hG (by
      rw [← add_zero (ν F), ← h2 (ν G), ← add_assoc, h, zero_add]))
    obtain ⟨H, hH, h4⟩ : ν F + ν G ∈ ν '' {F | IsFacet P F} := himg ▸ h3
    refine ⟨H, hH, h4, ?_, ?_⟩
    · rintro rfl
      exact hν.ne_zero hP hG (left_eq_add.1 h4)
    · rintro rfl
      exact hν.ne_zero hP hF (right_eq_add.1 h4)
  refine ⟨⟨hmaps, hinj, himg.ge⟩, fun T ⟨hT, hTf, hsum⟩ =>
    ⟨fun F hF G hG => hpair F G (hTf F hF) (hTf G hG), ?_⟩, ?_⟩
  · -- the labels of facets with a common point are linearly independent
    by_contra hcon
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hcon
    obtain ⟨F, G, H, -, -, -, rfl⟩ := Finset.card_eq_three.1 hT
    have hF := hTf F (by simp)
    have hG := hTf G (by simp)
    have hH := hTf H (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, iInter_iInter_eq_or_left,
      iInter_iInter_eq_left, mem_inter_iff] at hx
    obtain ⟨v, hv, hvF, hvGH⟩ := exists_extremePoint_mem hP (hF.1.inter (hG.1.inter hH.1)) ⟨x, hx⟩
    have h3 : LinearIndepOn (ZMod 2) ν (({F, G, H} : Finset (Set E)) : Set (Set E)) := by
      refine (hν v hv).1.mono fun K hK => ⟨hTf K hK, ?_⟩
      rcases Finset.mem_insert.1 hK with rfl | hK
      · exact hvF
      rcases Finset.mem_insert.1 hK with rfl | hK
      · exact hvGH.1
      · rw [Finset.mem_singleton.1 hK]
        exact hvGH.2
    rw [linearIndepOn_finset_iff] at h3
    exact one_ne_zero (h3 (fun _ => 1) (by simpa using hsum) F (by simp))
  · -- every pair of facets is in exactly one triple, and every triple contains three pairs
    set Φ := hfin.toFinset with hΦ
    have hmem {F : Set E} : F ∈ Φ ↔ IsFacet P F := hfin.mem_toFinset
    have hcard : Φ.card = 2 ^ n - 1 := by rw [← hN, ncard_eq_toFinset_card _ hfin]
    set 𝒯 := (Φ.powersetCard 3).filter fun T => ∑ F ∈ T, ν F = 0 with h𝒯
    have hmemT {T : Finset (Set E)} :
        T ∈ 𝒯 ↔ T.card = 3 ∧ (∀ F ∈ T, IsFacet P F) ∧ ∑ F ∈ T, ν F = 0 := by
      rw [h𝒯, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun h => ⟨h.1.2, fun F hF => hmem.1 (h.1.1 hF), h.2⟩,
        fun h => ⟨⟨fun F hF => hmem.2 (h.2.1 F hF), h.1⟩, h.2.2⟩⟩
    have hset : labelTriples P ν = 𝒯 := by
      ext T
      exact hmemT.symm
    have key := Finset.card_mul_eq_card_mul (s := Φ.powersetCard 2) (t := 𝒯) (m := 1) (n := 3)
      (fun p T => p ⊆ T) (fun p hp => ?_) fun T hT => ?_
    · rw [Finset.card_powersetCard, hcard, Nat.choose_two_right, mul_one] at key
      have h5 := Nat.even_mul_pred_self (2 ^ n - 1)
      rw [hset, ncard_coe_finset, show 6 = 2 * 3 from rfl, mul_assoc, mul_comm 3, ← key,
        Nat.mul_div_cancel' h5.two_dvd, Nat.sub_sub]
    · obtain ⟨hpΦ, hp2⟩ := Finset.mem_powersetCard.1 hp
      obtain ⟨F, G, hne, rfl⟩ := Finset.card_eq_two.1 hp2
      have hF := hmem.1 (hpΦ (Finset.mem_insert_self F {G}))
      have hG := hmem.1 (hpΦ (Finset.mem_insert_of_mem (Finset.mem_singleton_self G)))
      obtain ⟨H, hH, hsum, hHF, hHG⟩ := hthird hF hG hne
      refine Finset.card_eq_one.2 ⟨{H, F, G}, ?_⟩
      ext T
      rw [Finset.mem_bipartiteAbove, hmemT, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h3, h4⟩, h5⟩
        obtain ⟨K, hK, rfl⟩ : ∃ K ∉ ({F, G} : Finset (Set E)), insert K {F, G} = T := by
          refine (Finset.covBy_iff_exists_insert.1 ?_)
          exact Finset.covBy_iff_card_sdiff_eq_one.2 ⟨h5, by
            rw [Finset.card_sdiff_of_subset h5, h1, hp2]⟩
        rw [Finset.sum_insert hK, Finset.sum_pair hne, ← hsum] at h4
        have h6 : ν K = ν H := by rw [← add_zero (ν K), ← h2 (ν H), ← add_assoc, h4, zero_add]
        rw [hinj (h3 K (Finset.mem_insert_self _ _)) hH h6]
      · rintro rfl
        have hHp : H ∉ ({F, G} : Finset (Set E)) := by simp [hHF, hHG]
        refine ⟨⟨by rw [Finset.card_insert_of_notMem hHp, hp2], ?_, ?_⟩,
          Finset.subset_insert _ _⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro _ (rfl | rfl | rfl) <;> assumption
        · rw [Finset.sum_insert hHp, Finset.sum_pair hne, hsum, h2]
    · obtain ⟨h1, h3, -⟩ := hmemT.1 hT
      have h4 : Finset.bipartiteBelow (fun p T => p ⊆ T) (Φ.powersetCard 2) T =
          T.powersetCard 2 := by
        ext p
        rw [Finset.mem_bipartiteBelow, Finset.mem_powersetCard, Finset.mem_powersetCard]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨fun F hF => hmem.2 (h3 F (h.1 hF)), h.2⟩, h.1⟩⟩
      rw [h4, Finset.card_powersetCard, h1]
      rfl

end SmallCoverColoring
