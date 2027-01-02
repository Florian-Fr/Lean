module

public import DimensionalHelly.SkeletonJoin
public import DimensionalHelly.PositiveCases

/-!
# The counterexample and the optimal number of subsets

* `theorem_2_8_i`: Theorem 2.8 (i) of arXiv:2609.36242. For `d ≥ 2` the complex `X_d(E, {q})` and
  the matroid `U_{d,E} ⊕ U_{1,{q}}` with `|E| = d + 1` satisfy the strengthened Kim–Lew condition
  for `m = k = 2`, and the sum over all `d`-subsets of every basis is `-1`.
* `not_conjecture_2_6_for`, `not_conjecture_2_6`: Conjecture 2.6 does not hold for the parameters
  `(d, d + 1, 2, 2)` with `d ≥ 2`.
* `theorem_2_8_ii`: Theorem 2.8 (ii), the maximal sum over `ℓ` different subsets.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Leray

namespace DimensionalHelly

/-- The **strengthened Kim–Lew condition**: every set `U` of `d + m` vertices and rank at least `k`
contains at most `m - 1` sets of `d + 1` vertices that are not faces. -/
def StrengthenedKimLewCondition {α : Type*} (X : Set (Finset α)) (M : Matroid α) (d m k : ℕ) :
    Prop :=
  open Classical in ∀ U : Finset α, #U = d + m → k ≤ M.eRk U →
    #{A ∈ powersetCard (d + 1) U | A ∉ X} ≤ m - 1

/-- The strengthened condition implies the Kim–Lew condition. -/
theorem StrengthenedKimLewCondition.kimLewCondition {α : Type*} [LinearOrder α]
    {X : Set (Finset α)} {M : Matroid α} {d m k : ℕ} (hX : IsLowerSet X) (hm : 1 ≤ m)
    (h : StrengthenedKimLewCondition X M d m k) : KimLewCondition X M d m k := by
  classical
  intro A B hA hB hAB hr
  refine mem_or_exists_of_card_filter_lt hX (P := fun U => k ≤ M.eRk U) (fun U hU hUk => ?_) hA hB
    hAB hr
  have h1 := h U hU hUk
  refine lt_of_le_of_lt (le_of_eq ?_) (Nat.lt_of_le_pred (by omega) h1)
  congr!

section

variable {α : Type*} [LinearOrder α] [Fintype α] {R : Type*} [CommRing R] {d a : ℕ} {E : Finset α}

theorem eRank_sumMatroid (ha : a ≤ #E) : (sumMatroid a E).eRank = (a + #Eᶜ : ℕ) := by
  obtain ⟨D, hD, hDc⟩ := exists_subset_card_eq ha
  have hB := (observation_7_1_ii_isBase (a := a) (E := E) ha).2
    ⟨D, mem_powersetCard.2 ⟨hD, hDc⟩, rfl⟩
  rw [← hB.encard_eq_eRank, Set.encard_coe_eq_coe_finsetCard,
    card_union_of_disjoint (disjoint_compl_right.mono_left hD), hDc]

theorem indep_singleton_sumMatroid (ha : 1 ≤ a) (v : α) : (sumMatroid a E).Indep {v} := by
  rw [← coe_singleton, sumMatroid_indep_iff]
  exact (card_le_card inter_subset_left).trans (by rwa [card_singleton])

omit [Fintype α] in
theorem singleton_mem_skeletonJoin (hd : 1 ≤ d) (v : α) : {v} ∈ skeletonJoin d E := by
  change #({v} ∩ E) ≤ d
  exact (card_le_card inter_subset_left).trans (by rwa [card_singleton])

/-- The sum over the `d`-subsets of a basis in the counterexample. -/
theorem sum_linkLerayDim_eq_neg_one (hd : 2 ≤ d) (hE : #E = d + 1) (hQ : #Eᶜ = 1) {B : Finset α}
    (hB : (sumMatroid d E).IsBase B) :
    ∑ I ∈ powersetCard d B,
      linkLerayDim R (skeletonJoin d E) (outside (sumMatroid d E) (B \ I)) = -1 := by
  obtain ⟨h1, h2⟩ := card_inter_of_isBase (by omega) hB
  obtain ⟨q, hq⟩ := card_eq_one.1 hQ
  have hqE : q ∉ E := by
    have : q ∈ Eᶜ := by rw [hq]; exact mem_singleton_self q
    exact mem_compl.1 this
  have hE' (v : α) : v ∈ E ↔ v ≠ q := by
    rw [← not_iff_not, not_not, ← mem_compl, hq, mem_singleton]
  have hqB : q ∈ B := h2 (mem_compl.2 hqE)
  have hBc : #B = d + 1 := by
    have h3 : B ∩ E = B.erase q := by
      ext v
      rw [mem_inter, mem_erase, hE', and_comm]
    rw [h3, card_erase_of_mem hqB] at h1
    omega
  rw [sum_eq_single_of_mem (B ∩ E) (mem_powersetCard.2 ⟨inter_subset_left, h1⟩)]
  · -- the set `I = B ∩ E` gives `E`, which is not a face
    rw [observation_7_1_ii_outside (by omega) hB inter_subset_left, ite_eq_right]
    · refine linkLerayDim_of_notMem fun hmem => ?_
      have h3 : #((E \ (B \ (B ∩ E)) ∪ (B ∩ E) \ E) ∩ E) ≤ d := hmem
      have h4 : (E \ (B \ (B ∩ E)) ∪ (B ∩ E) \ E) ∩ E = E := by
        ext v
        simp only [mem_inter, mem_union, mem_sdiff]
        tauto
      rw [h4] at h3
      omega
    · rw [not_disjoint_iff_nonempty_inter, ← card_pos, inter_assoc, inter_self]
      omega
  · -- the other sets omit one element `x` of `B ∩ E` and give the maximal face `V ∖ {x}`
    intro I hI hne
    obtain ⟨hIB, hIc⟩ := mem_powersetCard.1 hI
    obtain ⟨x, hx⟩ := card_eq_one.1 (show #(B \ I) = 1 by rw [card_sdiff_of_subset hIB]; omega)
    have hxI : x ∈ B \ I := by rw [hx]; exact mem_singleton_self x
    have hxq : x ≠ q := by
      rintro rfl
      refine hne (eq_of_subset_of_card_le (fun v hv => mem_inter.2 ⟨hIB hv, ?_⟩) (by omega))
      rw [hE']
      rintro rfl
      exact (mem_sdiff.1 hxI).2 hv
    have hdis : ¬ Disjoint I E := fun h => by
      have h3 : I ⊆ Eᶜ := fun v hv => mem_compl.2 (disjoint_left.1 h hv)
      have := card_le_card h3
      omega
    have hqI : q ∈ I := by
      by_contra hqI
      have : q ∈ B \ I := mem_sdiff.2 ⟨hqB, hqI⟩
      rw [hx, mem_singleton] at this
      exact hxq this.symm
    have hS : outside (sumMatroid d E) (B \ I) = univ.erase x := by
      rw [observation_7_1_ii_outside (by omega) hB hIB, ite_eq_right hdis, hx]
      ext v
      simp only [mem_union, mem_sdiff, mem_singleton, mem_erase, mem_univ, and_true, hE', not_not]
      constructor
      · rintro (h | ⟨-, rfl⟩)
        · exact h.2
        · exact hxq.symm
      · intro h
        by_cases hv : v = q
        · exact Or.inr ⟨by rw [hv]; exact hqI, hv⟩
        · exact Or.inl ⟨hv, h⟩
    rw [hS]
    have hxE : x ∈ E := (hE' x).2 hxq
    refine linkLerayDim_eq_zero_of_maximal ?_ fun τ hτ hsub => ?_
    · change #(univ.erase x ∩ E) ≤ d
      rw [erase_inter, univ_inter, card_erase_of_mem hxE]
      omega
    · refine (subset_antisymm hsub fun v hv => mem_erase.2 ⟨?_, mem_univ v⟩).symm
      rintro rfl
      have h3 : E ⊆ τ ∩ E := fun w hw => mem_inter.2 ⟨by
        by_cases hwv : w = v
        · rwa [hwv]
        · exact hsub (mem_erase.2 ⟨hwv, mem_univ w⟩), hw⟩
      have h4 := (card_le_card h3).trans hτ
      omega

end

/-- **Theorem 2.8 (i) of arXiv:2609.36242.** For every `d ≥ 2` there are a `d`-Leray complex `X`
and a matroid `M` of rank `d + 1` on a vertex set with `d + 2` elements that satisfy the
strengthened Kim–Lew condition for `m = k = 2`, such that for every basis `B` of `M` the sum of the
link-Leray dimensions of the sets `V ∖ Span_M(B ∖ I)` over all `d`-subsets `I` of `B` is `-1`. -/
theorem theorem_2_8_i (R : Type*) [CommRing R] {d : ℕ} (hd : 2 ≤ d) :
    ∃ (X : Set (Finset (Fin (d + 2)))) (M : Matroid (Fin (d + 2))),
      IsLowerSet X ∧ (∀ v, {v} ∈ X) ∧ IsLeray R d X ∧
      M.E = Set.univ ∧ (∀ v, M.Indep {v}) ∧ M.eRank = (d + 1 : ℕ) ∧
      StrengthenedKimLewCondition X M d 2 2 ∧
      ∀ B : Finset (Fin (d + 2)), M.IsBase B →
        ∑ I ∈ powersetCard d B, linkLerayDim R X (outside M (B \ I)) = -1 := by
  classical
  obtain ⟨E, -, hE⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (d + 2)))) (n := d + 1)
    (by rw [card_univ, Fintype.card_fin]; omega)
  have hQ : #Eᶜ = 1 := by rw [card_compl, Fintype.card_fin, hE]; omega
  refine ⟨skeletonJoin d E, sumMatroid d E, isLowerSet_skeletonJoin d E,
    singleton_mem_skeletonJoin (by omega), observation_7_1_i R d E, sumMatroid_ground,
    indep_singleton_sumMatroid (by omega), by rw [eRank_sumMatroid (by omega), hQ],
    fun U _ _ => ?_, fun B hB => sum_linkLerayDim_eq_neg_one hd hE hQ hB⟩
  -- the only nonface with `d + 1` elements is `E`
  refine (card_le_card (t := {E}) fun A hA => ?_).trans (card_singleton E).le
  obtain ⟨hAU, hAX⟩ := mem_filter.1 hA
  have h1 := (mem_powersetCard.1 hAU).2
  have h2 : d < #(A ∩ E) := not_le.1 hAX
  have h3 : A ∩ E = A := eq_of_subset_of_card_le inter_subset_left (by omega)
  rw [mem_singleton]
  exact eq_of_subset_of_card_le (inter_eq_left.1 h3) (by omega)

/-- Conjecture 2.6 of arXiv:2609.36242 does not hold for the parameters `(d, d + 1, 2, 2)` with
`d ≥ 2`. -/
theorem not_conjecture_2_6_for (R : Type*) [CommRing R] {d : ℕ} (hd : 2 ≤ d) :
    ¬ Conjecture_2_6_for R d (d + 1) 2 2 := by
  intro hconj
  obtain ⟨X, M, hX, hXv, hL, hE, hMv, hr, hKL, hsum⟩ := theorem_2_8_i R hd
  obtain ⟨B, hB, 𝓘, h𝓘, hc, hnonneg⟩ := hconj _ X M (by rw [Fintype.card_fin]; omega) hX hXv hL hE
    hMv hr (hKL.kimLewCondition hX (by omega))
  rw [show d + 1 - 2 + 1 = d by omega] at h𝓘
  have h1 : 𝓘 = powersetCard d B := by
    refine eq_of_subset_of_card_le h𝓘 ?_
    rw [hc, card_powersetCard, card_eq_of_isBase hr hB, Nat.choose_succ_self_right]
    simp
  rw [h1, hsum B hB] at hnonneg
  norm_num at hnonneg

/-- **Conjecture 2.6 of arXiv:2609.36242 does not hold** (Theorem 2.8 (i)). The smallest instance
has `d = 2`, `r = 3` and `m = k = 2`. -/
theorem not_conjecture_2_6 (R : Type*) [CommRing R] : ¬ Conjecture_2_6 R := fun h =>
  not_conjecture_2_6_for R le_rfl
    (h 2 3 2 2 (by omega) (by omega) (by omega) (by omega) le_rfl (by omega))

/-- **Theorem 2.8 (ii) of arXiv:2609.36242.** Let `d ≥ 1`, `r ≥ d + 1` and `2 ≤ k ≤ r`, and put
`s = r - k + 1`. There are a `d`-Leray complex `X` and a matroid `M` of rank `r` on a vertex set
with `d + r` elements such that for every basis `B` of `M` and every `ℓ` with `1 ≤ ℓ ≤ C(r, s)` the
maximum of the sum of the link-Leray dimensions of the sets `V ∖ Span_M(B ∖ I)` over `ℓ` different
`s`-subsets `I` of `B` is `d + 1 - ℓ`. The pair satisfies the Kim–Lew condition for the parameter
`k` and every `m`. The formal statement does not need `r ≥ d + 1`. -/
theorem theorem_2_8_ii (R : Type*) [CommRing R] [Nontrivial R] {d r k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k)
    (hkr : k ≤ r) :
    ∃ (X : Set (Finset (Fin (d + r)))) (M : Matroid (Fin (d + r))),
      IsLowerSet X ∧ (∀ v, {v} ∈ X) ∧ IsLeray R d X ∧
      M.E = Set.univ ∧ (∀ v, M.Indep {v}) ∧ M.eRank = r ∧
      (∀ m, KimLewCondition X M d m k) ∧
      ∀ B : Finset (Fin (d + r)), M.IsBase B → ∀ ℓ, 1 ≤ ℓ → ℓ ≤ r.choose (r - k + 1) →
        IsGreatest {x : ℤ | ∃ 𝓘 ⊆ powersetCard (r - k + 1) B, #𝓘 = ℓ ∧
          x = ∑ I ∈ 𝓘, linkLerayDim R X (outside M (B \ I))} (d + 1 - ℓ) := by
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  obtain ⟨E, -, hE⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (d + r)))) (n := d + a)
    (by rw [card_univ, Fintype.card_fin]; omega)
  have hQ : #Eᶜ = r - (a + 1) + 1 := by rw [card_compl, Fintype.card_fin, hE]; omega
  have hr : (sumMatroid a E).eRank = r := by
    rw [eRank_sumMatroid (by omega), hQ]
    congr 1
    omega
  refine ⟨skeletonJoin d E, sumMatroid a E, isLowerSet_skeletonJoin d E,
    singleton_mem_skeletonJoin hd, observation_7_1_i R d E, sumMatroid_ground,
    indep_singleton_sumMatroid (by omega), hr, kimLewCondition_skeletonJoin,
    fun B hB ℓ hℓ hℓr => ?_⟩
  have hval : ∀ I ∈ powersetCard (r - (a + 1) + 1) B,
      linkLerayDim R (skeletonJoin d E) (outside (sumMatroid a E) (B \ I)) =
        (if I = Eᶜ then (d + 1 : ℤ) else 0) - 1 := fun I hI => by
    obtain ⟨hIB, hIc⟩ := mem_powersetCard.1 hI
    rw [observation_7_1_iii (by omega) hE hB hIB (hIc.trans hQ.symm)]
    split_ifs <;> ring
  have hsum {𝓘 : Finset (Finset (Fin (d + r)))} (h𝓘 : 𝓘 ⊆ powersetCard (r - (a + 1) + 1) B) :
      ∑ I ∈ 𝓘, linkLerayDim R (skeletonJoin d E) (outside (sumMatroid a E) (B \ I)) =
        (if Eᶜ ∈ 𝓘 then (d + 1 : ℤ) else 0) - #𝓘 := by
    rw [sum_congr rfl fun I hI => hval I (h𝓘 hI), sum_sub_distrib, sum_ite_eq', sum_const]
    simp
  constructor
  · have hQB : Eᶜ ∈ powersetCard (r - (a + 1) + 1) B :=
      mem_powersetCard.2 ⟨(card_inter_of_isBase (by omega) hB).2, hQ⟩
    obtain ⟨𝓘, h1, h2, h3⟩ := exists_subsuperset_card_eq (singleton_subset_iff.2 hQB)
      (by rwa [card_singleton]) (n := ℓ) (by rwa [card_powersetCard, card_eq_of_isBase hr hB])
    exact ⟨𝓘, h2, h3, by rw [hsum h2, ite_eq_left (singleton_subset_iff.1 h1), h3]⟩
  · rintro _ ⟨𝓘, h1, h2, rfl⟩
    rw [hsum h1, h2]
    split_ifs <;> linarith

end DimensionalHelly
