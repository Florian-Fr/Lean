module

public import TopComb.Kneser.Defect
public import TopComb.Kneser.Stretched

/-!
# Combinatorial colorability defect

The colorability defect of a family is the number of vertices left over after maximizing the
union of pairwise disjoint sets that contain no member of the family. The version on a prescribed
ground set supports the restriction argument in Theorem 4.2 of arXiv:1710.09434.

Lemma 4.5 of that paper is expressed by a topological-defect witness, using the affine map onto
the stretched moment curve.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The admissible tuples in the definition of the colorability defect on `E`
(Section 4 of arXiv:1710.09434). -/
def AvoidingTupleOn (r : ℕ) (E : Finset α) (F : Set (Finset α))
    (A : Fin r → Finset α) : Prop :=
  (∀ i, A i ⊆ E) ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    ∀ i, ∀ σ ∈ F, ¬ σ ⊆ A i

/-- The maximum number of vertices covered by an admissible tuple of sets
(Section 4 of arXiv:1710.09434). -/
def maxAvoidingCardOn (r : ℕ) (E : Finset α) (F : Set (Finset α)) : ℕ := by
  classical
  exact (univ.filter (AvoidingTupleOn r E F)).sup (fun A => ∑ i, (A i).card)

/-- The `r`-colorability defect on the ground set `E` (Section 4 of arXiv:1710.09434). -/
def colorabilityDefectOn (r : ℕ) (E : Finset α) (F : Set (Finset α)) : ℕ :=
  E.card - maxAvoidingCardOn r E F

/-- The `r`-colorability defect of a family on a finite ground type
(Section 4 of arXiv:1710.09434). -/
def colorabilityDefect (r : ℕ) (F : Set (Finset α)) : ℕ :=
  colorabilityDefectOn r univ F

omit [Fintype α] in
theorem AvoidingTupleOn.sum_card_le {r : ℕ} {E : Finset α} {F : Set (Finset α)}
    {A : Fin r → Finset α} (hA : AvoidingTupleOn r E F A) :
    ∑ i, (A i).card ≤ E.card := by
  rw [← card_biUnion (fun i _ j _ hij => hA.2.1 i j hij)]
  apply card_le_card
  intro a ha
  obtain ⟨i, -, hi⟩ := mem_biUnion.mp ha
  exact hA.1 i hi

theorem maxAvoidingCardOn_le (r : ℕ) (E : Finset α) (F : Set (Finset α)) :
    maxAvoidingCardOn r E F ≤ E.card := by
  classical
  unfold maxAvoidingCardOn
  apply Finset.sup_le
  intro A hA
  exact (mem_filter.mp hA).2.sum_card_le

omit [DecidableEq α] in
theorem AvoidingTupleOn.sum_card_le_max {r : ℕ} {E : Finset α} {F : Set (Finset α)}
    {A : Fin r → Finset α} (hA : AvoidingTupleOn r E F A) :
    ∑ i, (A i).card ≤ maxAvoidingCardOn r E F := by
  classical
  unfold maxAvoidingCardOn
  exact Finset.le_sup (s := univ.filter (AvoidingTupleOn r E F))
    (f := fun B : Fin r → Finset α => ∑ i, (B i).card)
    (mem_filter.mpr ⟨mem_univ A, hA⟩)

theorem maxAvoidingCardOn_add_defect (r : ℕ) (E : Finset α) (F : Set (Finset α)) :
    maxAvoidingCardOn r E F + colorabilityDefectOn r E F = E.card := by
  unfold colorabilityDefectOn
  exact Nat.add_sub_of_le (maxAvoidingCardOn_le r E F)

omit [DecidableEq α] in
theorem colorabilityDefectOn_le_card (r : ℕ) (E : Finset α) (F : Set (Finset α)) :
    colorabilityDefectOn r E F ≤ E.card := Nat.sub_le _ _

omit [DecidableEq α] in
theorem colorabilityDefect_le_card (r : ℕ) (F : Set (Finset α)) :
    colorabilityDefect r F ≤ Fintype.card α := by
  simpa [colorabilityDefect] using colorabilityDefectOn_le_card r univ F

omit [DecidableEq α] in
/-- A maximizing tuple exists when the family has no empty member
(the maximum in Section 4 of arXiv:1710.09434). -/
theorem exists_avoidingTupleOn_max (r : ℕ) (E : Finset α) {F : Set (Finset α)}
    (hF : ∅ ∉ F) : ∃ A : Fin r → Finset α,
      AvoidingTupleOn r E F A ∧ ∑ i, (A i).card = maxAvoidingCardOn r E F := by
  classical
  have hempty : AvoidingTupleOn r E F (fun _ => ∅) := by
    refine ⟨fun _ => empty_subset _, fun _ _ _ => disjoint_empty_left _, ?_⟩
    intro i σ hσ hsub
    exact hF ((subset_empty.mp hsub) ▸ hσ)
  obtain ⟨A, hA, heq⟩ := Finset.exists_mem_eq_sup
    (univ.filter (AvoidingTupleOn r E F)) ⟨fun _ => ∅, by simp [hempty]⟩
    (fun A => ∑ i, (A i).card)
  exact ⟨A, (mem_filter.mp hA).2, heq.symm⟩

/-- The defect is at most `b` exactly when admissible blocks cover all but at most `b` vertices
(the restriction criterion used in the proof of Theorem 4.2 of arXiv:1710.09434). -/
theorem colorabilityDefectOn_le_iff {r b : ℕ} {E : Finset α} {F : Set (Finset α)}
    (hF : ∅ ∉ F) : colorabilityDefectOn r E F ≤ b ↔
      ∃ A : Fin r → Finset α, (∀ i, A i ⊆ E) ∧
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
        (∀ i, ∀ σ ∈ F, ¬ σ ⊆ A i) ∧ E.card ≤ (∑ i, (A i).card) + b := by
  constructor
  · intro h
    obtain ⟨A, hA, heq⟩ := exists_avoidingTupleOn_max r E hF
    refine ⟨A, hA.1, hA.2.1, hA.2.2, ?_⟩
    have := maxAvoidingCardOn_add_defect r E F
    omega
  · rintro ⟨A, hAE, hAd, hAF, hcard⟩
    have hA : AvoidingTupleOn r E F A := ⟨hAE, hAd, hAF⟩
    have := hA.sum_card_le_max
    have := maxAvoidingCardOn_add_defect r E F
    omega

/-- The global form of the defect criterion from Section 4 of arXiv:1710.09434. -/
theorem colorabilityDefect_le_iff {r b : ℕ} {F : Set (Finset α)} (hF : ∅ ∉ F) :
    colorabilityDefect r F ≤ b ↔
      ∃ A : Fin r → Finset α, (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
        (∀ i, ∀ σ ∈ F, ¬ σ ⊆ A i) ∧ Fintype.card α ≤ (∑ i, (A i).card) + b := by
  simp only [colorabilityDefect, colorabilityDefectOn_le_iff hF, subset_univ,
    implies_true, true_and, card_univ]

/-- Admissible disjoint blocks cover at most the complement of the defect
(Section 4 of arXiv:1710.09434). -/
theorem sum_card_le_card_sub_colorabilityDefect {r : ℕ} {F : Set (Finset α)}
    {A : Fin r → Finset α} (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hF : ∀ i, ∀ σ ∈ F, ¬ σ ⊆ A i) :
    ∑ i, (A i).card ≤ Fintype.card α - colorabilityDefect r F := by
  have hA : AvoidingTupleOn r univ F A := ⟨fun _ => subset_univ _, hd, hF⟩
  have h₁ := hA.sum_card_le_max
  have h₂ := maxAvoidingCardOn_add_defect r univ F
  change maxAvoidingCardOn r univ F + colorabilityDefect r F = (univ : Finset α).card at h₂
  rw [card_univ] at h₂
  omega

section FinGroundSet

variable {r n M : ℕ}

/-- Pairwise disjoint sets use at most all of the vertices outside the first `n`
(the padding count in Section 4 of arXiv:1710.09434). -/
theorem sum_card_le_sum_preimage_add {A : Fin r → Finset (Fin M)} (hn : n ≤ M)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    ∑ i, (A i).card ≤
      (∑ i, ((A i).preimage (Fin.castLEEmb hn) (Fin.castLEEmb hn).injective.injOn).card) +
        (M - n) := by
  classical
  let e := Fin.castLEEmb hn
  have hlow (i : Fin r) :
      ((A i).preimage e e.injective.injOn).card = ((A i).filter fun v => v.val < n).card := by
    have heq : ((A i).preimage e e.injective.injOn).map e =
        (A i).filter fun v => v.val < n := by
      ext v
      simp only [mem_map, mem_preimage, mem_filter]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨ha, a.isLt⟩
      · rintro ⟨hv, hvn⟩
        have he : e ⟨v.val, hvn⟩ = v := Fin.ext rfl
        exact ⟨⟨v.val, hvn⟩, he.symm ▸ hv, he⟩
    rw [← card_map e, heq]
  have hhigh : ∑ i, ((A i).filter fun v => ¬ v.val < n).card ≤ M - n := by
    rw [← card_biUnion (fun i _ j _ hij => disjoint_filter_filter (hd i j hij))]
    have hsub : univ.biUnion (fun i => (A i).filter fun v => ¬ v.val < n) ⊆
        univ.filter fun v : Fin M => ¬ v.val < n := by
      intro v hv
      obtain ⟨i, -, hvi⟩ := mem_biUnion.mp hv
      simpa using (mem_filter.mp hvi).2
    refine (card_le_card hsub).trans ?_
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin M)))
      (fun v : Fin M => v.val < n)
    rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin, min_eq_right hn] at h
    omega
  have hsplit : ∑ i, (A i).card =
      (∑ i, ((A i).filter fun v => v.val < n).card) +
        ∑ i, ((A i).filter fun v => ¬ v.val < n).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (card_filter_add_card_filter_not _).symm
  have heq := sum_congr (s₁ := (univ : Finset (Fin r))) rfl (fun i _ => hlow i)
  change (∑ i, (A i).card) ≤ (∑ i, ((A i).preimage e e.injective.injOn).card) + (M - n)
  omega

/-- Lemma 4.5 of arXiv:1710.09434: the ordinary defect has a topological-defect witness.
The map is affine onto the stretched moment curve. -/
theorem tcdWitness_colorabilityDefect (hr : 2 ≤ r) {F : Set (Finset (Fin n))}
    (_hF : ∅ ∉ F) : TcdWitness r F (colorabilityDefect r F) := by
  classical
  set w := colorabilityDefect r F with hw
  set m := n - w with hm
  have hwle : w ≤ n := by simpa [w] using colorabilityDefect_le_card r F
  let d := n
  have hd : d = n := rfl
  set t := (r - 1) * (d + 1) - m with ht
  have hmle : m + 1 ≤ (r - 1) * (d + 1) := by
    have h := Nat.mul_le_mul_right (d + 1) (show 1 ≤ r - 1 by omega)
    simp only [one_mul] at h
    omega
  have htpos : 1 ≤ t := by omega
  set N := n + t - 1 with hN
  have hN1 : N + 1 = n + t := by omega
  have hnN : n ≤ N + 1 := by omega
  let e := Fin.castLEEmb hnN
  refine ⟨N, d, hnN, affMap (stretchedPts d (N + 1)), by omega,
    (continuous_affMap _).continuousOn, ?_⟩
  intro σ hσ hdisj hmeet
  let A : Fin r → Finset (Fin n) := fun i => (σ i).preimage e e.injective.injOn
  have hAd : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    apply disjoint_left.mpr
    intro a ha hb
    exact disjoint_left.mp (hdisj i j hij) (mem_preimage.mp ha) (mem_preimage.mp hb)
  have hAF : ∀ i, ∀ τ ∈ F, ¬ τ ⊆ A i := by
    intro i τ hτ hsub
    apply (hσ i).2 (τ.map e) ⟨τ, hτ, rfl⟩
    intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
    exact mem_preimage.mp (hsub ha)
  have hlow : ∑ i, (A i).card ≤ m := by
    simpa [m, w] using sum_card_le_card_sub_colorabilityDefect hAd hAF
  have htotal := sum_card_le_sum_preimage_add hnN hdisj
  change (∑ i, (σ i).card) ≤ (∑ i, (A i).card) + (N + 1 - n) at htotal
  apply not_imagesMeet_affMap_stretched (by omega) hdisj _ hmeet
  omega

/-- Theorem 4.1 of arXiv:1710.09434 for prime powers: Kříž's colorability-defect bound. -/
theorem not_familyColorable_of_colorabilityDefect_primePow (hpp : IsPrimePow r)
    {F : Set (Finset (Fin n))} (hF : ∅ ∉ F) {c : ℕ}
    (hc : (r - 1) * c < colorabilityDefect r F) : ¬ FamilyColorable r c F :=
  not_familyColorable_of_tcdWitness hpp (tcdWitness_colorabilityDefect hpp.two_le hF) hc

end FinGroundSet

end TopComb
