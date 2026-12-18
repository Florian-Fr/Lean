module

public import FairSplittings.KneserBalanced

/-!
# Conjecture 6.1 for every power of two

The last sentence of Theorem 7.2 of arXiv:1809.03268: Conjecture 6.1 holds when `q` is a power
of two. The paper combines the case `q = 2` with the product step of Alishahi and Meunier
(Proposition 1 of arXiv:1704.02921). That step uses splittings that leave exactly `q - 1`
vertices of every part uncovered: then the sets of the first splitting have the total size
`n - (q₁ - 1)m`, the sets obtained by splitting each of them again have the total size
`|S_i| - (q₂ - 1)m`, and balance passes to the refinement.

The two-set splitting of Theorem 7.2 is refined accordingly. In the elongated path, a part of
even size whose appended vertex is used by neither set is covered completely after restriction;
one vertex of that part is removed from one of the two sets, chosen so that the sizes stay
balanced. The tail count of `card_pathStable_two` leaves enough such parts.
-/

@[expose] public section

noncomputable section

open Finset TopComb
open scoped BigOperators

namespace FairSplittings

/-- Conjecture 6.1 with exactly `q - 1` uncovered vertices in every part, the form of the
conjecture used in the product step of Alishahi and Meunier (Proposition 1 of
arXiv:1704.02921). -/
def AMConjectureExact (q : ℕ) : Prop :=
  ∀ n m (c : Fin n → Fin m), (∀ j, q - 1 ≤ (part c j).card) →
    ∃ S : Fin q → Finset (Fin n), (∀ i, IsPathStable q (S i)) ∧
      IsAlmostFairSplitting c S ∧ IsBalanced S ∧
      ∀ j, (part c j \ univ.biUnion S).card = q - 1

theorem AMConjectureExact.amConjecture {q : ℕ} (h : AMConjectureExact q) : AMConjecture q := by
  intro n m c hpart
  obtain ⟨S, hs, hf, hb, -⟩ := h n m c hpart
  exact ⟨S, hs, hf, hb⟩

/-! ### Two sets -/

/-- Removing one vertex from one of two sets in each part where both sets contain half of the
part keeps an almost fair splitting, with exactly one uncovered vertex in every part. -/
theorem trim_exact_two {n m : ℕ} (c : Fin n → Fin m) (A B RA RB : Finset (Fin n))
    (hfair : IsAlmostFairSplitting c ![A, B]) (hRA : RA ⊆ A) (hRB : RB ⊆ B)
    (hone : ∀ j, (RA ∩ part c j).card + (RB ∩ part c j).card ≤ 1)
    (hgood : ∀ j, 0 < (RA ∩ part c j).card + (RB ∩ part c j).card →
      (part c j).card = 2 * (A ∩ part c j).card ∧ (A ∩ part c j).card = (B ∩ part c j).card)
    (hunc : ∀ j, (RA ∩ part c j).card + (RB ∩ part c j).card = 0 →
      (part c j \ univ.biUnion ![A, B]).card = 1) :
    IsAlmostFairSplitting c ![A \ RA, B \ RB] ∧
      ∀ j, (part c j \ univ.biUnion ![A \ RA, B \ RB]).card = 1 := by
  have hdisj : Disjoint A B := hfair.disjoint 0 1 (by decide)
  have hd : ∀ i j : Fin 2, i ≠ j → Disjoint (![A \ RA, B \ RB] i) (![A \ RA, B \ RB] j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hdisj.mono sdiff_subset sdiff_subset
    · exact (hdisj.mono sdiff_subset sdiff_subset).symm
    · exact False.elim (hij rfl)
  have hA (j : Fin m) := card_inter_sdiff_add A RA (part c j) hRA
  have hB (j : Fin m) := card_inter_sdiff_add B RB (part c j) hRB
  have hex (j : Fin m) : (part c j \ univ.biUnion ![A \ RA, B \ RB]).card = 1 := by
    have hn := uncovered_add_sum c ![A \ RA, B \ RB] hd j
    have ho := uncovered_add_sum c ![A, B] hfair.disjoint j
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hn ho
    have ha := hA j
    have hb := hB j
    have h1 := hone j
    by_cases hz : (RA ∩ part c j).card + (RB ∩ part c j).card = 0
    · have hu := hunc j hz
      omega
    · have hg := hgood j (by omega)
      omega
  refine ⟨⟨hd, fun i j => ?_, fun j => by rw [hex j]⟩, hex⟩
  have ha := hA j
  have hb := hB j
  have h1 := hone j
  fin_cases i
  · change ((part c j).card + 1) / 2 - 1 ≤ ((A \ RA) ∩ part c j).card
    have hl := hfair.large 0 j
    change ((part c j).card + 1) / 2 - 1 ≤ (A ∩ part c j).card at hl
    by_cases hz : (RA ∩ part c j).card = 0
    · omega
    · have hg := hgood j (by omega)
      omega
  · change ((part c j).card + 1) / 2 - 1 ≤ ((B \ RB) ∩ part c j).card
    have hl := hfair.large 1 j
    change ((part c j).card + 1) / 2 - 1 ≤ (B ∩ part c j).card at hl
    by_cases hz : (RB ∩ part c j).card = 0
    · omega
    · have hg := hgood j (by omega)
      omega

/-- Vertices with distinct labels in `J`, one for each label, meet the part of label `j` once if
`j ∈ J` and not at all otherwise. -/
theorem card_inter_part_of_labels {n m : ℕ} (c : Fin n → Fin m) (R : Finset (Fin n))
    (J : Finset (Fin m)) (hinj : Set.InjOn c (R : Set (Fin n))) (hlabel : ∀ v ∈ R, c v ∈ J)
    (hcard : R.card = J.card) (j : Fin m) :
    (R ∩ part c j).card = if j ∈ J then 1 else 0 := by
  have him : R.image c = J := eq_of_subset_of_card_le
    (fun k hk => by obtain ⟨v, hv, rfl⟩ := mem_image.mp hk; exact hlabel v hv)
    (by rw [card_image_of_injOn hinj, hcard])
  have hle : (R ∩ part c j).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact hinj (mem_inter.mp hx).1 (mem_inter.mp hy).1
      ((mem_part.mp (mem_inter.mp hx).2).trans (mem_part.mp (mem_inter.mp hy).2).symm)
  by_cases hj : j ∈ J
  · simp only [hj, ↓reduceIte]
    rw [← him] at hj
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
    have hpos : 0 < (R ∩ part c (c v)).card :=
      card_pos.mpr ⟨v, mem_inter.mpr ⟨hv, mem_part.mpr rfl⟩⟩
    omega
  · simp only [hj, ↓reduceIte]
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro v hv
    have hl := hlabel v (mem_inter.mp hv).1
    rw [mem_part.mp (mem_inter.mp hv).2] at hl
    exact hj hl

/-- The exact two-set splitting from the elongated path: balanced, with exactly one uncovered
vertex in every part. -/
theorem exact_from_ordered_padding {n m : ℕ} (c : Fin n → Fin m)
    (hpart : ∀ j, 1 ≤ (part c j).card)
    (A B : Finset (Fin (n + ∑ j, paddingSizes 2 c j)))
    (hA : IsPathStable 2 A) (hB : IsPathStable 2 B) (hd : Disjoint A B)
    (hcA : ∀ j, (A ∩ part (paddedColor c (paddingSizes 2 c)) j).card =
      (part c j).card / 2)
    (hcB : ∀ j, (B ∩ part (paddedColor c (paddingSizes 2 c)) j).card =
      (part c j).card / 2)
    (hle : (restrictTail A).card ≤ (restrictTail B).card) :
    ∃ S : Fin 2 → Finset (Fin n), (∀ i, IsPathStable 2 (S i)) ∧
      IsAlmostFairSplitting c S ∧ IsBalanced S ∧
      ∀ j, (part c j \ univ.biUnion S).card = 2 - 1 := by
  classical
  let t := paddingSizes 2 c
  let M := ∑ j, t j
  let A₀ := restrictInitial A
  let B₀ := restrictInitial B
  have ht (j : Fin m) : t j ≤ 1 := by dsimp [t, paddingSizes]; omega
  have hsame : A.card = B.card := by
    rw [← sum_card_inter_part (paddedColor c t) A,
      ← sum_card_inter_part (paddedColor c t) B]
    exact sum_congr rfl fun j _ => (hcA j).trans (hcB j).symm
  have hAsplit := card_initial_add_tail A
  have hBsplit := card_initial_add_tail B
  have hdpair : ∀ i j : Fin 2, i ≠ j → Disjoint (![A, B] i) (![A, B] j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hd
    · exact hd.symm
    · exact False.elim (hij rfl)
  have hspair : ∀ i : Fin 2, IsPathStable 2 (![A, B] i) := by
    intro i
    fin_cases i <;> simpa
  have hcpair : ∀ i j, (![A, B] i ∩ part (paddedColor c (paddingSizes 2 c)) j).card =
      (part c j).card / 2 := by
    intro i j
    fin_cases i <;> simp [hcA, hcB]
  have hfair : IsAlmostFairSplitting c ![A₀, B₀] := by
    have he : (fun i : Fin 2 => restrictInitial (![A, B] i)) = ![A₀, B₀] := by
      funext i
      fin_cases i <;> rfl
    rw [← he]
    exact almostFair_restrict_padding (by omega) c ![A, B] hspair hdpair hcpair
  have hAs : IsPathStable 2 A₀ := pathStable_restrictInitial hA
  have hBs : IsPathStable 2 B₀ := pathStable_restrictInitial hB
  let D : Finset (Fin M) := univ \ (restrictTail A ∪ restrictTail B)
  have hDcount : D.card + (restrictTail A).card + (restrictTail B).card = M := by
    have h := card_sdiff_add_card_eq_card
      (s := restrictTail A ∪ restrictTail B) (subset_univ _)
    rw [card_union_of_disjoint (disjoint_restrictTail hd), card_univ, Fintype.card_fin] at h
    simpa only [D, Nat.add_assoc] using h
  have hBbound := card_pathStable_two (pathStable_restrictTail hB)
  let label : Fin M → Fin m := fun v => (finSigmaFinEquiv.symm v).1
  let J := D.image label
  have hJcard : J.card = D.card := card_image_of_injective _ (paddingLabel_injective t ht)
  have hJgood (j : Fin m) (hj : j ∈ J) :
      (part c j).card = 2 * (A₀ ∩ part c j).card ∧
        (A₀ ∩ part c j).card = (B₀ ∩ part c j).card := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
    have hAv : Fin.natAdd n v ∉ A := by
      intro h
      exact (mem_sdiff.mp hv).2 (mem_union_left _ (mem_restrictTail.mpr h))
    have hBv : Fin.natAdd n v ∉ B := by
      intro h
      exact (mem_sdiff.mp hv).2 (mem_union_right _ (mem_restrictTail.mpr h))
    have hblock : paddingBlock n t (label v) = {Fin.natAdd n v} :=
      paddingBlock_eq_singleton t ht v
    have hta : (A ∩ paddingBlock n t (label v)).card = 0 := by simp [hblock, hAv]
    have htb : (B ∩ paddingBlock n t (label v)).card = 0 := by simp [hblock, hBv]
    have hlen : t (label v) = 1 := by
      have := card_paddingBlock n t (label v)
      rw [hblock, card_singleton] at this
      exact this.symm
    have ha := card_restrictInitial_inter c t A (label v)
    have hb := card_restrictInitial_inter c t B (label v)
    rw [hta, add_zero, hcA] at ha
    rw [htb, add_zero, hcB] at hb
    have hsz := padding_sizes_identity (q := 2) (by omega) c (label v)
    change (part c (label v)).card + t (label v) = _ at hsz
    rw [hlen] at hsz
    change (A₀ ∩ part c (label v)).card = _ at ha
    change (B₀ ∩ part c (label v)).card = _ at hb
    omega
  have hunc (j : Fin m) (hj : j ∉ J) : (part c j \ univ.biUnion ![A₀, B₀]).card = 1 := by
    have hsub : paddingBlock n t j ⊆ A ∪ B := by
      intro b hb
      obtain ⟨y, -, rfl⟩ := mem_map.mp hb
      have hpe : paddingEmb n t j y = Fin.natAdd n (finSigmaFinEquiv ⟨j, y⟩) := rfl
      by_contra hnot
      apply hj
      refine mem_image.mpr ⟨finSigmaFinEquiv ⟨j, y⟩, ?_, by simp [label]⟩
      refine mem_sdiff.mpr ⟨mem_univ _, fun hu => hnot ?_⟩
      rw [hpe]
      rcases mem_union.mp hu with h | h
      · exact mem_union_left _ (mem_restrictTail.mp h)
      · exact mem_union_right _ (mem_restrictTail.mp h)
    have hblock : (A ∩ paddingBlock n t j).card + (B ∩ paddingBlock n t j).card = t j := by
      rw [← card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left),
        ← union_inter_distrib_right, inter_eq_right.mpr hsub, card_paddingBlock]
    have ha := card_restrictInitial_inter c t A j
    have hb := card_restrictInitial_inter c t B j
    rw [hcA] at ha
    rw [hcB] at hb
    have hsz := padding_sizes_identity (q := 2) (by omega) c j
    change (part c j).card + t j = _ at hsz
    have hcnt := uncovered_add_sum c ![A₀, B₀] hfair.disjoint j
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hcnt
    change (A₀ ∩ part c j).card + _ = _ at ha
    change (B₀ ∩ part c j).card + _ = _ at hb
    omega
  have hJA_ne (j : Fin m) (hj : j ∈ J) : (A₀ ∩ part c j).Nonempty := by
    apply card_pos.mp
    have he := (hJgood j hj).1
    have hp := hpart j
    omega
  have hJB_ne (j : Fin m) (hj : j ∈ J) : (B₀ ∩ part c j).Nonempty := by
    apply card_pos.mp
    have he := hJgood j hj
    have hp := hpart j
    omega
  have hgap : A₀.card ≤ B₀.card + J.card + 1 := by
    dsimp [A₀, B₀, M, t] at *
    omega
  have hBA : B₀.card ≤ A₀.card := by dsimp [A₀, B₀] at *; omega
  obtain ⟨JA, hJA, hJAcard⟩ := exists_subset_card_eq (s := J)
    (n := (A₀.card - B₀.card + J.card) / 2) (by omega)
  let JB := J \ JA
  have hJBcard : JB.card = J.card - JA.card := card_sdiff_of_subset hJA
  obtain ⟨RA, hRA, hRAcard, hRAinj, hRAlabel⟩ :=
    exists_vertices_with_labels c A₀ JA (fun j hj => hJA_ne j (hJA hj)) (d := JA.card) le_rfl
  obtain ⟨RB, hRB, hRBcard, hRBinj, hRBlabel⟩ :=
    exists_vertices_with_labels c B₀ JB (fun j hj => hJB_ne j (sdiff_subset hj))
      (d := JB.card) le_rfl
  have hcRA := card_inter_part_of_labels c RA JA hRAinj hRAlabel hRAcard
  have hcRB := card_inter_part_of_labels c RB JB hRBinj hRBlabel hRBcard
  have hcases (j : Fin m) : (j ∈ JA ∧ j ∉ JB) ∨ (j ∉ JA ∧ j ∈ JB) ∨ (j ∉ JA ∧ j ∉ JB ∧ j ∉ J) := by
    by_cases ha : j ∈ JA
    · exact Or.inl ⟨ha, fun hb => (mem_sdiff.mp hb).2 ha⟩
    · by_cases hb : j ∈ J
      · exact Or.inr (Or.inl ⟨ha, mem_sdiff.mpr ⟨hb, ha⟩⟩)
      · exact Or.inr (Or.inr ⟨ha, fun h => hb (mem_sdiff.mp h).1, hb⟩)
  obtain ⟨htrim, hex⟩ := trim_exact_two c A₀ B₀ RA RB hfair hRA hRB
    (fun j => by
      rw [hcRA, hcRB]
      rcases hcases j with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, -⟩ <;> simp [h1, h2])
    (fun j hpos => by
      rw [hcRA, hcRB] at hpos
      apply hJgood
      rcases hcases j with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨h1, h2, -⟩
      · exact hJA h1
      · exact (mem_sdiff.mp h2).1
      · simp [h1, h2] at hpos)
    (fun j hzero => by
      rw [hcRA, hcRB] at hzero
      apply hunc
      rcases hcases j with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, -, h3⟩
      · simp [h1] at hzero
      · simp [h2] at hzero
      · exact h3)
  have hRAle : JA.card ≤ A₀.card := hRAcard ▸ card_le_card hRA
  have hRBle : JB.card ≤ B₀.card := hRBcard ▸ card_le_card hRB
  have hcA' : (A₀ \ RA).card = A₀.card - JA.card := by rw [card_sdiff_of_subset hRA, hRAcard]
  have hcB' : (B₀ \ RB).card = B₀.card - JB.card := by rw [card_sdiff_of_subset hRB, hRBcard]
  have hbal1 : (A₀ \ RA).card ≤ (B₀ \ RB).card + 1 := by omega
  have hbal2 : (B₀ \ RB).card ≤ (A₀ \ RA).card + 1 := by omega
  refine ⟨![A₀ \ RA, B₀ \ RB], fun i => ?_, htrim, fun i j => ?_, hex⟩
  · fin_cases i
    · exact hAs.mono sdiff_subset
    · exact hBs.mono sdiff_subset
  · fin_cases i <;> fin_cases j
    · exact Nat.le_succ _
    · exact hbal1
    · exact hbal2
    · exact Nat.le_succ _

/-- The two-set case of `AMConjectureExact` from the path-stable chromatic formula for two
sets, as in the balanced clause of Theorem 7.2 of arXiv:1809.03268. -/
theorem amConjectureExact_two_of_chromatic (hχ : PathStableChromaticFormula 2) :
    AMConjectureExact 2 := by
  intro n m c hpart
  obtain ⟨S, hs, hd, hc⟩ := exact_splitting_of_chromatic (q := 2) (by omega) hχ
    (paddedColor c (paddingSizes 2 c)) (fun j => (part c j).card / 2) (fun j => by
      rw [card_part_paddedColor]
      exact padding_sizes_identity (by omega) c j)
  rcases le_total (restrictTail (S 0)).card (restrictTail (S 1)).card with hle | hle
  · exact exact_from_ordered_padding c hpart (S 0) (S 1) (hs 0) (hs 1)
      (hd 0 1 (by decide)) (hc 0) (hc 1) hle
  · exact exact_from_ordered_padding c hpart (S 1) (S 0) (hs 1) (hs 0)
      (hd 1 0 (by decide)) (hc 1) (hc 0) hle

/-- Conjecture 6.1 for two sets, with exactly one uncovered vertex in every part. -/
theorem amConjectureExact_two : AMConjectureExact 2 :=
  amConjectureExact_two_of_chromatic pathStableChromaticFormula_two

/-- One set: the whole vertex set. -/
theorem amConjectureExact_one : AMConjectureExact 1 := by
  intro n m c _
  refine ⟨fun _ => univ, fun _ a _ b _ hab => Nat.dist_pos_of_ne (Fin.val_injective.ne hab),
    ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ j => ?_, fun j => ?_⟩,
    fun i j => by rw [Subsingleton.elim i j]; omega, fun j => ?_⟩
  · simp
  · simp
  · simp

/-! ### The product step -/

/-- In a balanced family the size of every set is the average, rounded down or up. -/
theorem balanced_card_bounds {α : Type*} {q : ℕ} (S : Fin q → Finset α) (hb : IsBalanced S)
    (a : Fin q) :
    q * (S a).card ≤ (∑ b, (S b).card) + (q - 1) ∧
      (∑ b, (S b).card) ≤ q * (S a).card + (q - 1) := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by have := a.isLt; omega⟩
  have hsplit := add_sum_erase (univ : Finset (Fin (p + 1))) (fun b => (S b).card) (mem_univ a)
  have hcard : (univ.erase a).card = p := by
    rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
    omega
  have h1 : ∑ _b ∈ univ.erase a, (S a).card ≤ ∑ b ∈ univ.erase a, ((S b).card + 1) :=
    sum_le_sum fun b _ => hb a b
  have h2 : ∑ b ∈ univ.erase a, (S b).card ≤ ∑ _b ∈ univ.erase a, ((S a).card + 1) :=
    sum_le_sum fun b _ => hb b a
  rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul, hcard, mul_one] at h1
  rw [sum_const, smul_eq_mul, hcard] at h2
  simp only [Nat.add_sub_cancel]
  constructor <;> nlinarith

/-- **Proposition 1 of Alishahi and Meunier** (arXiv:1704.02921), cited in the proof of
Theorem 7.2 of arXiv:1809.03268, in the form with exactly `q - 1` uncovered vertices in every
part: the conjecture for `q₁` and for `q₂` gives it for `q₁ q₂`. -/
theorem amConjectureExact_mul {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (h₁ : AMConjectureExact q₁) (h₂ : AMConjectureExact q₂) : AMConjectureExact (q₁ * q₂) := by
  intro n m c hpart
  have hqle : q₁ ≤ q₁ * q₂ := Nat.le_mul_of_pos_right q₁ hq₂
  obtain ⟨S, hstable, hS, hSbal, hSex⟩ := h₁ n m c (fun j => by have := hpart j; omega)
  let e (i : Fin q₁) := (S i).orderEmbOfFin rfl
  have hcard (i : Fin q₁) (j : Fin m) :
      (part (c ∘ e i) j).card = (S i ∩ part c j).card := by
    have hm := map_inter_part (e i).toEmbedding c univ j
    rw [map_orderEmbOfFin_univ (S i) rfl] at hm
    simpa using congrArg Finset.card hm.symm
  have hsmall (i : Fin q₁) (j : Fin m) : q₂ - 1 ≤ (part (c ∘ e i) j).card := by
    rw [hcard]
    exact (quota_compose hq₁ hq₂ (hpart j) (hS.large i j)).1
  choose T hTstable hT hTbal hTex using fun i => h₂ (S i).card m (c ∘ e i) (hsmall i)
  let R : Fin (q₁ * q₂) → Finset (Fin n) := fun k =>
    (T (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).map
      (e (finProdFinEquiv.symm k).1).toEmbedding
  have hfair : IsAlmostFairSplitting c R := refine_almostFair hq₁ hq₂ c hpart S hS T hT
  have hTsum (i : Fin q₁) : m * (q₂ - 1) + ∑ a, (T i a).card = (S i).card := by
    have hsum : ∑ j, ((part (c ∘ e i) j \ univ.biUnion (T i)).card +
        ∑ a, (T i a ∩ part (c ∘ e i) j).card) = ∑ j, (part (c ∘ e i) j).card :=
      sum_congr rfl fun j _ => uncovered_add_sum _ _ (hT i).disjoint j
    rw [sum_add_distrib, sum_comm, sum_card_part] at hsum
    simp only [hTex i, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      sum_card_inter_part] at hsum
    exact hsum
  refine ⟨R, fun k => ?_, hfair, fun k k' => ?_, fun j => ?_⟩
  · apply pathStable_map _ _ _ (hTstable _ _)
    simpa [e, map_orderEmbOfFin_univ] using hstable (finProdFinEquiv.symm k).1
  · simp only [R, card_map]
    set i := (finProdFinEquiv.symm k).1
    set a := (finProdFinEquiv.symm k).2
    set i' := (finProdFinEquiv.symm k').1
    set a' := (finProdFinEquiv.symm k').2
    have b1 := (balanced_card_bounds (T i) (hTbal i) a).1
    have b2 := (balanced_card_bounds (T i') (hTbal i') a').2
    have hs := hSbal i i'
    have t1 := hTsum i
    have t2 := hTsum i'
    have hlt : q₂ * (T i a).card < q₂ * ((T i' a').card + 2) := by
      rw [mul_add]
      omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)
  · have hR := uncovered_add_sum c R hfair.disjoint j
    have hS' := uncovered_add_sum c S hS.disjoint j
    rw [hSex j] at hS'
    have hsumR : ∑ k, (R k ∩ part c j).card =
        ∑ i, ∑ a, (T i a ∩ part (c ∘ e i) j).card := by
      let g : Fin q₁ × Fin q₂ → ℕ := fun p =>
        ((T p.1 p.2).map (e p.1).toEmbedding ∩ part c j).card
      have h1 : ∑ k, (R k ∩ part c j).card = ∑ k, g (finProdFinEquiv.symm k) := rfl
      rw [h1, Equiv.sum_comp finProdFinEquiv.symm g, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
      simp only [g]
      rw [map_inter_part, card_map]
      rfl
    have hTi (i : Fin q₁) : (q₂ - 1) + ∑ a, (T i a ∩ part (c ∘ e i) j).card =
        (S i ∩ part c j).card := by
      rw [← hcard, ← hTex i j]
      exact uncovered_add_sum _ _ (hT i).disjoint j
    have hsumS : ∑ i, (S i ∩ part c j).card =
        q₁ * (q₂ - 1) + ∑ i, ∑ a, (T i a ∩ part (c ∘ e i) j).card := by
      rw [← sum_congr rfl fun i _ => hTi i, sum_add_distrib, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [hsumR] at hR
    rw [hsumS] at hS'
    have hnum : q₁ - 1 + q₁ * (q₂ - 1) = q₁ * q₂ - 1 := by
      have heq : q₁ - 1 + q₁ * (q₂ - 1) + 1 = q₁ * q₂ := by
        obtain ⟨p₁, rfl⟩ : ∃ p, q₁ = p + 1 := ⟨q₁ - 1, by omega⟩
        obtain ⟨p₂, rfl⟩ : ∃ p, q₂ = p + 1 := ⟨q₂ - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring
      omega
    omega

/-- Conjecture 6.1 for every power of two, with exactly `2^t - 1` uncovered vertices in every
part. -/
theorem amConjectureExact_two_pow (t : ℕ) : AMConjectureExact (2 ^ t) := by
  induction t with
  | zero => exact amConjectureExact_one
  | succ t ih =>
    rw [pow_succ]
    exact amConjectureExact_mul Nat.one_le_two_pow (by omega) ih amConjectureExact_two

/-- **Theorem 7.2 of arXiv:1809.03268, last sentence**: Conjecture 6.1 holds for every power of
two. -/
theorem amConjecture_two_pow (t : ℕ) : AMConjecture (2 ^ t) :=
  (amConjectureExact_two_pow t).amConjecture

end FairSplittings
