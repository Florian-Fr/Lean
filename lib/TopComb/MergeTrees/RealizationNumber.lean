module

public import TopComb.MergeTrees.Realization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The tree realization formula

For a strict barcode `B` with essential bar `I₀` and finite bars `I₁, …, Iₙ`, the number of merge
trees up to isomorphism that realize `B` is `R(B) = ∏ μ(I_j)`, the product of the indices of the
finite bars: J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari, B. Mallery, *From trees to
barcodes and back again II*, arXiv:2107.11212 ([CDGHKM]), Proposition 2.20, quoted there from
Curry and from L. Kanari, A. Garin, K. Hess, *From trees to barcodes and back again*,
arXiv:2010.11620 ([KGH]), Lemma 3.2.

The proof is the induction of [KGH] Lemma 3.3 on the number of bars. `insMap` attaches the leaf of
the last bar `[b, d)` (the bar with the largest birth) at height `d` to the branch of a bar `I_m`
that contains it; `insMap_bijective` shows that this is a bijection from the pairs of a merge tree
realizing `B` without its last bar and such a bar `I_m` onto the merge trees realizing `B`.

* `realizationNumber_succ`: `R(B) = R(B') · μ(I_{n+1})`, where `B'` is `B` without its last bar,
  and `realizationNumber_eq_mul_card` with the index written as in [KGH] Lemma 3.3: the number of
  bars that die after the new bar.
* `realizationNumber_eq_prod_index`: [CDGHKM] Proposition 2.20 = [KGH] Lemma 3.2.
* `realizationNumber_eq_permRealization`: `R(B) = ∏ l_i(σ(B))`, [CDGHKM] Lemma 3.4; hence
  combinatorially equivalent barcodes have the same realization number
  (`realizationNumber_eq_of_combEquiv`, the remark after Lemma 3.4), and
  `realizationNumber_standard`: `R(B(σ)) = R(σ)` for the barcode in standard form.
* `realizationNumber_pos`: every strict barcode is realized by a merge tree.

The count is over all merge trees of [CDGHKM] Definition 2.2. A strict barcode in which a birth
equals a death, such as `{[0, ∞), [1, 2), [2, 3)}`, has a realizing merge tree, with a leaf and an
internal node at the same height, but no generic one.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.MergeTrees

namespace StrictBarcode

variable {n : ℕ}

lemma init_deathTop (B : StrictBarcode (n + 1)) (k : Fin (n + 1)) :
    B.init.deathTop k = B.deathTop k.castSucc := by
  induction k using Fin.cases <;> rfl

/-- The index of a bar other than the last one does not change when the last bar is removed. -/
lemma index_castSucc (B : StrictBarcode (n + 1)) (k : Fin (n + 1)) :
    B.index k.castSucc = B.init.index k := by
  rw [index_eq_card, index_eq_card]
  symm
  refine card_bij (fun m _ => m.castSucc) (fun m hm => ?_) (fun a _ b _ h =>
    Fin.castSucc_injective _ h) (fun m hm => ?_)
  · simpa [init_deathTop] using hm
  · induction m using Fin.lastCases with
    | last =>
      simp only [mem_filter, mem_univ, true_and] at hm
      exact absurd (B.strictMono_birth.lt_iff_lt.1 hm.1) (Fin.castSucc_lt_last k).not_gt
    | cast j => exact ⟨j, by simpa [init_deathTop] using hm, rfl⟩

/-- The bars that contain the last bar of `B`. -/
abbrev ElderChoice (B : StrictBarcode (n + 1)) : Type :=
  {m : Fin (n + 2) // B.birth m < B.birth (Fin.last _) ∧ B.deathTop (Fin.last _) < B.deathTop m}

lemma card_elderChoice (B : StrictBarcode (n + 1)) :
    Nat.card B.ElderChoice = B.index (Fin.last _) := by
  rw [index_eq_card, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma birth_last_lt_death_last (B : StrictBarcode (n + 1)) :
    B.birth (Fin.last _) < B.death (Fin.last _) := B.birth_lt_death (Fin.last n)

end StrictBarcode

open HTree StrictBarcode

variable {n : ℕ}

lemma lt_birth_last_of_mem {B : StrictBarcode (n + 1)} {t : HTree}
    (ht : t.barcode = B.init.toMultiset) : ∀ x ∈ t.leaves, x < B.birth (Fin.last _) := by
  rw [leaves_eq_of_barcode ht]
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 hx)
  exact B.strictMono_birth (Fin.castSucc_lt_last i)

/-- An elder bar has its birth among the leaves and is alive at the death of the last bar. -/
lemma elderChoice_spec {B : StrictBarcode (n + 1)} (t : CanonicalRealizer B.init)
    (m : B.ElderChoice) : B.birth m.1 ∈ t.1.leaves ∧
      ∀ y, (B.birth m.1, y) ∈ t.1.finiteBars → B.death (Fin.last _) < y := by
  obtain ⟨m, hm1, hm2⟩ := m
  have hfb := ((t.1.barcode_eq_toMultiset_iff _).1 t.2.2.2).2
  induction m using Fin.lastCases with
  | last => exact absurd hm1 (lt_irrefl _)
  | cast j =>
    refine ⟨?_, fun y hy => ?_⟩
    · rw [leaves_eq_of_barcode t.2.2.2]; exact Multiset.mem_coe.2 (List.mem_ofFn.2 ⟨j, rfl⟩)
    · rw [hfb, StrictBarcode.finiteBars] at hy
      obtain ⟨i, hi⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 hy)
      simp only [init_birth, init_death, Function.comp_apply, Prod.mk.injEq] at hi
      have hj : j = i.succ := Fin.castSucc_injective _ (B.strictMono_birth.injective hi.1).symm
      subst hj
      rw [← hi.2]
      have : (B.death (Fin.last n) : WithTop ℝ) < B.death i.castSucc := hm2
      exact WithTop.coe_lt_coe.1 this

/-- Attaching the leaf of the last bar to the branch of a bar that contains it. -/
def insMap (B : StrictBarcode (n + 1)) :
    CanonicalRealizer B.init × B.ElderChoice → CanonicalRealizer B := fun p =>
  ⟨p.1.1.ins (B.birth (Fin.last _)) (B.death (Fin.last _)) (B.birth p.2.1),
    canonical_ins B.birth_last_lt_death_last _ (lt_birth_last_of_mem p.1.2.2.2) p.1.2.1,
    increasing_ins B.birth_last_lt_death_last _ (lt_birth_last_of_mem p.1.2.2.2) p.1.2.2.1, by
      have h := (p.1.1.barcode_eq_toMultiset_iff _).1 p.1.2.2.2
      rw [barcode_eq_toMultiset_iff, minLeaf_ins B.birth_last_lt_death_last _
        (lt_birth_last_of_mem p.1.2.2.2), finiteBars_ins B.birth_last_lt_death_last _
        (lt_birth_last_of_mem p.1.2.2.2), h.1, h.2, finiteBars_succ]
      exact ⟨rfl, rfl⟩⟩

lemma insMap_injective (B : StrictBarcode (n + 1)) : Function.Injective (insMap B) := by
  rintro ⟨t₁, m₁⟩ ⟨t₂, m₂⟩ h
  have h' := congrArg Subtype.val h
  simp only [insMap] at h'
  have hbd := B.birth_last_lt_death_last
  have ht : t₁ = t₂ := Subtype.ext (by
    rw [← erase_ins hbd t₁.1 (lt_birth_last_of_mem t₁.2.2.2) (e := B.birth m₁.1), h',
      erase_ins hbd t₂.1 (lt_birth_last_of_mem t₂.2.2.2)])
  subst ht
  have hm := elder_ins hbd t₁.1 (lt_birth_last_of_mem t₁.2.2.2) t₁.2.2.1
    (elderChoice_spec t₁ m₁).1 (elderChoice_spec t₁ m₁).2
  rw [h', elder_ins hbd t₁.1 (lt_birth_last_of_mem t₁.2.2.2) t₁.2.2.1 (elderChoice_spec t₁ m₂).1
    (elderChoice_spec t₁ m₂).2] at hm
  exact Prod.ext rfl (Subtype.ext (B.strictMono_birth.injective hm).symm)

lemma insMap_surjective (B : StrictBarcode (n + 1)) : Function.Surjective (insMap B) := by
  rintro ⟨t', hc, hi, hB⟩
  obtain ⟨h0, hfb⟩ := (t'.barcode_eq_toMultiset_iff B).1 hB
  have hbd' := B.birth_last_lt_death_last
  set b := B.birth (Fin.last _)
  set d := B.death (Fin.last _)
  have hnd := leaves_nodup_of_barcode hB
  have hE : Erasable b t' := by
    refine ⟨hc, hi, hnd, ?_, fun x hx => ?_⟩
    · rw [nodes_eq, hfb, StrictBarcode.finiteBars, Multiset.map_coe, Multiset.coe_nodup,
        List.map_ofFn]
      exact List.nodup_ofFn.2 B.injective_death
    · rw [leaves_eq_of_barcode hB] at hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 hx)
      exact B.strictMono_birth.monotone (Fin.le_last i)
  have hbd : (b, d) ∈ t'.finiteBars := by
    rw [hfb, finiteBars_succ]; exact Multiset.mem_cons_self _ _
  have hb : b ∈ t'.leaves := t'.fst_mem_leaves_of_mem_finiteBars hbd
  have hne : t' ≠ leaf b := by rintro rfl; simp [HTree.finiteBars] at hbd
  obtain ⟨he1, he2, he3⟩ := elder_spec hE hbd
  have hlt : ∀ x ∈ (t'.erase b).leaves, x < b := by
    intro x hx
    rw [leaves_erase hE hb hne, hnd.mem_erase_iff] at hx
    exact (hE.2.2.2.2 x hx.2).lt_of_ne hx.1
  have hins := ins_erase hE hbd
  have hfb' : (t'.erase b).finiteBars = B.init.finiteBars := by
    have := finiteBars_ins hbd' (t'.erase b) hlt (e := t'.elder b)
    rw [hins, hfb, finiteBars_succ] at this
    exact ((Multiset.cons_inj_right _).1 this).symm
  have hmin : (t'.erase b).minLeaf = B.init.birth 0 := by rw [minLeaf_erase hE hne, h0]; rfl
  have hel : t'.elder b ∈ t'.leaves := by
    rw [leaves_erase hE hb hne] at he1; exact Multiset.mem_of_mem_erase he1
  rw [leaves_eq_of_barcode hB] at hel
  obtain ⟨m, hm⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 hel)
  refine ⟨(⟨t'.erase b, canonical_erase hE, increasing_erase hi,
    (barcode_eq_toMultiset_iff _ _).2 ⟨hmin, hfb'⟩⟩, ⟨m, hm ▸ he2, ?_⟩), ?_⟩
  · induction m using Fin.cases with
    | zero => exact WithTop.coe_lt_top (B.death (Fin.last n))
    | succ k =>
      have hk : (B.birth k.succ, B.death k) ∈ t'.finiteBars := by
        rw [hfb, StrictBarcode.finiteBars]; exact Multiset.mem_coe.2 (List.mem_ofFn.2 ⟨k, rfl⟩)
      rw [hm] at hk
      exact (WithTop.coe_lt_coe.2 (he3 _ hk) : (B.death (Fin.last n) : WithTop ℝ) < B.death k)
  · exact Subtype.ext (by simp only [insMap]; rw [hm]; exact hins)

/-- [KGH] Lemma 3.3: adding a bar with the largest birth multiplies the realization number by the
index of the new bar. -/
theorem realizationNumber_succ (B : StrictBarcode (n + 1)) :
    realizationNumber B = realizationNumber B.init * B.index (Fin.last _) := by
  rw [realizationNumber_eq_card, realizationNumber_eq_card, ← card_elderChoice, ← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨insMap_injective B, insMap_surjective B⟩)).symm

/-- [KGH] Lemma 3.3 as printed: if exactly `k` bars die after the new bar, which has the largest
birth, the realization number is multiplied by `k`. -/
theorem realizationNumber_eq_mul_card (B : StrictBarcode (n + 1)) :
    realizationNumber B = realizationNumber B.init *
      #{m | B.deathTop (Fin.last _) < B.deathTop m} := by
  rw [realizationNumber_succ, index_eq_card]
  congr 2; ext m
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  intro h
  exact B.strictMono_birth ((Fin.le_last m).lt_of_ne fun he => by subst he; exact lt_irrefl _ h)

lemma realizationNumber_zero (B : StrictBarcode 0) : realizationNumber B = 1 := by
  rw [realizationNumber_eq_card, Nat.card_eq_one_iff_unique]
  have hB0 : B.finiteBars = 0 := rfl
  have key : ∀ t : CanonicalRealizer B, t.1 = leaf (B.birth 0) := by
    rintro ⟨t, -, -, ht⟩
    obtain ⟨h0, h1⟩ := (t.barcode_eq_toMultiset_iff B).1 ht
    cases t with
    | leaf x => simpa [minLeaf] using h0
    | node h l r => rw [HTree.finiteBars, hB0] at h1; exact (Multiset.cons_ne_zero h1).elim
  refine ⟨⟨fun s t => Subtype.ext ((key s).trans (key t).symm)⟩,
    ⟨⟨leaf (B.birth 0), trivial, trivial, ?_⟩⟩⟩
  rw [barcode_eq_toMultiset_iff]; exact ⟨rfl, hB0.symm⟩

/-- [CDGHKM] Proposition 2.20 = [KGH] Lemma 3.2: the tree realization number of a strict barcode
is the product of the indices of its finite bars. -/
theorem realizationNumber_eq_prod_index : ∀ {n : ℕ} (B : StrictBarcode n),
    realizationNumber B = ∏ i : Fin n, B.index i.succ
  | 0, B => by simp [realizationNumber_zero]
  | n + 1, B => by
    rw [realizationNumber_succ, realizationNumber_eq_prod_index B.init, Fin.prod_univ_castSucc]
    congr 1
    exact prod_congr rfl fun i _ => (index_castSucc B i.succ).symm

/-- [CDGHKM] Lemma 3.4: the tree realization number is the product of the entries of the left
inversion vector of the permutation type. -/
theorem realizationNumber_eq_permRealization (B : StrictBarcode n) :
    realizationNumber B = permRealization B.permType := by
  rw [realizationNumber_eq_prod_index, permRealization]
  exact prod_congr rfl fun i _ => B.index_succ_eq_leftInv i

/-- The barcode form of [CDGHKM] Lemma 3.4 with the left inversion vector of Definition 3.1. -/
theorem realizationNumber_eq_prod_leftInvVector (B : StrictBarcode n) :
    realizationNumber B = ∏ i, B.leftInvVector i := by
  rw [realizationNumber_eq_prod_index]
  exact prod_congr rfl fun i _ => (B.leftInvVector_eq_index i).symm

/-- Combinatorially equivalent strict barcodes have the same realization number (the remark after
[CDGHKM] Lemma 3.4). -/
theorem realizationNumber_eq_of_combEquiv {B B' : StrictBarcode n} (h : B.CombEquiv B') :
    realizationNumber B = realizationNumber B' := by
  rw [realizationNumber_eq_permRealization, realizationNumber_eq_permRealization,
    show B.permType = B'.permType from h]

theorem realizationNumber_standard (σ : Equiv.Perm (Fin n)) :
    realizationNumber (StrictBarcode.standard σ) = permRealization σ := by
  rw [realizationNumber_eq_permRealization, permType_standard]

/-- Every strict barcode is the barcode of a merge tree. -/
theorem realizationNumber_pos (B : StrictBarcode n) : 0 < realizationNumber B := by
  rw [realizationNumber_eq_permRealization]; exact permRealization_pos _

/-! ### Example 3.2 of [CDGHKM] -/

/-- The barcode `{[0, ∞), [1, 7), [2, 6), [3, 5), [4, 8)}` of [CDGHKM] Example 3.2. -/
def example32 : StrictBarcode 4 where
  birth k := (k : ℕ)
  death := ![7, 6, 5, 8]
  strictMono_birth := fun _ _ h => Nat.cast_lt.2 (Fin.lt_def.1 h)
  injective_death := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at h)
  birth_lt_death i := by fin_cases i <;> norm_num

lemma permType_example32 : example32.permType = Equiv.swap 0 2 := by
  rw [← rankPerm_perm (Equiv.swap (0 : Fin 4) 2), permType, rankPerm_eq_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [example32] <;> norm_num <;> decide

/-- [CDGHKM] Example 3.2: the left inversion vector is `(1, 2, 3, 1)`, and `R(B) = 6`. -/
theorem leftInvVector_example32 :
    example32.leftInvVector = ![1, 2, 3, 1] ∧ realizationNumber example32 = 6 := by
  refine ⟨funext fun i => ?_, ?_⟩
  · rw [leftInvVector_eq_index, index_succ_eq_leftInv, permType_example32, leftInv_swap_zero_two]
  · rw [realizationNumber_eq_permRealization, permType_example32]; decide

end TopComb.MergeTrees
