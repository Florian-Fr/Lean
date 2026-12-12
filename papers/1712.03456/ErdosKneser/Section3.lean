module

public import ErdosKneser.Section2
public import ErdosKneser.Reduction
public import TopComb.Kneser.Schrijver

/-!
# Section 3 of arXiv:1712.03456: the generalized Erdős–Kneser conjecture

* `Conjecture_3_3`: Conjecture 3.3 (Ziegler), `χ(KG^r(n, k)_{r-stab}) = ⌈(n - r(k - 1))/(r - 1)⌉`,
  as a `Prop`;
* `lemma_3_4`: Lemma 3.4, the partition statement for `r = 2^t` and parts of size at most `r`;
* `Conjecture_3_5`: Conjecture 3.5, the partition statement for every `r` and parts of size at
  most `r`, as a `Prop`;
* `theorem_3_6`: Theorem 3.6, Conjecture 3.5 for parts of size at most `b(r)`;
* `theorem_3_7`: Theorem 3.7, `χ(KG^r_s(n, k)) ≥ ⌈(∑ s_i - r(k - 1))/(r - 1)⌉` for
  `s_i ∈ [b(r) - 1]`, and `theorem_3_7_uniform`, the case `s_i = s - 1`;
* `theorem_1_1`: Theorem 1.1, the generalized Erdős–Kneser conjecture for `2 ≤ s ≤ b(r)`.

The case `r = 2` with parts of size at most `2` (`partBound_two_two`) is Schrijver's theorem: the
ground set is reordered so that every part is a pair of consecutive elements, and then every
`2`-stable set is transversal to the partition, as in the observation printed before Lemma 3.4.
Lemma 3.4 follows from it by Lemma 3.2; the paper derives it from Conjecture 3.3 for powers of two
(Alon–Drewnowski–Łuczak), which is not formalized here. Theorem 3.6 is the induction on the prime
factors of `r` with Lemma 3.2, from Lemma 2.2 for odd primes and from `partBound_two_two`.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ErdosKneser

/-! ### The conjectures -/

/-- **Conjecture 3.3 of arXiv:1712.03456** (Ziegler): for `r ≥ 2`, `k ≥ 1` and `n ≥ r k`, the
Kneser hypergraph of the `r`-stable `k`-subsets of `[n]` has chromatic number
`⌈(n - r(k - 1)) / (r - 1)⌉`. -/
def Conjecture_3_3 : Prop :=
  ∀ r k n : ℕ, 2 ≤ r → 1 ≤ k → r * k ≤ n →
    familyChromatic r {σ | σ ∈ kSets n k ∧ IsStable r σ} = (n - r * (k - 1) + r - 2) / (r - 1)

/-- **Conjecture 3.5 of arXiv:1712.03456**: for `r ≥ 2`, `k ≥ 1`, `n ≥ r k` and a partition `P`
of `[n]` into parts of size at most `r` (the classes of `col`),
`χ(KG^r(n, k; P)) = ⌈(n - r(k - 1)) / (r - 1)⌉`. -/
def Conjecture_3_5 : Prop :=
  ∀ r k n : ℕ, 2 ≤ r → 1 ≤ k → r * k ≤ n → ∀ col : Fin n → ℕ,
    (∀ a, (univ.filter fun v => col v = a).card ≤ r) →
    familyChromatic r {σ | σ ∈ kSets n k ∧ IsTransversal col σ} =
      (n - r * (k - 1) + r - 2) / (r - 1)

/-! ### Partitions with arbitrary labels -/

section Labels

variable {n : ℕ} {ι : Type*} [DecidableEq ι]

/-- The label of the class of `v` by its least element, a natural number. -/
def natLabel (col : Fin n → ι) (v : Fin n) : ℕ :=
  ((univ.filter fun u => col u = col v).min' ⟨v, by simp⟩).val

theorem natLabel_eq_iff {col : Fin n → ι} {u v : Fin n} :
    natLabel col u = natLabel col v ↔ col u = col v := by
  constructor
  · intro h
    have hu := min'_mem (univ.filter fun w => col w = col u) ⟨u, by simp⟩
    have hv := min'_mem (univ.filter fun w => col w = col v) ⟨v, by simp⟩
    rw [Fin.ext_iff.mpr h] at hu
    exact (mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2
  · intro h
    unfold natLabel
    simp_rw [h]

theorem isTransversal_natLabel_iff {col : Fin n → ι} {σ : Finset (Fin n)} :
    IsTransversal (natLabel col) σ ↔ IsTransversal col σ :=
  ⟨fun h _ hu _ hv huv => h hu hv (natLabel_eq_iff.mpr huv),
    fun h _ hu _ hv huv => h hu hv (natLabel_eq_iff.mp huv)⟩

theorem card_natLabel_le {col : Fin n → ι} {m : ℕ}
    (hcol : ∀ a, (univ.filter fun v => col v = a).card ≤ m) (a : ℕ) :
    (univ.filter fun v => natLabel col v = a).card ≤ m := by
  by_cases h : ∃ v, natLabel col v = a
  · obtain ⟨v, rfl⟩ := h
    refine le_of_eq_of_le (congrArg card ?_) (hcol (col v))
    ext u
    simp [natLabel_eq_iff]
  · push Not at h
    rw [filter_false_of_mem fun v _ => h v, card_empty]
    exact Nat.zero_le _

end Labels

/-- A partition statement applies to partitions with labels in any type. -/
theorem PartBound.not_familyColorable {r m n k L : ℕ} (h : PartBound r m) {ι : Type*}
    [DecidableEq ι] (col : Fin n → ι) (hk : 1 ≤ k) (hn : r * k ≤ n)
    (hcol : ∀ a, (univ.filter fun v => col v = a).card ≤ m)
    (hL : (r - 1) * L < n - r * (k - 1)) :
    ¬ FamilyColorable r L {σ | σ ∈ kSets n k ∧ IsTransversal col σ} := by
  have := h n k L (natLabel col) hk hn (card_natLabel_le hcol) hL
  simpa only [isTransversal_natLabel_iff] using this

/-! ### The partition statement for `b(r)` -/

/-- The partition statement for `r = 1` and singleton parts: there is a transversal `k`-set. -/
theorem partBound_one_one : PartBound 1 1 := by
  intro n k L col _ hn hcol _
  obtain ⟨σ, -, hσ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k)
    (by simpa using hn)
  refine not_familyColorable_one_of_mem (σ := σ) ⟨hσ, fun u _ v _ huv => ?_⟩
  by_contra hne
  have h2 : 2 ≤ (univ.filter fun w => col w = col u).card := by
    rw [← card_pair hne]
    refine card_le_card fun w hw => ?_
    rcases mem_insert.mp hw with rfl | hw
    · simp
    · rw [mem_singleton.mp hw]
      simp [huv]
  have := hcol (col u)
  omega

/-- **Schrijver's theorem for partitions** (the case `r = 2` of Lemma 3.4 of arXiv:1712.03456):
for parts of size at most `2`, `χ(KG^2(n, k; P)) ≥ n - 2(k - 1)`. The ground set is ordered
lexicographically by (part, element), so that every part is a pair of consecutive elements; a
cyclically stable set in this order is transversal to the partition. -/
theorem partBound_two_two : PartBound 2 2 := by
  classical
  intro n k L col hk hn hcol hL hcolor
  let g : Fin n ↪ ℕ ×ₗ Fin n :=
    ⟨fun v => toLex (col v, v), fun u v h => by
      simpa using congrArg (fun p => (ofLex p).2) h⟩
  set X : Finset (ℕ ×ₗ Fin n) := univ.map g with hX
  have hXcard : X.card = n := by simp [hX]
  apply not_familyColorable_two_cyclicallyStableSubsets X hk (by omega)
  have hsub : {A | A ∈ X.cyclicallyStableSubsets k} ⊆
      (fun σ => σ.map g) '' {σ | σ ∈ kSets n k ∧ IsTransversal col σ} := by
    intro A hA
    have hA' : A ∈ X.cyclicallyStableSubsets k := hA
    obtain ⟨hAX, hAcard, hsep⟩ := Finset.mem_cyclicallyStableSubsets_iff.mp hA'
    set σ := univ.filter fun v => g v ∈ A with hσ
    have hmap : σ.map g = A := by
      ext z
      constructor
      · intro hz
        obtain ⟨v, hv, rfl⟩ := mem_map.mp hz
        exact (mem_filter.mp hv).2
      · intro hz
        obtain ⟨v, -, rfl⟩ := mem_map.mp (hAX hz)
        exact mem_map_of_mem _ (by simp [hσ, hz])
    refine ⟨σ, ⟨?_, ?_⟩, hmap⟩
    · change σ.card = k
      rw [← card_map g, hmap, hAcard]
    · -- two elements of one part in `σ` have a third one of the part between them
      have key : ∀ u ∈ σ, ∀ v ∈ σ, u < v → col u ≠ col v := by
        intro u hu v hv huv hcuv
        have hgu : g u < g v := Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨hcuv, huv⟩)
        obtain ⟨⟨z, hz, hz1, hz2⟩, -⟩ :=
          hsep (g u) (mem_filter.mp hu).2 (g v) (mem_filter.mp hv).2 hgu
        obtain ⟨w, -, rfl⟩ := mem_map.mp hz
        have h1 := Prod.Lex.toLex_lt_toLex.mp hz1
        have h2 := Prod.Lex.toLex_lt_toLex.mp hz2
        simp only at h1 h2
        have hcw : col w = col u ∧ u < w ∧ w < v := by
          rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩ <;> omega
        have h3 : 2 < (univ.filter fun x => col x = col u).card :=
          two_lt_card_iff.mpr ⟨u, v, w, by simp, by simp [hcuv], by simp [hcw.1],
            huv.ne, hcw.2.1.ne, (hcw.2.2).ne'⟩
        have := hcol (col u)
        omega
      intro u hu v hv huv
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact key u hu v hv h huv
      · exact key v hv u hu h huv.symm
  refine ((hcolor.map g).mono hsub).mono_colors ?_
  omega

/-- The partition statement for every `r ≥ 1` and parts of size at most `b(r)` (the lower bound of
Theorem 3.6 of arXiv:1712.03456): by induction on the prime factors of `r` with Lemma 3.2, from
Lemma 2.2 for odd primes and from Schrijver's theorem for `2`. -/
theorem partBound_b : ∀ r, 1 ≤ r → PartBound r (b r) := by
  intro r hr
  induction r using induction_on_primes with
  | zero => omega
  | one => simpa using partBound_one_one
  | prime_mul p a hp ih =>
    have ha : a ≠ 0 := by rintro rfl; simp at hr
    rw [b_mul hp.ne_zero ha, b_prime hp]
    refine lemma_3_2 ?_ (ih (Nat.one_le_iff_ne_zero.mpr ha))
    unfold bFactor
    split_ifs with h2
    · subst h2
      exact partBound_two_two
    · exact partBound_prime hp

/-! ### Lemma 3.4 and Theorem 3.6 -/

/-- **Lemma 3.4 of arXiv:1712.03456**: for `r = 2^t ≥ 2`, `k ≥ 1`, `n ≥ r k` and a partition `P`
of `[n]` into parts of size at most `r` (the classes of `col`),
`χ(KG^r(n, k; P)) = ⌈(n - r(k - 1)) / (r - 1)⌉`. -/
theorem lemma_3_4 {t k n : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) (hn : 2 ^ t * k ≤ n) {ι : Type*}
    [DecidableEq ι] (col : Fin n → ι)
    (hcol : ∀ a, (univ.filter fun v => col v = a).card ≤ 2 ^ t) :
    familyChromatic (2 ^ t) {σ | σ ∈ kSets n k ∧ IsTransversal col σ} =
      (n - 2 ^ t * (k - 1) + 2 ^ t - 2) / (2 ^ t - 1) := by
  have hr : 2 ≤ 2 ^ t := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ t := Nat.pow_le_pow_right two_pos ht
  have hb := partBound_b (2 ^ t) (by omega)
  rw [b_two_pow] at hb
  exact familyChromatic_eq_of_subset_kSets hr hk hn (fun _ hσ => hσ.1)
    fun _ hc => hb.not_familyColorable col hk hn hcol hc

/-- **Theorem 3.6 of arXiv:1712.03456**: for `r ≥ 2`, Conjecture 3.5 holds for every partition
`P` of `[n]` into parts of size at most `b(r)` (the classes of `col`): for `k ≥ 1` and `n ≥ r k`,
`χ(KG^r(n, k; P)) = ⌈(n - r(k - 1)) / (r - 1)⌉`. -/
theorem theorem_3_6 {r k n : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * k ≤ n) {ι : Type*}
    [DecidableEq ι] (col : Fin n → ι)
    (hcol : ∀ a, (univ.filter fun v => col v = a).card ≤ b r) :
    familyChromatic r {σ | σ ∈ kSets n k ∧ IsTransversal col σ} =
      (n - r * (k - 1) + r - 2) / (r - 1) :=
  familyChromatic_eq_of_subset_kSets hr hk hn (fun _ hσ => hσ.1)
    fun _ hc => (partBound_b r (by omega)).not_familyColorable col hk hn hcol hc

/-! ### Theorems 3.7 and 1.1 -/

/-- **Theorem 3.7 of arXiv:1712.03456**, in colorability form: for `r ≥ 2`, `k ≥ 1`, `n ≥ 1` and
`s_i ∈ [b(r) - 1]`, the hypergraph `KG^r_s(n, k)` has no proper coloring with `L` colors when
`(r - 1) L < ∑ s_i - r(k - 1)`; that is, `χ(KG^r_s(n, k)) ≥ ⌈(∑ s_i - r(k - 1)) / (r - 1)⌉`. -/
theorem theorem_3_7 {r k n L : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (_hn : 1 ≤ n) (s : Fin n → ℕ)
    (hs : ∀ i, 1 ≤ s i ∧ s i ≤ b r - 1) (c : Finset (Fin n) → Fin L)
    (hL : (r - 1) * L < (∑ i, s i) - r * (k - 1)) : ¬ MultiColoring r s k c := by
  intro hc
  rcases Nat.eq_zero_or_pos L with h0 | hpos
  · subst h0
    exact (c ∅).elim0
  have hbr := (one_le_b_and_b_le (r := r) (by omega)).2
  have hN : r * k ≤ ∑ i, s i := by
    have : r * k = r * (k - 1) + (r - 1) + 1 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.mul_succ]
      omega
    have : r - 1 ≤ (r - 1) * L := Nat.le_mul_of_pos_right _ hpos
    omega
  exact (partBound_b r (by omega)).not_familyColorable (blockCol s) hk hN
    (fun a => (card_blockCol s a).le.trans ((hs a).2.trans (Nat.sub_le _ _))) hL
    (lemma_3_1 s (fun i => ⟨(hs i).1, (hs i).2.trans (Nat.sub_le_sub_right hbr 1)⟩) hc)

/-- The uniform case of Theorem 3.7 of arXiv:1712.03456 (its "in particular"): for `r ≥ 2`,
`k ≥ 1`, `n ≥ 1` and `2 ≤ s ≤ b(r)`, `χ(KG^r_{s-1}(n, k)) ≥ ⌈((s - 1) n - r(k - 1)) / (r - 1)⌉`,
in colorability form. -/
theorem theorem_3_7_uniform {r k n s L : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hs : 2 ≤ s) (hsb : s ≤ b r) (c : Finset (Fin n) → Fin L)
    (hL : (r - 1) * L < (s - 1) * n - r * (k - 1)) :
    ¬ MultiColoring r (fun _ => s - 1) k c := by
  refine theorem_3_7 hr hk hn _ (fun _ => ⟨by omega, by omega⟩) c ?_
  simpa [Nat.mul_comm] using hL

/-- **Theorem 1.1 of arXiv:1712.03456** (the generalized Erdős–Kneser conjecture for
`s ≤ b(r)`): let `r ≥ 2`, `k ≥ 1`, `n ≥ s k` and `2 ≤ s ≤ b(r)`. For every coloring `c` of the
`k`-subsets of `[n]` with `L` colors, where `(r - 1) L < (s - 1) n - r(k - 1)`, that is,
`L < ⌈((s - 1) n - r(k - 1)) / (r - 1)⌉`, there are `r` (not necessarily distinct) `k`-subsets
`A_1, …, A_r` of the same color such that no `s` of them intersect. -/
theorem theorem_1_1 {r k n s L : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : s * k ≤ n) (hs : 2 ≤ s)
    (hsb : s ≤ b r) (c : Finset (Fin n) → Fin L)
    (hL : (r - 1) * L < (s - 1) * n - r * (k - 1)) :
    ∃ A : Fin r → Finset (Fin n), (∀ j, (A j).card = k) ∧ (∀ j j', c (A j) = c (A j')) ∧
      ∀ T : Finset (Fin r), T.card = s → ¬ ∃ x, ∀ j ∈ T, x ∈ A j := by
  classical
  have hn1 : 1 ≤ n := le_trans (le_trans (by omega) (Nat.mul_le_mul hs hk)) hn
  have h := theorem_3_7_uniform hr hk hn1 hs hsb c hL
  unfold MultiColoring MultiColoringOn at h
  push Not at h
  obtain ⟨A, hA, hmult, hmono⟩ := h
  refine ⟨A, hA, hmono, ?_⟩
  rintro T hT ⟨x, hx⟩
  have hle : T ⊆ univ.filter fun j => x ∈ A j := fun j hj => by simp [hx j hj]
  have := (card_le_card hle).trans (hmult x)
  omega

end ErdosKneser
