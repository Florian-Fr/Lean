module

public import TopComb.ConfigurationCells.BinaryWords
public import TopComb.ConfigurationCells.CellTrees
public import TopComb.ConfigurationCells.LetterWords
public import Mathlib.Data.Multiset.Sort
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

/-!
# Multisets as letters

Let `Z` be a linearly ordered set. A multiset in `Z` is written as a weakly decreasing word.

* `count_splits_sort`: the number of ways in which the word of `s` is a shuffle of the words of `a`
  and `b` is the product of the binomial coefficients `(count z s).choose (count z a)` if
  `s = a + b`, and zero otherwise;
* `multisetLetters`: the letter system whose letters are the nonempty multisets in `Z`; the division
  of `s` into `a` and `b` is admitted if `s = a + b` and these binomial coefficients are odd. The
  letters with one part are the multisets with `2 ^ j` equal elements `z`, that is
  `⟨z, j⟩ : Part Z`, and the parts of `s` are given by the binary digits of the multiplicities.
-/

namespace TopComb.ConfigurationCells

variable {Z : Type}

/-! ### Shuffles of decreasing words -/

section Count

variable [LinearOrder Z]

/-- A multiset as a weakly decreasing word. -/
def decreasingWord (s : Multiset Z) : List Z := s.sort (· ≥ ·)

theorem coe_decreasingWord (s : Multiset Z) : (decreasingWord s : Multiset Z) = s :=
  Multiset.sort_eq s _

theorem pairwise_decreasingWord (s : Multiset Z) : (decreasingWord s).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort s _

theorem eq_decreasingWord {w : List Z} (h : w.Pairwise (· ≥ ·)) : w = decreasingWord w :=
  (Multiset.coe_eq_coe.mp (coe_decreasingWord (w : Multiset Z)).symm).eq_of_pairwise
    (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁) h (pairwise_decreasingWord _)

theorem coe_add_of_mem_splits {X : Type} {t : List X} {p : List X × List X} (h : p ∈ splits t) :
    (p.1 : Multiset X) + p.2 = t := by
  induction t generalizing p with
  | nil =>
    obtain rfl : p = ([], []) := by simpa [splits] using h
    rfl
  | cons x t ih =>
    obtain ⟨u, v⟩ := p
    rcases mem_splits_cons.mp h with ⟨w, h₁, h₂⟩ | ⟨w, h₁, h₂⟩ <;> obtain rfl := h₁ <;>
      have := ih h₂ <;> simp only [← Multiset.cons_coe, ← this, Multiset.cons_add,
        Multiset.add_cons]

open Classical in
theorem count_splits_cons {X : Type} [DecidableEq X] (x : X) (t a b : List X) :
    (splits (x :: t)).count (a, b) =
      (if ∃ a', a = x :: a' then (splits t).count (a.tail, b) else 0) +
        if ∃ b', b = x :: b' then (splits t).count (a, b.tail) else 0 := by
  rw [splits, List.count_append]
  congr 1
  · split_ifs with h
    · obtain ⟨a, rfl⟩ := h
      exact List.count_map_of_injective _ (fun p : List X × List X ↦ (x :: p.1, p.2))
        (fun p q h ↦ by simpa [Prod.ext_iff] using h) (a, b)
    · refine List.count_eq_zero.mpr fun hm ↦ h ?_
      obtain ⟨p, -, hp⟩ := List.mem_map.mp hm
      exact ⟨p.1, (congrArg Prod.fst hp).symm⟩
  · split_ifs with h
    · obtain ⟨b, rfl⟩ := h
      exact List.count_map_of_injective _ (fun p : List X × List X ↦ (p.1, x :: p.2))
        (fun p q h ↦ by simpa [Prod.ext_iff] using h) (a, b)
    · refine List.count_eq_zero.mpr fun hm ↦ h ?_
      obtain ⟨p, -, hp⟩ := List.mem_map.mp hm
      exact ⟨p.2, (congrArg Prod.snd hp).symm⟩

theorem exists_eq_cons_of_mem {x : Z} {a : List Z} (ha : a.Pairwise (· ≥ ·)) (hx : x ∈ a)
    (h : ∀ y ∈ a, y ≤ x) : ∃ a', a = x :: a' := by
  cases a with
  | nil => simp at hx
  | cons y a =>
    refine ⟨a, congrArg (· :: a) (le_antisymm (h y List.mem_cons_self) ?_)⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact (List.pairwise_cons.mp ha).1 x hx

open Classical in
/-- The number of ways in which a decreasing word is a shuffle of two decreasing words. -/
theorem count_splits {s a b : List Z} (hs : s.Pairwise (· ≥ ·)) (ha : a.Pairwise (· ≥ ·))
    (hb : b.Pairwise (· ≥ ·)) (h : (a : Multiset Z) + b = s) (U : Finset Z) (hU : ∀ z ∈ s, z ∈ U) :
    (splits s).count (a, b) = ∏ z ∈ U, (s.count z).choose (a.count z) := by
  induction s generalizing a b with
  | nil =>
    obtain ⟨rfl, rfl⟩ : a = [] ∧ b = [] := by simpa using h
    simp [splits]
  | cons x t ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp hs
    have hxU := hU x List.mem_cons_self
    have hU' (z) (hz : z ∈ t) := hU z (List.mem_cons_of_mem _ hz)
    have hle (y) (hy : y ∈ x :: t) : y ≤ x := (List.mem_cons.mp hy).elim le_of_eq (hx y)
    have hmem (y) : y ∈ x :: t ↔ y ∈ a ∨ y ∈ b := by
      simpa using (congrArg (y ∈ ·) h).to_iff.symm
    have ha' := exists_eq_cons_of_mem (x := x) ha (h := fun y hy ↦ hle y ((hmem y).mpr (.inl hy)))
    have hb' := exists_eq_cons_of_mem (x := x) hb (h := fun y hy ↦ hle y ((hmem y).mpr (.inr hy)))
    have hc : a.count x + b.count x = t.count x + 1 := by
      have := congrArg (Multiset.count x) h
      simpa using this
    have hprod (a' : List Z) (h : ∀ z, z ≠ x → a'.count z = a.count z) :
        ∏ z ∈ U, (t.count z).choose (a'.count z) = (t.count x).choose (a'.count x) *
          ∏ z ∈ U.erase x, ((x :: t).count z).choose (a.count z) := by
      rw [← Finset.mul_prod_erase U _ hxU]
      congr 1
      refine Finset.prod_congr rfl fun z hz ↦ ?_
      have := Finset.ne_of_mem_erase hz
      rw [h z this, List.count_cons_of_ne this.symm]
    rw [count_splits_cons, ← Finset.mul_prod_erase U _ hxU, List.count_cons_self]
    by_cases hxa : x ∈ a <;> by_cases hxb : x ∈ b
    · obtain ⟨a, rfl⟩ := ha' hxa
      obtain ⟨b, rfl⟩ := hb' hxb
      rw [ite_eq_left ⟨a, rfl⟩, ite_eq_left ⟨b, rfl⟩, List.tail_cons, List.tail_cons,
        ih ht (List.pairwise_cons.mp ha).2 hb (by simpa [← Multiset.cons_coe] using h) hU',
        ih ht ha (List.pairwise_cons.mp hb).2 (by simpa [← Multiset.cons_coe] using h) hU',
        hprod a (fun z hz ↦ by rw [List.count_cons_of_ne hz.symm]), hprod (x :: a) fun _ _ ↦ rfl,
        List.count_cons_self, Nat.choose_succ_succ, add_mul]
    · obtain ⟨a, rfl⟩ := ha' hxa
      rw [ite_eq_left ⟨a, rfl⟩, ite_eq_right (by rintro ⟨b, rfl⟩; exact hxb List.mem_cons_self),
        List.tail_cons, ih ht (List.pairwise_cons.mp ha).2 hb
          (by simpa [← Multiset.cons_coe] using h) hU',
        hprod a (fun z hz ↦ by rw [List.count_cons_of_ne hz.symm]), add_zero]
      rw [List.count_eq_zero.mpr hxb, List.count_cons_self] at hc
      rw [List.count_cons_self, show t.count x = a.count x by omega, Nat.choose_self,
        Nat.choose_self]
    · obtain ⟨b, rfl⟩ := hb' hxb
      rw [ite_eq_right (by rintro ⟨a, rfl⟩; exact hxa List.mem_cons_self), ite_eq_left ⟨b, rfl⟩,
        List.tail_cons, ih ht ha (List.pairwise_cons.mp hb).2
          (by simpa [← Multiset.cons_coe] using h) hU', hprod a fun _ _ ↦ rfl, zero_add,
        List.count_eq_zero.mpr hxa, Nat.choose_zero_right, Nat.choose_zero_right]
    · exact absurd ((hmem x).mp List.mem_cons_self) (not_or.mpr ⟨hxa, hxb⟩)

open Classical in
theorem odd_count_splits_iff {s a b : Multiset Z} :
    Odd ((splits (decreasingWord s)).count (decreasingWord a, decreasingWord b)) ↔
      s = a + b ∧ ∀ z, Odd ((s.count z).choose (a.count z)) := by
  have hc (s : Multiset Z) (z) : (decreasingWord s).count z = s.count z := by
    rw [← Multiset.coe_count, coe_decreasingWord]
  by_cases h : s = a + b
  · rw [count_splits (pairwise_decreasingWord s) (pairwise_decreasingWord a)
      (pairwise_decreasingWord b) (by simp only [coe_decreasingWord, h]) s.toFinset fun z hz ↦ ?_]
    · simp only [hc, h, true_and]
      constructor
      · intro ho z
        by_cases hz : z ∈ (a + b).toFinset
        · exact ho.of_dvd_nat (Finset.dvd_prod_of_mem _ hz)
        · have h₀ : (a + b).count z = 0 := Multiset.count_eq_zero.mpr (by simpa using hz)
          rw [h₀, show a.count z = 0 by rw [Multiset.count_add] at h₀; omega]
          exact odd_one
      · exact fun ho ↦ Finset.prod_induction _ _ (fun _ _ ↦ Odd.mul) odd_one fun z _ ↦ ho z
    · rw [Multiset.mem_toFinset, ← coe_decreasingWord s]
      exact hz
  · refine iff_of_false (fun ho ↦ h ?_) fun h' ↦ h h'.1
    have := coe_add_of_mem_splits (List.count_pos_iff.mp ho.pos)
    simpa only [coe_decreasingWord] using this.symm

end Count

/-! ### Parts -/

/-- A pair of an element of `Z` and an exponent, for a multiset of `2 ^ exp` equal elements. -/
@[ext] structure Part (Z : Type) where
  /-- The element. -/
  base : Z
  /-- The exponent of the number of elements. -/
  exp : ℕ

/-- The multiset of `2 ^ j` equal elements. -/
def Part.multiset (p : Part Z) : Multiset Z := Multiset.replicate (2 ^ p.exp) p.base

theorem Part.multiset_ne_zero (p : Part Z) : p.multiset ≠ 0 := fun h ↦ by
  have := congrArg Multiset.card h
  rw [Part.multiset, Multiset.card_replicate, Multiset.card_zero] at this
  exact (Nat.two_pow_pos _).ne' this

open Classical in
theorem Part.count_multiset (p : Part Z) (z : Z) :
    p.multiset.count z = if z = p.base then 2 ^ p.exp else 0 := by
  rw [Part.multiset, Multiset.count_replicate]
  exact if_congr eq_comm rfl rfl

/-- If a binomial coefficient is odd, a power of `2` that divides the upper number divides the lower
number. -/
theorem two_pow_dvd_of_odd_choose {m k j : ℕ} (h : Odd (m.choose k)) (hm : 2 ^ j ∣ m) :
    2 ^ j ∣ k := by
  cases k with
  | zero => exact dvd_zero _
  | succ k =>
    cases m with
    | zero => simp at h
    | succ m =>
      refine (Nat.Coprime.pow_left j (Nat.coprime_two_left.mpr h)).dvd_of_dvd_mul_left ?_
      rw [← Nat.add_one_mul_choose_eq]
      exact hm.mul_right _

open Classical in
/-- The parts of a multiset: for every element `z` the lowest binary digit of its multiplicity. -/
noncomputable def lowParts (s : Multiset Z) : Finset (Part Z) :=
  s.toFinset.image fun z ↦ ⟨z, multiplicity 2 (s.count z)⟩

open Classical in
theorem mem_lowParts {s : Multiset Z} {p : Part Z} :
    p ∈ lowParts s ↔ p.base ∈ s ∧ p.exp = multiplicity 2 (s.count p.base) := by
  simp only [lowParts, Finset.mem_image, Multiset.mem_toFinset]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, rfl⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨p.base, h₁, Part.ext rfl h₂.symm⟩

open Classical in
theorem mk_mem_lowParts {s : Multiset Z} {z : Z} (hz : z ∈ s) :
    (⟨z, multiplicity 2 (s.count z)⟩ : Part Z) ∈ lowParts s := mem_lowParts.mpr ⟨hz, rfl⟩

theorem lowParts_nonempty {s : Multiset Z} (hs : s ≠ 0) : (lowParts s).Nonempty := by
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hs
  exact ⟨_, mk_mem_lowParts hz⟩

variable [LinearOrder (Part Z)]

open Classical in
/-- The least part of a multiset. -/
noncomputable def lowPart (s : Multiset Z) (hs : s ≠ 0) : Part Z :=
  (lowParts s).min' (lowParts_nonempty hs)

theorem lowPart_eq {s : Multiset Z} (hs : s ≠ 0) {p : Part Z} (hp : p ∈ lowParts s)
    (h : ∀ q ∈ lowParts s, p ≤ q) : lowPart s hs = p :=
  le_antisymm (Finset.min'_le _ _ hp) (Finset.le_min' _ _ _ h)

theorem lowPart_mem {s : Multiset Z} (hs : s ≠ 0) : lowPart s hs ∈ lowParts s :=
  Finset.min'_mem _ _

theorem lowPart_le {s : Multiset Z} (hs : s ≠ 0) {q : Part Z} (hq : q ∈ lowParts s) :
    lowPart s hs ≤ q := Finset.min'_le _ _ hq

open Classical in
/-- The addition of the multiset of a part `p` that is smaller than all parts of `s`. -/
theorem add_part (hmono : ∀ z : Z, StrictMono (Part.mk z)) {s : Multiset Z} {p : Part Z}
    (h : ∀ q ∈ lowParts s, p < q) :
    (∀ z, Odd (((p.multiset + s).count z).choose (p.multiset.count z))) ∧
      p ∈ lowParts (p.multiset + s) ∧ ∀ q ∈ lowParts (p.multiset + s), p ≤ q := by
  have hd : 2 ^ (p.exp + 1) ∣ s.count p.base := by
    by_cases hp : p.base ∈ s
    · refine (pow_dvd_pow 2 ?_).trans (pow_multiplicity_dvd _ _)
      exact (hmono p.base).lt_iff_lt.mp (h _ (mk_mem_lowParts hp))
    · rw [Multiset.count_eq_zero.mpr hp]
      exact dvd_zero _
  have hv : multiplicity 2 (2 ^ p.exp + s.count p.base) = p.exp := by
    have h₀ : 2 ^ p.exp + s.count p.base ≠ 0 := by have := Nat.two_pow_pos p.exp; omega
    refine le_antisymm (Nat.lt_succ_iff.mp (not_le.mp fun h' ↦ ?_))
      ((multiplicity_dvd_iff_le h₀).mp ((dvd_refl _).add ((pow_dvd_pow 2 p.exp.le_succ).trans hd)))
    exact not_dvd_two_pow_add hd le_rfl ((multiplicity_dvd_iff_le h₀).mpr h')
  refine ⟨fun z ↦ ?_, mem_lowParts.mpr ⟨?_, ?_⟩, fun q hq ↦ ?_⟩
  · rw [Multiset.count_add, p.count_multiset]
    split_ifs with hz
    · rw [hz]
      exact odd_choose_two_pow hd
    · simp
  · refine Multiset.mem_add.mpr (.inl (Multiset.mem_replicate.mpr ⟨?_, rfl⟩))
    exact (Nat.two_pow_pos _).ne'
  · rw [Multiset.count_add, p.count_multiset, ite_eq_left rfl, hv]
  · obtain ⟨h₁, h₂⟩ := mem_lowParts.mp hq
    rw [Multiset.count_add, p.count_multiset] at h₂
    split_ifs at h₂ with hz
    · rw [hz, hv] at h₂
      exact (Part.ext hz h₂ : q = p).ge
    · refine (h q (mem_lowParts.mpr ⟨?_, by rw [h₂, zero_add]⟩)).le
      exact (Multiset.mem_add.mp h₁).resolve_left fun h ↦ hz (Multiset.eq_of_mem_replicate h)

open Classical in
/-- The letters are the nonempty multisets in `Z`. -/
noncomputable def multisetLetters (hmono : ∀ z : Z, StrictMono (Part.mk z)) :
    LetterSystem {s : Multiset Z // s ≠ 0} (Part Z) where
  div s a b := s.1 = a.1 + b.1 ∧ ∀ z, Odd ((s.1.count z).choose (a.1.count z))
  el p := ⟨p.multiset, p.multiset_ne_zero⟩
  low s := lowPart s.1 s.2
  low_el p := by
    have h := (add_part hmono (s := 0) (p := p) (by simp [lowParts])).2
    rw [add_zero] at h
    exact lowPart_eq _ h.1 h.2
  not_div_el p a b h := by
    obtain ⟨h₁, h₂⟩ := h
    change p.multiset = a.1 + b.1 at h₁
    have ha : ∀ z ∈ a.1, z = p.base := fun z hz ↦
      Multiset.eq_of_mem_replicate (h₁ ▸ Multiset.mem_add.mpr (.inl hz) : z ∈ p.multiset)
    have hb : ∀ z ∈ b.1, z = p.base := fun z hz ↦
      Multiset.eq_of_mem_replicate (h₁ ▸ Multiset.mem_add.mpr (.inr hz) : z ∈ p.multiset)
    have hc := congrArg (Multiset.count p.base) h₁
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero a.2
    obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero b.2
    have hx' := Multiset.count_pos.mpr (ha x hx ▸ hx)
    have hy' := Multiset.count_pos.mpr (hb y hy ▸ hy)
    have h₃ := h₂ p.base
    rw [Multiset.count_add] at hc
    rw [p.count_multiset, ite_eq_left rfl] at hc h₃
    exact Nat.not_even_iff_odd.mpr h₃ (even_iff_two_dvd.mpr
      (Nat.prime_two.dvd_choose_pow hx'.ne' (by omega)))
  eq_el_or_exists_div s := by
    obtain ⟨s, hs⟩ := s
    obtain ⟨p, hp⟩ : ∃ p, p = lowPart s hs := ⟨_, rfl⟩
    obtain ⟨h₁, h₂⟩ := mem_lowParts.mp (hp ▸ lowPart_mem hs)
    have hpl (q) (hq : q ∈ lowParts s) : p ≤ q := hp.le.trans (lowPart_le hs hq)
    simp only [← hp]
    have hle : p.multiset ≤ s := by
      refine Multiset.le_count_iff_replicate_le.mp
        (Nat.le_of_dvd (Multiset.count_pos.mpr h₁) ?_)
      rw [h₂]
      exact (pow_multiplicity_dvd _ _)
    obtain ⟨s', rfl⟩ := Multiset.le_iff_exists_add.mp hle
    by_cases hs' : s' = 0
    · exact .inl (Subtype.ext (by simp [hs']))
    have hc₀ : (p.multiset + s').count p.base = 2 ^ p.exp + s'.count p.base := by
      rw [Multiset.count_add, p.count_multiset, ite_eq_left rfl]
    have hlt : ∀ q ∈ lowParts s', p < q := by
      intro q hq
      obtain ⟨h₃, h₄⟩ := mem_lowParts.mp hq
      by_cases hz : q.base = p.base
      · rw [hz] at h₃ h₄
        have hpos := Multiset.count_pos.mpr h₃
        have hd : 2 ^ p.exp ∣ s'.count p.base := by
          have : 2 ^ p.exp ∣ (p.multiset + s').count p.base := by
            conv_lhs => rw [h₂]
            exact (pow_multiplicity_dvd _ _)
          rw [hc₀] at this
          exact (Nat.dvd_add_right (dvd_refl _)).mp this
        have hd' : 2 ^ (p.exp + 1) ∣ s'.count p.base := by
          obtain ⟨c, hc⟩ := hd
          rcases Nat.even_or_odd c with ⟨c, rfl⟩ | ⟨c, rfl⟩
          · exact ⟨c, by rw [hc]; ring⟩
          · -- otherwise the lowest digit of the multiplicity is larger
            have h₅ : 2 ^ (p.exp + 1) ∣ (p.multiset + s').count p.base :=
              ⟨c + 1, by rw [hc₀, hc]; ring⟩
            have h₆ := (multiplicity_dvd_iff_le (p := 2) (by omega)).mp h₅
            have h₇ : p.exp = multiplicity 2 ((p.multiset + s').count p.base) := h₂
            omega
        have h₅ : p.exp < q.exp := by
          rw [h₄]
          exact (multiplicity_dvd_iff_le hpos.ne').mp hd'
        have := hmono p.base h₅
        rwa [show (⟨p.base, q.exp⟩ : Part Z) = q from Part.ext hz.symm rfl] at this
      · have hq' : q ∈ lowParts (p.multiset + s') := mem_lowParts.mpr
          ⟨Multiset.mem_add.mpr (.inr h₃), by
            rw [Multiset.count_add, p.count_multiset, ite_eq_right hz, zero_add, h₄]⟩
        exact lt_of_le_of_ne (hpl q hq') fun h ↦ hz (by rw [h])
    exact .inr ⟨⟨s', hs'⟩, ⟨rfl, (add_part hmono hlt).1⟩, hlt _ (lowPart_mem hs')⟩
  exists_div p s' h := by
    have h := add_part hmono (s := s'.1) (p := p) fun q hq ↦ h.trans_le (lowPart_le s'.2 hq)
    have hne : p.multiset + s'.1 ≠ 0 := fun h ↦ p.multiset_ne_zero (add_eq_zero.mp h).1
    exact ⟨⟨_, hne⟩, ⟨rfl, h.1⟩, lowPart_eq _ h.2.1 h.2.2⟩
  low_le s a b h := by
    obtain ⟨h₁, h₂⟩ := h
    obtain ⟨h₃, h₄⟩ := mem_lowParts.mp (lowPart_mem a.2)
    have hs : (lowPart a.1 a.2).base ∈ s.1 := h₁ ▸ Multiset.mem_add.mpr (.inl h₃)
    refine (lowPart_le s.2 (mk_mem_lowParts hs)).trans ?_
    refine (hmono _).monotone (h₄ ▸ ?_)
    exact (multiplicity_dvd_iff_le (Multiset.count_pos.mpr h₃).ne').mp
      (two_pow_dvd_of_odd_choose (h₂ _) (pow_multiplicity_dvd _ _))
  right_unique s a b b' h h' := Subtype.ext (add_left_cancel (h.1.symm.trans h'.1))
  whole_unique s s' a b h h' := Subtype.ext (h.1.trans h'.1.symm)

theorem multisetLetters_div_iff [DecidableEq Z] (hmono : ∀ z : Z, StrictMono (Part.mk z))
    {s a b : {s : Multiset Z // s ≠ 0}} : (multisetLetters hmono).div s a b ↔
      s.1 = a.1 + b.1 ∧ ∀ z, Odd ((s.1.count z).choose (a.1.count z)) := by
  unfold multisetLetters
  convert Iff.rfl

end TopComb.ConfigurationCells
