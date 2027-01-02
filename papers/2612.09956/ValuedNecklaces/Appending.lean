module

public import ValuedNecklaces.Example
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Necklaces with `cut(N) ≥ k + 2`

Proposition 4.10 of arXiv:2612.09956: if two beads of an additional color are appended to a necklace
`N`, then `cut(N)` increases by at least one. Together with Proposition 4.9 this gives, for every
`k ≥ 2`, a necklace with `k` colors and `cut(N) ≥ k + 2`.
-/

@[expose] public section

open Finset TopComb.FairDivision TopComb.Necklace

namespace ValuedNecklaces

variable {n : ℕ} {κ κ' : Type*} [DecidableEq κ] [DecidableEq κ'] {b : Fin n → κ}

/-- The necklace `N c c`: two beads of the additional color `none` are appended to the necklace `N`
with the colors `b`. -/
def appendPair (b : Fin n → κ) : Fin (n + 2) → Option κ :=
  fun e => if h : (e : ℕ) < n then some (b ⟨e, h⟩) else none

omit [DecidableEq κ] in
theorem appendPair_castAdd (e : Fin n) : appendPair b (e.castAdd 2) = some (b e) :=
  dite_eq_left e.2

omit [DecidableEq κ] in
theorem appendPair_eq_none_iff {e : Fin (n + 2)} : appendPair b e = none ↔ n ≤ e := by
  rw [appendPair]
  split_ifs with h
  · simpa using h
  · simpa using h

theorem card_appendPair_some (c : κ) :
    #{e | appendPair b e = some c} = #{e | b e = c} := by
  refine Eq.trans (congrArg card ?_) (card_map (Fin.castAddEmb 2))
  ext e
  simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castAddEmb_apply]
  constructor
  · intro h
    have he : (e : ℕ) < n := by
      by_contra he
      rw [appendPair_eq_none_iff.2 (not_lt.1 he)] at h
      simp at h
    exact ⟨⟨e, he⟩, by simpa [appendPair, he] using h, rfl⟩
  · rintro ⟨e, he, rfl⟩
    rw [appendPair_castAdd, he]

omit [DecidableEq κ] in
theorem card_appendPair_none : #{e | appendPair b e = none} = 2 := by
  refine Eq.trans (congrArg card ?_)
    (card_pair (a := (⟨n, by omega⟩ : Fin (n + 2))) (b := ⟨n + 1, by omega⟩) (by simp))
  ext e
  have := e.2
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, appendPair_eq_none_iff,
    Fin.ext_iff]
  omega

/-- If the last two beads are in different piles, then there is a cut between them. -/
theorem numCuts_castAdd_add_one_le {α : Type*} {p : Fin (n + 2) → α}
    (hp : p ⟨n, by omega⟩ ≠ p ⟨n + 1, by omega⟩) :
    numCuts (fun e => p (e.castAdd 2)) + 1 ≤ numCuts p := by
  classical
  rw [numCuts, numCuts, ← card_map (Fin.castAddEmb 2), ← card_insert_of_notMem
    (a := (⟨n, by omega⟩ : Fin (n + 2))) (by
      simp [Fin.ext_iff, Fin.exists_iff])]
  refine card_le_card fun e he => ?_
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  rcases mem_insert.1 he with rfl | he
  · exact ⟨Nat.lt_succ_self _, hp⟩
  · obtain ⟨e, he', rfl⟩ := mem_map.1 he
    obtain ⟨h, h'⟩ := (mem_filter.1 he').2
    exact ⟨Nat.lt_add_right 2 h, h'⟩

/-- A flipping sequence of fair bisections of `N c c` with at most `r` cuts gives one of `N` with at
most `r - 1` cuts. -/
theorem IsFairFlippingSequence.exists_of_appendPair (hn : 0 < n) {r m : ℕ}
    {x y : ℕ → Fin (n + 2)} (h : IsFairFlippingSequence (appendPair b) r m x y) :
    1 ≤ r ∧ ∃ x' y', IsFairFlippingSequence b (r - 1) (m - 1) x' y' := by
  have hcol := (forall_isFair_iff h.matching h.card).1 h.fair
  have hcard := h.card
  -- the two beads of the additional color are a pair
  obtain ⟨l, hl, hpair⟩ : ∃ l < m, n ≤ x l ∧ n ≤ y l := by
    have hu : (⟨n, by omega⟩ : Fin (n + 2)) ∈ flipSet m x y 0 ∨
        (⟨n, by omega⟩ : Fin (n + 2)) ∈ flipSet m y x 0 := by
      rw [← compl_flipSet h.matching h.card (Nat.zero_le m), mem_compl]
      exact em _
    rcases (mem_flipSet_or (Nat.zero_le m)).1 hu with ⟨l, hl, hl'⟩ | ⟨l, hl, hl'⟩
    · have h1 : n ≤ x l := by rw [hl']
      refine ⟨l, hl, h1, ?_⟩
      rw [← appendPair_eq_none_iff (b := b), ← hcol l hl]
      exact appendPair_eq_none_iff.2 h1
    · have h1 : n ≤ y l := by rw [hl']
      refine ⟨l, hl, ?_, h1⟩
      rw [← appendPair_eq_none_iff (b := b), hcol l hl]
      exact appendPair_eq_none_iff.2 h1
  have hxy : (x l : ℕ) ≠ y l := fun h' => h.matching.ne l hl l hl (Fin.ext h')
  have hx2 := (x l).2
  have hy2 := (y l).2
  -- the other beads belong to the other pairs
  have hlt : ∀ j < m, j ≠ l → (x j : ℕ) < n ∧ (y j : ℕ) < n := by
    intro j hj hjl
    have h1 : (x j : ℕ) ≠ x l := fun h' => hjl (h.matching.left hj hl (Fin.ext h'))
    have h2 : (x j : ℕ) ≠ y l := fun h' => h.matching.ne j hj l hl (Fin.ext h')
    have h3 : (y j : ℕ) ≠ y l := fun h' => hjl (h.matching.right hj hl (Fin.ext h'))
    have h4 : (y j : ℕ) ≠ x l := fun h' => h.matching.ne l hl j hj (Fin.ext h').symm
    have h5 := (x j).2
    have h6 := (y j).2
    omega
  let σ : ℕ → ℕ := fun j => if j < l then j else j + 1
  have hσ : ∀ j < m - 1, σ j < m ∧ σ j ≠ l := fun j hj => by
    simp only [σ]; split_ifs <;> omega
  have hσinj : ∀ i j, σ i = σ j → i = j := fun i j hij => by
    simp only [σ] at hij; split_ifs at hij <;> omega
  let down : Fin (n + 2) → Fin n := fun e => if he : (e : ℕ) < n then ⟨e, he⟩ else ⟨0, hn⟩
  have hdown : ∀ e : Fin (n + 2), (e : ℕ) < n → (down e).castAdd 2 = e := fun e he => by
    simp only [down, dite_eq_left he]; rfl
  have hx' : ∀ j < m - 1, (down (x (σ j))).castAdd 2 = x (σ j) := fun j hj =>
    hdown _ (hlt _ (hσ j hj).1 (hσ j hj).2).1
  have hy' : ∀ j < m - 1, (down (y (σ j))).castAdd 2 = y (σ j) := fun j hj =>
    hdown _ (hlt _ (hσ j hj).1 (hσ j hj).2).2
  have hmatch : IsFlipMatching (m - 1) (fun j => down (x (σ j))) fun j => down (y (σ j)) := by
    refine ⟨fun i hi j hj hij => ?_, fun i hi j hj hij => ?_, fun i hi j hj hij => ?_⟩
    · have hij := congrArg (Fin.castAdd 2) hij
      rw [hx' i hi, hx' j hj] at hij
      exact hσinj i j (h.matching.left (hσ i hi).1 (hσ j hj).1 hij)
    · have hij := congrArg (Fin.castAdd 2) hij
      rw [hy' i hi, hy' j hj] at hij
      exact hσinj i j (h.matching.right (hσ i hi).1 (hσ j hj).1 hij)
    · have hij := congrArg (Fin.castAdd 2) hij
      rw [hx' i hi, hy' j hj] at hij
      exact h.matching.ne _ (hσ i hi).1 _ (hσ j hj).1 hij
  have hcard' : n = 2 * (m - 1) := by omega
  -- the bisections of `N` are the restrictions of bisections of `N c c`
  have hset : ∀ i ≤ m - 1, ∀ e : Fin n,
      e.castAdd 2 ∈ flipSet m x y (if i ≤ l then i else i + 1) ↔
        e ∈ flipSet (m - 1) (fun j => down (x (σ j))) (fun j => down (y (σ j))) i := by
    intro i hi e
    have hi' : (if i ≤ l then i else i + 1) ≤ m := by split_ifs <;> omega
    have hcover : e ∈ flipSet (m - 1) (fun j => down (x (σ j))) (fun j => down (y (σ j))) i ∨
        e ∈ flipSet (m - 1) (fun j => down (y (σ j))) (fun j => down (x (σ j))) i := by
      rw [← compl_flipSet hmatch hcard' hi, mem_compl]
      exact em _
    rcases (mem_flipSet_or hi).1 hcover with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [hmatch.left_mem_iff hi hj, hx' j hj, h.matching.left_mem_iff hi' (hσ j hj).1]
      simp only [σ]
      split_ifs <;> omega
    · rw [hmatch.right_mem_iff hi hj, hy' j hj, h.matching.right_mem_iff hi' (hσ j hj).1]
      simp only [σ]
      split_ifs <;> omega
  have hcuts : ∀ i ≤ m - 1, numCuts (side (flipSet (m - 1) (fun j => down (x (σ j)))
      (fun j => down (y (σ j))) i)) + 1 ≤ r := by
    intro i hi
    have hi' : (if i ≤ l then i else i + 1) ≤ m := by split_ifs <;> omega
    have h1 : side (flipSet (m - 1) (fun j => down (x (σ j))) (fun j => down (y (σ j))) i) =
        fun e => side (flipSet m x y (if i ≤ l then i else i + 1)) (e.castAdd 2) := by
      funext e
      simp only [side, hset i hi e]
    rw [h1]
    refine (numCuts_castAdd_add_one_le ?_).trans (h.cuts _ hi')
    have h2 := h.matching.left_mem_iff hi' hl
    have h3 := h.matching.right_mem_iff hi' hl
    have h4 : side (flipSet m x y (if i ≤ l then i else i + 1)) (x l) ≠
        side (flipSet m x y (if i ≤ l then i else i + 1)) (y l) := by
      simp only [side, h2, h3]
      generalize (if i ≤ l then i else i + 1) = i'
      rcases le_or_gt i' l with h5 | h5
      · simp [h5, not_lt.2 h5]
      · simp [h5, not_le.2 h5]
    rcases (by omega : (x l : ℕ) = n ∧ (y l : ℕ) = n + 1 ∨ (x l : ℕ) = n + 1 ∧ (y l : ℕ) = n) with
      ⟨h5, h6⟩ | ⟨h5, h6⟩
    · rwa [show x l = ⟨n, by omega⟩ from Fin.ext h5, show y l = ⟨n + 1, by omega⟩ from Fin.ext h6]
        at h4
    · rw [show x l = ⟨n + 1, by omega⟩ from Fin.ext h5, show y l = ⟨n, by omega⟩ from Fin.ext h6]
        at h4
      exact h4.symm
  refine ⟨by have := hcuts 0 (Nat.zero_le _); omega, _, _, hmatch, hcard',
    (forall_isFair_iff hmatch hcard').2 fun j hj => ?_, fun i hi => by
      have := hcuts i hi; omega⟩
  have h1 := hcol _ (hσ j hj).1
  rw [← hx' j hj, ← hy' j hj, appendPair_castAdd, appendPair_castAdd] at h1
  exact Option.some_injective _ h1

/-- **Proposition 4.10** of arXiv:2612.09956: if `N c c` arises from a necklace `N` by appending two
beads of an additional color, then `cut(N c c) ≥ cut(N) + 1`. -/
theorem proposition_4_10 (hn : 0 < n) (hb : ∀ c, 2 ∣ #{e | b e = c}) :
    cutNumber b + 1 ≤ cutNumber (appendPair b) := by
  have hb' : ∀ c, 2 ∣ #{e | appendPair b e = c} := by
    rintro (_ | c)
    · rw [card_appendPair_none]
    · rw [card_appendPair_some]; exact hb c
  obtain ⟨m, x, y, h⟩ := (cutNumber_le_iff (Nat.succ_pos _) hb').1 le_rfl
  obtain ⟨h1, x', y', h2⟩ := h.exists_of_appendPair hn
  have := (cutNumber_le_iff hn hb).2 ⟨_, x', y', h2⟩
  omega

theorem isFair_comp_iff {g : κ → κ'} (hg : Function.Injective g) {p : Fin n → Fin 2} :
    IsFair (g ∘ b) p ↔ IsFair b p := by
  constructor
  · intro h c i j
    simpa only [Function.comp_apply, hg.eq_iff] using h (g c) i j
  · intro h c i j
    by_cases hc : ∃ c', g c' = c
    · obtain ⟨c, rfl⟩ := hc
      simpa only [Function.comp_apply, hg.eq_iff] using h c i j
    · have h0 : ∀ i, ({m ∈ bundle p i | (g ∘ b) m = c} : Finset (Fin n)) = ∅ := fun i =>
        filter_eq_empty_iff.2 fun m _ hm => hc ⟨b m, hm⟩
      rw [h0, h0]

/-- The parameter `cut(N)` does not depend on the names of the colors. -/
theorem cutNumber_comp {g : κ → κ'} (hg : Function.Injective g) :
    cutNumber (g ∘ b) = cutNumber b := by
  have h : ∀ r m x y, IsFairFlippingSequence (g ∘ b) r m x y ↔ IsFairFlippingSequence b r m x y :=
    fun r m x y =>
      ⟨fun h => ⟨h.matching, h.card, fun i hi => (isFair_comp_iff hg).1 (h.fair i hi), h.cuts⟩,
        fun h => ⟨h.matching, h.card, fun i hi => (isFair_comp_iff hg).2 (h.fair i hi), h.cuts⟩⟩
  simp only [cutNumber, h]

/-- **Proposition 4.10** of arXiv:2612.09956, second assertion: for every `k ≥ 2` there is a
necklace in which each of `k` colors occurs, an even number of times, with `cut(N) ≥ k + 2`. -/
theorem proposition_4_10_exists {k : ℕ} (hk : 2 ≤ k) : ∃ (n : ℕ) (b : Fin n → Fin k),
    (∀ c, 2 ∣ #{e | b e = c}) ∧ Function.Surjective b ∧ k + 2 ≤ cutNumber b := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨10, sixTwoTwo, even_sixTwoTwo, by decide, proposition_4_9.ge⟩
  | succ k hk ih =>
    obtain ⟨n, b, hb, hsurj, hcut⟩ := ih
    have hn : 0 < n := (hsurj ⟨0, by omega⟩).choose.pos
    let g : Option (Fin k) ≃ Fin (k + 1) := (finSuccEquiv k).symm
    refine ⟨n + 2, g ∘ appendPair b, fun c => ?_, g.surjective.comp ?_, ?_⟩
    · obtain ⟨c, rfl⟩ := g.surjective c
      simp only [Function.comp_apply, g.injective.eq_iff]
      rcases c with _ | c
      · rw [card_appendPair_none]
      · rw [card_appendPair_some]; exact hb c
    · rintro (_ | c)
      · exact ⟨⟨n, by omega⟩, appendPair_eq_none_iff.2 le_rfl⟩
      · obtain ⟨e, rfl⟩ := hsurj c
        exact ⟨e.castAdd 2, appendPair_castAdd e⟩
    · rw [cutNumber_comp g.injective]
      have := proposition_4_10 hn hb
      omega

end ValuedNecklaces
