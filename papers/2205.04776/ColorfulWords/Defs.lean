module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Colorful words (arXiv:2205.04776)

Definitions 2 and 3 of F. Frick, R. A. Jeffs, *Colorful Words and $d$-Tverberg Complexes*.

Words are lists, subwords are sublists (`List.Sublist`, written `<+`), and the indices of a word
are counted from `0`. A `d`-colorful word on a nonempty alphabet `σ` with `r` letters has length
`(r - 1)(d + 1) + 1`; its `d + 1` blocks are the segments of `r` consecutive letters starting at
the indices `0, r - 1, 2(r - 1), …, d(r - 1)`, and each block contains every letter of `σ` exactly
once (`IsColorfulWord`). Consecutive blocks share one index.

* `IsColorfulWord d σ W`, `HasColorful d σ W` (some subword of `W` is a `d`-colorful word on `σ`);
* `Represents d Δ W` (`W` `d`-colorfully represents the set system `Δ`: Definition 3, on the
  nonempty sets `σ`) and `ColorfullyRepresentable d Δ`;
* basic facts: every letter of a colorful word lies in its alphabet; dropping the first block of
  a `(d + 1)`-colorful word leaves a `d`-colorful word; colorful words are stable under injective
  relabeling.
-/

namespace ColorfulWords

open List

variable {α : Type*} [DecidableEq α]

/-- The block of `r` consecutive letters of `W` starting at the index `(r - 1) k`. -/
def block (r k : ℕ) (W : List α) : List α := (W.drop ((r - 1) * k)).take r

/-- **Definition 2 of arXiv:2205.04776**: `W` is a `d`-colorful word on the nonempty alphabet `σ`.
With `r = |σ|`, the word has length `(r - 1)(d + 1) + 1`, and each of its `d + 1` blocks
`block r k W` (`k ≤ d`), a word of length `r`, consists of the letters of `σ`; so each block
contains every letter of `σ` exactly once and `W` is a word on `σ`. -/
def IsColorfulWord (d : ℕ) (σ : Finset α) (W : List α) : Prop :=
  σ.Nonempty ∧ W.length = (σ.card - 1) * (d + 1) + 1 ∧
    ∀ k ≤ d, (block σ.card k W).toFinset = σ

/-- `W` contains a `d`-colorful subword on the alphabet `σ`. -/
def HasColorful (d : ℕ) (σ : Finset α) (W : List α) : Prop :=
  ∃ V, V <+ W ∧ IsColorfulWord d σ V

/-- **Definition 3 of arXiv:2205.04776**: the word `W` `d`-colorfully represents `Δ`: a nonempty
set `σ` belongs to `Δ` if and only if `W` contains a `d`-colorful subword on `σ`. -/
def Represents (d : ℕ) (Δ : Set (Finset α)) (W : List α) : Prop :=
  ∀ σ : Finset α, σ.Nonempty → (σ ∈ Δ ↔ HasColorful d σ W)

/-- **Definition 3 of arXiv:2205.04776**: `Δ` is `d`-colorfully representable. -/
def ColorfullyRepresentable (d : ℕ) (Δ : Set (Finset α)) : Prop :=
  ∃ W : List α, Represents d Δ W

theorem HasColorful.mono {d : ℕ} {σ : Finset α} {W W' : List α} (h : HasColorful d σ W)
    (hW : W <+ W') : HasColorful d σ W' := by
  obtain ⟨V, hV, hc⟩ := h
  exact ⟨V, hV.trans hW, hc⟩

omit [DecidableEq α] in
theorem length_block_of_le {r k : ℕ} {W : List α} (h : (r - 1) * k + r ≤ W.length) :
    (block r k W).length = r := by
  simp only [block, List.length_take, List.length_drop]
  omega

theorem block_le_length {r d k : ℕ} (hk : k ≤ d) : (r - 1) * k + r ≤ (r - 1) * (d + 1) + 1 := by
  have h1 : (r - 1) * k ≤ (r - 1) * d := Nat.mul_le_mul_left _ hk
  rw [Nat.mul_succ]
  omega

theorem IsColorfulWord.length_block {d : ℕ} {σ : Finset α} {W : List α}
    (h : IsColorfulWord d σ W) {k : ℕ} (hk : k ≤ d) : (block σ.card k W).length = σ.card :=
  length_block_of_le (h.2.1 ▸ block_le_length hk)

/-- Dropping the first block except its last letter turns a `(d + 1)`-colorful word into a
`d`-colorful word. -/
theorem IsColorfulWord.drop {d : ℕ} {σ : Finset α} {W : List α}
    (h : IsColorfulWord (d + 1) σ W) : IsColorfulWord d σ (W.drop (σ.card - 1)) := by
  obtain ⟨hne, hlen, hb⟩ := h
  refine ⟨hne, ?_, fun k hk => ?_⟩
  · rw [List.length_drop, hlen]
    have : (σ.card - 1) * (d + 1 + 1) = (σ.card - 1) * (d + 1) + (σ.card - 1) := by ring
    omega
  · have h := hb (k + 1) (by omega)
    simp only [block, List.drop_drop] at h ⊢
    have : σ.card - 1 + (σ.card - 1) * k = (σ.card - 1) * (k + 1) := by ring
    rwa [this]

/-- Every letter of a colorful word on `σ` lies in `σ`. -/
theorem IsColorfulWord.mem {d : ℕ} {σ : Finset α} {W : List α} (h : IsColorfulWord d σ W)
    {a : α} (ha : a ∈ W) : a ∈ σ := by
  induction d generalizing W with
  | zero =>
    have hb := h.2.2 0 le_rfl
    have hlen : W.length = σ.card := by
      have h1 := h.2.1; have := h.1.card_pos; rw [zero_add, Nat.mul_one] at h1; omega
    simp only [block, Nat.mul_zero, List.drop_zero] at hb
    rw [← hb, List.take_of_length_le (by omega)]
    exact List.mem_toFinset.2 ha
  | succ d ih =>
    rw [← List.take_append_drop (σ.card - 1) W, List.mem_append] at ha
    rcases ha with ha | ha
    · have hb := h.2.2 0 (by omega)
      simp only [block, Nat.mul_zero, List.drop_zero] at hb
      rw [← hb]
      exact List.mem_toFinset.2 (List.take_subset_take_left _ (by omega) ha)
    · exact ih h.drop ha

omit [DecidableEq α] in
theorem block_map {β : Type*} (f : α → β) (r k : ℕ) (W : List α) :
    block r k (W.map f) = (block r k W).map f := by
  simp [block, List.map_drop, List.map_take]

/-- Colorful words are stable under injective relabeling. -/
theorem isColorfulWord_map_iff {β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {d : ℕ} {σ : Finset α} {W : List α} :
    IsColorfulWord d (σ.image f) (W.map f) ↔ IsColorfulWord d σ W := by
  have hmap : ∀ l : List α, (l.map f).toFinset = l.toFinset.image f := fun l => by ext; simp
  simp only [IsColorfulWord, Finset.image_nonempty, List.length_map,
    Finset.card_image_of_injective σ hf, block_map, hmap]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun k _ => ?_))
  exact ⟨fun h => Finset.image_injective hf h, fun h => by rw [h]⟩

theorem hasColorful_map_iff {β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {d : ℕ} {σ : Finset α} {W : List α} :
    HasColorful d (σ.image f) (W.map f) ↔ HasColorful d σ W := by
  constructor
  · rintro ⟨V, hV, hc⟩
    obtain ⟨V', hV', rfl⟩ := List.sublist_map_iff.1 hV
    exact ⟨V', hV', (isColorfulWord_map_iff hf).1 hc⟩
  · rintro ⟨V, hV, hc⟩
    exact ⟨V.map f, hV.map f, (isColorfulWord_map_iff hf).2 hc⟩

/-- Prepending `r - 1` letters to a `d`-colorful word on `σ` (`r = |σ|`) gives a
`(d + 1)`-colorful word, provided the resulting first block consists of the letters of `σ`. -/
theorem IsColorfulWord.prepend {d : ℕ} {σ : Finset α} {W Q : List α}
    (h : IsColorfulWord d σ W) (hQ : Q.length = σ.card - 1)
    (h0 : (Q ++ W.take 1).toFinset = σ) : IsColorfulWord (d + 1) σ (Q ++ W) := by
  obtain ⟨hne, hlen, hb⟩ := h
  have hr : 1 ≤ σ.card := hne.card_pos
  refine ⟨hne, ?_, fun k hk => ?_⟩
  · rw [List.length_append, hlen, hQ]
    have : (σ.card - 1) * (d + 1 + 1) = (σ.card - 1) * (d + 1) + (σ.card - 1) := by ring
    omega
  · rcases k with _ | k
    · simp only [block, Nat.mul_zero, List.drop_zero]
      rw [List.take_append, hQ, show σ.card - (σ.card - 1) = 1 by omega,
        List.take_of_length_le (by omega)]
      exact h0
    · have hk' := hb k (by omega)
      simp only [block] at hk' ⊢
      rw [show (σ.card - 1) * (k + 1) = Q.length + (σ.card - 1) * k by rw [hQ]; ring,
        List.drop_length_add_append]
      exact hk'

end ColorfulWords
