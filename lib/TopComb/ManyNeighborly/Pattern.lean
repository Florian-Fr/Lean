module

public import TopComb.ManyNeighborly.Pairs

/-!
# A sequence of exchanges of facets

Three equal-sized translates `X`, `up X`, `up (up X)` give two tilings.
Switching replaces the one to the right by the one to the left.
-/

@[expose] public section

open Finset

namespace TopComb.ManyNeighborly

variable {n k : ℕ} {X Y T : Finset ℕ} {I : Finset (Finset ℕ)}

/-- Switches have positions from zero to `n - 2`. -/
structure Tag (n k : ℕ) (X : Finset ℕ) : Prop where
  card : X.card = k
  spaced : Spaced X
  lt : ∀ i ∈ X, i + 1 < n

/-- Facets with an edge crossing the cut. -/
def Wrap (n k : ℕ) (T : Finset ℕ) : Prop :=
  ∃ Z : Finset ℕ, Z.card + 1 = k ∧ Spaced Z ∧ (∀ i ∈ Z, 0 < i ∧ i + 1 < n) ∧
    T = insert 0 (insert n (tile Z))

/-- Facets away from the distinguished vertex. -/
def Pattern (n k : ℕ) (I : Finset (Finset ℕ)) (T : Finset ℕ) : Prop :=
  Wrap n k T ∨ (∃ X, Tag n k X ∧ X ∉ I ∧ T = tile (up X)) ∨
    ∃ X, Tag n k X ∧ X ∈ I ∧ T = tile X

/-- Facets at the end of the sequence. -/
def Last (n k : ℕ) (T : Finset ℕ) : Prop :=
  Wrap n k T ∨ ∃ X, Tag n k X ∧ T = tile X

/-- Eligibility for the next switch, allowing ties of the weight. -/
structure Ready (n k : ℕ) (I : Finset (Finset ℕ)) (X : Finset ℕ) : Prop where
  tag : Tag n k X
  fresh : X ∉ I
  before : ∀ Y ∈ I, weight Y ≤ weight X
  after : ∀ Y, Tag n k Y → Y ∉ I → weight X ≤ weight Y

theorem Tag.hi (h : Tag n k X) : ∀ i ∈ X, i ≤ n :=
  fun i hi => by have := h.lt i hi; omega

theorem Tag.middle (h : Tag n k X) : ∀ i ∈ up X, 0 < i ∧ i < n := by
  intro i hi
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
  exact ⟨Nat.succ_pos _, h.lt _ hx⟩

theorem Tag.right (h : Tag n k X) : ∀ i ∈ up (up X), i ≤ n := by
  intro i hi
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
  exact (h.middle _ hx).2

theorem Tag.no_left (h : Tag n k X) : n + 1 ∉ X :=
  fun hx => (Nat.lt_irrefl _ ((h.hi _ hx).trans_lt (Nat.lt_succ_self _)))

theorem Tag.no_mid (h : Tag n k X) : n + 1 ∉ up X := by
  intro hx
  have := h.middle _ hx
  omega

theorem Tag.no_right (h : Tag n k X) : n + 1 ∉ up (up X) := by
  intro hx
  have := h.right _ hx
  omega

theorem Tag.no_wrap (h : Tag n k X) (hu : up X ⊆ T) (hw : Wrap n k T) : False := by
  obtain ⟨Z,hz,_,_,rfl⟩ := hw
  have sub : up X ⊆ tile Z := by
    intro i hi
    have := h.middle i hi
    exact (mem_insert.mp ((mem_insert.mp (hu hi)).resolve_left (by omega))).resolve_left
      (by omega)
  have hh := h.spaced.shift.card_le sub
  rw [card_up,h.card] at hh
  omega

theorem Ready.contains_mid (h : Ready n k I X) (hu : up X ⊆ T) :
    Pattern n k I T ↔ T = tile (up X) := by
  refine ⟨?_, fun he => .inr (.inl ⟨X,h.tag,h.fresh,he⟩)⟩
  rintro (hw|⟨Y,hy,hn,rfl⟩|⟨Y,hy,hp,rfl⟩)
  · exact (h.tag.no_wrap hu hw).elim
  · have hc : (up Y).card = (up X).card := by rw [card_up, card_up, hy.card, h.tag.card]
    rcases (h.tag.spaced.shift.bounds hu hc).1 with eq|hl
    · exact congrArg tile eq
    · have := h.after Y hy hn
      rw [weight_up, weight_up, hy.card, h.tag.card] at hl
      omega
  · have hc : Y.card = (up X).card := by rw [card_up, hy.card, h.tag.card]
    rcases (h.tag.spaced.shift.bounds hu hc).2 with eq|hl
    · have he : Y = X := image_injective Nat.succ_injective eq
      exact (h.fresh (he ▸ hp)).elim
    · have := h.before Y hp
      rw [weight_up, weight_up, hy.card, h.tag.card] at hl
      omega

theorem Ready.contains_left (h : Ready n k I X) (hk : 0 < k) (hu : X ⊆ T) :
    Pattern n k I T ↔ Last n k T ∧ T ≠ tile X := by
  have absent : ¬Pattern n k I (tile X) := by
    intro hm
    have he := (h.contains_mid (T := tile X) subset_union_right).mp hm
    have hh := congrArg weight he
    rw [h.tag.spaced.weight_tile,h.tag.spaced.shift.weight_tile,card_up,weight_up,
      h.tag.card] at hh
    omega
  constructor
  · intro ht
    refine ⟨?_, fun he => absent (he ▸ ht)⟩
    rcases ht with hw|⟨Y,hy,hn,rfl⟩|⟨Y,hy,hp,rfl⟩
    · exact .inl hw
    · have hc : (up Y).card = X.card := by rw [card_up, hy.card, h.tag.card]
      have hl := (h.tag.spaced.bounds hu hc).1
      have := h.after Y hy hn
      have hle : weight (up Y) ≤ weight X := hl.elim (fun he => (congrArg weight he).le)
        (fun hh => hh.le)
      rw [weight_up,hy.card] at hle
      omega
    · exact .inr ⟨Y,hy,rfl⟩
  · rintro ⟨hw|⟨Y,hy,rfl⟩,hne⟩
    · exact .inl hw
    · refine .inr (.inr ⟨Y,hy,?_,rfl⟩)
      by_contra hn
      have := h.after Y hy hn
      rcases (h.tag.spaced.bounds hu (hy.card.trans h.tag.card.symm)).1 with he|hl
      · exact hne (congrArg tile he)
      · omega

theorem Ready.update (h : Ready n k I X) (hk : 0 < k) :
    Pattern n k (insert X I) T ↔ (Pattern n k I T ∧ ¬up X ⊆ T) ∨ T = tile X := by
  have drop : ∀ Y, Tag n k Y → Y ∉ I → up X ⊆ tile (up Y) → X = Y := by
    intro Y hy hn hu
    have hh := congrArg weight ((h.contains_mid hu).mp (.inr (.inl ⟨Y,hy,hn,rfl⟩)))
    rw [hy.spaced.shift.weight_tile,h.tag.spaced.shift.weight_tile,card_up,card_up,weight_up,
      weight_up,hy.card,h.tag.card] at hh
    rcases (h.tag.spaced.shift.bounds hu (by rw [card_up,card_up,hy.card,h.tag.card])).1
      with eq|hl
    · exact (image_injective Nat.succ_injective eq).symm
    · rw [weight_up,weight_up,h.tag.card,hy.card] at hl
      omega
  constructor
  · rintro (hw|⟨Y,hy,hn,rfl⟩|⟨Y,hy,hp,rfl⟩)
    · exact .inl ⟨.inl hw, fun hu => h.tag.no_wrap hu hw⟩
    · have hni : Y ∉ I := fun hyi => hn (mem_insert_of_mem hyi)
      exact .inl ⟨.inr (.inl ⟨Y,hy,hni,rfl⟩),
        fun hu => hn (mem_insert.mpr (.inl (drop Y hy hni hu).symm))⟩
    · rcases mem_insert.mp hp with rfl|hp
      · exact .inr rfl
      · refine .inl ⟨.inr (.inr ⟨Y,hy,hp,rfl⟩), fun hu => ?_⟩
        have he := congrArg weight ((h.contains_mid hu).mp (.inr (.inr ⟨Y,hy,hp,rfl⟩)))
        have := h.before Y hp
        rw [hy.spaced.weight_tile,h.tag.spaced.shift.weight_tile,card_up,weight_up,
          h.tag.card,hy.card] at he
        omega
  · rintro (⟨hw|⟨Y,hy,hn,rfl⟩|⟨Y,hy,hp,rfl⟩,hno⟩|rfl)
    · exact .inl hw
    · refine .inr (.inl ⟨Y,hy,?_,rfl⟩)
      intro hmem
      rcases mem_insert.mp hmem with rfl|he
      · exact hno subset_union_left
      · exact hn he
    · exact .inr (.inr ⟨Y,hy,mem_insert_of_mem hp,rfl⟩)
    · exact .inr (.inr ⟨X,h.tag,mem_insert_self _ _,rfl⟩)

end TopComb.ManyNeighborly
