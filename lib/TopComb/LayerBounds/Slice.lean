module

public import TopComb.LayerBounds.Exchange

/-!
# Links and the conditional base in Section 7

Conjecture 7.1 concerns flags of the layered family, in the sense that no
facet extends to a larger clique. It is kept explicit in the conditional results.
-/

@[expose] public section

open Finset TopComb.FacetPaths

namespace TopComb.LayerBounds

variable {ι : Type*} [DecidableEq ι]

/-- The link, keeping all original layer indices. -/
def slice (F : ℕ → Set (Finset ι)) (T : Finset ι) (i : ℕ) : Set (Finset ι) :=
  {U | Disjoint U T ∧ U ∪ T ∈ F i}

/-- No facet of the layered family extends to a larger clique. -/
def LayerFlag (F : ℕ → Set (Finset ι)) (a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i ≤ b → ∀ U ∈ F i, ∀ x ∉ U,
    ¬ ∀ y ∈ U, ∃ j, a ≤ j ∧ j ≤ b ∧ Hit F {x, y} j

/-- Conjecture 7.1 of Benedetti and Menara on a given type of vertex labels. -/
def Conjecture71 (ι : Type*) [DecidableEq ι] : Prop :=
  ∀ {F : ℕ → Set (Finset ι)} {d a b W}, 0 < d → Segment F d ∅ a b W →
    LayerFlag F a b → b - a + 1 ≤ W.card - d + 1

variable {F : ℕ → Set (Finset ι)} {T W U : Finset ι} {a b d i p : ℕ}

theorem hit_slice : Hit (slice F T) U i ↔ Disjoint U T ∧ Hit F (U ∪ T) i := by
  constructor
  · rintro ⟨V, ⟨hv, hV⟩, hus⟩
    exact ⟨Disjoint.mono_left hus hv, _, hV, union_subset_union hus (Subset.refl _)⟩
  · rintro ⟨hd, A, hA, hs⟩
    have ht := (subset_union_right (s₁ := U)).trans hs
    exact ⟨A \ T, ⟨sdiff_disjoint, by rwa [sdiff_union_of_subset ht]⟩,
      fun x hx => mem_sdiff.mpr ⟨hs (mem_union_left _ hx), disjoint_left.mp hd hx⟩⟩

theorem Segment.slice (h : Segment F d T a b W) :
    Segment (LayerBounds.slice F T) (d - T.card) ∅ a b (W \ T) where
  le := h.le
  hit i hl hr := hit_slice.mpr ⟨by simp, by simpa using h.hit i hl hr⟩
  ground i hl hr U hU _ := by
    obtain ⟨hd, hA⟩ := hU
    obtain ⟨hw, hc⟩ := h.ground i hl hr _ hA subset_union_right
    rw [card_union_of_disjoint hd] at hc
    exact ⟨fun x hx => mem_sdiff.mpr ⟨hw (mem_union_left _ hx), disjoint_left.mp hd hx⟩,
      by omega⟩
  unique _ _ _ hU hV := h.unique _ _ _ hU.2 hV.2
  mid U hu i j k hl hij hjk hr hi hk := by
    obtain ⟨hd, hi⟩ := hit_slice.mp hi
    have hs : T ⊂ U ∪ T := by
      refine ⟨subset_union_right, fun ht => hu.2 ?_⟩
      exact fun x hx => (disjoint_left.mp hd hx (ht (mem_union_left _ hx))).elim
    exact hit_slice.mpr ⟨hd, h.mid _ hs _ _ _ hl hij hjk hr hi (hit_slice.mp hk).2⟩

/-- The recursion stops when all higher links are flag as layered families. -/
def LayerDeficiency (F : ℕ → Set (Finset ι)) (d p : ℕ) : Prop :=
  ∀ {T a b W}, Segment F d T a b W → p ≤ T.card → T.card < d →
    LayerFlag (slice F T) a b

theorem LayerDeficiency.base (hf : LayerDeficiency F d p) (hc : Conjecture71 ι) :
    LinearBase F d p := by
  intro T a b W h hT
  by_cases he : d ≤ T.card
  · rw [h.tight (.inr he)]; omega
  have hs := hc (by omega) h.slice (hf h hT (by omega))
  rw [card_sdiff_of_subset h.sizes.1] at hs
  omega

/-- Lemma 7.2 under precisely the conjectured flag estimate. -/
theorem conditional_layer_bound (hc : Conjecture71 ι) (hf : LayerDeficiency F d p)
    (h : Segment F d ∅ a b W) :
    b - a + 1 ≤ (W.card - d + 1) * (Nat.log 2 (W.card - d + 1) + p).choose p :=
  h.pascal (hf.base hc) (by simp)

end TopComb.LayerBounds
