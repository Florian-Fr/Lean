module

public import TopComb.Corridor.Chain

/-! # Exactly two facets at each ridge of the doubled complex -/

@[expose] public section
noncomputable section
namespace TopComb.Corridor.Chain
open Finset
variable {V : Type} [DecidableEq V] {d m i j : ℕ} {B : ℕ → Layer V} (h : Chain B d m)
private theorem unique_at (i : ℕ) (R : Finset (V × Bool))
    (hr : (∃ f, R = paint (B i).left f) ∨ (∃ f, R = paint (B i).right f)) :
    ∃! A, (B i).Has A ∧ R ⊆ A := by
  rcases hr with ⟨f,rfl⟩|⟨f,rfl⟩
  · exact (B i).left_unique f
  · exact (B i).right_unique f

include h

theorem neighbor (hi : i ≤ m) (R : Finset (V × Bool))
    (hr : (∃ f, R = paint (B i).left f) ∨ (∃ f, R = paint (B i).right f)) :
    ∃ j ≤ m, i ≠ j ∧ ∃! A, (B j).Has A ∧ R ⊆ A := by
  have := h.length
  have next (hlt : i < m) (f : V → Bool) (he : R = paint (B i).right f) :
      ∃ j ≤ m, i ≠ j ∧ ∃! A, (B j).Has A ∧ R ⊆ A := by
    rw [he,h.link i hlt]
    exact ⟨i+1,hlt,by omega,(B _).left_unique _⟩
  have prev (hlt : 0 < i) (f : V → Bool) (he : R = paint (B i).left f) :
      ∃ j ≤ m, i ≠ j ∧ ∃! A, (B j).Has A ∧ R ⊆ A := by
    have hl := h.link (i-1) (by omega)
    rw [Nat.sub_add_cancel hlt] at hl
    rw [he,← hl]
    exact ⟨i-1,by omega,by omega,(B _).right_unique _⟩
  rcases hr with ⟨f,he⟩|⟨f,he⟩
  · by_cases ht : i = 0
    · apply next (by omega) f
      simpa [ht,Layer.left,Layer.right,h.first] using he
    exact prev (by omega) f he
  · rcases hi.eq_or_lt with e|e
    · apply prev (by omega) f
      simpa [e,Layer.left,Layer.right,h.last] using he
    exact next e f he

theorem two (A) (ha : A ∈ family B m) (x) (hx : x ∈ A) :
    ∃! C, C ∈ family B m ∧ C ≠ A ∧ A.erase x ⊆ C := by
  obtain ⟨i,hi,hA⟩ := ha
  have hr := (card_erase_add_one hx).trans (h.card hi hA)
  have hs := erase_subset x A
  by_cases hp : (∃ f, A.erase x = paint (B i).left f) ∨
      (∃ f, A.erase x = paint (B i).right f)
  · obtain ⟨j,hj,hij,hC⟩ := h.neighbor hi _ hp
    obtain ⟨C,hc,hc'⟩ := hC
    have hne : C ≠ A := fun e => hij (h.index_eq hi hj hA (e ▸ hc.1))
    refine ⟨C,⟨⟨j,hj,hc.1⟩,hne,hc.2⟩,?_⟩
    rintro D ⟨⟨k,hk,hD⟩,hd,ht⟩
    by_cases e : i = k
    · subst k
      exact (hd ((unique_at i _ hp).unique ⟨hD,ht⟩ ⟨hA,hs⟩)).elim
    have he := h.uniqueSeam hj hk (h.seam hi hj hij hA hc.1 hr hs hc.2)
      (h.seam hi hk e hA hD hr hs ht)
    subst k
    exact hc' D ⟨hD,ht⟩
  have ht := (B i).erase_cases hA hx
  obtain ⟨hu,hn⟩ := (or_assoc.mpr ht).resolve_left hp
  obtain ⟨C,hc,hc'⟩ := (B i).internal hA hx hu hn
  refine ⟨C,⟨⟨i,hi,hc.1⟩,hc.2⟩,?_⟩
  rintro D ⟨⟨j,hj,hD⟩,hd,hs'⟩
  by_cases e : i = j
  · subst j
    exact hc' D ⟨hD,hd,hs'⟩
  rcases h.seam hi hj e hA hD hr hs hs' with ⟨_,he⟩|⟨_,he⟩
  · exact (hn (by rw [he]; exact mem_insert_of_mem hu)).elim
  · exact (hn (by rw [he]; exact mem_insert_of_mem hu)).elim

end TopComb.Corridor.Chain
