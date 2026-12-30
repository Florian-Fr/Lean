module

public import TopComb.RelativeSqueezed.Sweep

/-!
# Two ideals separated by a unit translate

For the difference of two ideals, first sweep the initial configurations
and all translates of the inner ideal. Its relative layer is the base case.
The other configurations only enlarge the difference.
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex TopComb.StellarMoves
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

variable {L : Finset (Finset ℕ)}

/-- The order relation `L ≺ₚ I` on the generated ideals. -/
structure Cut (n k : ℕ) (I L : Finset (Finset ℕ)) : Prop where
  outer : Lower n k I
  inner : Lower n k L
  push : ∀ X ∈ L, up X ∈ I

namespace Cut

variable (h : Cut n k I L)
include h

theorem subset : L ⊆ I := fun _ hx => h.outer.weaker (h.push _ hx)

theorem seed_eq (hmin : ∀ X, up X ∈ I → X ∈ L) : I \ L = layer I := by
  ext X
  rw [mem_sdiff,mem_layer]
  exact and_congr_right fun _ => not_congr ⟨h.push _,hmin _⟩

/-- If there are excess translates, a maximal one can be removed. -/
theorem step (he : I.Nonempty) (hk : 1 ≤ k) (hn : ¬ ∀ X, up X ∈ I → X ∈ L) :
    ∃ X, X ∉ L ∧ up X ∈ I ∧ (I.erase (up X)).Nonempty ∧
      Cut n k (I.erase (up X)) L ∧ Extension n k (I.erase (up X)) I X := by
  let P := I.filter fun X => up X ∈ I ∧ X ∉ L
  have hp : P.Nonempty := by
    push Not at hn
    obtain ⟨X,hx,ho⟩ := hn
    exact ⟨X,mem_filter.mpr ⟨h.outer.weaker hx,hx,ho⟩⟩
  obtain ⟨X,hx,hmax⟩ := P.exists_max_image weight hp
  obtain ⟨h₁,hx,ho⟩ := mem_filter.mp hx
  have hlo : Lower n k (I.erase (up X)) := by
    refine ⟨fun _ hy => h.outer.tag _ (mem_of_mem_erase hy),?_⟩
    intro Y Z hy hz hle
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    refine mem_erase.mpr ⟨?_,h.outer.down hy hz hle⟩
    rintro rfl
    have hc := (h.outer.tag _ h₁).card
    obtain ⟨W,rfl⟩ := decr (below_pos hle (hc.trans (h.outer.tag _ hy).card.symm))
    have hl := below_shift.mp hle
    have ht := h.outer.weaker hy
    have hw : W ∉ L := fun hm => ho (h.inner.down hm (h.outer.tag _ h₁) hl)
    exact (hl.strict (hc.trans (h.outer.tag _ ht).card.symm)
      (fun e => hne (congrArg up e.symm))).not_ge (hmax W (mem_filter.mpr ⟨ht,hy,hw⟩))
  obtain ⟨Z,hz,hz'⟩ := h.outer.base he hk
  refine ⟨X,ho,hx,⟨Z,mem_erase.mpr ⟨fun e => zero_notMem_up (e ▸ hz'),hz⟩⟩,
    ⟨hlo,h.inner,?_⟩,⟨hlo,h.outer,notMem_erase _ _,(insert_erase hx).symm⟩⟩
  intro Y hy
  refine mem_erase.mpr ⟨?_,h.push Y hy⟩
  intro e
  exact ho (image_injective Nat.succ_injective e ▸ hy)

theorem maximal (hh : Extension n k I J X) (ho : X ∉ L) (hk : 1 ≤ k) (hc : T.card = 2*k) :
    T ∈ body (J \ L) ↔ T ∈ body (I \ L) ∨ T = facet (up X) := by
  have he : up X ∉ L := fun h' => ho (h.inner.weaker h')
  have heq : J \ L = insert (up X) (I \ L) := by
    rw [hh.step]
    ext Z
    simp only [mem_sdiff,mem_insert]
    by_cases hx : Z = up X
    · simp [hx,he]
    simp [hx]
  rw [heq,mem_body,mem_body]
  have hp := card_pos.mp (by omega : 0 < T.card)
  simp only [hp,true_and,exists_mem_insert]
  rw [or_comm]
  exact or_congr Iff.rfl ⟨fun h' => eq_of_subset_of_card_le h' (by
    rw [facet_size hh.hi,hc]), fun e => e.subset⟩

end Cut

end TopComb.RelativeSqueezed
