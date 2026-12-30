module

public import TopComb.RelativeSqueezed.Initial
public import TopComb.RelativeSqueezed.Moves

/-!
# Sweeping the entire order ideal
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex TopComb.StellarMoves
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

/-- A maximal configuration outside the initial slice can be removed while
preserving the lower ideal and all of its initial slice. -/
theorem Lower.step (hi : Lower n k I) (he : I.Nonempty) (hk : 1 ≤ k)
    (h : ¬ ∀ X ∈ I, 0 ∈ X) :
    ∃ X, up X ∈ I ∧ (I.erase (up X)).Nonempty ∧ Extension n k (I.erase (up X)) I X := by
  let P := I.filter fun Z => 0 ∉ Z
  have hp : P.Nonempty := by
    push Not at h
    obtain ⟨X,hx,h₀⟩ := h
    exact ⟨_,mem_filter.mpr ⟨hx,h₀⟩⟩
  obtain ⟨Y,hy,hmax⟩ := P.exists_max_image weight hp
  obtain ⟨hy,h₀⟩ := mem_filter.mp hy
  obtain ⟨X,rfl⟩ := decr h₀
  obtain ⟨Z,hz,hz'⟩ := hi.base he hk
  refine ⟨X,hy,⟨Z,mem_erase.mpr ⟨fun e => h₀ (e ▸ hz'),hz⟩⟩,
    ⟨fun _ hc => hi.tag _ (mem_of_mem_erase hc),?_⟩,hi,notMem_erase _ _,(insert_erase hy).symm⟩
  intro U V hu hv hle
  obtain ⟨hneq,hmem⟩ := mem_erase.mp hu
  refine mem_erase.mpr ⟨?_,hi.down hmem hv hle⟩
  rintro rfl
  have hc := hv.card.trans (hi.tag _ hmem).card.symm
  have hn := below_pos hle (card_up.symm.trans hc)
  exact (hle.strict hc (Ne.symm hneq)).not_ge (hmax U (mem_filter.mpr ⟨hmem,hn⟩))

/-- A coned complement exists for every nonempty lower ideal. -/
theorem sweep (hi : Lower n k I) (he : I.Nonempty) (hk : 2 ≤ k) (hn : 2*k ≤ n) :
    ∃ K, Witness n k I K := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases hb : ∀ X ∈ I, 0 ∈ X
    · exact ⟨_,seed hi he hb (by omega) hn⟩
    obtain ⟨X,hx,hne,h⟩ := hi.step he (by omega) hb
    obtain ⟨K,hs⟩ := ih _ (erase_ssubset hx) h.old hne
    exact ⟨_,h.advance hs hk hn⟩

theorem Wide.neighbor (hi : Lower n k I) (he : I.Nonempty) (hk : 2 ≤ k) (hn : 2*k ≤ n)
    (hw : Wide n k I) (ht : T ⊆ Icc 1 n) (hne : T.Nonempty) (hc : T.card ≤ k-1) :
    T ∈ relative I := by
  obtain ⟨K,hs⟩ := sweep hi he hk hn
  have hx := hs.full hw _ ht hne hc
  have hl : T ∈ link K {n+2} := by
    have hp : n+2 ∉ T := fun h => by have := mem_Icc.mp (ht h); omega
    exact mem_link.mpr ⟨mem_of_subset hx (subset_insert _ _) hne,
      disjoint_singleton_right.mpr hp,by rwa [union_singleton]⟩
  rw [← hs.boundary hi (by omega) hn] at hl
  exact pseudomanifoldBoundary_le _ _ hl

end TopComb.RelativeSqueezed
