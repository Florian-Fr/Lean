module

public import TopComb.RelativeSqueezed.Main

/-!
# The exceptional vertex clause in dimension one
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex TopComb.StellarMoves
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

/-- At `k = 1` and `n = 3`, the distinguished element is the edge
`[1,2]`. The corresponding relative ball omits vertex `3`. -/
theorem edge_example :
    Family 3 1 {{0}} ∧ Cap 3 1 {0} ∧
      ball 3 1 {{0}} = PreAbstractSimplicialComplex.simplex {1,2} ∧
      {3} ∉ ball 3 1 {{0}} := by
  have hf : Family 3 1 {{0}} := by
    refine ⟨fun X hx => ?_,fun X hx Y hy _ => by simp at hx hy; rw [hx,hy]⟩
    rw [mem_singleton.mp hx]
    exact ⟨card_singleton _,by simp [Spaced],by simp⟩
  have he : facet {0} = {1,2} := by simp [facet,tile,up]
  have hm : Cap 3 1 {0} := by
    unfold Cap
    rw [he]
    decide
  refine ⟨hf,hm,?_⟩
  let I : Finset (Finset ℕ) := ideal 3 1 {{0}}
  have hi : Lower 3 1 I := ideal_lower _ _ _
  have h₀ : {0} ∈ layer I := by
    refine mem_layer.mpr ⟨hf.sub (mem_singleton_self _),fun h => ?_⟩
    obtain ⟨_,Y,hy,hle⟩ := mem_ideal.mp h
    rw [mem_singleton.mp hy] at hle
    exact below_pos hle rfl (mem_singleton_self _)
  obtain ⟨X,hx,hb⟩ := single hi (hf.nonempty (singleton_nonempty _))
  have hv := (facet_mem hi le_rfl (hf.tag _ (mem_singleton_self _))).mpr h₀
  rw [hb] at hv
  have hsub := (mem_simplex.mp hv).2
  have hfac := eq_of_subset_of_card_le hsub
    (by rw [facet_size hx,facet_size (hf.tag _ (mem_singleton_self _))])
  rw [hf.difference le_rfl,hb,← hfac,he]
  exact ⟨rfl,fun h => (by decide : 3 ∉ ({1,2} : Finset ℕ))
    (singleton_subset_iff.mp (mem_simplex.mp h).2)⟩

end TopComb.RelativeSqueezed
