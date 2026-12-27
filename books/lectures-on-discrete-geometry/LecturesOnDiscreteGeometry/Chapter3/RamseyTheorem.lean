module

public import Mathlib.Data.Finset.Preimage
public import TopComb.Por.Ramsey

/-!
# Chapter 3: Ramsey's theorem

J. Matoušek, *Lectures on Discrete Geometry*, Chapter 3, p. 29.
-/

public section

open Finset

namespace LecturesOnDiscreteGeometry

/-- **Ramsey's theorem** (p. 29). For all natural numbers `p`, `r` and `n` there is a number `N`
such that for every set `X` with at least `N` elements and every coloring of the `p`-element subsets
of `X` with `r` colors there is an `n`-element subset `Y` of `X` all of whose `p`-element subsets
have the same color. -/
theorem page_29_ramsey (p r n : ℕ) : ∃ N : ℕ, ∀ (X : Type*) [Fintype X], N ≤ Fintype.card X →
    ∀ c : {T : Finset X // #T = p} → Fin r, ∃ Y : Finset X, #Y = n ∧
      ∃ i : Fin r, ∀ T : {T : Finset X // #T = p}, T.1 ⊆ Y → c T = i := by
  classical
  obtain ⟨N, hN⟩ := TopComb.ramsey_finset p (Option (Fin r)) (max n p)
  refine ⟨N, fun X _ hX c => ?_⟩
  let e : X ↪ ℕ := (Fintype.equivFin X).toEmbedding.trans Fin.valEmbedding
  let χ : Finset ℕ → Option (Fin r) := fun S =>
    if h : ∃ T : {T : Finset X // #T = p}, T.1.map e = S then some (c h.choose) else none
  have hχ : ∀ T : {T : Finset X // #T = p}, χ (T.1.map e) = some (c T) := fun T => by
    have h : ∃ T' : {T : Finset X // #T = p}, T'.1.map e = T.1.map e := ⟨T, rfl⟩
    simp only [χ, h, dite_true]
    rw [Subtype.ext (map_injective e h.choose_spec)]
  obtain ⟨H, hH, hHn, i, hi⟩ := hN (univ.map e) (by simpa using hX) χ
  obtain ⟨Z, -, rfl⟩ := Finset.subset_map_iff.1 hH
  rw [card_map] at hHn
  obtain ⟨T, hTZ, hT⟩ := exists_subset_card_eq (hHn ▸ le_max_right n p)
  obtain ⟨Y, hYZ, hY⟩ := exists_subset_card_eq (hHn ▸ le_max_left n p)
  have key : ∀ S : {T : Finset X // #T = p}, S.1 ⊆ Z → some (c S) = i := fun S hS => by
    rw [← hχ, hi _ (map_subset_map.2 hS) (by rw [card_map, S.2])]
  exact ⟨Y, hY, c ⟨T, hT⟩, fun S hS => Option.some_injective _
    ((key S (hS.trans hYZ)).trans (key ⟨T, hT⟩ hTZ).symm)⟩

end LecturesOnDiscreteGeometry
