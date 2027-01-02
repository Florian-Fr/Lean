module

public import TopComb.Leray.ThetaNumber

@[expose] public section

/-!
# The theta-number and the links of the faces of a given size

The iterated form of the bound `θ(S) ≤ 1 + max θ(lk v)` for the theta-number of Bıyıkoğlu and Civan
(Lemma 5.6 of arXiv:2611.20820, S. Selvaraja, *Collapsibility of Vietoris–Rips complexes of
hypercube graphs in codimension two*).

* `TopComb.Leray.ThetaLE.of_forall_card_eq`: `θ(S)` is at most the maximum of the numbers
  `s + θ(lk σ)`, for the faces `σ` with `s` elements, and of the sizes of the faces with less than
  `s` elements whose link is a simplex.
* `TopComb.Leray.ThetaLE.of_deletionSequence`: `θ(S) ≤ d + 1` for a complex that is reduced to one
  with this property by deletions of vertices whose links have theta-number at most `d` (Lemma 2.3
  of arXiv:2611.20820).
-/

open Finset

namespace TopComb.Leray

variable {α : Type*} [DecidableEq α] {S : Set (Finset α)}

/-- The link of a face in the link of a vertex. -/
theorem link_singleton_link (S : Set (Finset α)) {v : α} {σ : Finset α} (hv : v ∉ σ) :
    link (link S {v}) σ = link S (insert v σ) := by
  ext s
  simp only [mem_link, disjoint_singleton_right, disjoint_insert_right, mem_union, not_or,
    union_singleton, union_insert]
  tauto

/-- **Iterated link bound** (Lemma 5.6 of arXiv:2611.20820). Let `S` be a finite complex. If
`#τ ≤ d` for all faces `τ` with less than `s` elements whose link is a simplex, and
`s + θ(lk σ) ≤ d` for all faces `σ` with `s` elements, then `θ(S) ≤ d`. -/
theorem ThetaLE.of_forall_card_eq (hS : IsLowerSet S) (hfin : S.Finite) (h0 : ∅ ∈ S) {s d : ℕ}
    (h1 : ∀ τ ∈ S, #τ < s → (∃ ρ : Finset α, Leray.link S τ = {σ | σ ⊆ ρ}) → #τ ≤ d)
    (h2 : ∀ σ ∈ S, #σ = s → ∃ k, s + k ≤ d ∧ ThetaLE k (Leray.link S σ)) : ThetaLE d S := by
  induction s generalizing S d with
  | zero =>
    obtain ⟨k, hk, h⟩ := h2 ∅ h0 card_empty
    rw [link_empty] at h
    exact h.mono (by omega)
  | succ s ih =>
    by_cases hv : ∃ v, {v} ∈ S
    · obtain ⟨v, hv⟩ := hv
      have hd : 1 ≤ d := by
        obtain ⟨τ, hvτ, hτ⟩ := hfin.exists_le_maximal hv
        have h3 : 1 ≤ #τ := card_pos.2 ⟨v, hvτ (mem_singleton_self v)⟩
        rcases lt_or_ge #τ (s + 1) with h4 | h4
        · refine h3.trans (h1 τ hτ.prop h4 ⟨∅, ?_⟩)
          ext ρ
          refine ⟨fun hρ => ?_, fun hρ => ?_⟩
          · have h5 : ρ ⊆ τ := subset_union_left.trans (hτ.le_of_ge hρ.2 subset_union_right)
            exact (disjoint_self_iff_empty ρ).1 (hρ.1.mono_right h5) ▸ Subset.rfl
          · obtain rfl : ρ = ∅ := subset_empty.1 hρ
            exact ⟨disjoint_empty_left _, by rw [empty_union]; exact hτ.prop⟩
        · obtain ⟨σ, hσ, hcard⟩ := exists_subset_card_eq h4
          obtain ⟨k, hk, -⟩ := h2 σ (hS hσ hτ.prop) hcard
          omega
      obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      refine thetaLE_of_forall_link hS hfin h0 fun u hu => ih (isLowerSet_link hS _)
        (hfin.subset fun ρ hρ => hS subset_union_left hρ.2) (empty_mem_link hu) ?_ ?_
      · rintro τ hτ hcard ⟨ρ, hρ⟩
        have hu' : u ∉ τ := disjoint_singleton_right.1 hτ.1
        have h3 := h1 (insert u τ) (by simpa using hτ.2)
          (by rw [card_insert_of_notMem hu']; omega)
          ⟨ρ, by rw [← link_singleton_link S hu', hρ]⟩
        rw [card_insert_of_notMem hu'] at h3
        omega
      · intro σ hσ hcard
        have hu' : u ∉ σ := disjoint_singleton_right.1 hσ.1
        obtain ⟨k, hk, h3⟩ := h2 (insert u σ) (by simpa using hσ.2)
          (by rw [card_insert_of_notMem hu', hcard])
        exact ⟨k, by omega, by rwa [link_singleton_link S hu']⟩
    · rw [eq_simplex_empty hS h0 (not_exists.1 hv)]
      exact .simplex _ _

/-- **Deletion of a sequence of vertices** (Lemma 2.3 of arXiv:2611.20820). Let `X₀, …, X_m` be
complexes such that `X_{i+1}` is the deletion of a vertex `vᵢ` of `Xᵢ`. If `θ(lk(Xᵢ, vᵢ)) ≤ d` for
all `i` and `θ(X_m) ≤ d + 1`, then `θ(X₀) ≤ d + 1`. -/
theorem ThetaLE.of_deletionSequence {m d : ℕ} {X : ℕ → Set (Finset α)} {v : ℕ → α}
    (hX : IsLowerSet (X 0)) (hv : ∀ i < m, {v i} ∈ X i)
    (hdel : ∀ i < m, X (i + 1) = Leray.vertexDeletion (X i) (v i))
    (hlk : ∀ i < m, ThetaLE d (Leray.link (X i) {v i})) (hm : ThetaLE (d + 1) (X m)) :
    ThetaLE (d + 1) (X 0) := by
  induction m generalizing X v with
  | zero => exact hm
  | succ m ih =>
    refine .of_vertex hX (hv 0 (by omega)) le_rfl ?_ (hlk 0 (by omega))
    rw [← hdel 0 (by omega)]
    refine ih (X := fun i => X (i + 1)) (v := fun i => v (i + 1)) ?_ (fun i hi => hv _ (by omega))
      (fun i hi => hdel _ (by omega)) (fun i hi => hlk _ (by omega)) hm
    simp only [zero_add]
    rw [show X 1 = X (0 + 1) from rfl, hdel 0 (by omega)]
    exact isLowerSet_vertexDeletion hX

end TopComb.Leray
