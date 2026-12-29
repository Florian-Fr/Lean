module

public import TopComb.HypergraphMatching.Exact

/-! # The size of a hypergraph and its matching number

Theorem 1.2 and Corollary 3.2 of arXiv:1107.5544, deduced from
the corresponding colored statements by using a constant family.
-/

@[expose] public section
namespace TopComb.HypergraphMatching

open Finset

variable {α ι : Type*} [DecidableEq α] {V S : Finset α}
  {I : Finset ι} {G : Finset (Finset α)} {k t : ℕ}

theorem matching_of_constant (hk : 1 ≤ k) (hu : Uniform V k G)
    (h : Rainbow I (fun _ => G)) :
    ∃ E ⊆ G, #E = #I ∧ (E : Set (Finset α)).Pairwise Disjoint := by
  obtain ⟨f,hf,hd⟩ := h
  have hi : Set.InjOn f I := by
    intro i hi j hj he
    by_contra hn
    have hn' := hd hi hj hn
    change Disjoint (f i) (f j) at hn'
    rw [← he,disjoint_self] at hn'
    have hc := (hu _ (hf i hi)).2
    change f i = ∅ at hn'
    rw [hn',card_empty] at hc
    omega
  refine ⟨I.image f,image_subset_iff.mpr hf,card_image_iff.mpr hi,?_⟩
  intro e he d hd' hne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hd'
  exact hd hi hj (fun he => hne (congrArg f he))

/-- Corollary 3.2 of arXiv:1107.5544. The vertices of `S` have high degree. -/
theorem matching_of_degrees (hk : 1 ≤ k) (hn : k * #S ≤ #V)
    (hu : Uniform V k G) (hs : S ⊆ V)
    (hd : ∀ x ∈ S, 2 * (#S-1) * (#V-2).choose (k-2) < #(link x G)) :
    ∃ E ⊆ G, #E = #S ∧ (E : Set (Finset α)).Pairwise Disjoint :=
  matching_of_constant hk hu (rainbow_of_degrees (v := id) hk hn
    (fun _ _ => hu) (fun _ h => hs h) Function.injective_id.injOn hd)

/-- Theorem 1.2 of arXiv:1107.5544. For `3 k² t < n`, a `k`-uniform
hypergraph on `n` vertices with no `t` mutually disjoint edges has
at most `C(n,k) - C(n-t+1,k)` edges. -/
theorem edge_bound (hk : 1 ≤ k) (hn : 3 * k^2 * t < #V)
    (hu : Uniform V k G)
    (h : ¬ ∃ E ⊆ G, #E = t ∧ (E : Set (Finset α)).Pairwise Disjoint) :
    #G ≤ (#V).choose k - (#V-(t-1)).choose k := by
  by_contra! hf
  have ht : #(univ : Finset (Fin t)) = t := by simp
  have hr : Rainbow (univ : Finset (Fin t)) (fun _ => G) :=
    rainbow hk (by rwa [ht]) (fun _ _ => hu) (fun _ _ => by rwa [ht])
  exact h (by simpa using matching_of_constant hk hu hr)

end TopComb.HypergraphMatching
