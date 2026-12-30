module

public import TopComb.DiscreteBoxes.Chains

/-!
# Quantitative colorful Helly theorems for boxes

For each of the `2d` directions in turn, choose a box with the strongest condition in
that direction among the unused colors. The intersection of the chosen transversal is
contained in every box of the last color. This proves Theorems 1.2 and 2.8 of
T. Edwards and P. Soberón, *Extensions of discrete Helly theorems for boxes*,
arXiv:2404.14308, for arbitrary point sets.
-/

@[expose] public section

open Finset

namespace TopComb.DiscreteBoxes

section Chains

variable {C D X : Type*} {V : C → Type*} [∀ c, Finite (V c)] [∀ c, Nonempty (V c)]
    [Fintype C] {B : (Σ c, V c) → Set X}

/-- For a nonempty set of directions and at least as many available colors, the chosen
intersection satisfies the conditions of one whole color in the given directions. -/
private theorem select_directions (A : ChainPresentation B D) (I : Finset D)
    (K : Finset C) (hne : I.Nonempty) (h : #I ≤ #K) :
    ∃ c ∈ K, ∃ f : ∀ i, V i, ∀ x, (∀ i ∈ K, x ∈ B ⟨i, f i⟩) →
      ∀ v : V c, ∀ j ∈ I, x ∈ A.U j ⟨c, v⟩ := by
  classical
  induction I using Finset.induction_on generalizing K with
  | empty => simp at hne
  | @insert j I hj ih =>
    rw [card_insert_of_notMem hj] at h
    obtain ⟨a, ha⟩ := card_pos.1 (show 0 < #K by omega)
    let := Fintype.ofFinite (Σ c, V c)
    let T : Finset (Σ c, V c) := {p | p.1 ∈ K}
    have hT : T.Nonempty := ⟨⟨a, Classical.arbitrary (V a)⟩, mem_filter.2 ⟨mem_univ _, ha⟩⟩
    obtain ⟨⟨b, w⟩, hb, hmin⟩ := A.exists_least j hT
    have hbK : b ∈ K := (mem_filter.1 hb).2
    -- Reserve color b for direction j and select the other colors recursively.
    have hrest : ∃ c ∈ K, ∃ f : ∀ i, V i, ∀ x, (∀ i ∈ K.erase b, x ∈ B ⟨i, f i⟩) →
        ∀ v : V c, ∀ k ∈ I, x ∈ A.U k ⟨c, v⟩ := by
      rcases I.eq_empty_or_nonempty with rfl | hI
      · exact ⟨b, hbK, fun i => Classical.arbitrary (V i), fun _ _ _ _ hk =>
          (notMem_empty _ hk).elim⟩
      · obtain ⟨c, hc, f, hf⟩ := ih (K.erase b) hI (by rw [card_erase_of_mem hbK]; omega)
        exact ⟨c, (mem_erase.1 hc).2, f, hf⟩
    obtain ⟨c, hc, f, hf⟩ := hrest
    refine ⟨c, hc, Function.update f b w, fun x hx v k hk => ?_⟩
    rcases mem_insert.1 hk with rfl | hk
    · have hw : x ∈ B ⟨b, w⟩ := by simpa using hx b hbK
      exact hmin ⟨c, v⟩ (mem_filter.2 ⟨mem_univ _, hc⟩) ((A.mem_iff _ _).1 hw _)
    · refine hf x (fun i hi => ?_) v k hk
      obtain ⟨hib, hiK⟩ := mem_erase.1 hi
      simpa [Function.update_of_ne hib] using hx i hiK

/-- For intersections of `k ≥ 1` chains, some transversal of at least `k` colors has
intersection contained in the intersection of a whole color. -/
theorem ChainPresentation.exists_transversal_subset [Fintype D] [Nonempty D]
    (A : ChainPresentation B D) (h : Fintype.card D ≤ Fintype.card C) :
    ∃ c : C, ∃ f : ∀ i, V i, (⋂ i, B ⟨i, f i⟩) ⊆ ⋂ v, B ⟨c, v⟩ := by
  obtain ⟨c, -, f, hf⟩ := select_directions A univ univ univ_nonempty (by simpa)
  refine ⟨c, f, fun x hx => Set.mem_iInter.2 fun v => (A.mem_iff _ _).2 fun j => ?_⟩
  exact hf x (fun i _ => Set.mem_iInter.1 hx i) v j (mem_univ _)

end Chains

section Boxes

variable {d : ℕ} {V : Fin (2 * d) → Type*} [∀ c, Finite (V c)] [∀ c, Nonempty (V c)]
    {B : ∀ i, V i → Set (Fin d → ℝ)}

/-- A transversal whose intersection lies in every box of one color, in the setting of
Theorem 1.2 of arXiv:2404.14308. -/
theorem exists_transversal_subset (hd : 0 < d) (hB : ∀ i v, Piercing.IsIntervalProduct (B i v)) :
    ∃ c, ∃ f : ∀ i, V i, (⋂ i, B i (f i)) ⊆ ⋂ v, B c v := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨A⟩ := nonempty_chainPresentation_of_isIntervalProduct
    (B := fun p : Σ c, V c => B p.1 p.2) (fun p => hB p.1 p.2)
  exact A.exists_transversal_subset (by simp)

/-- **Very colorful Halman**, Theorem 2.8 of arXiv:2404.14308. A single color satisfies
all the point quotas, for any collection of point sets. -/
theorem veryColorfulHalman (hd : 0 < d) (hB : ∀ i v, Piercing.IsIntervalProduct (B i v))
    {J : Type*} (S : J → Set (Fin d → ℝ)) (n : J → ℕ)
    (h : ∀ f : ∀ i, V i, ∀ j, n j ≤ (S j ∩ ⋂ i, B i (f i)).encard) :
    ∃ c, ∀ j, n j ≤ (S j ∩ ⋂ v, B c v).encard := by
  obtain ⟨c, f, hf⟩ := exists_transversal_subset hd hB
  exact ⟨c, fun j => (h f j).trans (Set.encard_mono (Set.inter_subset_inter_right _ hf))⟩

/-- **Quantitative colorful Halman**, Theorem 1.2 of arXiv:2404.14308.
If every transversal of `2d` nonempty finite families of boxes contains at least `n`
points of `S` in its intersection, one color does too. -/
theorem colorfulHalman (hd : 0 < d) (hB : ∀ i v, Piercing.IsIntervalProduct (B i v))
    (S : Set (Fin d → ℝ)) (n : ℕ)
    (h : ∀ f : ∀ i, V i, n ≤ (S ∩ ⋂ i, B i (f i)).encard) :
    ∃ c, n ≤ (S ∩ ⋂ v, B c v).encard := by
  obtain ⟨c, f, hf⟩ := exists_transversal_subset hd hB
  exact ⟨c, (h f).trans (Set.encard_mono (Set.inter_subset_inter_right _ hf))⟩

end Boxes

end TopComb.DiscreteBoxes
