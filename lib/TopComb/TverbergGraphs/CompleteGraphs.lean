module

public import TopComb.Combinatorics.Chessboard.Connectivity
public import TopComb.TverbergGraphs.ConnectivityLemmas
public import TopComb.TverbergGraphs.Criterion

/-!
# Complexes of partial proper list colorings of complete graphs

Let the colors be partitioned into parts with `b ≥ 1` elements, and let the lists of the vertices of
the complete graph `K_ℓ` be nonempty unions of parts. The complex of partial proper list colorings
is homologically `(ν(ℓ, b) - 2)`-connected, where `ν(ℓ, b) = min {ℓ, b, ⌊(ℓ + b + 1)/3⌋}` is the
number `TopComb.Chessboard.connBound ℓ b`. If all lists are equal to one part, the complex is a
chessboard complex, and the statement is the theorem of A. Björner, L. Lovász, S. T. Vrećica and R.
T. Živaljević.

* `TopComb.TverbergGraphs.connBound_add_le`: the function `ν` is subadditive in `ℓ ≥ 1`;
* `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_const`: equal lists;
* `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_top`: **Proposition 3.6 of
  arXiv:2611.41670**.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Chessboard

namespace TopComb.TverbergGraphs

/-! ### The numbers `ν(ℓ, b)` -/

/-- The inequality `ν(ℓ₁ + ℓ₂, b) ≤ ν(ℓ₁, b) + ν(ℓ₂, b)` for `ℓ₁, ℓ₂ ≥ 1` in the proof of
Proposition 3.6 of arXiv:2611.41670. -/
theorem connBound_add_le {ℓ₁ ℓ₂ b : ℕ} (h₁ : 1 ≤ ℓ₁) (h₂ : 1 ≤ ℓ₂) :
    connBound (ℓ₁ + ℓ₂) b ≤ connBound ℓ₁ b + connBound ℓ₂ b := by
  unfold connBound
  omega

theorem connBound_sub_one_le (ℓ b : ℕ) : connBound ℓ b - 1 ≤ connBound (ℓ - 1) b := by
  unfold connBound
  omega

/-- The equality `ν(ℓ, b) = ℓ` for `b ≥ 2ℓ - 1`. -/
theorem connBound_eq_left {ℓ b : ℕ} (h : 2 * ℓ ≤ b + 1) : connBound ℓ b = ℓ := by
  unfold connBound
  omega

/-! ### Complete graphs -/

variable {Y κ : Type} [DecidableEq Y] [DecidableEq κ] {F : SimpleGraph Y} {R : Type*} [CommRing R]

/-- **Equal lists.** If the vertices in `s` are pairwise adjacent and have the same list `P`, the
complex is a chessboard complex. -/
theorem isAcyclicBelow_listColoringComplex_const {s : Finset Y} (P : Finset κ) {L : Y → Finset κ}
    (hL : ∀ y ∈ s, L y = P) (hL' : ∀ y ∉ s, L y = ∅)
    (hF : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → F.Adj x y) :
    IsAcyclicBelow R (listColoringComplex F L) (connBound #s #P) := by
  have hmem (y : Y) (c : κ) : c ∈ L y ↔ y ∈ s ∧ c ∈ P := by
    by_cases hy : y ∈ s
    · rw [hL y hy, and_iff_right hy]
    · rw [hL' y hy]
      simp [hy]
  have h : listColoringComplex F L = rookPre (Equiv.sigmaEquivProd Y κ) s P := by
    refine SetLike.ext fun σ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun v hv => (hmem _ _).1 (h1 v hv), fun v hv w hw h => h2 v hv w hw h,
        fun v hv w hw h => ?_⟩
      by_contra hvw
      exact h3 v hv w hw (hF _ ((hmem _ _).1 (h1 v hv)).1 _ ((hmem _ _).1 (h1 w hw)).1
        fun h' => hvw (h2 v hv w hw h')) h
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun v hv => (hmem _ _).2 (h1 v hv), fun v hv w hw h => h2 hv hw h,
        fun v hv w hw h h' => h.ne (congrArg Sigma.fst (h3 hv hw h'))⟩
  rcases Nat.eq_zero_or_pos (connBound #s #P) with h0 | h0
  · rw [h0]
    exact isAcyclicBelow_zero
  · rw [h]
    have := isAcyclicBelow_of_isConnBelow (R := R)
      (isConnBelow_poly_rookPre (e := Equiv.sigmaEquivProd Y κ) ⊤ s P (fun σ hσ => hσ.1) h0)
    rwa [Nat.sub_add_cancel h0] at this

variable [Fintype κ] {ι : Type*} [DecidableEq ι] {π : κ → ι} {b : ℕ}

/-- **Proposition 3.6 of arXiv:2611.41670** for the vertices in a finite set `s` of pairwise
adjacent vertices, where the vertices outside `s` have empty lists. -/
theorem isAcyclicBelow_listColoringComplex_of_clique (hπ : ∀ c, #{c' | π c' = π c} = b) :
    ∀ (k : ℕ) (s : Finset Y) (L : Y → Finset κ), ∑ y ∈ s, #(L y) ≤ k →
      (∀ y ∈ s, (L y).Nonempty) → (∀ y ∈ s, IsUnionOfParts π (L y)) → (∀ y ∉ s, L y = ∅) →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → F.Adj x y) →
        IsAcyclicBelow R (listColoringComplex F L) (connBound #s b) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s L hk hne hL hL' hF
  -- the case of a smaller sum
  have hrec (s' : Finset Y) (L' : Y → Finset κ) (hs : s' ⊆ s)
      (hlt : ∑ y ∈ s', #(L' y) < ∑ y ∈ s, #(L y)) (h1 : ∀ y ∈ s', (L' y).Nonempty)
      (h2 : ∀ y ∈ s', IsUnionOfParts π (L' y)) (h3 : ∀ y ∉ s', L' y = ∅) :
      IsAcyclicBelow R (listColoringComplex F L') (connBound #s' b) :=
    ih _ (hlt.trans_le hk) s' L' le_rfl h1 h2 h3 fun x hx y hy => hF x (hs hx) y (hs hy)
  rcases s.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact isAcyclicBelow_zero.mono (by simp [connBound])
  by_cases hsingle : ∀ u ∈ s, ∀ c ∈ L u, L u = ({c' | π c' = π c} : Finset κ)
  · -- every list is a single part
    obtain ⟨c₀, hc₀⟩ := hne u₀ hu₀
    have hcard : #(L u₀) = b := by rw [hsingle u₀ hu₀ c₀ hc₀, hπ]
    by_cases hall : ∀ y ∈ s, L y = L u₀
    · rw [← hcard]
      exact isAcyclicBelow_listColoringComplex_const _ hall hL' hF
    · push Not at hall
      obtain ⟨y₁, hy₁, hy₁'⟩ := hall
      let P : Set Y := {y | L y = L u₀}
      have : DecidablePred (· ∈ P) := fun y => decEq (L y) (L u₀)
      have hu₀P : u₀ ∈ s.filter (· ∈ P) := mem_filter.2 ⟨hu₀, rfl⟩
      have hy₁P : y₁ ∈ s.filter (· ∉ P) := mem_filter.2 ⟨hy₁, hy₁'⟩
      have hadd := sum_filter_add_sum_filter_not s (· ∈ P) fun y => #(L y)
      have hpos₁ : 0 < ∑ y ∈ s.filter (· ∈ P), #(L y) :=
        sum_pos' (fun _ _ => Nat.zero_le _) ⟨u₀, hu₀P, card_pos.2 (hne u₀ hu₀)⟩
      have hpos₂ : 0 < ∑ y ∈ s.filter (· ∉ P), #(L y) :=
        sum_pos' (fun _ _ => Nat.zero_le _) ⟨y₁, hy₁P, card_pos.2 (hne y₁ hy₁)⟩
      have h1 : IsAcyclicBelow R (listColoringComplex F fun w => if w ∈ P then L w else ∅)
          (connBound #(s.filter (· ∈ P)) b) := by
        refine hrec _ _ (filter_subset _ _) ?_ (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_
        · rw [sum_congr rfl fun y hy => by rw [ite_eq_left (mem_filter.1 hy).2]]
          omega
        · rw [ite_eq_left (mem_filter.1 hy).2]
          exact hne y (mem_filter.1 hy).1
        · rw [ite_eq_left (mem_filter.1 hy).2]
          exact hL y (mem_filter.1 hy).1
        · split_ifs with h
          · exact hL' y fun hys => hy (mem_filter.2 ⟨hys, h⟩)
          · rfl
      have h2 : IsAcyclicBelow R (listColoringComplex F fun w => if w ∈ P then ∅ else L w)
          (connBound #(s.filter (· ∉ P)) b) := by
        refine hrec _ _ (filter_subset _ _) ?_ (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_
        · rw [sum_congr rfl fun y hy => by rw [ite_eq_right (mem_filter.1 hy).2]]
          omega
        · rw [ite_eq_right (mem_filter.1 hy).2]
          exact hne y (mem_filter.1 hy).1
        · rw [ite_eq_right (mem_filter.1 hy).2]
          exact hL y (mem_filter.1 hy).1
        · split_ifs with h
          · rfl
          · exact hL' y fun hys => hy (mem_filter.2 ⟨hys, h⟩)
      refine (isAcyclicBelow_listColoringComplex_of_disjoint (P := P) (fun x hx y hy _ => ?_)
        h1 h2).mono ?_
      · -- different parts are disjoint
        refine disjoint_left.2 fun c hcx hcy => hy ?_
        have hys : y ∈ s := by
          by_contra h
          rw [hL' y h] at hcy
          exact notMem_empty _ hcy
        have hxs : x ∈ s := by
          by_contra h
          rw [hL' x h] at hcx
          exact notMem_empty _ hcx
        exact (hsingle y hys c hcy).trans ((hsingle x hxs c hcx).symm.trans hx)
      · rw [← card_filter_add_card_filter_not (s := s) (· ∈ P)]
        exact connBound_add_le (card_pos.2 ⟨u₀, hu₀P⟩) (card_pos.2 ⟨y₁, hy₁P⟩)
  · -- the list of `u` contains several parts
    push Not at hsingle
    obtain ⟨u, hu, c, hc, hLu⟩ := hsingle
    have hpart (c' : κ) (hc' : c' ∈ L u) (hne' : ∃ x ∈ L u, π x ≠ π c') :
        #{x ∈ L u | π x = π c'} < #(L u) := by
      obtain ⟨x, hx, hx'⟩ := hne'
      exact card_lt_card (filter_ssubset.2 ⟨x, hx, hx'⟩)
    obtain ⟨c₁, hc₁, hc₁'⟩ : ∃ x ∈ L u, π x ≠ π c := by
      by_contra! hno
      exact hLu (Subset.antisymm (fun x hx => by simpa using hno x hx) fun x hx =>
        hL u hu c x (mem_filter.1 hx).2.symm hc)
    have hsum (L' : Y → Finset κ) (h : ∀ y ≠ u, L' y = L y) (h' : #(L' u) < #(L u)) :
        ∑ y ∈ s, #(L' y) < ∑ y ∈ s, #(L y) :=
      sum_lt_sum (fun y _ => by
        by_cases hy : y = u
        · exact hy ▸ h'.le
        · rw [h y hy]) ⟨u, hu, h'⟩
    refine isAcyclicBelow_listColoringComplex_of_partition (u := u) (J := (L u).image π)
      (S := fun j => {x ∈ L u | π x = j}) ((hne u hu).image π) ?_ ?_ (fun j hj => ?_) ?_
    · ext x
      simp only [mem_biUnion, mem_image, mem_filter]
      exact ⟨fun hx => ⟨π x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
    · intro j _ j' _ hjj'
      exact disjoint_left.2 fun x hx hx' =>
        hjj' ((mem_filter.1 hx).2.symm.trans (mem_filter.1 hx').2)
    · obtain ⟨c', hc', rfl⟩ := mem_image.1 hj
      have hne' : ∃ x ∈ L u, π x ≠ π c' := by
        by_cases h : π c = π c'
        · exact ⟨c₁, hc₁, h ▸ hc₁'⟩
        · exact ⟨c, hc, h⟩
      refine hrec s _ subset_rfl (hsum _ (fun y hy => Function.update_of_ne hy ..) (by
        rw [Function.update_self]; exact hpart c' hc' hne')) (fun y hy => ?_) (fun y hy => ?_)
        fun y hy => ?_
      · by_cases hyu : y = u
        · rw [hyu, Function.update_self]
          exact ⟨c', mem_filter.2 ⟨hc', rfl⟩⟩
        · rw [Function.update_of_ne hyu]
          exact hne y hy
      · by_cases hyu : y = u
        · rw [hyu, Function.update_self]
          intro x x' hxx' hx
          obtain ⟨hx, hxc⟩ := mem_filter.1 hx
          exact mem_filter.2 ⟨hL u hu x x' hxx' hx, hxx'.symm.trans hxc⟩
        · rw [Function.update_of_ne hyu]
          exact hL y hy
      · rw [Function.update_of_ne fun h : y = u => hy (h ▸ hu)]
        exact hL' y hy
    · have h1 : ∑ y ∈ s.erase u, #(Function.update L u ∅ y) < ∑ y ∈ s, #(L y) := by
        rw [← add_sum_erase _ _ hu, sum_congr rfl fun y hy => by
          rw [Function.update_of_ne (ne_of_mem_erase hy)]]
        have := card_pos.2 (hne u hu)
        omega
      refine (hrec (s.erase u) _ (erase_subset _ _) h1 (fun y hy => ?_) (fun y hy => ?_)
        fun y hy => ?_).mono ?_
      · rw [Function.update_of_ne (ne_of_mem_erase hy)]
        exact hne y (mem_of_mem_erase hy)
      · rw [Function.update_of_ne (ne_of_mem_erase hy)]
        exact hL y (mem_of_mem_erase hy)
      · by_cases hyu : y = u
        · rw [hyu, Function.update_self]
        · rw [Function.update_of_ne hyu]
          exact hL' y fun h => hy (mem_erase.2 ⟨hyu, h⟩)
      · rw [card_erase_of_mem hu]
        exact connBound_sub_one_le _ _

/-- **Proposition 3.6 of arXiv:2611.41670.** Let the finite set of colors be partitioned into parts
with `b` elements, and let the lists of the vertices of the complete graph `K_ℓ` be nonempty unions
of parts. Then the complex of partial proper list colorings is homologically `(ν(ℓ, b) -
2)`-connected, `ν(ℓ, b) = min {ℓ, b, ⌊(ℓ + b + 1)/3⌋}`. -/
theorem isAcyclicBelow_listColoringComplex_top [Fintype Y] (hπ : ∀ c, #{c' | π c' = π c} = b)
    {L : Y → Finset κ} (hne : ∀ y, (L y).Nonempty) (hL : ∀ y, IsUnionOfParts π (L y)) :
    IsAcyclicBelow R (listColoringComplex (⊤ : SimpleGraph Y) L)
      (connBound (Fintype.card Y) b) := by
  rw [← card_univ]
  exact isAcyclicBelow_listColoringComplex_of_clique hπ _ univ L le_rfl (fun y _ => hne y)
    (fun y _ => hL y) (fun y hy => absurd (mem_univ y) hy) fun _ _ _ _ h => h

end TopComb.TverbergGraphs
