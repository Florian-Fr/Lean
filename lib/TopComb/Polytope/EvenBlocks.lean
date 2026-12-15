module

public import TopComb.Polytope.Cyclic

/-!
# Even block sets on a cycle

A vertex set `σ ⊆ ℤ/n` (`Fin n` with its cyclic addition) is an *even block set with `d` blocks*
(`IsEvenBlockSet d σ`) when it is a disjoint union of `d` sets `{i, i + 1}` of cyclically
consecutive vertices. In even dimension `2d` these are the facets of the cyclic polytope
`C_{2d}(n)` (Gale's evenness condition in cyclic form, Section 5 of arXiv:1410.4336).

* `IsEvenBlockSet.card`: an even block set with `d` blocks has `2d` elements;
* `exists_dominoes`: on the path `0, 1, …, L - 1` with `2d ≤ L`, a set without `d + 1` pairwise
  nonadjacent elements is covered by `d` disjoint dominoes `{x, x + 1}`;
* `exists_isEvenBlockSet_superset_iff`: for `2d + 1 ≤ n`, a set of vertices of the cycle lies in
  an even block set with `d` blocks iff it is proper and has no `2`-stable `(d + 1)`-subset;
* `mem_boundaryCx_cyclicPts_iff_stable`: the faces of `C_{2d}(N + 1)` are the proper nonempty
  vertex sets without `2`-stable `(d + 1)`-subsets;
* `mem_boundaryCx_cyclicPts_iff_evenBlock`: the faces of `C_{2d}(N + 1)` are the nonempty subsets
  of even block sets with `d` blocks.
-/

@[expose] public section

open Finset Fin.NatCast

namespace TopComb.Polytope

/-- `σ` is a disjoint union of `d` blocks `{i, i + 1}` of cyclically consecutive vertices of
`ℤ/n`: the set `s` of first elements of the blocks has `d` elements, no two of them consecutive. -/
def IsEvenBlockSet {n : ℕ} [NeZero n] (d : ℕ) (σ : Finset (Fin n)) : Prop :=
  ∃ s : Finset (Fin n), s.card = d ∧ (∀ i ∈ s, i + 1 ∉ s) ∧ σ = s ∪ s.image (· + 1)

/-- An even block set with `d` blocks has `2d` elements. -/
theorem IsEvenBlockSet.card {n d : ℕ} [NeZero n] {σ : Finset (Fin n)}
    (h : IsEvenBlockSet d σ) : σ.card = 2 * d := by
  obtain ⟨s, hs, hcons, rfl⟩ := h
  have hdisj : Disjoint s (s.image (· + 1)) := by
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv'
    exact hcons u hu hv
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_left_injective 1), hs]
  ring

/-- **Dominoes on a path.** On the path `0, 1, …, L - 1` with `2d ≤ L`, a set `S` without
`d + 1` pairwise nonadjacent elements is covered by `d` disjoint dominoes `{x, x + 1}`. -/
theorem exists_dominoes {L d : ℕ} {S : Finset ℕ} (hS : S ⊆ range L)
    (hst : ∀ T ⊆ S, (∀ x ∈ T, x + 1 ∉ T) → T.card ≤ d) (hL : 2 * d ≤ L) :
    ∃ D : Finset ℕ, D.card = d ∧ (∀ x ∈ D, x + 1 < L) ∧ (∀ x ∈ D, x + 1 ∉ D) ∧
      S ⊆ D ∪ D.image (· + 1) := by
  induction L using Nat.strong_induction_on generalizing d S with
  | _ L ih =>
  rcases L with _ | L
  · obtain rfl : d = 0 := by omega
    refine ⟨∅, rfl, by simp, by simp, fun x hx => ?_⟩
    simpa using hS hx
  by_cases hLS : L ∈ S
  · have hd : 1 ≤ d := by simpa using hst {L} (by simpa using hLS) (by simp)
    obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have hsub : S.filter (· < L) ⊆ range L := fun x hx => mem_range.mpr (mem_filter.mp hx).2
    have hst' : ∀ T ⊆ S.filter (· < L), (∀ x ∈ T, x + 1 ∉ T) → T.card ≤ d - 1 := by
      intro T hT hTst
      have hTlt : ∀ y ∈ T, y < L := fun y hy => (mem_filter.mp (hT hy)).2
      have hnot : L + 1 ∉ T := fun h => by have := hTlt _ h; omega
      have := hst (insert (L + 1) T) (insert_subset hLS (hT.trans (filter_subset _ _))) (by
        intro x hx hx1
        rcases mem_insert.mp hx with rfl | hx
        · rcases mem_insert.mp hx1 with h | h
          · omega
          · have := hTlt _ h; omega
        · rcases mem_insert.mp hx1 with h | h
          · have := hTlt x hx; omega
          · exact hTst x hx h)
      rw [card_insert_of_notMem hnot] at this
      omega
    obtain ⟨D, hDc, hDlt, hDcons, hDS⟩ := ih L (by omega) hsub hst' (by omega)
    refine ⟨insert L D, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem (fun h => by have := hDlt L h; omega), hDc]
      omega
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · omega
      · have := hDlt x hx; omega
    · intro x hx hx1
      rcases mem_insert.mp hx with rfl | hx
      · rcases mem_insert.mp hx1 with h | h
        · omega
        · have := hDlt _ h; omega
      · rcases mem_insert.mp hx1 with h | h
        · have := hDlt x hx; omega
        · exact hDcons x hx h
    · intro x hx
      simp only [mem_union, mem_insert, mem_image]
      by_cases hxL : x < L
      · rcases mem_union.mp (hDS (mem_filter.mpr ⟨hx, hxL⟩)) with h | h
        · exact Or.inl (Or.inr h)
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
          exact Or.inr ⟨y, Or.inr hy, rfl⟩
      · have := mem_range.mp (hS hx)
        rcases (show x = L ∨ x = L + 1 by omega) with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨L, Or.inl rfl, h.symm⟩
  · have hS' : S ⊆ range L := fun x hx => by
      have := mem_range.mp (hS hx)
      exact mem_range.mpr (lt_of_le_of_ne (by omega) fun h => hLS (h ▸ hx))
    by_cases h2 : 2 * d ≤ L
    · obtain ⟨D, h1, h2, h3, h4⟩ := ih L (by omega) hS' hst h2
      exact ⟨D, h1, fun x hx => by have := h2 x hx; omega, h3, h4⟩
    · refine ⟨(range d).image (2 * ·), ?_, ?_, ?_, ?_⟩
      · rw [card_image_of_injective _ (mul_right_injective₀ two_ne_zero), card_range]
      · simp only [mem_image, mem_range]
        rintro _ ⟨k, hk, rfl⟩
        omega
      · simp only [mem_image, mem_range]
        rintro _ ⟨k, -, rfl⟩ ⟨j, -, h⟩
        omega
      · intro x hx
        have := mem_range.mp (hS' hx)
        simp only [mem_union, mem_image, mem_range]
        rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
        · exact Or.inl ⟨k, by omega, rfl⟩
        · exact Or.inr ⟨2 * k, ⟨k, by omega, rfl⟩, rfl⟩

/-- **Even block sets on a cycle.** For `2d + 1 ≤ n`, a set of vertices of the cycle `ℤ/n` lies
in an even block set with `d` blocks iff it is proper and has no `2`-stable `(d + 1)`-subset.
Cutting the cycle at a vertex outside the set reduces the converse to `exists_dominoes`. -/
theorem exists_isEvenBlockSet_superset_iff {n d : ℕ} [NeZero n] (hn : 2 * d + 1 ≤ n)
    {σ : Finset (Fin n)} :
    (∃ τ, IsEvenBlockSet d τ ∧ σ ⊆ τ) ↔
      σ ≠ Finset.univ ∧ ∀ ρ ⊆ σ, IsStable 2 ρ → ρ.card ≤ d := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  constructor
  · rintro ⟨τ, hτ, hστ⟩
    have hcard := hτ.card
    obtain ⟨s, hs, hcons, rfl⟩ := hτ
    refine ⟨fun h => ?_, fun ρ hρ hρst => ?_⟩
    · have := card_le_card (h ▸ hστ)
      rw [card_univ, Fintype.card_fin, hcard] at this
      omega
    · let g : Fin (N + 1) → Fin (N + 1) := fun x => if x ∈ s then x else x - 1
      have hmaps : ∀ x ∈ ρ, g x ∈ s := by
        intro x hx
        simp only [g]
        split_ifs with hxs
        · exact hxs
        · rcases mem_union.mp (hστ (hρ hx)) with h | h
          · exact absurd h hxs
          · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
            rwa [add_sub_cancel_right]
      have hinj : Set.InjOn g ρ := by
        intro x hx y hy hxy
        by_contra hne
        rcases Nat.eq_zero_or_pos N with rfl | h1
        · exact hne (Fin.ext (by have := x.isLt; have := y.isLt; omega))
        have hst := (isStable_two_iff h1).mp hρst
        simp only [g] at hxy
        split_ifs at hxy with hxs hys hys
        · exact hne hxy
        · exact hst x hx (by rw [hxy, sub_add_cancel]; exact hy)
        · exact hst y hy (by rw [← hxy, sub_add_cancel]; exact hx)
        · exact hne (sub_left_injective hxy)
      exact (card_le_card_of_injOn g hmaps hinj).trans hs.le
  · rintro ⟨hnu, hst⟩
    obtain ⟨a, ha⟩ : ∃ a, a ∉ σ := by
      by_contra h
      push Not at h
      exact hnu (eq_univ_of_forall h)
    -- the path `a + 1, a + 2, …, a + N` of the cycle with the vertex `a` removed
    let f : ℕ → Fin (N + 1) := fun k => a + 1 + (k : Fin (N + 1))
    have hfinj : Set.InjOn f (range (N + 1)) := by
      intro x hx y hy hxy
      have h := congrArg Fin.val (add_left_cancel hxy)
      rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hx),
        Nat.mod_eq_of_lt (mem_range.mp hy)] at h
    have hfsucc : ∀ k : ℕ, f k + 1 = f (k + 1) := fun k => by
      simp only [f]
      rw [Nat.cast_succ, add_assoc (a + 1)]
    have hfN : f N = a := by
      simp only [f]
      rw [add_assoc, add_comm 1, Fin.natCast_eq_last, Fin.last_add_one, add_zero]
    have hmem : ∀ {k : ℕ}, k < N + 1 → k ∈ (range (N + 1) : Set ℕ) := fun h => by
      simpa using h
    set S := (range N).filter (fun k => f k ∈ σ) with hS
    have hstS : ∀ T ⊆ S, (∀ x ∈ T, x + 1 ∉ T) → T.card ≤ d := by
      intro T hT hTst
      have hTN : ∀ x ∈ T, x < N := fun x hx => mem_range.mp (mem_filter.mp (hT hx)).1
      have hρ : IsStable 2 (T.image f) := by
        rcases Nat.eq_zero_or_pos N with rfl | h1
        · intro i _ j _ hij
          exact absurd (Fin.ext (by have := i.isLt; have := j.isLt; omega)) hij
        rw [isStable_two_iff h1]
        intro i hi hi1
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
        obtain ⟨y, hy, hxy⟩ := mem_image.mp hi1
        rw [hfsucc] at hxy
        have := hfinj (hmem (by have := hTN y hy; omega)) (hmem (by have := hTN x hx; omega))
          hxy
        exact hTst x hx (this ▸ hy)
      have := hst _ (fun v hv => by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
        exact (mem_filter.mp (hT hx)).2) hρ
      rwa [card_image_of_injOn (hfinj.mono fun x hx => hmem (by have := hTN x hx; omega))]
        at this
    obtain ⟨D, hDc, hDlt, hDcons, hDS⟩ := exists_dominoes (filter_subset _ _) hstS (by omega)
    refine ⟨D.image f ∪ (D.image f).image (· + 1), ⟨D.image f, ?_, ?_, rfl⟩, ?_⟩
    · rw [card_image_of_injOn (hfinj.mono fun x hx => hmem (by have := hDlt x hx; omega)), hDc]
    · intro i hi hi1
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      obtain ⟨y, hy, hxy⟩ := mem_image.mp hi1
      rw [hfsucc] at hxy
      have := hfinj (hmem (by have := hDlt y hy; omega)) (hmem (by have := hDlt x hx; omega))
        hxy
      exact hDcons x hx (this ▸ hy)
    · intro v hv
      have hfk : f (v - a - 1).val = v := by
        simp only [f, Fin.cast_val_eq_self]
        abel
      have hkN : (v - a - 1).val < N := by
        have := (v - a - 1).isLt
        refine lt_of_le_of_ne (by omega) fun h => ha ?_
        have : f N = v := by rw [← hfk, h]
        rw [← hfN, this]
        exact hv
      have hkS : (v - a - 1).val ∈ S := mem_filter.mpr ⟨mem_range.mpr hkN, by rw [hfk]; exact hv⟩
      rcases mem_union.mp (hDS hkS) with h | h
      · exact mem_union.mpr (Or.inl (hfk ▸ mem_image_of_mem f h))
      · obtain ⟨x, hx, hxk⟩ := mem_image.mp h
        refine mem_union.mpr (Or.inr (mem_image.mpr ⟨f x, mem_image_of_mem f hx, ?_⟩))
        rw [hfsucc, hxk, hfk]

variable {N : ℕ}

/-- **The faces of the even-dimensional cyclic polytope.** Every face of `C_{2d}(N + 1)` is a
proper vertex set without `2`-stable `(d + 1)`-subsets, and conversely. -/
theorem mem_boundaryCx_cyclicPts_iff_stable {t : Fin (N + 1) → ℝ} (ht : StrictMono t) {d : ℕ}
    (hd : 1 ≤ d) (hn : 2 * d + 1 ≤ N + 1) {σ : Finset (Fin (N + 1))} :
    σ ∈ (boundaryCx (cyclicPts (2 * d) t)).faces ↔
      σ.Nonempty ∧ σ ≠ Finset.univ ∧ ∀ ρ ⊆ σ, IsStable 2 ρ → ρ.card ≤ d := by
  have h1 : 1 ≤ N := by omega
  constructor
  · intro hσ
    refine ⟨hσ.1, fun hu => ?_, fun ρ hρσ hρ => ?_⟩
    · -- the polytope is full-dimensional, so no supporting functional is constant on it
      subst hu
      obtain ⟨ℓ, hℓ, c, hle, heq⟩ := exists_level hσ
      obtain ⟨y, hy⟩ := interior_hull_cyclicPts_nonempty (D := 2 * d) ht.injective (by omega)
      refine not_mem_interior_of_isMaxOn hℓ (fun z hz => ?_) hy
      have hz' := map_le_of_mem_hull hle hz
      have hy' := map_le_of_mem_hull (ℓ := -ℓ) (c := -c)
        (fun v => by simp [heq v (mem_univ v)]) (interior_subset hy)
      simp only [neg_apply] at hy'
      linarith
    · by_contra hlt
      push Not at hlt
      obtain ⟨ρ', hρ'ρ, hρ'c⟩ := exists_subset_card_eq (show d + 1 ≤ ρ.card by omega)
      exact not_mem_boundaryCx_cyclicPts_of_stable ht hd (IsStable.mono hρ hρ'ρ) hρ'c
        ((boundaryCx _).down_closed _ hσ _ (hρ'ρ.trans hρσ) (card_pos.mp (by omega)))
  · rintro ⟨hne, hnu, hst⟩
    exact (isExactFace_cyclicPts_of_stable_card_le ht h1 hne hnu hst).mem_boundaryCx hne

/-- **Facets of the even-dimensional cyclic polytope** (Gale's evenness condition in cyclic
form): the faces of `C_{2d}(N + 1)` are the nonempty subsets of even block sets with `d`
blocks. -/
theorem mem_boundaryCx_cyclicPts_iff_evenBlock {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    {d : ℕ} (hd : 1 ≤ d) (hn : 2 * d + 1 ≤ N + 1) {σ : Finset (Fin (N + 1))} :
    σ ∈ (boundaryCx (cyclicPts (2 * d) t)).faces ↔
      σ.Nonempty ∧ ∃ τ, IsEvenBlockSet d τ ∧ σ ⊆ τ := by
  rw [mem_boundaryCx_cyclicPts_iff_stable ht hd hn, exists_isEvenBlockSet_superset_iff hn]

end TopComb.Polytope
