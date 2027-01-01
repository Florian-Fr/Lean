module

public import Mathlib.Analysis.Convex.Radon
public import TauCeti.Analysis.Convex.Intrinsic
public import TopComb.TverbergGraphs.ConvexSeparation

/-!
# Signs of tuples of affine functions with sum zero

Let `x_j` be points that affinely span a real vector space `E` of dimension `d ≥ 1`, and let
`f = (f_i)_{i ∈ κ}` be a nonzero finite tuple of affine functions on `E` with sum zero. Let `T_j` be
the set of the indices `i` with `f_i(x_j) ≤ 0`. Assume that every nonzero tuple `g` with sum zero
that satisfies `g_i(x_j) ≤ 0` for `i ∈ T_j` also satisfies `g_i(x_j) > 0` for `i ∉ T_j`. Then
`|T_j| ≥ |κ| - d` for all `j`.

* `TopComb.TverbergGraphs.IsStrict`: the condition on the sets `T_j`;
* `TopComb.TverbergGraphs.presentHull`: the convex hull `P_i` of the points `x_j` with `i ∈ T_j`;
* `TopComb.TverbergGraphs.missingIndices`: the set `D` of the indices that are missing in at least
  one set `T_j`;
* `TopComb.TverbergGraphs.iInter_intrinsicInterior_presentHull_eq_empty`: the relative interiors of
  the sets `P_i` have no common point;
* `TopComb.TverbergGraphs.IsStrict.card_missingIndices_le`: `|D| ≤ d + 1`, by the separation of
  finitely many convex sets and Helly's theorem;
* `TopComb.TverbergGraphs.IsStrict.exists_mem_missingIndices`: if `|D| ≥ 2`, every set `T_j`
  meets `D`;
* `TopComb.TverbergGraphs.IsStrict.card_sub_finrank_le_card`: `|T_j| ≥ |κ| - d`, the statement on
  affine functions in the proof of Theorem 2.6 of arXiv:2611.41670.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace TopComb.TverbergGraphs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J κ : Type*} [Fintype κ]
  {x : J → E} {T : J → Finset κ} {f : κ → E →ᵃ[ℝ] ℝ}

/-- The condition on the points `x_j` and the sets `T_j` of indices that every nonzero tuple
`(g_i)` of affine functions with sum zero and `g_i(x_j) ≤ 0` for all `i ∈ T_j` satisfies
`g_i(x_j) > 0` for all `i ∉ T_j`. -/
def IsStrict (x : J → E) (T : J → Finset κ) : Prop :=
  ∀ g : κ → E →ᵃ[ℝ] ℝ, g ≠ 0 → (∀ z, ∑ i, g i z = 0) → (∀ j, ∀ i ∈ T j, g i (x j) ≤ 0) →
    ∀ j, ∀ i ∉ T j, 0 < g i (x j)

/-- The convex hull `P_i` of the points `x_j` with `i ∈ T_j`. -/
def presentHull (x : J → E) (T : J → Finset κ) (i : κ) : Set E :=
  convexHull ℝ (x '' {j | i ∈ T j})

open Classical in
/-- The set `D` of the indices `i` with `i ∉ T_j` for at least one `j`. -/
def missingIndices (T : J → Finset κ) : Finset κ := {i | ∃ j, i ∉ T j}

theorem mem_missingIndices {i : κ} : i ∈ missingIndices T ↔ ∃ j, i ∉ T j := by
  simp [missingIndices]

omit [Fintype κ] in
theorem mem_presentHull {i : κ} {j : J} (h : i ∈ T j) : x j ∈ presentHull x T i :=
  subset_convexHull ℝ _ ⟨j, h, rfl⟩

/-- If the sets `T_j = {i | f_i(x_j) ≤ 0}` are given by a tuple of affine functions with sum zero
and one of them does not contain all indices, the relative interiors of the sets `P_i` have no
common point. -/
theorem iInter_intrinsicInterior_presentHull_eq_empty (hsum : ∀ z, ∑ i, f i z = 0)
    (hI : ∀ j i, i ∈ T j ↔ f i (x j) ≤ 0) {j : J} {i : κ} (hi : i ∉ T j) :
    ⋂ i, intrinsicInterior ℝ (presentHull x T i) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
  rw [Set.mem_iInter] at hz
  have hle (i : κ) : ∀ y ∈ x '' {j | i ∈ T j}, f i y ≤ (0 : E →ᵃ[ℝ] ℝ) y := by
    rintro _ ⟨j, hj, rfl⟩
    exact (hI j i).1 hj
  have hz0 (i : κ) : f i z = 0 :=
    (sum_eq_zero_iff_of_nonpos fun i _ => TauCeti.le_of_forall_le_of_mem_convexHull (hle i)
      (intrinsicInterior_subset (hz i))).1 (hsum z) i (mem_univ i)
  have h0 (k : κ) (hk : k ∈ T j) : f k (x j) = 0 :=
    TauCeti.eq_of_le_of_mem_intrinsicInterior (hle k) (hz k) (hz0 k) (mem_presentHull hk)
  refine (sum_pos' (fun k _ => ?_) ⟨i, mem_univ i, ?_⟩).ne' (hsum (x j))
  · by_cases hk : k ∈ T j
    · exact (h0 k hk).ge
    · exact (not_le.1 fun h => hk ((hI j k).2 h)).le
  · exact not_le.1 fun h => hi ((hI j i).2 h)

namespace IsStrict

/-- A tuple with sum zero and `g_i(x_j) ≤ 0` for `i ∈ T_j` is zero if one of its entries with an
index in `D` is zero. -/
theorem eq_zero_of_apply_eq_zero (h : IsStrict x T) {g : κ → E →ᵃ[ℝ] ℝ}
    (hsum : ∀ z, ∑ i, g i z = 0) (hg : ∀ j, ∀ i ∈ T j, g i (x j) ≤ 0) {i₀ : κ}
    (hi₀ : i₀ ∈ missingIndices T) (h0 : g i₀ = 0) : g = 0 := by
  by_contra hne
  obtain ⟨j, hj⟩ := mem_missingIndices.1 hi₀
  have := h g hne hsum hg j i₀ hj
  rw [h0] at this
  exact lt_irrefl _ this

/-- If there are at least three indices and `i₀ ∈ D`, the sets `P_i` with `i ≠ i₀` are not empty. -/
theorem presentHull_nonempty (h : IsStrict x T) (hκ : 3 ≤ Fintype.card κ) {i₀ : κ}
    (hi₀ : i₀ ∈ missingIndices T) {i : κ} (hi : i ≠ i₀) : (presentHull x T i).Nonempty := by
  classical
  rw [presentHull, convexHull_nonempty_iff, Set.image_nonempty]
  by_contra! hemp
  obtain ⟨k, hk⟩ : ∃ k, k ∉ ({i, i₀} : Finset κ) := by
    by_contra! hall
    have h1 := card_le_card (fun k _ => hall k : (univ : Finset κ) ⊆ {i, i₀})
    have h2 := card_le_two (a := i) (b := i₀)
    rw [card_univ] at h1
    omega
  rw [mem_insert, mem_singleton, not_or] at hk
  let g : κ → E →ᵃ[ℝ] ℝ :=
    Pi.single i (AffineMap.const ℝ E 1) + Pi.single k (AffineMap.const ℝ E (-1))
  have hg (l : κ) (z : E) : g l z = (if l = i then 1 else 0) + if l = k then -1 else 0 := by
    change (Pi.single i (AffineMap.const ℝ E (1 : ℝ)) : κ → E →ᵃ[ℝ] ℝ) l z +
      (Pi.single k (AffineMap.const ℝ E (-1 : ℝ)) : κ → E →ᵃ[ℝ] ℝ) l z = _
    congr 1
    · by_cases hl : l = i
      · subst hl; simp
      · simp [hl]
    · by_cases hl : l = k
      · subst hl; simp
      · simp [hl]
  have h0 := h.eq_zero_of_apply_eq_zero (g := g) (fun z => by simp [hg, sum_add_distrib])
    (fun j l hl => ?_) hi₀ (AffineMap.ext fun z => by simp [hg, hi.symm, Ne.symm hk.2])
  · have := hg i 0
    rw [h0] at this
    simp [Ne.symm hk.1] at this
  · have hli : l ≠ i := by
      rintro rfl
      exact Set.eq_empty_iff_forall_notMem.1 hemp j hl
    rw [hg]
    rcases eq_or_ne l k with rfl | hlk
    · simp [hli]
    · simp [hli, hlk]

variable [FiniteDimensional ℝ E]

/-- If there are at least three indices and `i₀ ∈ D`, the relative interiors of the sets `P_i` with
`i ≠ i₀` have a common point. -/
theorem exists_forall_mem_intrinsicInterior (h : IsStrict x T) (hκ : 3 ≤ Fintype.card κ) {i₀ : κ}
    (hi₀ : i₀ ∈ missingIndices T) :
    ∃ z, ∀ i ≠ i₀, z ∈ intrinsicInterior ℝ (presentHull x T i) := by
  classical
  by_contra! hno
  obtain ⟨l, hl0, hsum, hl⟩ := exists_affineMap_nonpos_of_iInter_eq_empty
    (C := fun i : {i // i ≠ i₀} => presentHull x T i) (fun i => convex_convexHull ℝ _)
    (fun i => h.presentHull_nonempty hκ hi₀ i.2) (Set.eq_empty_iff_forall_notMem.2 fun z hz => by
      obtain ⟨i, hi, hzi⟩ := hno z
      exact hzi (Set.mem_iInter.1 hz ⟨i, hi⟩))
  let g (i : κ) : E →ᵃ[ℝ] ℝ := if hi : i ≠ i₀ then l ⟨i, hi⟩ else 0
  have hg (i : {i // i ≠ i₀}) : g i = l i := dite_eq_left i.2
  have hg0 : g i₀ = 0 := dite_eq_right (not_not.2 rfl)
  have h0 := h.eq_zero_of_apply_eq_zero (g := g) (fun z => ?_) (fun j i hi => ?_) hi₀ hg0
  · exact hl0 (funext fun i => (hg i).symm.trans (congrFun h0 i))
  · rw [← hsum z, ← Fintype.sum_subtype_add_sum_subtype (· ≠ i₀) fun i => g i z]
    have h1 : ∑ i : {i // ¬ i ≠ i₀}, g i z = 0 := sum_eq_zero fun i _ => by
      rw [not_not.1 i.2, hg0]; rfl
    rw [h1, add_zero]
    exact sum_congr rfl fun i _ => by rw [hg]
  · by_cases hi' : i = i₀
    · rw [hi', hg0]; rfl
    · rw [hg ⟨i, hi'⟩]
      exact hl ⟨i, hi'⟩ _ (mem_presentHull hi)

/-- At most `d + 1` indices are missing in at least one of the sets `T_j`. -/
theorem card_missingIndices_le (h : IsStrict x T) (hd : 1 ≤ finrank ℝ E)
    (hsum : ∀ z, ∑ i, f i z = 0) (hI : ∀ j i, i ∈ T j ↔ f i (x j) ≤ 0) :
    #(missingIndices T) ≤ finrank ℝ E + 1 := by
  classical
  by_contra! hD
  have hcard := card_le_univ (missingIndices T)
  obtain ⟨i, hi⟩ : (missingIndices T).Nonempty := card_pos.1 (by omega)
  obtain ⟨j, hj⟩ := mem_missingIndices.1 hi
  obtain ⟨z, hz⟩ := Convex.helly_theorem (𝕜 := ℝ) (s := (univ : Finset κ))
    (F := fun i => intrinsicInterior ℝ (presentHull x T i)) (by rw [card_univ]; omega)
    (fun i _ => convex_intrinsicInterior (convex_convexHull ℝ _)) fun A _ hA => by
      obtain ⟨i₀, hi₀, hA'⟩ := exists_mem_notMem_of_card_lt_card (hA.trans_lt hD)
      obtain ⟨z, hz⟩ := h.exists_forall_mem_intrinsicInterior (by omega) hi₀
      exact ⟨z, Set.mem_iInter₂.2 fun i hi => hz i fun h => hA' (h ▸ hi)⟩
  have := iInter_intrinsicInterior_presentHull_eq_empty hsum hI hj
  exact Set.eq_empty_iff_forall_notMem.1 this z (Set.mem_iInter.2 fun i =>
    Set.mem_iInter₂.1 hz i (mem_univ i))

omit [FiniteDimensional ℝ E] in
/-- Let `g` be a tuple with sum zero and `g_i(x_j) ≤ 0` for `i ∈ T_j`. If some set `T_j` does not
meet `D`, then all entries of `g` with indices in `D` except one are zero. -/
theorem apply_eq_zero_of_disjoint (h : IsStrict x T) {g : κ → E →ᵃ[ℝ] ℝ}
    (hsum : ∀ z, ∑ i, g i z = 0) (hg : ∀ j, ∀ i ∈ T j, g i (x j) ≤ 0) {j₀ : J}
    (hj₀ : Disjoint (T j₀) (missingIndices T)) {i₁ : κ} (hi₁ : i₁ ∈ missingIndices T) {i : κ}
    (hi : i ∈ missingIndices T) (hne : i ≠ i₁) : g i = 0 := by
  classical
  set D := missingIndices T
  have hmem {k : κ} (hk : k ∉ D) (j : J) : k ∈ T j := by
    by_contra hj
    exact hk (mem_missingIndices.2 ⟨j, hj⟩)
  -- move the entries outside `D` to the index `i₁`
  let m : E →ᵃ[ℝ] ℝ := ∑ k ∈ Dᶜ, g k
  have hm (z : E) : m z = ∑ k ∈ Dᶜ, g k z :=
    map_sum (⟨⟨fun a : E →ᵃ[ℝ] ℝ => a z, rfl⟩, fun _ _ => rfl⟩ : (E →ᵃ[ℝ] ℝ) →+ ℝ) g Dᶜ
  let g' (k : κ) : E →ᵃ[ℝ] ℝ := if k = i₁ then g i₁ + m else if k ∈ D then g k else 0
  have h1 : g' i₁ = g i₁ + m := ite_eq_left rfl
  have h2 {k : κ} (hk : k ∈ D) (hk' : k ≠ i₁) : g' k = g k :=
    (ite_eq_right hk').trans (ite_eq_left hk)
  have h3 {k : κ} (hk : k ∉ D) : g' k = 0 :=
    (ite_eq_right fun h : k = i₁ => hk (h ▸ hi₁)).trans (ite_eq_right hk)
  have hsumD (z : E) : ∑ k ∈ D, g' k z = 0 := by
    rw [← hsum z, ← sum_add_sum_compl D, ← hm, ← add_sum_erase _ _ hi₁, ← add_sum_erase _ _ hi₁, h1,
      sum_congr rfl fun k hk => by rw [h2 (mem_of_mem_erase hk) (ne_of_mem_erase hk)]]
    change g i₁ z + m z + _ = _
    ring
  have h0 : g' = 0 := by
    by_contra hne'
    refine (sum_pos (fun k hk => ?_) ⟨i₁, hi₁⟩).ne' (hsumD (x j₀))
    refine h g' hne' (fun z => ?_) (fun j k hk => ?_) j₀ k (disjoint_right.1 hj₀ hk)
    · rw [← sum_add_sum_compl D, hsumD, zero_add]
      exact sum_eq_zero fun k hk => by rw [h3 (mem_compl.1 hk)]; rfl
    · by_cases hkD : k ∈ D
      · rcases eq_or_ne k i₁ with rfl | hk'
        · rw [h1]
          refine add_nonpos (hg j k hk) ?_
          rw [hm]
          exact sum_nonpos fun l hl => hg j l (hmem (mem_compl.1 hl) j)
        · rw [h2 hkD hk']
          exact hg j k hk
      · rw [h3 hkD]; rfl
  rw [← h2 hi hne, h0, Pi.zero_apply]

omit [FiniteDimensional ℝ E] in
/-- If `D` has at least two elements, every set `T_j` contains an element of `D`. -/
theorem exists_mem_missingIndices (h : IsStrict x T) (hx : affineSpan ℝ (Set.range x) = ⊤)
    (hf : f ≠ 0) (hsum : ∀ z, ∑ i, f i z = 0) (hI : ∀ j i, i ∈ T j ↔ f i (x j) ≤ 0)
    (hD : 2 ≤ #(missingIndices T)) (j : J) : ∃ i ∈ T j, i ∈ missingIndices T := by
  classical
  rw [← not_disjoint_iff]
  intro hj
  have hle : ∀ j, ∀ i ∈ T j, f i (x j) ≤ 0 := fun j i => (hI j i).1
  have h0 (i : κ) (hi : i ∈ missingIndices T) : f i = 0 := by
    obtain ⟨i₁, hi₁, hne⟩ := exists_mem_ne (by omega : 1 < #(missingIndices T)) i
    exact h.apply_eq_zero_of_disjoint hsum hle hj hi₁ hi hne.symm
  refine hf (funext fun i => ?_)
  by_cases hi : i ∈ missingIndices T
  · exact h0 i hi
  · refine AffineMap.ext_on hx ?_
    rintro _ ⟨j, rfl⟩
    refine (sum_eq_zero_iff_of_nonpos fun k _ => ?_).1 (hsum (x j)) i (mem_univ i)
    by_cases hk : k ∈ missingIndices T
    · rw [h0 k hk]; rfl
    · exact hle j k (by_contra fun hj => hk (mem_missingIndices.2 ⟨j, hj⟩))

/-- **Signs of tuples of affine functions.** Let the points `x_j` affinely span a space of dimension
`d ≥ 1`, let `f` be a nonzero tuple of affine functions with sum zero, indexed by a finite set `κ`,
and let `T_j = {i | f_i(x_j) ≤ 0}`. Assume that every nonzero tuple `g` with sum zero and
`g_i(x_j) ≤ 0` for all `i ∈ T_j` satisfies `g_i(x_j) > 0` for all `i ∉ T_j`. Then
`|T_j| ≥ |κ| - d` for all `j`. This is the statement on affine functions in the proof of Theorem 2.6
of arXiv:2611.41670. -/
theorem card_sub_finrank_le_card (h : IsStrict x T) (hd : 1 ≤ finrank ℝ E)
    (hx : affineSpan ℝ (Set.range x) = ⊤) (hf : f ≠ 0) (hsum : ∀ z, ∑ i, f i z = 0)
    (hI : ∀ j i, i ∈ T j ↔ f i (x j) ≤ 0) (j : J) :
    Fintype.card κ - finrank ℝ E ≤ #(T j) := by
  classical
  have hsub : (T j)ᶜ ⊆ missingIndices T := fun i hi => mem_missingIndices.2 ⟨j, mem_compl.1 hi⟩
  have h1 := card_compl_add_card (T j)
  have h2 : #(T j)ᶜ ≤ finrank ℝ E := by
    by_cases hD : 2 ≤ #(missingIndices T)
    · obtain ⟨i, hi, hiD⟩ := h.exists_mem_missingIndices hx hf hsum hI hD j
      have h3 := card_lt_card (hsub.ssubset_of_mem_notMem hiD fun h => mem_compl.1 h hi)
      have h4 := h.card_missingIndices_le hd hsum hI
      omega
    · have h3 := card_le_card hsub
      omega
  omega

end IsStrict

end TopComb.TverbergGraphs
