module

public import TopComb.Leray.RelativeFacewise
public import TopComb.Leray.ToleranceMatroid

/-!
# Extensions of the colorful Helly theorem for Leray complexes

Let `X` be a complex on a finite set `V` that is `d`-Leray over a field, and let `M` be a matroid on
`V` with rank function `r`.

* `TopComb.Leray.IsLeray.exists_eRk_compl_lt_of_card_eq`: let `1 ≤ k ≤ d + 1`. If all sets of
  `d + 1` elements and rank at least `k` are faces of `X`, then some face of `X` has a complement of
  rank less than `k`.
* `TopComb.Leray.IsLeray.exists_eRk_compl_lt`: let `1 ≤ m ≤ k ≤ m + d`. Suppose that for all
  disjoint sets `A` with `d + 1` and `B` with `m - 1` elements and with `r(A ∪ B) ≥ k`, either `A`
  is a face, or there is an element `v` of `B` such that all sets `σ ∪ {v}` with `σ ⊊ A` are faces.
  Then some face of `X` has a complement of rank less than `k`.
* `TopComb.Leray.IsLeray.exists_eRk_compl_lt_of_card_filter_lt`: the same conclusion holds if every
  set of `d + m` elements and rank at least `k` has fewer than `m` subsets of `d + 1` elements that
  are not faces.
* `TopComb.Leray.IsLeray.erase_union_mem`: let `A` be a set of more than `d` vertices that is not a
  face of the `d`-Leray complex `X`. If `W` is a nonempty set of vertices `w` such that all sets
  `(A ∖ {a}) ∪ {w}` are faces, then the sets `(A ∖ {a}) ∪ W` are faces.

The first statement applies the face-wise theorem on independent sets outside a complex
(`TopComb.Leray.exists_indep_notMem_of_acyc_link`) to the tolerance matroid of `M`, whose rank
function is `min(|A|, r(A) + d + 1 - k)`. The second follows by induction on `m`.

The last section compares the conditions of these theorems with the condition for `d`-collapsible
complexes: for all disjoint sets `A` with `d` and `B` with `m` elements and `r(A ∪ B) ≥ k` some set
`A ∪ {v}` with `v ∈ B` is a face.

## References

* M. Kim, A. Lew, *Extensions of the colorful Helly theorem for d-collapsible and d-Leray
  complexes*, arXiv:2305.12360.
* G. Kalai, R. Meshulam, *A topological colorful Helly theorem*, Adv. Math. 191 (2005), 305–311.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*} [LinearOrder α]

/-! ### Joins of the boundary of a simplex and a simplex -/

section Join

variable {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ} {X : Set (Finset α)}

/-- Two cones over the boundary of a simplex form a sphere: if `A` is not a face of a `d`-Leray
complex, `A` has more than `d` elements, and all sets `(A ∖ {a}) ∪ {v}` and `(A ∖ {a}) ∪ {w}` are
faces, then the sets `(A ∖ {a}) ∪ {v, w}` are faces. -/
theorem IsLeray.insert_insert_erase_mem (h : IsLeray R d X) (hX : IsLowerSet X) {A : Finset α}
    (hA : d < #A) (hAX : A ∉ X) {v w : α} (hv : v ∉ A) (hw : w ∉ A) (hvw : v ≠ w)
    (h1 : ∀ a ∈ A, insert v (A.erase a) ∈ X) (h2 : ∀ a ∈ A, insert w (A.erase a) ∈ X) {a : α}
    (ha : a ∈ A) : insert v (insert w (A.erase a)) ∈ X := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, #A = n + 1 := ⟨#A - 1, by omega⟩
  -- the faces of the boundary of `A`
  have hbd : ∀ t, bdFace R A t ≠ 0 → ∃ b ∈ A, A.erase b = t := fun t ht => by
    rw [bdFace_apply] at ht
    obtain ⟨b, hb, hbt⟩ := exists_ne_zero_of_sum_ne_zero ht
    exact ⟨b, hb, by_contra fun h => hbt (ite_eq_right h)⟩
  have hsupp : ∀ u ∈ ({v, w} : Finset α), (∀ a ∈ A, insert u (A.erase a) ∈ X) → u ∉ A →
      supp R (Leray.induced X (A ∪ {v, w})) (n + 1) (cone R u (bdFace R A)) := by
    intro u hu hX' huA
    rw [supp_iff]
    intro s hs
    obtain ⟨t, ht, hut, rfl⟩ := exists_of_cone_apply_ne_zero R hs
    obtain ⟨b, hb, rfl⟩ := hbd t ht
    refine ⟨⟨hX' b hb, insert_subset (mem_union_right _ hu)
      ((erase_subset b A).trans subset_union_left)⟩, ?_⟩
    rw [card_insert_of_notMem hut, card_erase_of_mem hb, hn]
    rfl
  -- the suspension of the boundary of `A` bounds
  obtain ⟨y, hy, hyz⟩ := h.acyc (A ∪ {v, w}) (n := n + 1) (by omega)
    (cone R v (bdFace R A) - cone R w (bdFace R A))
    (supp_sub R (hsupp v (by simp) h1 hv) (hsupp w (by simp) h2 hw))
    (by rw [map_sub, bd_cone_eq, bd_cone_eq, bd_bdFace, map_zero, map_zero, sub_self])
  have hvA : v ∉ A.erase a := fun h => hv (mem_of_mem_erase h)
  have hcoef : bd R y (insert v (A.erase a)) ≠ 0 := by
    have h3 : cone R w (bdFace R A) (insert v (A.erase a)) = 0 := by
      by_contra h3
      obtain ⟨t, -, -, h4⟩ := exists_of_cone_apply_ne_zero R h3
      have h5 : w ∈ insert v (A.erase a) := h4 ▸ mem_insert_self w t
      rcases mem_insert.1 h5 with h5 | h5
      · exact hvw h5.symm
      · exact hw (mem_of_mem_erase h5)
    have h4 : bdFace R A (A.erase a) = sgn R A a := by
      rw [bdFace_apply, Finset.sum_eq_single_of_mem a ha, ite_eq_left rfl]
      intro b hb hba
      refine ite_eq_right fun h5 => notMem_erase b A ?_
      rw [h5]
      exact mem_erase.2 ⟨hba, hb⟩
    rw [hyz, Finsupp.sub_apply, h3, sub_zero, cone_apply_insert R hvA, h4]
    exact (((isUnit_neg_one (α := R)).pow _).mul ((isUnit_neg_one (α := R)).pow _)).ne_zero
  -- a face of the bounding chain that contains `(A ∖ {a}) ∪ {v}`
  obtain ⟨s, hs, b, hb, hbs⟩ : ∃ s, y s ≠ 0 ∧ ∃ b ∈ s, s.erase b = insert v (A.erase a) := by
    rw [bd, linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply] at hcoef
    obtain ⟨s, hs, hne⟩ := exists_ne_zero_of_sum_ne_zero hcoef
    rw [Finsupp.smul_apply, bdFace_apply] at hne
    obtain ⟨b, hb, hbs⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
    exact ⟨s, Finsupp.mem_support_iff.1 hs, b, hb, by_contra fun h => hbs (ite_eq_right h)⟩
  have hsX := ((supp_iff R).1 hy s hs).1
  have hs' : s = insert b (insert v (A.erase a)) := by rw [← hbs, insert_erase hb]
  have hbn : b ∉ insert v (A.erase a) := hbs ▸ notMem_erase b s
  rw [mem_insert, mem_erase, not_or] at hbn
  rcases mem_union.1 (hsX.2 hb) with hbA | hbW
  · -- the face `A ∪ {v}` does not occur
    obtain rfl : b = a := by_contra fun h => hbn.2 ⟨h, hbA⟩
    refine absurd (hX ?_ hsX.1) hAX
    rw [hs']
    intro x hx
    simp only [mem_insert, mem_erase]
    tauto
  · rw [mem_insert, mem_singleton] at hbW
    obtain rfl := hbW.resolve_left hbn.1
    rw [Finset.insert_comm, ← hs']
    exact hsX.1

/-- **Nonfaces of Leray complexes** (Lemma 5.4 of arXiv:2305.12360). Let `A` be a set of more
than `d` vertices that is not a face of the `d`-Leray complex `X`, and let `W` be a nonempty set
of vertices outside `A` such that `(A ∖ {a}) ∪ {w}` is a face for all `a ∈ A` and `w ∈ W`. Then
`(A ∖ {a}) ∪ W` is a face for all `a ∈ A`. -/
theorem IsLeray.erase_union_mem (h : IsLeray R d X) (hX : IsLowerSet X) {A W : Finset α}
    (hA : d < #A) (hAX : A ∉ X) (hAW : Disjoint A W) (hW : W.Nonempty)
    (hAW' : ∀ w ∈ W, ∀ a ∈ A, insert w (A.erase a) ∈ X) {a : α} (ha : a ∈ A) :
    A.erase a ∪ W ∈ X := by
  induction hW using Finset.Nonempty.cons_induction generalizing X with
  | singleton w =>
    rw [union_comm, ← insert_eq]
    exact hAW' w (mem_singleton_self w) a ha
  | cons w W hw hW ih =>
    rw [cons_eq_insert] at hAW hAW' ⊢
    rw [disjoint_insert_right] at hAW
    -- the link of `w`
    have h1 := ih (X := Leray.link X {w}) (h.link hX _) (isLowerSet_link hX _)
      (fun h' => hAX (link_subset hX _ h')) hAW.2 fun u hu b hb => by
        have huw : u ≠ w := fun h' => hw (h' ▸ hu)
        have huA : u ∉ A := fun h' => Finset.disjoint_left.1 hAW.2 h' hu
        refine ⟨?_, ?_⟩
        · rw [disjoint_singleton_right, mem_insert, mem_erase]
          exact not_or.2 ⟨huw.symm, fun h' => hAW.1 h'.2⟩
        · rw [union_comm, ← insert_eq]
          exact h.insert_insert_erase_mem hX hA hAX hAW.1 huA huw.symm
            (hAW' w (mem_insert_self w W)) (hAW' u (mem_insert_of_mem hu)) hb
    have h2 := h1.2
    rwa [union_assoc, union_comm W, ← insert_eq] at h2

end Join

/-! ### Leray complexes and matroids -/

section Matroid

variable {K : Type*} [Field K] [Fintype α] {d k m : ℕ} {X : Set (Finset α)}

/-- **Leray complexes and sets of large rank** (Theorem 5.1 of arXiv:2305.12360). Let `X` be a
complex on a finite set `V` that is `d`-Leray over a field, and let `M` be a matroid on `V`. Let
`1 ≤ k ≤ d + 1`, where `k` is at most the rank of `M`, and let `V` have at least `d + 1`
elements. If all sets of `d + 1` elements and rank at least `k` are faces of `X`, then there is a
face `τ` of `X` whose complement has rank at most `k - 1`. -/
theorem IsLeray.exists_eRk_compl_lt_of_card_eq (hd : IsLeray K d X) (hX : IsLowerSet X)
    (M : Matroid α) (hM : M.E = Set.univ) (hk : 1 ≤ k) (hkd : k ≤ d + 1) (hkM : k ≤ M.eRank)
    (hV : d + 1 ≤ Fintype.card α) (h : ∀ A : Finset α, #A = d + 1 → k ≤ M.eRk A → A ∈ X) :
    ∃ τ ∈ X, M.eRk (τ : Set α)ᶜ < k := by
  classical
  by_contra hcon
  push Not at hcon
  have : M.Finite := ⟨Set.toFinite _⟩
  obtain ⟨t, ht⟩ : ∃ t, k + t = d + 1 := ⟨d + 1 - k, by omega⟩
  have ht' : (k : ℕ∞) + t = d + 1 := by exact_mod_cast ht
  have hcompl : ∀ σ : Finset α, M.E \ (σ : Set α) = (σ : Set α)ᶜ := fun σ => by
    rw [hM, Set.compl_eq_univ_sdiff]
  -- an independent set of the tolerance matroid that is not a face
  obtain ⟨s, hs, hsX⟩ := exists_indep_notMem_of_acyc_link K hX (toleranceMatroid M t)
    (fun s _ => by rw [toleranceMatroid_ground, hM]; exact Set.subset_univ _)
    (fun s hs hsE => by
      have h1 := hcon s hs
      rw [hsE, toleranceMatroid_ground, hM, Set.compl_univ, Matroid.eRk_empty] at h1
      have : k ≤ 0 := by exact_mod_cast h1
      omega)
    fun σ hσ hdep n hn => by
      rw [toleranceMatroid_ground, hcompl] at hdep hn
      have hsub : (σ : Set α)ᶜ ⊆ M.E := by rw [hM]; exact Set.subset_univ _
      have h1 : M.eRk (σ : Set α)ᶜ + t < (σ : Set α)ᶜ.encard := by
        by_contra hlt
        exact hdep ⟨hsub, not_lt.1 hlt⟩
      rw [toleranceMatroid_eRk M t hsub, min_eq_right h1.le] at hn
      have h2 : ((d + 1 : ℕ) : ℕ∞) ≤ n := by
        push_cast
        rw [← ht']
        exact le_trans (by gcongr; exact hcon σ hσ) hn
      have h3 : d + 1 ≤ n := by exact_mod_cast h2
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact (hd.link hX σ).hZero (by omega)
  -- such a set with `d + 1` elements
  have key : ∀ A : Finset α, #A = d + 1 → (toleranceMatroid M t).Indep A → A ∈ X := by
    intro A hA hAt
    refine h A hA ?_
    have h1 := hAt.2
    rw [Set.encard_coe_eq_coe_finsetCard, hA] at h1
    push_cast at h1
    rw [← ht'] at h1
    exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top t)).1 h1
  refine hsX (hd.mem_of_forall_card_le fun u hu hcard => ?_)
  have hu' : (toleranceMatroid M t).Indep u := hs.subset (coe_subset.2 hu)
  obtain ⟨B, hB, huB⟩ := hu'.exists_isBase_superset
  obtain ⟨b, rfl⟩ : ∃ b : Finset α, (b : Set α) = B := ⟨B.toFinite.toFinset, by simp⟩
  have hb : d + 1 ≤ #b := by
    have h1 : ((d + 1 : ℕ) : ℕ∞) ≤ (toleranceMatroid M t).eRank := by
      rw [← Matroid.eRk_ground, toleranceMatroid_ground, toleranceMatroid_eRk M t subset_rfl,
        Matroid.eRk_ground]
      refine le_min ?_ ?_
      · rw [hM, Set.encard_univ, ENat.card_eq_coe_fintype_card]
        exact_mod_cast hV
      · push_cast
        rw [← ht']
        gcongr
    rw [← hB.encard_eq_eRank, Set.encard_coe_eq_coe_finsetCard] at h1
    exact_mod_cast h1
  obtain ⟨A, huA, hAb, hA⟩ := exists_subsuperset_card_eq (coe_subset.1 huB) hcard hb
  exact hX huA (key A hA (hB.indep.subset (coe_subset.2 hAb)))

/-- **An extension of the colorful Helly theorem for Leray complexes** (Theorem 1.7 of
arXiv:2305.12360). Let `X` be a complex on a finite set `V` that is `d`-Leray over a field, and
let `M` be a matroid on `V` with rank function `r`. Let `1 ≤ m ≤ k ≤ m + d` and `|V| ≥ m + d`,
where `k` is at most the rank of `M`. Suppose that for every set `U = A ∪ B` with `r(U) ≥ k`,
where `A` has `d + 1` elements and `B` has `m - 1` elements outside `A`, either `A` is a face of
`X`, or there is an element `v` of `B` such that `σ ∪ {v}` is a face for every proper subset `σ`
of `A`. Then there is a face `τ` of `X` whose complement has rank at most `k - 1`.

In the paper the rank of `M` is at least `d + 1` and `d ≥ 1`; these conditions are not needed. -/
theorem IsLeray.exists_eRk_compl_lt (hd : IsLeray K d X) (hX : IsLowerSet X) (M : Matroid α)
    (hM : M.E = Set.univ) (hm : 1 ≤ m) (hmk : m ≤ k) (hkm : k ≤ m + d) (hkM : k ≤ M.eRank)
    (hV : m + d ≤ Fintype.card α)
    (h : ∀ A B : Finset α, #A = d + 1 → #B + 1 = m → Disjoint A B →
      k ≤ M.eRk (A ∪ B : Finset α) → A ∈ X ∨ ∃ v ∈ B, ∀ σ ⊂ A, insert v σ ∈ X) :
    ∃ τ ∈ X, M.eRk (τ : Set α)ᶜ < k := by
  classical
  induction m, hm using Nat.le_induction generalizing k with
  | base =>
    refine hd.exists_eRk_compl_lt_of_card_eq hX M hM hmk (by omega) hkM (by omega)
      fun A hA hAk => ?_
    rcases h A ∅ hA rfl (disjoint_empty_right A) (by rwa [union_empty]) with h | ⟨v, hv, -⟩
    · exact h
    · exact absurd hv (notMem_empty v)
  | succ m hm ih =>
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    have hl : (l : ℕ∞) ≤ (l + 1 : ℕ) := by exact_mod_cast l.le_succ
    by_cases hcase : ∀ A B : Finset α, #A = d + 1 → #B + 1 = m → Disjoint A B →
        l ≤ M.eRk (A ∪ B : Finset α) → A ∈ X ∨ ∃ v ∈ B, ∀ σ ⊂ A, insert v σ ∈ X
    · obtain ⟨τ, hτ, h1⟩ := ih (k := l) (by omega) (by omega) (hl.trans hkM) (by omega) hcase
      exact ⟨τ, hτ, h1.trans_le hl⟩
    push Not at hcase
    obtain ⟨A, B, hA, hB, hAB, hr, hAX, hBX⟩ := hcase
    -- the elements that increase the rank of `A ∪ B` to `k`
    have hins : ∀ v, v ∉ A → v ∉ B → (l + 1 : ℕ) ≤ M.eRk (insert v (A ∪ B : Finset α) : Set α) →
        ∀ a ∈ A, insert v (A.erase a) ∈ X := fun v hvA hvB hv a ha => by
      rcases h A (insert v B) hA (by rw [card_insert_of_notMem hvB, hB])
        (disjoint_insert_right.2 ⟨hvA, hAB⟩)
        (by rwa [union_insert, coe_insert]) with h1 | ⟨w, hw, h1⟩
      · exact absurd h1 hAX
      · rcases mem_insert.1 hw with rfl | hw
        · exact h1 _ (erase_ssubset ha)
        · obtain ⟨σ, hσ, h2⟩ := hBX w hw
          exact absurd (h1 σ hσ) h2
    obtain ⟨a, ha⟩ : A.Nonempty := card_pos.1 (by omega)
    by_cases hrk : ((l + 1 : ℕ) : ℕ∞) ≤ M.eRk (A ∪ B : Finset α)
    · -- the complement of a subset with `m` elements
      have hne : ((A ∪ B)ᶜ).Nonempty := by
        rw [← card_pos, card_compl, card_union_of_disjoint hAB]
        omega
      refine ⟨A.erase a ∪ (A ∪ B)ᶜ, hd.erase_union_mem hX (by omega) hAX ?_ hne ?_ ha, ?_⟩
      · exact disjoint_compl_right.mono_right (compl_subset_compl.2 subset_union_left)
      · intro v hv
        rw [mem_compl, mem_union, not_or] at hv
        exact hins v hv.1 hv.2 (hrk.trans (M.eRk_mono (Set.subset_insert _ _)))
      · have hsub : ((A.erase a ∪ (A ∪ B)ᶜ : Finset α) : Set α)ᶜ ⊆ (insert a B : Finset α) := by
          rw [← coe_compl, coe_subset]
          intro x hx
          simp only [mem_compl, mem_union, mem_erase, mem_insert] at hx ⊢
          tauto
        refine (M.eRk_mono hsub).trans_lt ((M.eRk_le_encard _).trans_lt ?_)
        rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt]
        have := card_insert_le a B
        omega
    · -- the complement of the closure of `A ∪ B`
      obtain ⟨C, hC⟩ : ∃ C : Finset α, (C : Set α) = M.closure (A ∪ B : Finset α) :=
        ⟨(M.closure (A ∪ B : Finset α)).toFinite.toFinset, by simp⟩
      have hUC : A ∪ B ⊆ C := by
        rw [← coe_subset, hC]
        exact M.subset_closure _ (by rw [hM]; exact Set.subset_univ _)
      have hrC : M.eRk (C : Set α) = M.eRk (A ∪ B : Finset α) := by rw [hC, M.eRk_closure_eq]
      have hne : (Cᶜ).Nonempty := by
        rw [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]
        intro h1
        rw [h1, coe_univ, ← hM, M.eRk_ground] at hrC
        exact hrk (hrC ▸ hkM)
      have hmem : A.erase a ∪ Cᶜ ∈ X := by
        refine hd.erase_union_mem hX (by omega) hAX ?_ hne (fun v hv => ?_) ha
        · exact disjoint_compl_right.mono_right (compl_subset_compl.2 (subset_union_left.trans hUC))
        · have hvC := mem_compl.1 hv
          refine hins v (fun h1 => hvC (hUC (mem_union_left _ h1)))
            (fun h1 => hvC (hUC (mem_union_right _ h1))) ?_
          rw [M.eRk_insert_eq_add_one ⟨by rw [hM]; trivial, by rwa [← hC, mem_coe]⟩]
          rw [Nat.cast_add, Nat.cast_one]
          exact add_le_add hr le_rfl
      refine ⟨Cᶜ, hX subset_union_right hmem, ?_⟩
      rw [coe_compl, compl_compl, hrC]
      exact not_le.1 hrk

end Matroid

/-! ### Comparison of the conditions

The rank condition `r(U) ≥ k` is replaced by an arbitrary condition `P U`. -/

section Conditions

omit [LinearOrder α] in
/-- **Comparison of the conditions for Leray and for collapsible complexes** (the remark after
Theorem 1.7 of arXiv:2305.12360). Suppose that for every set `U = A ∪ B` with `P U`, where `A`
has `d + 1` elements and `B` has `m - 1` elements outside `A`, either `A` is a face or there is
an element `v` of `B` such that `σ ∪ {v}` is a face for every proper subset `σ` of `A`. Then for
every set `U = A ∪ B` with `P U`, where `A` has `d` elements and `B` has `m ≥ 1` elements outside
`A`, some set `A ∪ {v}` with `v ∈ B` is a face. -/
theorem exists_insert_mem_of_forall_mem_or [DecidableEq α] {X : Set (Finset α)}
    {P : Finset α → Prop} {d m : ℕ} (hm : 1 ≤ m)
    (h : ∀ A B : Finset α, #A = d + 1 → #B + 1 = m → Disjoint A B → P (A ∪ B) →
      A ∈ X ∨ ∃ v ∈ B, ∀ σ ⊂ A, insert v σ ∈ X)
    {A B : Finset α} (hA : #A = d) (hB : #B = m) (hAB : Disjoint A B) (hP : P (A ∪ B)) :
    ∃ v ∈ B, insert v A ∈ X := by
  obtain ⟨v, hv⟩ : B.Nonempty := card_pos.1 (by omega)
  have hvA : v ∉ A := fun h' => Finset.disjoint_left.1 hAB h' hv
  have hU : insert v A ∪ B.erase v = A ∪ B := by
    rw [insert_union, ← union_insert, insert_erase hv]
  rcases h (insert v A) (B.erase v) (by rw [card_insert_of_notMem hvA, hA])
    (by rw [card_erase_of_mem hv]; omega)
    (disjoint_insert_left.2 ⟨notMem_erase v B, hAB.mono_right (erase_subset v B)⟩)
    (by rwa [hU]) with h1 | ⟨w, hw, h1⟩
  · exact ⟨v, hv, h1⟩
  · exact ⟨w, mem_of_mem_erase hw, h1 A (ssubset_insert hvA)⟩

omit [LinearOrder α] in
/-- **A condition on the number of nonfaces** (the remark after Theorem 1.7 of arXiv:2305.12360).
Suppose that every set `U` of `d + m` elements with `P U` has at most `m - 1` subsets of `d + 1`
elements that are not faces. Then for every set `U = A ∪ B` with `P U`, where `A` has `d + 1`
elements and `B` has `m - 1` elements outside `A`, either `A` is a face or there is an element
`v` of `B` such that `σ ∪ {v}` is a face for every proper subset `σ` of `A`. -/
theorem mem_or_exists_of_card_filter_lt [DecidableEq α] {X : Set (Finset α)}
    [DecidablePred (· ∈ X)] (hX : IsLowerSet X) {P : Finset α → Prop} {d m : ℕ}
    (h : ∀ U : Finset α, #U = d + m → P U → #{s ∈ powersetCard (d + 1) U | s ∉ X} < m)
    {A B : Finset α} (hA : #A = d + 1) (hB : #B + 1 = m) (hAB : Disjoint A B) (hP : P (A ∪ B)) :
    A ∈ X ∨ ∃ v ∈ B, ∀ σ ⊂ A, insert v σ ∈ X := by
  classical
  by_contra! hcon
  obtain ⟨hAX, hcon⟩ := hcon
  choose! σ hσ hσX using hcon
  -- a nonface with `d + 1` elements for every element of `B`
  have hex : ∀ v ∈ B, ∃ a ∈ A, σ v ⊆ A.erase a := fun v hv => by
    obtain ⟨a, ha, haσ⟩ := exists_of_ssubset (hσ v hv)
    exact ⟨a, ha, fun x hx => mem_erase.2 ⟨fun h' => haσ (h' ▸ hx), (hσ v hv).1 hx⟩⟩
  choose! a ha haσ using hex
  let f : α → Finset α := fun v => insert v (A.erase (a v))
  have hfA : ∀ v ∈ B, ∀ w ∈ B, w ∈ f v → w = v := fun v hv w hw hwf =>
    (mem_insert.1 hwf).resolve_right fun h' =>
      Finset.disjoint_left.1 hAB (mem_of_mem_erase h') hw
  have hinj : Set.InjOn f B := fun v hv w hw hvw =>
    hfA w hw v hv (hvw ▸ mem_insert_self v _)
  have hAf : A ∉ B.image f := fun h' => by
    obtain ⟨v, hv, h1⟩ := mem_image.1 h'
    exact Finset.disjoint_left.1 hAB (h1 ▸ mem_insert_self v _) hv
  have hsub : insert A (B.image f) ⊆ {s ∈ powersetCard (d + 1) (A ∪ B) | s ∉ X} := by
    intro s hs
    rw [mem_filter, mem_powersetCard, and_assoc]
    rcases mem_insert.1 hs with rfl | hs
    · exact ⟨subset_union_left, hA, hAX⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hs
      refine ⟨insert_subset (mem_union_right _ hv) ((erase_subset _ _).trans subset_union_left),
        ?_, fun h' => hσX v hv (hX (insert_subset_insert v (haσ v hv)) h')⟩
      have hvA : v ∉ A.erase (a v) := fun h' =>
        Finset.disjoint_left.1 hAB (mem_of_mem_erase h') hv
      rw [card_insert_of_notMem hvA, card_erase_of_mem (ha v hv), hA]
      rfl
  have h1 := card_le_card hsub
  rw [card_insert_of_notMem hAf, card_image_of_injOn hinj] at h1
  have h2 := h (A ∪ B) (by rw [card_union_of_disjoint hAB, hA]; omega) hP
  omega

omit [LinearOrder α] in
/-- **The three conditions are equivalent for `m ≤ 2`** (the remark after Theorem 1.7 of
arXiv:2305.12360). Let `1 ≤ m ≤ 2`, and suppose that for every set `U = A ∪ B` with `P U`, where
`A` has `d` elements and `B` has `m` elements outside `A`, some set `A ∪ {v}` with `v ∈ B` is a
face. Then every set `U` of `d + m` elements with `P U` has at most `m - 1` subsets of `d + 1`
elements that are not faces. -/
theorem card_filter_lt_of_exists_insert_mem [DecidableEq α] {X : Set (Finset α)}
    [DecidablePred (· ∈ X)] {P : Finset α → Prop} {d m : ℕ} (hm : 1 ≤ m) (hm2 : m ≤ 2)
    (h : ∀ A B : Finset α, #A = d → #B = m → Disjoint A B → P (A ∪ B) → ∃ v ∈ B, insert v A ∈ X)
    {U : Finset α} (hU : #U = d + m) (hP : P U) :
    #{s ∈ powersetCard (d + 1) U | s ∉ X} < m := by
  classical
  obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
  · rw [Nat.lt_one_iff, card_eq_zero, eq_empty_iff_forall_notMem]
    intro s hs
    rw [mem_filter, mem_powersetCard] at hs
    obtain ⟨⟨hsU, hs⟩, hsX⟩ := hs
    obtain rfl := eq_of_subset_of_card_le hsU (by omega)
    obtain ⟨v, hv⟩ : s.Nonempty := card_pos.1 (by omega)
    obtain ⟨w, hw, h1⟩ := h (s.erase v) {v} (by rw [card_erase_of_mem hv]; omega)
      (card_singleton v) (disjoint_singleton_right.2 (notMem_erase v s))
      (by rwa [union_comm, ← insert_eq, insert_erase hv])
    rw [mem_singleton.1 hw, insert_erase hv] at h1
    exact hsX h1
  · rw [Nat.lt_succ_iff, card_le_one]
    intro s hs t ht
    rw [mem_filter, mem_powersetCard] at hs ht
    obtain ⟨⟨hsU, hs⟩, hsX⟩ := hs
    obtain ⟨⟨htU, ht⟩, htX⟩ := ht
    by_contra hst
    -- the sets `s` and `t` are the complements of two elements
    have hc : ∀ s ⊆ U, #s = d + 1 → ∃ x ∈ U, U.erase x = s := fun s hsU hs => by
      obtain ⟨x, hx⟩ := card_eq_one.1 (show #(U \ s) = 1 by
        rw [card_sdiff_of_subset hsU]; omega)
      refine ⟨x, (mem_sdiff.1 (hx ▸ mem_singleton_self x)).1, ?_⟩
      rw [erase_eq, ← hx, Finset.sdiff_sdiff_eq_self hsU]
    obtain ⟨x, hx, rfl⟩ := hc s hsU hs
    obtain ⟨y, hy, rfl⟩ := hc t htU ht
    have hxy : x ≠ y := fun h' => hst (h' ▸ rfl)
    have hy' : y ∈ U.erase x := mem_erase.2 ⟨hxy.symm, hy⟩
    have hx' : x ∈ U.erase y := mem_erase.2 ⟨hxy, hx⟩
    obtain ⟨w, hw, h1⟩ := h ((U.erase x).erase y) {x, y}
      (by rw [card_erase_of_mem hy', card_erase_of_mem hx]; omega) (card_pair hxy)
      (by simp [disjoint_insert_right])
      (by
        rw [union_comm, insert_union, ← insert_eq, insert_erase hy', insert_erase hx]
        exact hP)
    rcases mem_insert.1 hw with rfl | hw
    · rw [erase_right_comm, insert_erase hx'] at h1
      exact htX h1
    · rw [mem_singleton.1 hw, insert_erase hy'] at h1
      exact hsX h1

end Conditions

/-- **Leray complexes with few nonfaces of `d + 1` elements** (Theorem 1.7 of arXiv:2305.12360
and the remark after it). Let `X` be a complex on a finite set `V` that is `d`-Leray over a
field, and let `M` be a matroid on `V`. Let `1 ≤ m ≤ k ≤ m + d` and `|V| ≥ m + d`, where `k` is
at most the rank of `M`. If every set of `d + m` elements and rank at least `k` has at most
`m - 1` subsets of `d + 1` elements that are not faces of `X`, then there is a face `τ` of `X`
whose complement has rank at most `k - 1`. -/
theorem IsLeray.exists_eRk_compl_lt_of_card_filter_lt {K : Type*} [Field K] [Fintype α]
    {d k m : ℕ} {X : Set (Finset α)} [DecidablePred (· ∈ X)] (hd : IsLeray K d X)
    (hX : IsLowerSet X) (M : Matroid α) (hM : M.E = Set.univ) (hm : 1 ≤ m) (hmk : m ≤ k)
    (hkm : k ≤ m + d) (hkM : k ≤ M.eRank) (hV : m + d ≤ Fintype.card α)
    (h : ∀ U : Finset α, #U = d + m → k ≤ M.eRk U →
      #{s ∈ powersetCard (d + 1) U | s ∉ X} < m) :
    ∃ τ ∈ X, M.eRk (τ : Set α)ᶜ < k :=
  hd.exists_eRk_compl_lt hX M hM hm hmk hkm hkM hV fun _ _ hA hB hAB hr =>
    mem_or_exists_of_card_filter_lt hX (P := fun U => k ≤ M.eRk U) h hA hB hAB hr

end TopComb.Leray
