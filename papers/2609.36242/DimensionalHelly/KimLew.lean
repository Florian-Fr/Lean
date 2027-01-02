module

public import DimensionalHelly.Certificates

/-!
# The Kim–Lew condition

* `KimLewCondition X M d m k`: the condition of M. Kim and A. Lew for a complex `X` and a matroid
  `M` on the same vertex set (Theorem 2.3 and Conjecture 2.6 of arXiv:2609.36242).
* `theorem_2_3`: the theorem of Kim and Lew.
* `exists_nonface_of_not_kimLewCondition`: a nonface if the condition does not hold.
* `compl_span_mem`: the complement of the span of a set of rank `k - 1` that contains such a
  nonface is a face with link-Leray dimension at least `d`.
* `union_erase_mem`: the boundary lemma of Kim and Lew (Lemma 3.4) in this situation.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Leray

namespace DimensionalHelly

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- **The Kim–Lew condition.** For all sets `A = {u₁, …, u_{d+1}}` and `B = {v₁, …, v_{m-1}}` of
`d + m` different vertices together, such that `A ∪ B` has rank at least `k`, either `A` is a face,
or there is a `v ∈ B` such that `σ ∪ {v}` is a face for every proper subset `σ` of `A`. -/
def KimLewCondition (X : Set (Finset α)) (M : Matroid α) (d m k : ℕ) : Prop :=
  ∀ A B : Finset α, #A = d + 1 → #B + 1 = m → Disjoint A B → k ≤ M.eRk (A ∪ B : Finset α) →
    A ∈ X ∨ ∃ v ∈ B, ∀ σ ⊂ A, insert v σ ∈ X

variable {R : Type*} [CommRing R] {X : Set (Finset α)} {M : Matroid α} {d r m k q : ℕ}

/-- **Theorem 2.3 of arXiv:2609.36242** (M. Kim, A. Lew). Let `1 ≤ m ≤ k ≤ min {m + d, r}` and
`|V| ≥ m + d`. If the `d`-Leray complex `X` and the matroid `M` of rank `r` on `V` satisfy the
Kim–Lew condition, then there is a face `τ` of `X` such that the rank of `V ∖ τ` is at most
`k - 1`. -/
theorem theorem_2_3 [IsDomain R] (hm : 1 ≤ m) (hmk : m ≤ k) (hk : k ≤ min (m + d) r)
    (hV : m + d ≤ Fintype.card α) (hX : IsLowerSet X) (hd : IsLeray R d X) (hE : M.E = Set.univ)
    (hr : M.eRank = r) (h : KimLewCondition X M d m k) :
    ∃ τ ∈ X, M.eRk (τ : Set α)ᶜ ≤ (k - 1 : ℕ) := by
  obtain ⟨τ, hτ, hlt⟩ := (hd.of_isFractionRing (FractionRing R)).exists_eRk_compl_lt hX M hE hm hmk
    (by omega) (by rw [hr]; exact_mod_cast hk.trans (min_le_right _ _)) hV h
  refine ⟨τ, hτ, ?_⟩
  obtain ⟨n, hn⟩ := exists_eRk_eq_natCast M (τ : Set α)ᶜ
  rw [hn] at hlt ⊢
  have : n < k := by exact_mod_cast hlt
  exact_mod_cast (by omega : n ≤ k - 1)

omit [Fintype α] in
/-- If the Kim–Lew condition holds for `m + 1` and `k + 1`, but not for `m` and `k`, then there is a
nonface `A` of `d + 1` elements and a set `B` of `m - 1` elements with `r(A ∪ B) ≥ k`, such that all
sets `σ ∪ {w}` with `σ ⊂ A` are faces if `w ∉ A ∪ B` and `A ∪ B ∪ {w}` has rank at least `k + 1`. -/
theorem exists_nonface_of_not_kimLewCondition (h : KimLewCondition X M d (m + 1) (k + 1))
    (h' : ¬ KimLewCondition X M d m k) :
    ∃ A B : Finset α, #A = d + 1 ∧ #B + 1 = m ∧ Disjoint A B ∧ k ≤ M.eRk (A ∪ B : Finset α) ∧
      A ∉ X ∧ ∀ w ∉ A ∪ B, ((k + 1 : ℕ) : ℕ∞) ≤ M.eRk (insert w (A ∪ B) : Finset α) →
        ∀ σ ⊂ A, insert w σ ∈ X := by
  unfold KimLewCondition at h'
  push Not at h'
  obtain ⟨A, B, hA, hB, hAB, hr, hAX, hBX⟩ := h'
  refine ⟨A, B, hA, hB, hAB, hr, hAX, fun w hw hwr => ?_⟩
  rw [mem_union, not_or] at hw
  rcases h A (insert w B) hA (by rw [card_insert_of_notMem hw.2, hB])
    (disjoint_insert_right.2 ⟨hw.1, hAB⟩) (by rwa [union_insert]) with h1 | ⟨v, hv, h1⟩
  · exact absurd h1 hAX
  · rcases mem_insert.1 hv with rfl | hv
    · exact h1
    · obtain ⟨σ, hσ, hσX⟩ := hBX v hv
      exact absurd (h1 σ hσ) hσX

omit [Fintype α] in
/-- The boundary lemma (Lemma 3.4 of arXiv:2609.36242) for a nonface `A` with `d + 1` elements. -/
theorem union_erase_mem [Nontrivial R] (hX : IsLowerSet X) (hd : IsLeray R d X) {A W : Finset α}
    (hA : #A = d + 1) (hAX : A ∉ X) (hAW : Disjoint A W) (hW : W.Nonempty)
    (h : ∀ w ∈ W, ∀ σ ⊂ A, insert w σ ∈ X) {σ : Finset α} (hσ : σ ⊂ A) : σ ∪ W ∈ X := by
  obtain ⟨a, ha, haσ⟩ := exists_of_ssubset hσ
  refine hX (union_subset_union_left fun x hx => mem_erase.2 ⟨?_, hσ.1 hx⟩)
    (hd.erase_union_mem hX (by omega) hAX hAW hW
      (fun w hw a ha => h w hw _ (erase_ssubset ha)) ha)
  rintro rfl
  exact haσ hx

/-- Let `A` be a nonface with `d + 1` elements, and let `U ⊇ A` have rank `k < r`. If all sets
`σ ∪ {w}` with `σ ⊂ A` and `w ∉ Span_M(U)` are faces, then the set `V ∖ Span_M(U)` is a face with
link-Leray dimension at least `d`. -/
theorem compl_span_mem [Nontrivial R] (hd1 : 1 ≤ d) (hX : IsLowerSet X) (hd : IsLeray R d X)
    (hE : M.E = Set.univ) (hr : M.eRank = r) {A U : Finset α} (hA : #A = d + 1) (hAX : A ∉ X)
    (hAU : A ⊆ U) (hk : M.eRk (U : Set α) = k) (hkr : k < r)
    (h : ∀ w ∉ M.closure (U : Set α), ∀ σ ⊂ A, insert w σ ∈ X) :
    outside M U ∈ X ∧ (d : ℤ) ≤ linkLerayDim R X (outside M U) ∧
      M.eRk (outside M U : Set α)ᶜ = k := by
  have hcompl : (outside M U : Set α)ᶜ = M.closure U := by ext v; simp
  have hAW : Disjoint A (outside M U) := disjoint_left.2 fun v hv hvW =>
    mem_outside.1 hvW (M.subset_closure (U : Set α) (by rw [hE]; exact Set.subset_univ _) (hAU hv))
  have hW : (outside M U).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, coe_empty, Set.compl_empty] at hcompl
    have h1 : M.eRk (U : Set α) = r := by
      rw [← M.eRk_closure_eq, ← hcompl, ← hE, M.eRk_ground, hr]
    rw [hk] at h1
    have : k = r := by exact_mod_cast h1
    omega
  have hmem {σ : Finset α} (hσ : σ ⊂ A) : σ ∪ outside M U ∈ X :=
    union_erase_mem hX hd hA hAX hAW hW (fun w hw => h w (mem_outside.1 hw)) hσ
  have hWX : outside M U ∈ X := by
    have h1 := hmem (σ := ∅) (empty_ssubset.2 (card_pos.1 (by omega)))
    rwa [empty_union] at h1
  refine ⟨hWX, ?_, by rw [hcompl, M.eRk_closure_eq, hk]⟩
  -- the link contains all proper subsets of `A`, but not `A`
  by_contra! hlt
  have h1 : IsLeray R (d - 1) (link X (outside M U)) :=
    (linkLerayDim_le_iff hWX).1 (by omega)
  refine hAX (hX subset_union_left (h1.mem_of_forall_card_le (W := A) fun s hs hsc => ?_).2)
  refine ⟨hAW.mono_left hs, hmem (hs.ssubset_of_ne ?_)⟩
  rintro rfl
  omega

end DimensionalHelly
