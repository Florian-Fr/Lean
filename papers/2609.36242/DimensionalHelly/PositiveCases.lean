module

public import DimensionalHelly.KimLew

/-!
# The Kim–Lew condition for `m = 1` and for `k ≥ m + d - 1`

Section 6 of arXiv:2609.36242.

* `proposition_6_3`: the case `m = 1`, Proposition 6.3.
* `proposition_6_4`: the case `k = m + d - 1`, Proposition 6.4.
* `lemma_6_5`, `proposition_6_6`: the case `k = m + d`, Lemma 6.5 and Proposition 6.6.
* `KimLewConclusion`, `Conjecture_2_6_for`, `Conjecture_2_6`: the conclusion of Conjecture 2.6, its
  statement for fixed parameters, and the conjecture.
* `theorem_2_7`, `conjecture_2_6_for_of_le`: Theorem 2.7.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Leray

namespace DimensionalHelly

variable {α : Type*} [LinearOrder α] [Fintype α] {R : Type*} [CommRing R] [IsDomain R]
  {X : Set (Finset α)} {M : Matroid α} {d r m k q : ℕ}

/-- If all sets of nonloops with `d + 1` elements are faces of the `d`-Leray complex `X`, then the
set of all nonloops is a face. -/
theorem outside_empty_mem (hrd : d + 1 ≤ r) (hX : IsLowerSet X) (hd : IsLeray R d X)
    (hE : M.E = Set.univ) (hr : M.eRank = r)
    (h : ∀ U : Finset α, #U = d + 1 → 1 ≤ M.eRk U → U ∈ X) : outside M ∅ ∈ X := by
  refine hd.mem_of_forall_card_le fun u hu hcard => ?_
  obtain ⟨B, hB⟩ := M.exists_isBase
  obtain ⟨b, rfl⟩ : ∃ b : Finset α, (b : Set α) = B := ⟨B.toFinite.toFinset, by simp⟩
  have hbS : b ⊆ outside M ∅ := fun v hv => by
    rw [mem_outside, coe_empty]
    exact (hB.indep.isNonloop_of_mem hv).not_isLoop
  have hS : d + 1 ≤ #(outside M ∅) :=
    hrd.trans ((card_eq_of_isBase hr hB).ge.trans (card_le_card hbS))
  obtain ⟨U, huU, hUS, hU⟩ := exists_subsuperset_card_eq hu hcard hS
  refine hX huU (h U hU ?_)
  rw [Order.one_le_iff_ne_zero, Ne, M.eRk_eq_zero_iff (by rw [hE]; exact Set.subset_univ _)]
  obtain ⟨v, hv⟩ : U.Nonempty := card_pos.1 (by omega)
  intro hloops
  have h1 := mem_outside.1 (hUS hv)
  rw [coe_empty] at h1
  exact h1 (hloops hv)

/-- **Proposition 6.3 of arXiv:2609.36242, the case `m = 1`.** Let `X` be a `d`-Leray complex and
`M` a matroid of rank `r ≥ d + 1` on `V`, and let `1 ≤ k ≤ d + 1`. If all sets of `d + 1` elements
and rank at least `k` are faces of `X`, then for `1 ≤ q ≤ r - k + 1` there are a basis `B` and `p`
different `q`-subsets `I` of `B` such that the sum of the link-Leray dimensions of the sets
`V ∖ Span_M(B ∖ I)` is not negative. Here `p = 1` if `k = 1` and `q = r`, and `p = d + 1`
otherwise. -/
theorem proposition_6_3 (hrd : d + 1 ≤ r) (hk : 1 ≤ k) (hkd : k ≤ d + 1) (hX : IsLowerSet X)
    (hd : IsLeray R d X) (hE : M.E = Set.univ) (hr : M.eRank = r)
    (h : ∀ U : Finset α, #U = d + 1 → k ≤ M.eRk U → U ∈ X) (hq : 1 ≤ q) (hqr : q ≤ r - k + 1) :
    HasSets R X M q (if k = 1 ∧ q = r then 1 else d + 1) := by
  rcases hk.eq_or_lt with rfl | hk
  · have hS := outside_empty_mem hrd hX hd hE hr (by simpa using h)
    obtain ⟨B, hB⟩ := M.exists_isBase
    obtain ⟨b, rfl⟩ : ∃ b : Finset α, (b : Set α) = B := ⟨B.toFinite.toFinset, by simp⟩
    have hb := card_eq_of_isBase hr hB
    have hcard : (if 1 = 1 ∧ q = r then 1 else d + 1) ≤ #(powersetCard q b) := by
      rw [card_powersetCard, hb]
      split_ifs with hqr'
      · exact Nat.choose_pos (by omega)
      · exact hrd.trans (le_choose hq (by omega))
    obtain ⟨𝓘, h1, h2⟩ := exists_subset_card_eq hcard
    exact ⟨b, hB, 𝓘, h1, h2, sum_nonneg fun I _ =>
      linkLerayDim_nonneg (hX (outside_anti M (empty_subset _)) hS)⟩
  · rw [ite_eq_right (by omega)]
    exact lemma_6_1 hrd hk (by omega) hq hqr hX hE hr (lemma_6_2 hrd hk hkd hX hd hE hr h hq hqr)

omit [Fintype α] in
theorem KimLewCondition.mem (h : KimLewCondition X M d 1 k) {U : Finset α} (hU : #U = d + 1)
    (hk : k ≤ M.eRk U) : U ∈ X := by
  rcases h U ∅ hU rfl (disjoint_empty_right U) (by rwa [union_empty]) with h | ⟨v, hv, -⟩
  · exact h
  · exact absurd hv (notMem_empty v)

/-- The case of a set `U = A ∪ B` of rank `k` for which the smaller condition does not hold: the
complement of its span is a certificate. -/
theorem hasCertificate_of_eRk_eq (hd1 : 1 ≤ d) (hk : k + 1 ≤ r) (hX : IsLowerSet X)
    (hd : IsLeray R d X) (hE : M.E = Set.univ) (hr : M.eRank = r) {A B : Finset α}
    (hA : #A = d + 1) (hAX : A ∉ X) (hU : M.eRk (A ∪ B : Finset α) = k)
    (h : ∀ w ∉ A ∪ B, ((k + 1 : ℕ) : ℕ∞) ≤ M.eRk (insert w (A ∪ B) : Finset α) →
      ∀ σ ⊂ A, insert w σ ∈ X) (hqr : q ≤ r - k) : HasCertificate R X M d r (k + 1) q := by
  obtain ⟨h1, h2, h3⟩ := compl_span_mem hd1 hX hd hE hr hA hAX subset_union_left hU hk
    fun w hw => h w (fun hwU =>
      hw (M.subset_closure _ (by rw [hE]; exact Set.subset_univ _) hwU)) (by
      rw [coe_insert, M.eRk_insert_eq_add_one ⟨by rw [hE]; exact Set.mem_univ w, hw⟩, hU]
      exact_mod_cast le_rfl)
  refine ⟨_, h1, k, h3, by omega, ?_⟩
  have h4 : (1 : ℤ) ≤ (r - k).choose q := by exact_mod_cast Nat.choose_pos hqr
  nlinarith

/-- **Lemma 6.5 of arXiv:2609.36242.** Let `k = m + d ≤ r`, and let the Kim–Lew condition hold.
Then for `1 ≤ q ≤ r - k + 1` there is a face `τ` with `ρ₀ = r(V ∖ τ) ≤ k - 1` and
`(δ_X(τ) + 1) · C(r - ρ₀, q) ≥ d + 1`. -/
theorem lemma_6_5 (hd1 : 1 ≤ d) (hm : 1 ≤ m) (hkr : m + d ≤ r) (hX : IsLowerSet X)
    (hd : IsLeray R d X) (hE : M.E = Set.univ) (hr : M.eRank = r)
    (h : KimLewCondition X M d m (m + d)) (hq : 1 ≤ q) (hqr : q ≤ r - (m + d) + 1) :
    HasCertificate R X M d r (m + d) q := by
  induction m, hm using Nat.le_induction with
  | base =>
    exact lemma_6_2 (by omega) (by omega) (by omega) hX hd hE hr (fun U hU => h.mem hU) hq hqr
  | succ m hm ih =>
    rw [Nat.add_right_comm] at h hqr ⊢
    by_cases h' : KimLewCondition X M d m (m + d)
    · obtain ⟨τ, hτ, ρ₀, h1, h2, h3⟩ := ih (by omega) h' (by omega)
      exact ⟨τ, hτ, ρ₀, h1, by omega, h3⟩
    · obtain ⟨A, B, hA, hB, hAB, hU, hAX, hw⟩ := exists_nonface_of_not_kimLewCondition h h'
      refine hasCertificate_of_eRk_eq hd1 (by omega) hX hd hE hr hA hAX (le_antisymm ?_ hU) hw
        (by omega)
      refine (M.eRk_le_encard _).trans ?_
      rw [Set.encard_coe_eq_coe_finsetCard, card_union_of_disjoint hAB]
      exact_mod_cast (by omega : #A + #B ≤ m + d)

/-- **Proposition 6.6 of arXiv:2609.36242, the case `k = m + d`.** Let `k = m + d ≤ r`, and let the
Kim–Lew condition hold. Then there are a basis `B` and `d + 1` different subsets `I` of `B` with
`r - k + 1` elements such that the sum of the link-Leray dimensions of the sets
`V ∖ Span_M(B ∖ I)` is not negative. -/
theorem proposition_6_6 (hd1 : 1 ≤ d) (hm : 1 ≤ m) (hkr : m + d ≤ r) (hX : IsLowerSet X)
    (hd : IsLeray R d X) (hE : M.E = Set.univ) (hr : M.eRank = r)
    (h : KimLewCondition X M d m (m + d)) : HasSets R X M (r - (m + d) + 1) (d + 1) :=
  lemma_6_1 (by omega) (by omega) hkr (by omega) le_rfl hX hE hr
    (lemma_6_5 hd1 hm hkr hX hd hE hr h (by omega) le_rfl)

/-- The case of Proposition 6.4 of arXiv:2609.36242 in which the set `A ∪ B` is a basis of its span:
the `q`-subsets are `R' ∪ {a}` with `a ∈ A`, for a fixed set `R'`. -/
theorem hasSets_of_indep (hd1 : 1 ≤ d) (hX : IsLowerSet X) (hd : IsLeray R d X)
    (hr : M.eRank = r) {A B : Finset α} (hA : #A = d + 1) (hAX : A ∉ X)
    (hU : M.Indep (A ∪ B : Finset α)) (hV : (A ∪ B)ᶜ.Nonempty)
    (h : ∀ w ∉ A ∪ B, ∀ σ ⊂ A, insert w σ ∈ X) (hq : 1 ≤ q) (hqr : q ≤ r - #(A ∪ B) + 1) :
    HasSets R X M q (d + 1) := by
  have hdisj : Disjoint A (A ∪ B)ᶜ := disjoint_compl_right.mono_left subset_union_left
  have hT {a : α} (ha : a ∈ A) : insert a (A ∪ B)ᶜ ∈ X := by
    rw [insert_eq]
    refine union_erase_mem hX hd hA hAX hdisj hV (fun w hw => h w (mem_compl.1 hw))
      ((singleton_subset_iff.2 ha).ssubset_of_ne ?_)
    rintro rfl
    rw [card_singleton] at hA
    omega
  obtain ⟨C, hC, hUC⟩ := hU.exists_isBase_superset
  obtain ⟨b, rfl⟩ : ∃ b : Finset α, (b : Set α) = C := ⟨C.toFinite.toFinset, by simp⟩
  have hUb : A ∪ B ⊆ b := coe_subset.1 hUC
  have hb := card_eq_of_isBase hr hC
  obtain ⟨Q, hQ, hQc⟩ := exists_subset_card_eq (s := b \ (A ∪ B)) (n := q - 1)
    (by rw [card_sdiff_of_subset hUb, hb]; omega)
  have hQA {a : α} (ha : a ∈ A) : a ∉ Q := fun h =>
    (mem_sdiff.1 (hQ h)).2 (mem_union_left _ ha)
  have hinj : Set.InjOn (fun a => insert a Q) A := fun a ha a' ha' haa => by
    have h1 : a ∈ insert a' Q := by
      have : a ∈ insert a Q := mem_insert_self a Q
      rwa [show insert a Q = insert a' Q from haa] at this
    exact (mem_insert.1 h1).resolve_right (hQA ha)
  refine ⟨b, hC, A.image fun a => insert a Q, image_subset_iff.2 fun a ha => ?_,
    by rw [card_image_of_injOn hinj, hA], ?_⟩
  · refine mem_powersetCard.2
      ⟨insert_subset (hUb (mem_union_left _ ha)) (hQ.trans sdiff_subset), ?_⟩
    rw [card_insert_of_notMem (hQA ha), hQc]
    omega
  · rw [sum_image hinj]
    refine sum_nonneg fun a ha => linkLerayDim_nonneg (hX (fun v hv => ?_) (hT ha))
    by_contra hva
    rw [mem_insert, not_or, mem_compl, not_not] at hva
    refine mem_outside.1 hv (M.subset_closure _
      ((coe_subset.2 sdiff_subset).trans hC.subset_ground) ?_)
    refine mem_coe.2 (mem_sdiff.2 ⟨hUb hva.2, fun h => ?_⟩)
    rcases mem_insert.1 h with h | h
    · exact hva.1 h
    · exact (mem_sdiff.1 (hQ h)).2 hva.2

/-- **Proposition 6.4 of arXiv:2609.36242, the case `k = m + d - 1`.** Let `d ≥ 1`, `r ≥ d + 1` and
`k = m + d - 1 ≤ r`, and let `V` have at least `m + d` elements. If the `d`-Leray complex `X` and
the matroid `M` of rank `r` satisfy the Kim–Lew condition, then for `1 ≤ q ≤ r - k + 1` there are a
basis `B` and `p` different `q`-subsets `I` of `B` such that the sum of the link-Leray dimensions
of the sets `V ∖ Span_M(B ∖ I)` is not negative. Here `p = 1` if `k = 1` and `q = r`, and
`p = d + 1` otherwise. -/
theorem proposition_6_4 (hd1 : 1 ≤ d) (hrd : d + 1 ≤ r) (hm : 1 ≤ m) (hk : k = m + d - 1)
    (hkr : k ≤ r) (hV : m + d ≤ Fintype.card α) (hX : IsLowerSet X) (hd : IsLeray R d X)
    (hE : M.E = Set.univ) (hr : M.eRank = r) (h : KimLewCondition X M d m k) (hq : 1 ≤ q)
    (hqr : q ≤ r - k + 1) : HasSets R X M q (if k = 1 ∧ q = r then 1 else d + 1) := by
  induction m, hm using Nat.le_induction generalizing k with
  | base =>
    exact proposition_6_3 hrd (by omega) (by omega) hX hd hE hr (fun U hU => h.mem hU) hq hqr
  | succ m hm ih =>
    obtain rfl : k = m + d - 1 + 1 := by omega
    rw [ite_eq_right (by omega)]
    by_cases h' : KimLewCondition X M d m (m + d - 1)
    · have h1 := ih rfl (by omega) (by omega) h' (by omega)
      rwa [ite_eq_right (by omega)] at h1
    · obtain ⟨A, B, hA, hB, hAB, hU, hAX, hw⟩ := exists_nonface_of_not_kimLewCondition h h'
      have hUc : #(A ∪ B) = m + d - 1 + 1 := by rw [card_union_of_disjoint hAB]; omega
      obtain ⟨n, hn⟩ := exists_eRk_eq_natCast M (A ∪ B : Finset α)
      have hnk : m + d - 1 ≤ n := by rw [hn] at hU; exact_mod_cast hU
      have hnU : n ≤ m + d - 1 + 1 := by
        have h1 := M.eRk_le_encard (A ∪ B : Finset α)
        rw [hn, Set.encard_coe_eq_coe_finsetCard, hUc] at h1
        exact_mod_cast h1
      rcases hnk.eq_or_lt with hnk | hnk
      · refine lemma_6_1 hrd (by omega) hkr hq hqr hX hE hr
          (hasCertificate_of_eRk_eq hd1 hkr hX hd hE hr hA hAX (by rw [hn, hnk]) hw (by omega))
      · obtain rfl : n = m + d - 1 + 1 := by omega
        refine hasSets_of_indep hd1 hX hd hr hA hAX ?_ ?_ (fun w hwU => hw w hwU ?_) hq (by omega)
        · rw [Matroid.indep_iff_eRk_eq_encard_of_finite (finite_toSet _), hn,
            Set.encard_coe_eq_coe_finsetCard, hUc]
        · rw [← card_pos, card_compl, hUc]; omega
        · rw [← hn]
          exact M.eRk_mono (coe_subset.2 (subset_insert _ _))

variable (R X M) in
/-- The conclusion of Conjecture 2.6 of arXiv:2609.36242: with `p = 1` for `k = 1` and `p = d + 1`
for `k ≥ 2`, there are a basis `B` of `M` and `p` different subsets `I` of `B` with `r - k + 1`
elements such that the sum of the link-Leray dimensions of the sets `V ∖ Span_M(B ∖ I)` is not
negative. -/
def KimLewConclusion (d r k : ℕ) : Prop :=
  ∃ B : Finset α, M.IsBase B ∧ ∃ 𝓘 ⊆ powersetCard (r - k + 1) B, #𝓘 = (if k = 1 then 1 else d + 1) ∧
    0 ≤ ∑ I ∈ 𝓘, linkLerayDim R X (outside M (B \ I))

/-- **Theorem 2.7 of arXiv:2609.36242.** Let `d ≥ 1`, `r ≥ d + 1`, `1 ≤ m` and
`m ≤ k ≤ min {m + d, r}`, and let `V` have at least `m + d` elements. Let `X` be a `d`-Leray
complex and `M` a matroid of rank `r` on `V` that satisfy the Kim–Lew condition. If `m = 1` or
`k ≥ m + d - 1`, then the conclusion of Conjecture 2.6 holds. The matroid may have loops. -/
theorem theorem_2_7 (hd1 : 1 ≤ d) (hrd : d + 1 ≤ r) (hm : 1 ≤ m) (hmk : m ≤ k)
    (hk : k ≤ min (m + d) r) (hV : m + d ≤ Fintype.card α) (hX : IsLowerSet X) (hd : IsLeray R d X)
    (hE : M.E = Set.univ) (hr : M.eRank = r) (h : KimLewCondition X M d m k)
    (hcase : m = 1 ∨ m + d - 1 ≤ k) : KimLewConclusion R X M d r k := by
  have hif : (if k = 1 ∧ r - k + 1 = r then 1 else d + 1) = if k = 1 then 1 else d + 1 := by
    split_ifs <;> omega
  unfold KimLewConclusion
  rw [← hif]
  rcases hcase with rfl | hcase
  · exact proposition_6_3 hrd hmk (by omega) hX hd hE hr (fun U hU => h.mem hU) (by omega) le_rfl
  · rcases (by omega : k = m + d - 1 ∨ k = m + d) with hk' | rfl
    · exact proposition_6_4 hd1 hrd hm hk' (by omega) hV hX hd hE hr h (by omega) le_rfl
    · rw [ite_eq_right (by omega)]
      exact proposition_6_6 hd1 hm (by omega) hX hd hE hr h

/-- The statement of Conjecture 2.6 of arXiv:2609.36242 for the parameters `(d, r, m, k)`: if a
`d`-Leray complex `X` and a matroid `M` of rank `r` with the same finite vertex set `V`, where
`|V| ≥ max {m + d, r}`, satisfy the Kim–Lew condition, then the conclusion `KimLewConclusion` holds.
Every vertex is a face of `X` and is independent in `M`. -/
def Conjecture_2_6_for (R : Type*) [CommRing R] (d r m k : ℕ) : Prop :=
  ∀ (α : Type) [LinearOrder α] [Fintype α] (X : Set (Finset α)) (M : Matroid α),
    max (m + d) r ≤ Fintype.card α → IsLowerSet X → (∀ v, {v} ∈ X) → IsLeray R d X →
    M.E = Set.univ → (∀ v, M.Indep {v}) → M.eRank = r → KimLewCondition X M d m k →
    KimLewConclusion R X M d r k

/-- **Conjecture 2.6 of arXiv:2609.36242** as a proposition: the statement `Conjecture_2_6_for` for
all integers `d ≥ 1`, `r ≥ d + 1`, `1 ≤ m ≤ r` and `m ≤ k ≤ min {m + d, r}`. It does not hold; see
`not_conjecture_2_6`. -/
def Conjecture_2_6 (R : Type*) [CommRing R] : Prop :=
  ∀ d r m k : ℕ, 1 ≤ d → d + 1 ≤ r → 1 ≤ m → m ≤ r → m ≤ k → k ≤ min (m + d) r →
    Conjecture_2_6_for R d r m k

/-- **Theorem 2.7 of arXiv:2609.36242** as a statement on Conjecture 2.6: the conjecture holds for
the parameters `(d, r, m, k)` if `m = 1` or `k ≥ m + d - 1`. -/
theorem conjecture_2_6_for_of_le (R : Type*) [CommRing R] [IsDomain R] (hd1 : 1 ≤ d)
    (hrd : d + 1 ≤ r) (hm : 1 ≤ m) (hmk : m ≤ k) (hk : k ≤ min (m + d) r)
    (hcase : m = 1 ∨ m + d - 1 ≤ k) : Conjecture_2_6_for R d r m k :=
  fun _ _ _ _ _ hV hX _ hd hE _ hr h =>
    theorem_2_7 hd1 hrd hm hmk hk ((le_max_left _ _).trans hV) hX hd hE hr h hcase

end DimensionalHelly
