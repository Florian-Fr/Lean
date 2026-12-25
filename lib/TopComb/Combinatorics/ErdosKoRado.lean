module

public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import PaperLib.Combinatorics.SetFamily.ErdosKoRado

/-!
# Intersection theorems for antichains of finite sets

P. Erdős, C. Ko and R. Rado, *Intersection theorems for systems of finite sets*, Quart. J. Math.
Oxford Ser. (2) 12 (1961), 313–320.

Let `𝒜` be a family of subsets of a set with `m` elements, each with at most `l` elements.

* `TopComb.card_le_choose_of_intersecting_antichain`,
  `TopComb.card_lt_choose_of_intersecting_antichain`: if no member of `𝒜` contains another one, any
  two members intersect and `2l ≤ m`, then `𝒜` has at most `C(m - 1, l - 1)` members, and fewer if
  some member has less than `l` elements.
* `TopComb.tIntersecting_alternative_of_sized`, `TopComb.tIntersecting_alternative_of_antichain`:
  let any two members have at least `k` common elements, and let all members have exactly `l`
  elements, or let `𝒜` be an antichain with `2l ≤ 1 + k + m`. Then either all members have `k`
  common elements and there are at most `C(m - k, l - k)` of them, or there are at most
  `C(l, k)³ C(m - k - 1, l - k - 1)` of them.
* `TopComb.card_le_choose_of_tIntersecting_sized`,
  `TopComb.card_le_choose_of_tIntersecting_antichain`: under the same hypotheses there are at most
  `C(m - k, l - k)` members if `m ≥ k + (l - k) C(l, k)³`.

For the first result the members with the least number of elements are replaced by the sets with
one more element that contain them, until all members have `l` elements. For the second one, fix a
member `A`. Every member contains a set `T` of `k` elements of `A`. If some member `B` does not
contain `T`, every member that contains `T` contains also an element of `B` outside of `T`.
-/

@[expose] public section

open Finset
open scoped FinsetFamily

namespace TopComb

variable {α : Type*} [Fintype α] [DecidableEq α] {𝒜 : Finset (Finset α)} {k l : ℕ}

/-! ### Intersecting antichains -/

/-- The upper shadow of a family of `r`-sets in a set of `m ≥ 2r + 2` elements is larger than the
family. -/
private theorem card_lt_card_upShadow {r : ℕ} (h : (𝒜 : Set (Finset α)).Sized r)
    (hr : 2 * (r + 1) ≤ Fintype.card α) (hne : 𝒜.Nonempty) : #𝒜 < #(∂⁺ 𝒜) := by
  have hc : (𝒜ᶜˢ : Set (Finset α)).Sized (Fintype.card α - r) := fun A hA => by
    have := h (mem_compls.mp (mem_coe.mp hA))
    rw [card_compl] at this
    have := card_le_univ A
    omega
  have h1 := local_lubell_yamamoto_meshalkin_inequality_mul hc
  rw [shadow_compls, card_compls, card_compls,
    show Fintype.card α - (Fintype.card α - r) + 1 = r + 1 by omega] at h1
  by_contra! hle
  have h2 := h1.trans (Nat.mul_le_mul_right (r + 1) hle)
  have := Nat.le_of_mul_le_mul_left h2 hne.card_pos
  omega

/-- An intersecting antichain of sets with at most `l` elements, `2l ≤ m`, is at most as large as
some intersecting family of `l`-sets, and smaller if it has a member with less than `l` elements. -/
private theorem exists_sized_of_antichain (hl : 2 * l ≤ Fintype.card α) (d : ℕ)
    (hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α))) (hint : (𝒜 : Set (Finset α)).Intersecting)
    (hle : ∀ A ∈ 𝒜, #A ≤ l) (hd : ∀ A ∈ 𝒜, l ≤ #A + d) :
    ∃ ℬ : Finset (Finset α), (ℬ : Set (Finset α)).Sized l ∧ (ℬ : Set (Finset α)).Intersecting ∧
      #𝒜 ≤ #ℬ ∧ ((∃ A ∈ 𝒜, #A < l) → #𝒜 < #ℬ) := by
  induction d generalizing 𝒜 with
  | zero =>
    exact ⟨𝒜, fun A hA => le_antisymm (hle A hA) (hd A hA), hint, le_rfl,
      fun ⟨A, hA, hlt⟩ => absurd (hd A hA) (by omega)⟩
  | succ d ih =>
    let 𝒜₀ := 𝒜.filter fun A => #A + d + 1 = l
    by_cases h₀ : 𝒜₀ = ∅
    · refine ih hanti hint hle fun A hA => ?_
      have h1 := hd A hA
      have h2 : ¬ #A + d + 1 = l := fun h => notMem_empty A (h₀ ▸ mem_filter.mpr ⟨hA, h⟩)
      omega
    have hne : 𝒜₀.Nonempty := nonempty_iff_ne_empty.mpr h₀
    have hmem₀ : ∀ {A}, A ∈ 𝒜₀ → A ∈ 𝒜 ∧ #A + d + 1 = l := fun hA => mem_filter.mp hA
    have hsub : ∀ {B}, B ∈ ∂⁺ 𝒜₀ → ∃ A ∈ 𝒜, A ⊆ B ∧ #A + d + 1 = l ∧ #B = #A + 1 := fun hB => by
      obtain ⟨A, hA, hAB, hc⟩ := mem_upShadow_iff_exists_mem_card_add_one.mp hB
      exact ⟨A, (hmem₀ hA).1, hAB, (hmem₀ hA).2, hc⟩
    -- Every member of the new family contains a member of the old one.
    let 𝒜₁ := 𝒜.filter fun A => ¬ #A + d + 1 = l
    have hmem₁ : ∀ {A}, A ∈ 𝒜₁ → A ∈ 𝒜 ∧ ¬ #A + d + 1 = l := fun hA => mem_filter.mp hA
    have hdisj : Disjoint 𝒜₁ (∂⁺ 𝒜₀) := disjoint_left.mpr fun B hB hB' => by
      obtain ⟨A, hA, hAB, -, hc⟩ := hsub hB'
      have := hanti.eq hA (hmem₁ hB).1 hAB
      rw [← this] at hc
      omega
    have hold : ∀ B ∈ 𝒜₁ ∪ ∂⁺ 𝒜₀, ∃ A ∈ 𝒜, A ⊆ B := fun B hB => by
      rcases mem_union.mp hB with hB | hB
      · exact ⟨B, (hmem₁ hB).1, Subset.rfl⟩
      · obtain ⟨A, hA, hAB, -⟩ := hsub hB
        exact ⟨A, hA, hAB⟩
    have hlt : #𝒜 < #(𝒜₁ ∪ ∂⁺ 𝒜₀) := by
      rw [card_union_of_disjoint hdisj,
        ← card_filter_add_card_filter_not (s := 𝒜) (fun A => #A + d + 1 = l), Nat.add_comm]
      refine Nat.add_lt_add_left (card_lt_card_upShadow (r := l - d - 1) (fun A hA => ?_) ?_ hne) _
      · have := (hmem₀ (mem_coe.mp hA)).2
        omega
      · obtain ⟨A, hA⟩ := hne
        have := (hmem₀ hA).2
        omega
    obtain ⟨ℬ, h1, h2, h3, -⟩ := ih (𝒜 := 𝒜₁ ∪ ∂⁺ 𝒜₀)
      (by
        intro B hB C hC hBC hsubBC
        rcases mem_union.mp (mem_coe.mp hB) with hB | hB <;>
          rcases mem_union.mp (mem_coe.mp hC) with hC | hC
        · exact hanti (hmem₁ hB).1 (hmem₁ hC).1 hBC hsubBC
        · obtain ⟨A, hA, hAC, hAc, hc⟩ := hsub hC
          have h1 := card_le_card hsubBC
          have h2 := hd B (hmem₁ hB).1
          have h3 := (hmem₁ hB).2
          exact hBC (eq_of_subset_of_card_le hsubBC (by omega))
        · obtain ⟨A, hA, hAB, -, hc⟩ := hsub hB
          have h1 := hanti.eq hA (hmem₁ hC).1 (hAB.trans hsubBC)
          have h2 := card_le_card hsubBC
          rw [← h1] at h2
          omega
        · obtain ⟨A, -, -, hA, hc⟩ := hsub hB
          obtain ⟨A', -, -, hA', hc'⟩ := hsub hC
          exact hBC (eq_of_subset_of_card_le hsubBC (by omega)))
      (by
        intro B hB C hC hBC
        obtain ⟨A, hA, hAB⟩ := hold B hB
        obtain ⟨A', hA', hAC⟩ := hold C hC
        exact hint hA hA' (hBC.mono hAB hAC))
      (by
        intro B hB
        rcases mem_union.mp hB with hB | hB
        · exact hle B (hmem₁ hB).1
        · obtain ⟨A, -, -, hA, hc⟩ := hsub hB
          omega)
      (by
        intro B hB
        rcases mem_union.mp hB with hB | hB
        · have h1 := hd B (hmem₁ hB).1
          have h2 := (hmem₁ hB).2
          omega
        · obtain ⟨A, -, -, hA, hc⟩ := hsub hB
          omega)
    exact ⟨ℬ, h1, h2, hlt.le.trans h3, fun _ => hlt.trans_le h3⟩

/-- **The Erdős–Ko–Rado theorem for antichains**, Theorem 1 of P. Erdős, C. Ko and R. Rado,
*Intersection theorems for systems of finite sets* (1961). Let `𝒜` be a family of pairwise
intersecting subsets of a set with `m` elements, none of which contains another one. If all of them
have at most `l` elements, where `1 ≤ l` and `2l ≤ m`, then `𝒜` has at most `C(m - 1, l - 1)`
members. -/
theorem card_le_choose_of_intersecting_antichain (h1 : 1 ≤ l) (hl : 2 * l ≤ Fintype.card α)
    (hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α))) (hint : (𝒜 : Set (Finset α)).Intersecting)
    (hle : ∀ A ∈ 𝒜, #A ≤ l) : #𝒜 ≤ (Fintype.card α - 1).choose (l - 1) := by
  obtain ⟨ℬ, hs, hi, hc, -⟩ := exists_sized_of_antichain hl l hanti hint hle fun _ _ => by omega
  exact hc.trans (PaperLib.Finset.card_le_choose_pred_of_sized_intersecting h1 hl hs hi)

/-- **The Erdős–Ko–Rado theorem for antichains, strict inequality**, Theorem 1 of P. Erdős, C. Ko
and R. Rado, *Intersection theorems for systems of finite sets* (1961). If, moreover, some member
of `𝒜` has less than `l` elements, then `𝒜` has less than `C(m - 1, l - 1)` members. -/
theorem card_lt_choose_of_intersecting_antichain (h1 : 1 ≤ l) (hl : 2 * l ≤ Fintype.card α)
    (hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α))) (hint : (𝒜 : Set (Finset α)).Intersecting)
    (hle : ∀ A ∈ 𝒜, #A ≤ l) (hlt : ∃ A ∈ 𝒜, #A < l) :
    #𝒜 < (Fintype.card α - 1).choose (l - 1) := by
  obtain ⟨ℬ, hs, hi, -, hc⟩ := exists_sized_of_antichain hl l hanti hint hle fun _ _ => by omega
  exact (hc hlt).trans_le (PaperLib.Finset.card_le_choose_pred_of_sized_intersecting h1 hl hs hi)

/-! ### Families with larger intersections -/

omit [DecidableEq α] in
/-- An antichain of sets with at most `r` elements in a set of `N` elements, `2r ≤ N + 1`, has at
most `C(N, r)` members. -/
theorem _root_.IsAntichain.card_le_choose_of_card_le {r : ℕ}
    (hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α))) (hr : 2 * r ≤ Fintype.card α + 1)
    (hle : ∀ A ∈ 𝒜, #A ≤ r) : #𝒜 ≤ (Fintype.card α).choose r := by
  have hmono : ∀ i ≤ r, (Fintype.card α).choose i ≤ (Fintype.card α).choose r := by
    intro i hi
    clear hle hanti
    induction r with
    | zero => rw [Nat.le_zero.mp hi]
    | succ r ih =>
      rcases Nat.lt_or_ge i (r + 1) with h | h
      · refine (ih (by omega) (by omega)).trans ?_
        refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos r)
        rw [Nat.succ_eq_add_one, Nat.choose_succ_right_eq]
        exact Nat.mul_le_mul_left _ (by omega)
      · rw [le_antisymm hi h]
  have hpos : ∀ A ∈ 𝒜, 0 < (Fintype.card α).choose #A := fun A _ =>
    Nat.choose_pos (card_le_univ A)
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
  · simp
  have hr0 : (0 : ℚ) < (Fintype.card α).choose r := by
    exact_mod_cast (hpos A₀ hA₀).trans_le (hmono _ (hle A₀ hA₀))
  have h1 := lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℚ) hanti
  have h2 : (#𝒜 : ℚ) * ((Fintype.card α).choose r : ℚ)⁻¹ ≤ 1 := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ fun A hA => ?_).trans h1
    exact inv_anti₀ (by exact_mod_cast hpos A hA) (by exact_mod_cast hmono _ (hle A hA))
  rw [mul_inv_le_iff₀ hr0, one_mul] at h2
  exact_mod_cast h2

/-- The members of a family that contain a set `U`, considered as subsets of the complement of
`U`. -/
private def link (𝒜 : Finset (Finset α)) (U : Finset α) : Finset (Finset {x // x ∉ U}) :=
  {A ∈ 𝒜 | U ⊆ A}.image fun A => A.subtype (· ∉ U)

omit [Fintype α] in
private theorem subset_of_subtype_subset {U A B : Finset α} (hB : U ⊆ B)
    (h : A.subtype (· ∉ U) ⊆ B.subtype (· ∉ U)) : A ⊆ B := fun x hx => by
  by_cases hxU : x ∈ U
  · exact hB hxU
  · exact mem_subtype.mp (h (mem_subtype (a := ⟨x, hxU⟩).mpr hx))

omit [Fintype α] in
private theorem card_link (𝒜 : Finset (Finset α)) (U : Finset α) :
    #(link 𝒜 U) = #{A ∈ 𝒜 | U ⊆ A} :=
  card_image_of_injOn fun _ hA _ hB h =>
    Subset.antisymm (subset_of_subtype_subset (mem_filter.mp hB).2 (subset_of_eq h))
      (subset_of_subtype_subset (mem_filter.mp hA).2 (subset_of_eq h.symm))

omit [Fintype α] in
private theorem exists_of_mem_link {U : Finset α} {B : Finset {x // x ∉ U}} (hB : B ∈ link 𝒜 U) :
    ∃ A ∈ 𝒜, U ⊆ A ∧ A.subtype (· ∉ U) = B ∧ #B = #A - #U := by
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
  obtain ⟨hA, hUA⟩ := mem_filter.mp hA
  refine ⟨A, hA, hUA, rfl, ?_⟩
  rw [card_subtype, ← card_sdiff_of_subset hUA]
  congr 1
  ext x
  simp

private theorem card_compl_type (U : Finset α) :
    Fintype.card {x // x ∉ U} = Fintype.card α - #U := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

/-- At most `C(m - u, l - u)` sets with `l` elements contain a given set with `u` elements. -/
private theorem card_filter_superset_le_of_sized (h : (𝒜 : Set (Finset α)).Sized l)
    (U : Finset α) : #{A ∈ 𝒜 | U ⊆ A} ≤ (Fintype.card α - #U).choose (l - #U) := by
  rw [← card_link, ← card_compl_type]
  refine (card_le_card fun B hB => ?_).trans (card_powersetCard _ univ).le
  obtain ⟨A, hA, -, -, hc⟩ := exists_of_mem_link hB
  rw [mem_powersetCard_univ, hc, h hA]

/-- At most `C(m - u, l - u)` members of an antichain of sets with at most `l` elements contain a
given set with `u` elements, if `2l ≤ m + u + 1`. -/
private theorem card_filter_superset_le_of_antichain
    (hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α))) (hle : ∀ A ∈ 𝒜, #A ≤ l) (U : Finset α)
    (hU : #U ≤ l) (hl : 2 * l ≤ Fintype.card α + #U + 1) :
    #{A ∈ 𝒜 | U ⊆ A} ≤ (Fintype.card α - #U).choose (l - #U) := by
  rw [← card_link, ← card_compl_type]
  refine IsAntichain.card_le_choose_of_card_le ?_ ?_ fun B hB => ?_
  · intro B hB C hC hBC hsub
    obtain ⟨A, hA, -, rfl, -⟩ := exists_of_mem_link (mem_coe.mp hB)
    obtain ⟨A', hA', hU', rfl, -⟩ := exists_of_mem_link (mem_coe.mp hC)
    exact hBC (by rw [hanti.eq hA hA' (subset_of_subtype_subset hU' hsub)])
  · rw [card_compl_type]
    have := card_le_univ U
    omega
  · obtain ⟨A, hA, -, -, hc⟩ := exists_of_mem_link hB
    have := hle A hA
    omega

/-- The counting argument: if not all members of a `k`-intersecting family contain a common set of
`k` elements, every member contains one of the sets `T ∪ {x}`, where `T` is a set of `k` elements
of a fixed member and `x` is one of at most `l` elements that depend on `T`. -/
private theorem card_le_of_inf_card_lt (hle : ∀ A ∈ 𝒜, #A ≤ l) (hne : 𝒜.Nonempty)
    (hint : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, k ≤ #(A ∩ B)) (hinf : #(𝒜.inf id) < k) {b : ℕ}
    (hb : ∀ U : Finset α, #U = k + 1 → #{A ∈ 𝒜 | U ⊆ A} ≤ b) : #𝒜 ≤ l.choose k * (l * b) := by
  obtain ⟨A, hA⟩ := hne
  have hB : ∀ T ∈ A.powersetCard k, ∃ B ∈ 𝒜, ¬ T ⊆ B := fun T hT => by
    by_contra! hcon
    have h1 : T ⊆ 𝒜.inf id := Finset.le_inf hcon
    have h2 := card_le_card h1
    rw [(mem_powersetCard.mp hT).2] at h2
    omega
  choose! B hB hTB using hB
  have hsub : 𝒜 ⊆ (A.powersetCard k).biUnion fun T => (B T \ T).biUnion fun x =>
      {C ∈ 𝒜 | insert x T ⊆ C} := fun C hC => by
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (hint A hA C hC)
    have hT' : T ∈ A.powersetCard k := mem_powersetCard.mpr ⟨hT.trans inter_subset_left, hTc⟩
    -- The set `C ∩ B T` has at least `k` elements and is not contained in `T`.
    have hnot : ¬ C ∩ B T ⊆ T := fun h => hTB T hT' <| by
      have h1 := eq_of_subset_of_card_le h (by rw [hTc]; exact hint C hC _ (hB T hT'))
      exact h1.ge.trans inter_subset_right
    obtain ⟨x, hx, hxT⟩ := not_subset.mp hnot
    refine mem_biUnion.mpr ⟨T, hT', mem_biUnion.mpr ⟨x, mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxT⟩,
      mem_filter.mpr ⟨hC, insert_subset (mem_inter.mp hx).1 (hT.trans inter_subset_right)⟩⟩⟩
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ (l * b) fun T hT => ?_).trans ?_)
  · have h1 : #((B T \ T).biUnion fun x => {C ∈ 𝒜 | insert x T ⊆ C}) ≤ #(B T \ T) * b :=
      card_biUnion_le_card_mul _ _ _ fun x hx => hb _ <| by
        rw [card_insert_of_notMem (mem_sdiff.mp hx).2, (mem_powersetCard.mp hT).2]
    exact h1.trans (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans (hle _ (hB T hT))))
  · rw [card_powersetCard]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_choose k (hle A hA))

private theorem le_choose_of_lt {l k : ℕ} (h0 : 1 ≤ k) (hk : k < l) : l ≤ l.choose k := by
  induction l with
  | zero => omega
  | succ l ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rcases Nat.lt_or_ge (j + 1) l with h | h
    · have h1 := ih h
      have h2 : 0 < l.choose j := Nat.choose_pos (by omega)
      rw [Nat.choose_succ_succ']
      omega
    · obtain rfl : l = j + 1 := by omega
      rw [Nat.choose_succ_self_right]

/-- The two alternatives for a `k`-intersecting family, from bounds for the number of members that
contain a set of `k` or `k + 1` elements. -/
private theorem alternative_of_bounds (hle : ∀ A ∈ 𝒜, #A ≤ l) (hne : 𝒜.Nonempty)
    (hint : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, k ≤ #(A ∩ B))
    (htwo : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → k < l ∧ l < Fintype.card α)
    (h0 : ∀ U : Finset α, #U = k → #{A ∈ 𝒜 | U ⊆ A} ≤ (Fintype.card α - k).choose (l - k))
    (h1 : k < l → ∀ U : Finset α, #U = k + 1 →
      #{A ∈ 𝒜 | U ⊆ A} ≤ (Fintype.card α - (k + 1)).choose (l - (k + 1))) :
    (k ≤ #(𝒜.inf id) ∧ #𝒜 ≤ (Fintype.card α - k).choose (l - k)) ∨
      (#(𝒜.inf id) < k ∧ k < l ∧ l < Fintype.card α ∧
        #𝒜 ≤ l.choose k ^ 3 * (Fintype.card α - k - 1).choose (l - k - 1)) := by
  rcases Nat.lt_or_ge #(𝒜.inf id) k with hinf | hinf
  · right
    obtain ⟨A, hA⟩ := hne
    obtain ⟨B, hB, hAB⟩ : ∃ B ∈ 𝒜, A ≠ B := by
      by_contra! hcon
      have h2 : A ⊆ 𝒜.inf id := Finset.le_inf fun B hB => (hcon B hB).le
      have h3 := card_le_card h2
      have h4 := hint A hA A hA
      rw [inter_self] at h4
      omega
    obtain ⟨hkl, hlm⟩ := htwo A hA B hB hAB
    refine ⟨hinf, hkl, hlm, (card_le_of_inf_card_lt hle ⟨A, hA⟩ hint hinf (h1 hkl)).trans ?_⟩
    rw [Nat.sub_sub, Nat.sub_sub, pow_succ', mul_assoc]
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
    exact (le_choose_of_lt (by omega) hkl).trans (Nat.le_self_pow two_ne_zero _)
  · obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hinf
    refine Or.inl ⟨hinf, (card_le_card fun A hA => ?_).trans (h0 T hTc)⟩
    exact mem_filter.mpr ⟨hA, hT.trans (Finset.inf_le (f := id) hA)⟩

/-- **The Erdős–Ko–Rado theorem for `k`-intersecting families, uniform case**, Theorem 2 (a) of
P. Erdős, C. Ko and R. Rado, *Intersection theorems for systems of finite sets* (1961). Let `𝒜` be
a nonempty family of `l`-sets in a set with `m` elements, any two of which have at least `k` common
elements. Then either all members have `k` common elements and there are at most `C(m - k, l - k)`
members, or `k < l < m` and there are at most `C(l, k)³ C(m - k - 1, l - k - 1)` members. -/
theorem tIntersecting_alternative_of_sized (hs : (𝒜 : Set (Finset α)).Sized l) (hne : 𝒜.Nonempty)
    (hint : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, k ≤ #(A ∩ B)) :
    (k ≤ #(𝒜.inf id) ∧ #𝒜 ≤ (Fintype.card α - k).choose (l - k)) ∨
      (#(𝒜.inf id) < k ∧ k < l ∧ l < Fintype.card α ∧
        #𝒜 ≤ l.choose k ^ 3 * (Fintype.card α - k - 1).choose (l - k - 1)) := by
  refine alternative_of_bounds (fun A hA => (hs hA).le) hne hint (fun A hA B hB hAB => ?_)
    (fun U hU => ?_) fun _ U hU => ?_
  · have h1 : A ∩ B ⊂ A := by
      refine inter_subset_left.ssubset_of_ne fun h => hAB ?_
      exact eq_of_subset_of_card_le (inter_eq_left.mp h) (by rw [hs hA, hs hB])
    have h2 := card_lt_card h1
    have h3 := hint A hA B hB
    have h4 : A ≠ univ := fun h => hAB <| by
      rw [h]
      exact (eq_univ_of_card B (by rw [hs hB, ← hs hA, h, card_univ])).symm
    have h5 := card_lt_univ_of_notMem (not_forall.mp (mt eq_univ_iff_forall.mpr h4)).choose_spec
    rw [hs hA] at h2 h5
    omega
  · simpa only [hU] using card_filter_superset_le_of_sized hs U
  · simpa only [hU] using card_filter_superset_le_of_sized hs U

/-- **The Erdős–Ko–Rado theorem for `k`-intersecting antichains**, Theorem 2 (a) of P. Erdős, C. Ko
and R. Rado, *Intersection theorems for systems of finite sets* (1961). Let `𝒜` be a nonempty
family of sets with at most `l` elements in a set with `m` elements, none of which contains another
one and any two of which have at least `k` common elements, and let `2l ≤ 1 + k + m`. Then either
all members have `k` common elements and there are at most `C(m - k, l - k)` members, or `k < l < m`
and there are at most `C(l, k)³ C(m - k - 1, l - k - 1)` members. -/
theorem tIntersecting_alternative_of_antichain (hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α)))
    (hle : ∀ A ∈ 𝒜, #A ≤ l) (hl : 2 * l ≤ 1 + k + Fintype.card α) (hne : 𝒜.Nonempty)
    (hint : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, k ≤ #(A ∩ B)) :
    (k ≤ #(𝒜.inf id) ∧ #𝒜 ≤ (Fintype.card α - k).choose (l - k)) ∨
      (#(𝒜.inf id) < k ∧ k < l ∧ l < Fintype.card α ∧
        #𝒜 ≤ l.choose k ^ 3 * (Fintype.card α - k - 1).choose (l - k - 1)) := by
  have hkl : k ≤ l := by
    obtain ⟨A, hA⟩ := hne
    have h1 := hint A hA A hA
    rw [inter_self] at h1
    exact h1.trans (hle A hA)
  refine alternative_of_bounds hle hne hint (fun A hA B hB hAB => ?_)
    (fun U hU => ?_) fun hkl' U hU => ?_
  · have h1 : A ∩ B ⊂ A := inter_subset_left.ssubset_of_ne fun h =>
      hanti hA hB hAB (inter_eq_left.mp h)
    have h2 : A ∩ B ⊂ B := inter_subset_right.ssubset_of_ne fun h =>
      hanti hB hA hAB.symm (inter_eq_right.mp h)
    have h3 := card_lt_card h1
    have h4 := card_lt_card h2
    have h5 := hint A hA B hB
    have h6 := card_union_add_card_inter A B
    have h7 := card_le_univ (A ∪ B)
    have h8 := hle A hA
    omega
  · simpa only [hU] using
      card_filter_superset_le_of_antichain hanti hle U (hU ▸ hkl) (by rw [hU]; omega)
  · simpa only [hU] using
      card_filter_superset_le_of_antichain hanti hle U (hU ▸ hkl') (by rw [hU]; omega)

private theorem card_le_of_alternative (hm : k + (l - k) * l.choose k ^ 3 ≤ Fintype.card α)
    (h : (k ≤ #(𝒜.inf id) ∧ #𝒜 ≤ (Fintype.card α - k).choose (l - k)) ∨
      (#(𝒜.inf id) < k ∧ k < l ∧ l < Fintype.card α ∧
        #𝒜 ≤ l.choose k ^ 3 * (Fintype.card α - k - 1).choose (l - k - 1))) :
    #𝒜 ≤ (Fintype.card α - k).choose (l - k) := by
  rcases h with ⟨-, h⟩ | ⟨-, hkl, hlm, h⟩
  · exact h
  refine h.trans (Nat.le_of_mul_le_mul_left ?_ (show 0 < l - k by omega))
  obtain ⟨p, hp⟩ : ∃ p, l - k = p + 1 := ⟨l - k - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card α - k = q + 1 := ⟨Fintype.card α - k - 1, by omega⟩
  have h1 := Nat.add_one_mul_choose_eq q p
  rw [hp] at hm
  rw [hp, hq, Nat.add_sub_cancel, Nat.add_sub_cancel, ← mul_assoc,
    Nat.mul_comm (p + 1) (Nat.choose _ _), ← h1]
  exact Nat.mul_le_mul_right _ (by omega)

/-- **The Erdős–Ko–Rado theorem for `k`-intersecting families of `l`-sets**, Theorem 2 (b) of
P. Erdős, C. Ko and R. Rado, *Intersection theorems for systems of finite sets* (1961). If any two
members of a family of `l`-sets in a set with `m ≥ k + (l - k) C(l, k)³` elements have at least `k`
common elements, then there are at most `C(m - k, l - k)` members. -/
theorem card_le_choose_of_tIntersecting_sized (hs : (𝒜 : Set (Finset α)).Sized l)
    (hint : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, k ≤ #(A ∩ B))
    (hm : k + (l - k) * l.choose k ^ 3 ≤ Fintype.card α) :
    #𝒜 ≤ (Fintype.card α - k).choose (l - k) := by
  rcases 𝒜.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact card_le_of_alternative hm (tIntersecting_alternative_of_sized hs hne hint)

/-- **The Erdős–Ko–Rado theorem for `k`-intersecting antichains, large ground sets**, Theorem 2 (b)
of P. Erdős, C. Ko and R. Rado, *Intersection theorems for systems of finite sets* (1961). Let `𝒜`
be a family of sets with at most `l` elements in a set with `m` elements, none of which contains
another one and any two of which have at least `k` common elements. If `2l ≤ 1 + k + m` and
`m ≥ k + (l - k) C(l, k)³`, then there are at most `C(m - k, l - k)` members. -/
theorem card_le_choose_of_tIntersecting_antichain
    (hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α))) (hle : ∀ A ∈ 𝒜, #A ≤ l)
    (hl : 2 * l ≤ 1 + k + Fintype.card α) (hint : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, k ≤ #(A ∩ B))
    (hm : k + (l - k) * l.choose k ^ 3 ≤ Fintype.card α) :
    #𝒜 ≤ (Fintype.card α - k).choose (l - k) := by
  rcases 𝒜.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact card_le_of_alternative hm (tIntersecting_alternative_of_antichain hanti hle hl hne hint)

end TopComb
