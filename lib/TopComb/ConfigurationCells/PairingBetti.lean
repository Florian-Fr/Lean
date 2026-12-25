module

public import TopComb.ConfigurationCells.CellBetti
public import TopComb.ConfigurationCells.Pairing

@[expose] public section

/-!
# Pairs of cells that determine the Betti numbers

Let a `CellPairing` be given such that the coefficients of `coboundary` at the cells that belong to
no pair are zero. Then the number of these cells of codimension `i` is the dimension of
`Hⁱ(F(ℝ^d, N + 1)/𝔖_{N+1}; 𝔽₂)` (`CellPairing.finrank_unordered_eq`).

The upper bound is `CellPairing.finrank_unordered_le`. For the lower bound a coboundary that
vanishes at the cells `a ∈ upper` is zero (`CellPairing.eq_zero_of_coboundary`), hence the rank of
`coboundary d N i` is at most the number of these cells of codimension `i + 1`.
-/

noncomputable section

namespace TopComb.ConfigurationCells.CellPairing

open Module
open TopComb.Height (F H)
open TopComb.Geometry (UnorderedEuclidean)

variable {d N : ℕ} {κ : Type} [LinearOrder κ] (P : CellPairing d N κ)
  (hP : ∀ a ∈ P.unmatched, ∀ l, codim a = codim l + 1 → Even (rayPerms l a).card)

include hP in
/-- A coboundary that vanishes at the cells of larger codimension of the pairs is zero. -/
theorem eq_zero_of_coboundary {i : ℕ} (x : CellIndex d N i → F)
    (h : ∀ a, a.1 ∈ P.upper → coboundary d N i x a = 0) : coboundary d N i x = 0 := by
  classical
  obtain ⟨y, hy⟩ : ∃ y, y = coboundary d N i x := ⟨_, rfl⟩
  rw [← hy] at h ⊢
  have hy₂ : coboundary d N (i + 1) y = 0 := by
    rw [hy]
    exact LinearMap.congr_fun (coboundary_comp d N i) x
  have hex (l : CellIndex d N (i + 1)) (hl : y l ≠ 0) :
      ∃ a : CellIndex d N (i + 2), a.1 ∈ P.upper ∧ P.partner a.1 = l.1 := by
    by_contra! hn
    have hu : l.1 ∈ P.unmatched := P.mem_unmatched.mpr
      ⟨fun hu ↦ hl (h l hu), fun a ha he ↦ hn ⟨a, by rw [P.codim_eq a ha, he, l.2]⟩ ha he⟩
    refine hl ?_
    rw [hy, coboundary_apply]
    refine Finset.sum_eq_zero fun l' _ ↦ ?_
    rw [ZMod.natCast_eq_zero_iff_even.mpr (hP l.1 hu l'.1 (by rw [l.2, l'.2])), zero_mul]
  by_contra hne
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hne
  let S : Finset (CellIndex d N (i + 2)) := Finset.univ.filter fun a ↦
    a.1 ∈ P.upper ∧ ∃ l : CellIndex d N (i + 1), P.partner a.1 = l.1 ∧ y l ≠ 0
  obtain ⟨a₀, h₀, h₀'⟩ := hex l hl
  obtain ⟨a, haS, hmin⟩ := S.exists_min_image (fun a ↦ P.key a.1)
    ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀, l, h₀', hl⟩⟩
  obtain ⟨-, hau, w, hw, hyw⟩ := Finset.mem_filter.mp haS
  refine hyw ?_
  have hs := congrFun hy₂ a
  rw [coboundary_apply, Finset.sum_eq_single w] at hs
  · rwa [ZMod.natCast_eq_one_iff_odd.mpr (hw ▸ P.odd_card a.1 hau), one_mul] at hs
  · intro w' _ hne'
    by_contra h'
    have hodd := ZMod.natCast_ne_zero_iff_odd.mp (left_ne_zero_of_mul h')
    have hyw' := right_ne_zero_of_mul h'
    obtain ⟨b, hb, hbw⟩ := hex w' hyw'
    refine absurd (hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, w', hbw, hyw'⟩))
      (not_le.mpr (P.key_lt b.1 hb a.1 hau (fun he ↦ hne' (Subtype.ext ?_)) (by rw [a.2, b.2])
        (hbw ▸ hodd)))
    rw [← hbw, ← hw, he]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

include hP in
/-- The rank of the coboundary is at most the number of the pairs. -/
theorem finrank_range_coboundary_le (i : ℕ) : finrank F (LinearMap.range (coboundary d N i)) ≤
    (P.upper.filter fun a ↦ codim a = i + 1).card := by
  classical
  let r : (CellIndex d N (i + 1) → F) →ₗ[F]
      ({a // a ∈ P.upper.filter fun a ↦ codim a = i + 1} → F) :=
    LinearMap.funLeft F F fun a ↦ ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
  have hr : Function.Injective (r.domRestrict (LinearMap.range (coboundary d N i))) := by
    refine (injective_iff_map_eq_zero _).mpr fun ⟨y, x, hx⟩ hy ↦ Subtype.ext ?_
    refine hx.symm.trans (P.eq_zero_of_coboundary hP x fun a ha ↦ ?_)
    rw [hx]
    exact congrFun hy ⟨a.1, Finset.mem_filter.mpr ⟨ha, a.2⟩⟩
  refine (LinearMap.finrank_le_finrank_of_injective hr).trans (le_of_eq ?_)
  rw [finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- The cells without pair, the cells `a ∈ upper` and their partners are different cells. -/
theorem card_add_card_le (i : ℕ) : (P.unmatched.filter fun l ↦ codim l = i).card +
    (P.upper.filter fun a ↦ codim a = i).card + (P.upper.filter fun a ↦ codim a = i + 1).card ≤
      Fintype.card (CellIndex d N i) := by
  classical
  have h₁ : ((P.upper.filter fun a ↦ codim a = i + 1).image P.partner).card =
      (P.upper.filter fun a ↦ codim a = i + 1).card :=
    Finset.card_image_of_injOn (P.injOn_partner.mono fun _ h ↦ (Finset.mem_filter.mp h).1)
  rw [← h₁, ← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint,
    Fintype.card_subtype]
  · refine Finset.card_le_card fun l hl ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hl with hl | hl
    · exact (Finset.mem_union.mp hl).elim (fun h ↦ (Finset.mem_filter.mp h).2)
        fun h ↦ (Finset.mem_filter.mp h).2
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨ha, hc⟩ := Finset.mem_filter.mp ha
      have := P.codim_eq a ha
      omega
  · refine Finset.disjoint_left.mpr fun l hl hl' ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl'
    have ha := (Finset.mem_filter.mp ha).1
    rcases Finset.mem_union.mp hl with hl | hl
    · exact (P.mem_unmatched.mp (Finset.mem_filter.mp hl).1).2 a ha rfl
    · exact P.partner_notMem a ha (Finset.mem_filter.mp hl).1
  · exact Finset.disjoint_left.mpr fun l hl hl' ↦
      (P.mem_unmatched.mp (Finset.mem_filter.mp hl).1).1 (Finset.mem_filter.mp hl').1

include hP in
/-- **Betti numbers from pairs of cells.** If the coefficients of the coboundary at the cells
without pair are zero, the dimension of `Hⁱ(F(ℝ^d, N + 1)/𝔖_{N+1}; 𝔽₂)` is the number of these
cells of codimension `i`. -/
theorem finrank_unordered_eq (i : ℕ) : finrank F (H (UnorderedEuclidean d (N + 1)) i) =
    (P.unmatched.filter fun l ↦ codim l = i).card := by
  refine le_antisymm (P.finrank_unordered_le i) ?_
  have h := P.card_add_card_le i
  cases i with
  | zero =>
    obtain ⟨e⟩ := nonempty_linearEquiv_cohomology_zero d N
    rw [e.finrank_eq, coboundary_zero, LinearMap.ker_zero, finrank_top,
      finrank_fintype_fun_eq_card]
    omega
  | succ i =>
    have h₁ := finrank_unordered_add_rank d N i
    have h₂ := P.finrank_range_coboundary_le hP i
    have h₃ := P.finrank_range_coboundary_le hP (i + 1)
    omega

end TopComb.ConfigurationCells.CellPairing
