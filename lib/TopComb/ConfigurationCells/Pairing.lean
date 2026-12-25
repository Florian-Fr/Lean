module

public import TopComb.ConfigurationCells.DualClass
public import TopComb.ConfigurationCells.LinkSurjective
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot

@[expose] public section

/-!
# Removing pairs of cells

Pairs of cells `(w, a)` of the space of unordered configurations with `codim a = codim w + 1` and an
odd number of elements of `rayPerms w a` do not contribute to the bound for the Betti numbers, if
they can be ordered in a suitable way (`CellPairing`, `CellPairing.cellBound`,
`CellPairing.finrank_unordered_le`).

The charts are added in the order of the codimension; among those of the same codimension the charts
of the cells `a` of the pairs come first, in the given order. By `exists_dualClass` the class of `w`
extends to the space reached before `a` is added, and its restriction to the link of `a` is not
zero.
-/

noncomputable section

namespace TopComb.ConfigurationCells

open Module Topology
open TopComb.Height (F R H)
open TopComb.Geometry (UnorderedEuclidean)

variable {d N : ℕ}

theorem res_refl {Z : Type} [TopologicalSpace Z] {A : Set Z} (h : A ⊆ A) (i : ℕ) (x : H A i) :
    res h i x = x := Postnikov.pull_id x

theorem res_eq_zero_congr {Z : Type} [TopologicalSpace Z] {A A' B : Set Z} (e : A = A')
    (h : A ⊆ B) (h' : A' ⊆ B) (i : ℕ) (x : H B i) : res h i x = 0 ↔ res h' i x = 0 := by
  subst e
  rfl

theorem chartUnion_mono {s t : Finset (Fin N → Fin d)} (h : s ⊆ t) : chartUnion s ⊆ chartUnion t :=
  Set.biUnion_subset_biUnion_left (Finset.coe_subset.mpr h)

/-- A class on the union of the charts of codimension at most `j` that vanishes on the links of the
cells in `t`, of codimension `j + 1`, extends to the union with the charts in `t`. -/
theorem exists_extension {j : ℕ} (c : H (chartUnion (upTo d N j)) j) (t : Finset (Fin N → Fin d))
    (ht : ∀ b ∈ t, ∃ h : codim b = j + 1, res (link_subset_chartUnion h) j c = 0)
    (s : Finset (Fin N → Fin d)) (hs : ∀ l, l ∈ s ↔ codim l ≤ j ∨ l ∈ t) :
    ∃ (h : upTo d N j ⊆ s) (y : H (chartUnion s) j), res (chartUnion_mono h) j y = c := by
  classical
  induction t using Finset.induction_on generalizing s with
  | empty =>
    obtain rfl : s = upTo d N j := by ext l; simp [hs]
    exact ⟨subset_rfl, c, res_refl _ _ _⟩
  | insert b t hb ih =>
    obtain ⟨h, y, hy⟩ := ih (fun b' hb' ↦ ht b' (Finset.mem_insert_of_mem hb'))
      (upTo d N j ∪ t) fun l ↦ by simp
    obtain ⟨hbj, hbc⟩ := ht b (Finset.mem_insert_self b t)
    obtain rfl : s = insert b (upTo d N j ∪ t) := by
      ext l
      rw [hs]
      simp only [Finset.mem_insert, Finset.mem_union, mem_upTo]
      tauto
    have hle : ∀ l ∈ insert b (upTo d N j ∪ t), codim l ≤ j + 1 := by
      intro l hl
      rcases (hs l).mp hl with h | h
      · omega
      · exact (ht l h).1.le
    have hint := chartUnion_inter (s := upTo d N j ∪ t) (a := b)
      (fun l hl l' h' ↦ (hs l').mpr (.inl (by have := hle l hl; omega)))
      (by simp [hb, hbj]) fun l hl ↦ hbj ▸ hle l (Finset.mem_insert_of_mem hl)
    obtain ⟨z, hz⟩ := exists_res_eq (isOpen_chartUnion _) (isOpen_chartSet b) y (by
      rw [res_eq_zero_congr hint _ ((link_subset_chartUnion hbj).trans (chartUnion_mono h)),
        ← res_res (link_subset_chartUnion hbj) (chartUnion_mono h), hy, hbc])
    have hsub : upTo d N j ⊆ insert b (upTo d N j ∪ t) := h.trans (Finset.subset_insert _ _)
    refine ⟨hsub, ?_⟩
    have e := chartUnion_insert (s := upTo d N j ∪ t) (a := b)
    refine ⟨res e.subset j z, ?_⟩
    rw [res_res, ← hy, ← hz, res_res]

/-- Pairs of cells that can be removed: for each `a ∈ upper` the pair consists of `partner a` and
`a`. The order given by `key` is such that the class of `partner a` vanishes on the links of the
cells `b ∈ upper` of the same codimension that come before `a`. -/
structure CellPairing (d N : ℕ) (κ : Type) [LinearOrder κ] where
  /-- The cells of larger codimension of the pairs. -/
  upper : Finset (Fin N → Fin d)
  /-- The other cell of a pair. -/
  partner : (Fin N → Fin d) → Fin N → Fin d
  /-- The order in which the pairs are removed. -/
  key : (Fin N → Fin d) → κ
  one_le_codim : ∀ a ∈ upper, 1 ≤ codim (partner a)
  codim_eq : ∀ a ∈ upper, codim a = codim (partner a) + 1
  partner_notMem : ∀ a ∈ upper, partner a ∉ upper
  injOn_partner : Set.InjOn partner upper
  odd_card : ∀ a ∈ upper, Odd (rayPerms (partner a) a).card
  key_lt : ∀ a ∈ upper, ∀ b ∈ upper, a ≠ b → codim b = codim a →
    Odd (rayPerms (partner a) b).card → key a < key b

namespace CellPairing

variable {κ : Type} [LinearOrder κ] (P : CellPairing d N κ)

open Classical in
/-- The cells of `s` that do not belong to a pair of cells of `s`. -/
def unmatchedIn (s : Finset (Fin N → Fin d)) : Finset (Fin N → Fin d) :=
  s.filter fun l ↦ l ∉ P.upper ∧ ∀ a ∈ P.upper, a ∈ s → P.partner a ≠ l

theorem mem_unmatchedIn {s : Finset (Fin N → Fin d)} {l : Fin N → Fin d} :
    l ∈ P.unmatchedIn s ↔ l ∈ s ∧ l ∉ P.upper ∧ ∀ a ∈ P.upper, a ∈ s → P.partner a ≠ l := by
  simp [unmatchedIn]

/-- The cells that belong to no pair. -/
def unmatched : Finset (Fin N → Fin d) := P.unmatchedIn Finset.univ

theorem mem_unmatched {l : Fin N → Fin d} :
    l ∈ P.unmatched ↔ l ∉ P.upper ∧ ∀ a ∈ P.upper, P.partner a ≠ l := by
  simp [unmatched, mem_unmatchedIn]

open Classical in
/-- The position of a cell: first the codimension, then the order of the pairs, then the cells that
are not in `upper`. -/
def rank (a : Fin N → Fin d) : ℕ ×ₗ WithTop κ :=
  toLex (codim a, if a ∈ P.upper then (P.key a : WithTop κ) else ⊤)

theorem codim_le_of_rank_le {a b : Fin N → Fin d} (h : P.rank a ≤ P.rank b) : codim a ≤ codim b :=
  (Prod.Lex.toLex_le_toLex.mp h).elim le_of_lt fun h ↦ h.1.le

theorem rank_lt_of_codim_lt {a b : Fin N → Fin d} (h : codim a < codim b) : P.rank a < P.rank b :=
  Prod.Lex.toLex_lt_toLex.mpr (.inl h)

theorem mem_upper_of_rank_le {a b : Fin N → Fin d} (h : P.rank b ≤ P.rank a) (ha : a ∈ P.upper)
    (hc : codim b = codim a) : b ∈ P.upper ∧ P.key b ≤ P.key a := by
  rcases Prod.Lex.toLex_le_toLex.mp h with h | ⟨-, h⟩
  · exact absurd hc h.ne
  · simp only [ha, ite_true] at h
    by_cases hb : b ∈ P.upper
    · simp only [hb, ite_true, WithTop.coe_le_coe] at h
      exact ⟨hb, h⟩
    · simp only [hb, ite_false, top_le_iff, WithTop.coe_ne_top] at h

/-- Adding the chart of a cell of `upper` removes the class of its partner. -/
theorem cellBound_insert_upper [DecidableEq (Fin N → Fin d)] {s : Finset (Fin N → Fin d)}
    {a : Fin N → Fin d} (hs : Saturated (insert a s)) (has : a ∉ s)
    (hmax : ∀ l ∈ s, P.rank l ≤ P.rank a) (ha : a ∈ P.upper)
    (h : CellBound (chartUnion s) (countCells (P.unmatchedIn s))) :
    CellBound (chartUnion (insert a s)) (countCells (P.unmatchedIn (insert a s))) := by
  have hc := P.codim_eq a ha
  have hcm (l) (hl : l ∈ s) : codim l ≤ codim a := P.codim_le_of_rank_le (hmax l hl)
  have hsub (l) (hl : codim l < codim a) : l ∈ s :=
    (Finset.mem_insert.mp (hs a (Finset.mem_insert_self a s) l hl)).resolve_left
      (by rintro rfl; exact lt_irrefl _ hl)
  have hint := chartUnion_inter hs has hcm
  obtain ⟨c, hcl⟩ := exists_dualClass (P.one_le_codim a ha)
  -- the class of the partner extends to the union of the charts in `s`
  obtain ⟨hup, y, hy⟩ := exists_extension c (s.filter fun b ↦ codim b = codim a) (fun b hb ↦ by
      obtain ⟨hbs, hba⟩ := Finset.mem_filter.mp hb
      refine ⟨hba.trans hc, not_not.mp fun h₀ ↦ ?_⟩
      obtain ⟨hbu, hk⟩ := P.mem_upper_of_rank_le (hmax b hbs) ha hba
      exact absurd (P.key_lt a ha b hbu (by rintro rfl; exact has hbs) hba
        ((hcl b (hba.trans hc)).mp h₀)) (not_lt.mpr hk)) s fun l ↦ by
      rw [Finset.mem_filter]
      refine ⟨fun hl ↦ ?_, ?_⟩
      · have := hcm l hl
        by_cases he : codim l = codim a
        · exact .inr ⟨hl, he⟩
        · exact .inl (by omega)
      · rintro (h | h)
        · exact hsub l (by omega)
        · exact h.1
  rw [chartUnion_insert]
  refine h.of_isLink_of_res_ne_zero (isOpen_chartUnion s) (isOpen_chartSet a) (P.one_le_codim a ha)
    ?_ (x := y) ?_ ?_
  · rw [hint, ← hc]
    exact isLink_chartSet a
  · rw [Ne, res_eq_zero_congr hint _ ((link_subset_chartUnion hc).trans (chartUnion_mono hup)),
      ← res_res (link_subset_chartUnion hc) (chartUnion_mono hup), hy]
    exact (hcl a hc).mpr (P.odd_card a ha)
  · have hnot : P.partner a ∉ P.unmatchedIn (insert a s) := fun h ↦
      ((P.mem_unmatchedIn.mp h).2.2 a ha (Finset.mem_insert_self a s)) rfl
    rw [← countCells_insert hnot]
    congr 1
    ext l
    simp only [Finset.mem_insert, mem_unmatchedIn]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      by_cases hl : l = P.partner a
      · exact .inl hl
      · refine .inr ⟨.inr h₁, h₂, fun b hb hbs ↦ ?_⟩
        rcases hbs with rfl | hbs
        · exact Ne.symm hl
        · exact h₃ b hb hbs
    · rintro (rfl | ⟨h₁, h₂, h₃⟩)
      · exact ⟨hsub _ (by omega), P.partner_notMem a ha, fun b hb hbs he ↦
          has (P.injOn_partner hb ha he ▸ hbs)⟩
      · exact ⟨h₁.resolve_left (by rintro rfl; exact h₂ ha), h₂, fun b hb hbs ↦
          h₃ b hb (.inr hbs)⟩

/-- The bound for the union of the charts of the cells up to some position. -/
theorem cellBound_chartUnion (s : Finset (Fin N → Fin d)) :
    (∀ l ∈ s, ∀ l', P.rank l' < P.rank l → l' ∈ s) →
      CellBound (chartUnion s) (countCells (P.unmatchedIn s)) := by
  classical
  induction s using Finset.induction_on_max_value P.rank with
  | empty =>
    intro _
    have : IsEmpty ↥(chartUnion (∅ : Finset (Fin N → Fin d))) :=
      ⟨fun x ↦ by simpa [chartUnion] using x.2⟩
    exact cellBound_of_isEmpty
  | insert a s ha hmax ih =>
    intro hs
    have hsat : Saturated (insert a s) := fun l hl l' h ↦ hs l hl l' (P.rank_lt_of_codim_lt h)
    have ih := ih fun l hl l' h ↦ (Finset.mem_insert.mp
      (hs l (Finset.mem_insert_of_mem hl) l' h)).resolve_left (by
        rintro rfl
        exact absurd (hmax l hl) (not_le.mpr h))
    by_cases hau : a ∈ P.upper
    · exact P.cellBound_insert_upper hsat ha hmax hau ih
    · have hcm (l) (hl : l ∈ s) : codim l ≤ codim a := P.codim_le_of_rank_le (hmax l hl)
      have he : P.unmatchedIn (insert a s) = insert a (P.unmatchedIn s) := by
        ext l
        simp only [Finset.mem_insert, mem_unmatchedIn]
        constructor
        · rintro ⟨h₁, h₂, h₃⟩
          exact h₁.imp_right fun h₁ ↦ ⟨h₁, h₂, fun b hb hbs ↦ h₃ b hb (.inr hbs)⟩
        · rintro (rfl | ⟨h₁, h₂, h₃⟩)
          · refine ⟨.inl rfl, hau, fun b hb hbs hba ↦ ?_⟩
            have h₁ := P.codim_eq b hb
            rcases hbs with rfl | hbs
            · exact hau hb
            · have := hcm b hbs
              rw [hba] at h₁
              omega
          · refine ⟨.inr h₁, h₂, fun b hb hbs ↦ h₃ b hb (hbs.resolve_left ?_)⟩
            rintro rfl
            exact hau hb
      rw [he, countCells_insert fun h ↦ ha (P.mem_unmatchedIn.mp h).1]
      exact cellBound_insert hsat ha hcm ih

/-- The Betti numbers of the space of unordered configurations are bounded by the numbers of cells
that belong to no pair, with the same Euler characteristic. -/
theorem cellBound : CellBound (UnorderedEuclidean d (N + 1)) (countCells P.unmatched) :=
  (P.cellBound_chartUnion _ fun _ _ l' _ ↦ Finset.mem_univ l').unordered

/-- **Removing pairs of cells.** The dimension of `Hⁱ(F(ℝ^d, N + 1)/𝔖_{N+1}; 𝔽₂)` is at most the
number of cells of codimension `i` that belong to no pair. -/
theorem finrank_unordered_le (i : ℕ) : finrank F (H (UnorderedEuclidean d (N + 1)) i) ≤
    (P.unmatched.filter fun l ↦ codim l = i).card :=
  P.cellBound.finrank_le i

end CellPairing

end TopComb.ConfigurationCells
