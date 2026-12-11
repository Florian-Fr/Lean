module

public import TopComb.ColoredTverberg.Cells

@[expose] public section

/-! # The factors and symmetries of special BMZ cells -/

noncomputable section

open Finset

namespace TopComb

variable {r d : ℕ}
variable {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}

theorem IsBMZSpecial.colors_of_ne (h : IsBMZSpecial r d μ) {j : Fin r}
    (hj : μ j = {Fin.last ((r - 1) * (d + 1))}) {i : Fin r} (hij : i ≠ j)
    (c : Fin (d + 1)) : ∃ v ∈ μ i, bmzCol r d v = c.castSucc := by
  obtain ⟨k, hk, hcolors⟩ := h.2
  have hjk : j = k := by
    by_contra hjk
    have hvj : Fin.last ((r - 1) * (d + 1)) ∈ μ j := by simp [hj]
    have hvk : Fin.last ((r - 1) * (d + 1)) ∈ μ k := by simp [hk]
    exact Finset.disjoint_left.mp (h.1.2.1 j k hjk) hvj hvk
  subst hjk
  exact hcolors i hij c

theorem IsBMZSpecial.star_notMem_of_ne (h : IsBMZSpecial r d μ) {j : Fin r}
    (hj : μ j = {Fin.last ((r - 1) * (d + 1))}) {i : Fin r} (hij : i ≠ j) :
    Fin.last ((r - 1) * (d + 1)) ∉ μ i := by
  intro hi
  apply Finset.disjoint_left.mp (h.1.2.1 i j hij) hi
  simp [hj]

theorem IsBMZSpecial.image_colors_of_ne (hr : 2 ≤ r) (h : IsBMZSpecial r d μ)
    {j : Fin r} (hj : μ j = {Fin.last ((r - 1) * (d + 1))})
    {i : Fin r} (hij : i ≠ j) :
    (μ i).image (bmzCol r d) = univ.erase (Fin.last (d + 1)) := by
  ext c
  induction c using Fin.lastCases with
  | last =>
    simp only [mem_erase, ne_eq, not_true_eq_false, false_and, iff_false]
    rintro hc
    obtain ⟨v, hv, hc⟩ := mem_image.mp hc
    have hvstar := (bmzCol_eq_last_iff hr).mp hc
    exact h.star_notMem_of_ne hj hij (hvstar ▸ hv)
  | cast c =>
    have hcne : c.castSucc ≠ Fin.last (d + 1) := by
      intro he
      have := congrArg Fin.val he
      have := c.isLt
      simp only [Fin.val_castSucc, Fin.val_last] at *
      omega
    constructor
    · intro _
      exact mem_erase.mpr ⟨hcne, mem_univ _⟩
    · intro _
      obtain ⟨v, hv, hc⟩ := h.colors_of_ne hj hij c
      exact mem_image.mpr ⟨v, hv, hc⟩

theorem IsBMZSpecial.card_of_ne (hr : 2 ≤ r) (h : IsBMZSpecial r d μ)
    {j : Fin r} (hj : μ j = {Fin.last ((r - 1) * (d + 1))})
    {i : Fin r} (hij : i ≠ j) : (μ i).card = d + 1 := by
  have hi : Set.InjOn (bmzCol r d) (μ i : Set (Fin ((r - 1) * (d + 1) + 1))) :=
    (h.1.1 i).2
  rw [← card_image_of_injOn hi, h.image_colors_of_ne hr hj hij]
  simp

/-- Every special cell has the top dimension `(r - 1) d`. -/
theorem IsBMZSpecial.isCell (hr : 2 ≤ r) (h : IsBMZSpecial r d μ) :
    IsCell (bmzCx r d) (fun _ => (r - 1) * (d + 1)) ((r - 1) * d) μ := by
  refine ⟨h.1, ?_⟩
  obtain ⟨j, hj, _⟩ := h.2
  have hdims : ∀ i, dims μ i = if i = j then 0 else d := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp [dims, hj]
    · simp [dims, h.card_of_ne hr hj hij, hij]
  simp only [prodDim, hdims]
  simp [Finset.sum_ite, Finset.filter_ne']

theorem IsBMZSpecial.tupAct (h : IsBMZSpecial r d μ) (π : Equiv.Perm (Fin r)) :
    IsBMZSpecial r d (tupAct π μ) := by
  refine ⟨(isPiCell_tupAct_iff π).mpr h.1, ?_⟩
  obtain ⟨j, hj, hcolors⟩ := h.2
  refine ⟨π j, by simpa using hj, ?_⟩
  intro i hij c
  have hi : π.symm i ≠ j := by
    intro he
    exact hij (by rw [← he]; simp)
  exact hcolors (π.symm i) hi c

@[simp]
theorem isBMZSpecial_tupAct_iff (π : Equiv.Perm (Fin r)) :
    IsBMZSpecial r d (tupAct π μ) ↔ IsBMZSpecial r d μ := by
  constructor
  · intro h
    simpa using h.tupAct π⁻¹
  · exact fun h => h.tupAct π

end TopComb
