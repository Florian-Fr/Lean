module

public import TopComb.ColoredTverberg.Special
public import TopComb.ColoredTverberg.Owner

@[expose] public section

/-!
# Counting the special BMZ cells

Choose the singleton row. For each ordinary color, its vertices biject with the other rows.
These choices are independent, giving `r · ((r - 1)!)^(d + 1)` cells.
-/

noncomputable section

open Finset

namespace TopComb

variable {r d : ℕ}

/-- A distinguished row and a bijective assignment of each ordinary color to the other rows. -/
abbrev BMZAssignment (r d : ℕ) :=
  Σ j : Fin r, Fin (d + 1) → (Fin (r - 1) ≃ {i : Fin r // i ≠ j})

/-- The special cell reconstructed from its color assignments. -/
def bmzAssignmentCell (a : BMZAssignment r d) (i : Fin r) :
    Finset (Fin ((r - 1) * (d + 1) + 1)) :=
  if hi : i = a.1 then {Fin.last ((r - 1) * (d + 1))}
  else univ.image fun c : Fin (d + 1) => bmzVertex r d c ((a.2 c).symm ⟨i, hi⟩)

@[simp]
theorem bmzAssignmentCell_self (a : BMZAssignment r d) :
    bmzAssignmentCell a a.1 = {Fin.last ((r - 1) * (d + 1))} := by
  simp [bmzAssignmentCell]

theorem bmzAssignmentCell_of_ne (a : BMZAssignment r d) {i : Fin r} (hi : i ≠ a.1) :
    bmzAssignmentCell a i =
      univ.image (fun c : Fin (d + 1) => bmzVertex r d c ((a.2 c).symm ⟨i, hi⟩)) := by
  simp [bmzAssignmentCell, hi]

@[simp]
theorem star_mem_bmzAssignmentCell_iff (a : BMZAssignment r d) (i : Fin r) :
    Fin.last ((r - 1) * (d + 1)) ∈ bmzAssignmentCell a i ↔ i = a.1 := by
  by_cases hi : i = a.1
  · subst hi
    simp
  · rw [bmzAssignmentCell_of_ne a hi]
    constructor
    · intro hs
      obtain ⟨c, _, hc⟩ := mem_image.mp hs
      exact False.elim ((bmzVertex_lt_last r d c ((a.2 c).symm ⟨i, hi⟩)).ne hc)
    · exact fun h => (hi h).elim

theorem bmzVertex_mem_assignment_iff (a : BMZAssignment r d) (c : Fin (d + 1))
    (k : Fin (r - 1)) (i : Fin r) :
    bmzVertex r d c k ∈ bmzAssignmentCell a i ↔ (a.2 c k).val = i := by
  by_cases hi : i = a.1
  · subst hi
    have hv := (bmzVertex_lt_last r d c k).ne
    have hk := (a.2 c k).property
    simp [hv, hk]
  · rw [bmzAssignmentCell_of_ne a hi]
    constructor
    · intro hv
      obtain ⟨c', _, he⟩ := mem_image.mp hv
      have hcc : c' = c := by
        have hc := congrArg (bmzCol r d) he
        simpa using hc
      subst c'
      have hkk := bmzVertex_injective r d c he
      have hh := congrArg (a.2 c) hkk
      simpa using (congrArg Subtype.val hh).symm
    · intro hk
      refine mem_image.mpr ⟨c, mem_univ _, ?_⟩
      congr 1
      apply (a.2 c).injective
      simp only [Equiv.apply_symm_apply]
      exact Subtype.ext hk.symm

theorem isBMZSpecial_bmzAssignmentCell (a : BMZAssignment r d) :
    IsBMZSpecial r d (bmzAssignmentCell a) := by
  refine ⟨isPiCell_const_iff.mpr ⟨?_, ?_⟩, a.1, bmzAssignmentCell_self a, ?_⟩
  · intro i
    by_cases hi : i = a.1
    · subst hi
      simp
    · rw [bmzAssignmentCell_of_ne a hi, Cx.mem_rainbow_faces]
      refine ⟨image_nonempty.mpr ⟨0, mem_univ _⟩, ?_⟩
      intro v hv w hw hcol
      obtain ⟨c, _, rfl⟩ := mem_image.mp hv
      obtain ⟨c', _, rfl⟩ := mem_image.mp hw
      have hc : c = c' := by simpa using hcol
      subst hc
      rfl
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    by_cases hi : i = a.1
    · subst hi
      have hv : v = Fin.last ((r - 1) * (d + 1)) := by simpa using hvi
      subst hv
      exact hij ((star_mem_bmzAssignmentCell_iff a j).mp hvj).symm
    · rw [bmzAssignmentCell_of_ne a hi] at hvi
      obtain ⟨c, _, rfl⟩ := mem_image.mp hvi
      have hj := (bmzVertex_mem_assignment_iff a c ((a.2 c).symm ⟨i, hi⟩) j).mp hvj
      simp only [Equiv.apply_symm_apply] at hj
      exact hij hj
  · intro i hi c
    refine ⟨bmzVertex r d c ((a.2 c).symm ⟨i, hi⟩), ?_, bmzCol_bmzVertex r d c _⟩
    rw [bmzVertex_mem_assignment_iff]
    simp

theorem bmzAssignmentCell_injective : Function.Injective (@bmzAssignmentCell r d) := by
  intro a b hab
  have hj : a.1 = b.1 := by
    have hs : Fin.last ((r - 1) * (d + 1)) ∈ bmzAssignmentCell b a.1 := by
      rw [← hab]
      simp
    exact (star_mem_bmzAssignmentCell_iff b a.1).mp hs
  obtain ⟨j, a⟩ := a
  obtain ⟨k, b⟩ := b
  dsimp only at hj
  subst hj
  congr 1
  funext c
  apply Equiv.ext
  intro k
  apply Subtype.ext
  have hv : bmzVertex r d c k ∈ bmzAssignmentCell ⟨j, a⟩ (a c k).val := by
    rw [bmzVertex_mem_assignment_iff]
  rw [hab] at hv
  exact ((bmzVertex_mem_assignment_iff ⟨j, b⟩ c k (a c k).val).mp hv).symm

/-- In a special cell each ordinary color bijects with the rows other than the singleton. -/
def bmzSpecialRowsEquiv (hr : 2 ≤ r)
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))} (h : IsBMZSpecial r d μ)
    {j : Fin r} (hj : μ j = {Fin.last ((r - 1) * (d + 1))}) (c : Fin (d + 1)) :
    Fin (r - 1) ≃ {i : Fin r // i ≠ j} := by
  let : NeZero r := ⟨by omega⟩
  have hfull := ((isBMZTop_iff (by omega : 1 ≤ r)).mp (h.isCell hr)).2
  have hmem : ∀ k : Fin (r - 1), bmzVertex r d c k ∈ μ (bmzOwner μ (bmzVertex r d c k)) := by
    intro k
    apply bmzOwner_mem
    rw [hfull]
    exact mem_univ _
  let g : Fin (r - 1) → {i : Fin r // i ≠ j} := fun k =>
    ⟨bmzOwner μ (bmzVertex r d c k), by
      intro he
      have hv : bmzVertex r d c k ∈ μ j := he ▸ hmem k
      have hv' : bmzVertex r d c k = Fin.last ((r - 1) * (d + 1)) := by simpa [hj] using hv
      exact (bmzVertex_lt_last r d c k).ne hv'⟩
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro k l he
    have he' : bmzOwner μ (bmzVertex r d c k) = bmzOwner μ (bmzVertex r d c l) :=
      congrArg Subtype.val he
    have hl : bmzVertex r d c l ∈ μ (bmzOwner μ (bmzVertex r d c k)) := by
      rw [he']
      exact hmem l
    exact bmzVertex_injective r d c
      ((h.1.1 (bmzOwner μ (bmzVertex r d c k))).2 (hmem k) hl (by simp))
  · intro i
    obtain ⟨v, hv, hc⟩ := h.colors_of_ne hj i.property c
    obtain ⟨k, hk⟩ := (bmzCol_eq_castSucc_iff hr c v).mp hc
    refine ⟨k, Subtype.ext ?_⟩
    exact bmzOwner_eq h.1.2.1 (hk.symm ▸ hv)

theorem bmzSpecialRowsEquiv_mem (hr : 2 ≤ r)
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))} (h : IsBMZSpecial r d μ)
    {j : Fin r} (hj : μ j = {Fin.last ((r - 1) * (d + 1))})
    (c : Fin (d + 1)) (k : Fin (r - 1)) :
    bmzVertex r d c k ∈ μ (bmzSpecialRowsEquiv hr h hj c k).val := by
  let : NeZero r := ⟨by omega⟩
  change bmzVertex r d c k ∈ μ (bmzOwner μ (bmzVertex r d c k))
  apply bmzOwner_mem
  rw [((isBMZTop_iff (by omega : 1 ≤ r)).mp (h.isCell hr)).2]
  exact mem_univ _

theorem bmzSpecialRowsEquiv_eq_of_mem (hr : 2 ≤ r)
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))} (h : IsBMZSpecial r d μ)
    {j : Fin r} (hj : μ j = {Fin.last ((r - 1) * (d + 1))})
    (c : Fin (d + 1)) (k : Fin (r - 1)) {i : Fin r} (hv : bmzVertex r d c k ∈ μ i) :
    (bmzSpecialRowsEquiv hr h hj c k).val = i := by
  by_contra hi
  exact Finset.disjoint_left.mp (h.1.2.1 _ _ hi) (bmzSpecialRowsEquiv_mem hr h hj c k) hv

theorem exists_bmzAssignment_of_special (hr : 2 ≤ r)
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))} (h : IsBMZSpecial r d μ) :
    ∃ a : BMZAssignment r d, bmzAssignmentCell a = μ := by
  obtain ⟨j, hj, _⟩ := h.2
  let a : BMZAssignment r d := ⟨j, fun c => bmzSpecialRowsEquiv hr h hj c⟩
  refine ⟨a, ?_⟩
  funext i
  by_cases hi : i = j
  · subst hi
    exact (bmzAssignmentCell_self a).trans hj.symm
  · ext v
    constructor
    · intro hv
      rw [bmzAssignmentCell_of_ne a hi] at hv
      obtain ⟨c, _, rfl⟩ := mem_image.mp hv
      have hv' := bmzSpecialRowsEquiv_mem hr h hj c ((a.2 c).symm ⟨i, hi⟩)
      simpa [a] using hv'
    · intro hv
      have hvstar : v ≠ Fin.last ((r - 1) * (d + 1)) := by
        intro he
        exact h.star_notMem_of_ne hj hi (he ▸ hv)
      have hcstar : bmzCol r d v ≠ Fin.last (d + 1) :=
        fun he => hvstar ((bmzCol_eq_last_iff hr).mp he)
      obtain ⟨c, hc⟩ := Fin.exists_castSucc_eq.mpr hcstar
      obtain ⟨k, hk⟩ := (bmzCol_eq_castSucc_iff hr c v).mp hc.symm
      rw [← hk, bmzVertex_mem_assignment_iff]
      exact bmzSpecialRowsEquiv_eq_of_mem hr h hj c k (hk.symm ▸ hv)

/-- Special cells are exactly independent bijective color-to-row assignments. -/
def bmzSpecialEquiv (hr : 2 ≤ r) :
    BMZAssignment r d ≃
      {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1)) // IsBMZSpecial r d μ} :=
  Equiv.ofBijective (fun a => ⟨bmzAssignmentCell a, isBMZSpecial_bmzAssignmentCell a⟩) ⟨
    fun _ _ he => bmzAssignmentCell_injective (congrArg Subtype.val he),
    fun μ => by
      obtain ⟨a, ha⟩ := exists_bmzAssignment_of_special hr μ.property
      exact ⟨a, Subtype.ext ha⟩⟩

theorem card_bmzAssignment : Fintype.card (BMZAssignment r d) =
    r * ((r - 1).factorial) ^ (d + 1) := by
  classical
  have hc : ∀ j : Fin r,
      Fintype.card (Fin (r - 1) ≃ {i : Fin r // i ≠ j}) = (r - 1).factorial := by
    intro j
    have he : Fintype.card (Fin (r - 1)) = Fintype.card {i : Fin r // i ≠ j} := by
      simp [Fintype.card_subtype_compl]
    simpa using Fintype.card_equiv (Fintype.equivOfCardEq he)
  simp [BMZAssignment, Fintype.card_sigma, Fintype.card_pi, hc]

open scoped Classical in
theorem card_bmzSpecial_mul (hr : 2 ≤ r) :
    (univ.filter (IsBMZSpecial r d)).card = r * ((r - 1).factorial) ^ (d + 1) := by
  classical
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr (bmzSpecialEquiv (d := d) hr)).symm.trans card_bmzAssignment

open scoped Classical in
/-- The obstruction evaluation has one contribution for each of these special cells. -/
theorem card_bmzSpecial (hr : 2 ≤ r) :
    (univ.filter (IsBMZSpecial r d)).card = r.factorial * ((r - 1).factorial) ^ d := by
  rw [card_bmzSpecial_mul (d := d) hr, pow_succ]
  have hf : r.factorial = r * (r - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ r by omega)]
    rw [Nat.factorial_succ]
    congr 1
    omega
  rw [hf]
  ring

end TopComb
