module

public import TopComb.ColoredTverberg.Cells

@[expose] public section

/-! # Row ownership of vertices and missing colors -/

noncomputable section

open Finset

namespace TopComb

variable {r d : ℕ}

/-- The row containing a vertex, with row zero as a harmless default outside the union. -/
def bmzOwner [NeZero r]
    (μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1)))
    (v : Fin ((r - 1) * (d + 1) + 1)) : Fin r :=
  if h : ∃ i, v ∈ μ i then Classical.choose h else 0

theorem bmzOwner_mem [NeZero r]
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    {v : Fin ((r - 1) * (d + 1) + 1)} (hv : v ∈ cellVerts μ) : v ∈ μ (bmzOwner μ v) := by
  have he := mem_cellVerts.mp hv
  rw [bmzOwner, dite_eq_left he]
  exact Classical.choose_spec he

theorem bmzOwner_eq [NeZero r]
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (hdisj : ∀ i j, i ≠ j → Disjoint (μ i) (μ j))
    {v : Fin ((r - 1) * (d + 1) + 1)} {i : Fin r} (hv : v ∈ μ i) : bmzOwner μ v = i := by
  by_contra hi
  exact Finset.disjoint_left.mp (hdisj _ _ hi)
    (bmzOwner_mem (mem_cellVerts.mpr ⟨i, hv⟩)) hv

theorem bmzOwner_tupAct [NeZero r]
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (hdisj : ∀ i j, i ≠ j → Disjoint (μ i) (μ j))
    {v : Fin ((r - 1) * (d + 1) + 1)} (hv : v ∈ cellVerts μ)
    (π : Equiv.Perm (Fin r)) : bmzOwner (tupAct π μ) v = π (bmzOwner μ v) := by
  apply bmzOwner_eq
  · intro i j hij
    exact hdisj _ _ (fun he => hij (π.symm.injective he))
  · simpa using bmzOwner_mem hv

/-- A row missing the specified ordinary color; row zero is used if no such row exists. -/
def bmzMissingColor [NeZero r]
    (μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) (c : Fin (d + 1)) : Fin r :=
  if h : ∃ i, ∀ v ∈ μ i, bmzCol r d v ≠ c.castSucc then Classical.choose h else 0

theorem exists_missing_bmzColor (hr : 2 ≤ r)
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (hdisj : ∀ i j, i ≠ j → Disjoint (μ i) (μ j)) (c : Fin (d + 1)) :
    ∃ i, ∀ v ∈ μ i, bmzCol r d v ≠ c.castSucc := by
  classical
  by_contra hn
  push Not at hn
  choose v hv hc using hn
  have hinj : Function.Injective v := by
    intro i j he
    by_contra hij
    exact Finset.disjoint_left.mp (hdisj i j hij) (hv i) (he.symm ▸ hv j)
  have hsub : univ.image v ⊆ univ.filter (fun w => bmzCol r d w = c.castSucc) := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    exact mem_filter.mpr ⟨mem_univ _, hc i⟩
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, card_bmzCol_fiber hr c]
    at hcard
  omega

theorem bmzMissingColor_spec [NeZero r] (hr : 2 ≤ r)
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (hdisj : ∀ i j, i ≠ j → Disjoint (μ i) (μ j)) (c : Fin (d + 1)) :
    ∀ v ∈ μ (bmzMissingColor μ c), bmzCol r d v ≠ c.castSucc := by
  have he := exists_missing_bmzColor hr hdisj c
  rw [bmzMissingColor, dite_eq_left he]
  exact Classical.choose_spec he

/-- If an entire ordinary color is used by a rainbow cell, its row assignments extend to a
permutation of all rows. -/
theorem exists_bmzColorPermutation (hr : 2 ≤ r)
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (h : IsPiCell (bmzCx r d) (fun _ => (r - 1) * (d + 1)) μ) (c : Fin (d + 1))
    (hcover : ∀ k : Fin (r - 1), bmzVertex r d c k ∈ cellVerts μ) :
    ∃ β : Equiv.Perm (Fin r), ∀ k : Fin (r - 1),
      bmzVertex r d c k ∈ μ (β (k.castLE (Nat.sub_le r 1))) := by
  let : NeZero r := ⟨by omega⟩
  have hmem : ∀ k : Fin (r - 1), bmzVertex r d c k ∈ μ (bmzOwner μ (bmzVertex r d c k)) :=
    fun k => bmzOwner_mem (hcover k)
  have hinj : Function.Injective (fun k : Fin (r - 1) => bmzOwner μ (bmzVertex r d c k)) := by
    intro k l he
    change bmzOwner μ (bmzVertex r d c k) = bmzOwner μ (bmzVertex r d c l) at he
    have hl : bmzVertex r d c l ∈ μ (bmzOwner μ (bmzVertex r d c k)) := by
      rw [he]
      exact hmem l
    have hv := (h.1 (bmzOwner μ (bmzVertex r d c k))).2 (hmem k) hl
      (by simp only [bmzCol_bmzVertex])
    exact bmzVertex_injective r d c hv
  obtain ⟨β, hβ⟩ := Equiv.Perm.exists_extending_pair
    (fun k : Fin (r - 1) => k.castLE (Nat.sub_le r 1))
    (fun k : Fin (r - 1) => bmzOwner μ (bmzVertex r d c k))
    (by intro k l hkl; exact Fin.ext (congrArg (fun i : Fin r => i.val) hkl)) hinj
  exact ⟨β, fun k => by rw [hβ k]; exact hmem k⟩

end TopComb
