module

public import TopComb.SkeletonChordal.Closed
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Strictness of the interval inclusions

For Theorem 40 of arXiv:2607.21166, one construction works in every
positive dimension. Take a subdivided three-leaf star and a disjoint
simplex of the required dimension. A path avoiding the neighbors of
a vertex cannot cross its label in an underclosed order.
-/

@[expose] public section

open Finset

namespace TopComb.SkeletonChordal

namespace StarExample

/-- The predecessor in the rooted subdivided star. -/
def parent (i : ℕ) := if i ≤ 3 then 0 else i - 3

/-- The star on vertices 0 through 6, together with the simplex on 7 through 7 + d. -/
def faces (d : ℕ) : Set (Finset ℕ) :=
  {F | F ⊆ Icc 7 (7+d) ∨ ∃ b, 1 ≤ b ∧ b ≤ 6 ∧ F ⊆ {b, parent b}}

variable {d i j : ℕ}

theorem lower (d : ℕ) : IsLowerSet (faces d) := by
  rintro F G h (hG | ⟨b, hb, hb', hG⟩)
  · exact Or.inl (h.trans hG)
  · exact Or.inr ⟨b, hb, hb', h.trans hG⟩

theorem bound (hd : 1 ≤ d) {F : Finset ℕ} (hf : F ∈ faces d) :
    F ⊆ range (d+8) ∧ #F ≤ d+1 := by
  rcases hf with h | ⟨b, hb, hb', h⟩
  · refine ⟨fun x hx => mem_range.mpr ?_, (card_le_card h).trans ?_⟩
    · have := mem_Icc.mp (h hx)
      omega
    · rw [Nat.card_Icc]
      omega
  · refine ⟨fun x hx => mem_range.mpr ?_, (card_le_card h).trans ?_⟩
    · have := h hx
      simp only [mem_insert, mem_singleton, parent] at this
      split_ifs at this <;> omega
    · have := card_insert_le b {parent b}
      rw [card_singleton] at this
      omega

theorem initial (hv : i ∈ range (d+8)) :
    ∃ B ∈ faces d, i ∈ B ∧ ∀ F ⊆ (range (d+8)).filter (fun x => x ≤ i),
      F ∈ faces d → i ∈ F → F ⊆ B := by
  by_cases hi : i ≤ 6
  · refine ⟨{i, parent i}, Or.inr ?_, mem_insert_self _ _, ?_⟩
    · by_cases hz : i = 0
      · subst i
        exact ⟨1, le_rfl, by decide, by decide⟩
      exact ⟨i, by omega, hi, le_rfl⟩
    rintro F hF (h | ⟨b, hb, hb', h⟩) hv' x hx
    · have := mem_Icc.mp (h hv')
      omega
    have h₁ := h hx
    have h₂ := h hv'
    have h₃ := (mem_filter.mp (hF hx)).2
    simp only [mem_insert, mem_singleton, parent] at h₁ h₂ ⊢
    split_ifs at * <;> omega
  · refine ⟨Icc 7 (7+d), Or.inl le_rfl, mem_Icc.mpr ?_, ?_⟩
    · have := mem_range.mp hv
      omega
    rintro F _ (h | ⟨b, hb, hb', h⟩) hv'
    · exact h
    have := h hv'
    simp only [mem_insert, mem_singleton, parent] at this
    split_ifs at this <;> omega

theorem chordal (d : ℕ) : Chordal .emtander (faces d) (range (d+8)) := by
  refine ⟨id, Set.injOn_id _, ?_⟩
  intro v hv F hf hF hvF G hg hG hvG _ _ H ht _
  obtain ⟨B, hb, _, h⟩ := initial hv
  exact lower _ (ht.trans (union_subset (h F hf hF hvF) (h G hg hG hvG))) hb

theorem path_edge (d : ℕ) (hi : 4 ≤ i) (hi' : i ≤ 6) :
    {i, i-3} ∈ faces d ∧ {i-3, 0} ∈ faces d := by
  constructor
  · exact Or.inr ⟨i, by omega, hi', by simp [parent, show ¬i ≤ 3 by omega]⟩
  · exact Or.inr ⟨i-3, by omega, by omega, by simp [parent, show i-3 ≤ 3 by omega]⟩

theorem missing (d : ℕ) (hj : 4 ≤ j) (hij : i ≠ j) (hp : i ≠ j-3) (hi : i ≤ 6) :
    {j, i} ∉ faces d := by
  rintro (h | ⟨b, hb, hb', h⟩)
  · have := mem_Icc.mp (h (mem_insert_of_mem (mem_singleton_self i)))
    omega
  have h₁ := h (mem_insert_self j {i})
  have h₂ := h (mem_insert_of_mem (mem_singleton_self i))
  simp only [mem_insert, mem_singleton, parent] at h₁ h₂
  split_ifs at * <;> omega

theorem not_underclosed (d : ℕ) : ¬ Underclosed (faces d) (range (d+8)) := by
  rintro ⟨l, hi, hl⟩
  have mem (x : ℕ) (hx : x ≤ 6) : x ∈ range (d+8) := mem_range.mpr (by omega)
  have ne {x y : ℕ} (hx : x ≤ 6) (hy : y ≤ 6) (hne : x ≠ y) : l x ≠ l y :=
    fun e => hne (hi (mem _ hx) (mem _ hy) e)
  have step {x y z : ℕ} (hx : x ≤ 6) (hy : y ≤ 6) (hz : z ≤ 6) (hyz : y ≠ z)
      (hxy : {x, y} ∈ faces d) (hzx : {z, x} ∉ faces d)
      (h : l x < l z) : l y < l z := by
    by_contra! h'
    have hzy := lt_of_le_of_ne h' (Ne.symm (ne hy hz hyz))
    have hne : x ≠ y := fun e => (h.trans hzy).ne (congrArg l e)
    apply hzx
    have he := hl.lower (lower d)
      (insert_subset (mem _ hx) (singleton_subset_iff.mpr (mem _ hy)))
      hxy (mem_insert_self x _) (mem_insert_of_mem (mem_singleton_self y))
      (mem _ hz) h.le hzy
    rw [pair_comm x y, erase_insert (by simpa using hne.symm)] at he
    exact he
  have side (i j : ℕ) (ha : 4 ≤ i) (hb : i ≤ 6) (hc : 4 ≤ j) (hd : j ≤ 6)
      (hij : i ≠ j) : l i < l j ↔ l 0 < l j := by
    obtain ⟨h₁, h₂⟩ := path_edge d ha hb
    have hm₀ : {j, 0} ∉ faces d := missing d hc (by omega) (by omega) (by omega)
    have hm₁ : {j, i-3} ∉ faces d := missing d hc (by omega) (by omega) (by omega)
    have hm₂ := missing d hc hij (by omega) hb
    constructor
    · exact fun h => step (by omega) (by omega) hd (by omega) h₂ hm₁
        (step hb (by omega) hd (by omega) h₁ hm₂ h)
    rw [pair_comm] at h₁ h₂
    exact fun h => step (by omega) hb hd hij h₁ hm₁
      (step (by omega) (by omega) hd (by omega) h₂ hm₀ h)
  have order (i j : ℕ) (ha : 4 ≤ i) (hb : i ≤ 6) (hc : 4 ≤ j) (hd : j ≤ 6)
      (hij : i ≠ j) : l 0 < l i ↔ ¬ l 0 < l j := by
    rw [← side i j ha hb hc hd hij, ← side j i hc hd ha hb hij.symm]
    have := ne hb hd hij
    omega
  have h₁ := order 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₂ := order 4 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₃ := order 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  tauto

end StarExample

open StarExample in
/-- Both strict inclusions of Theorem 40 of arXiv:2607.21166, in each dimension. -/
theorem strict_interval (d : ℕ) (hd : 1 ≤ d) :
    ∃ (K : Set (Finset ℕ)) (S : Finset ℕ),
      IsLowerSet K ∧ (∀ x ∈ S, {x} ∈ K) ∧
      (∀ F ∈ K, F ⊆ S ∧ #F ≤ d+1) ∧ (∃ F ∈ K, #F = d+1) ∧
      Chordal .emtander K S ∧ Chordal .weak K S ∧ ¬ Underclosed K S ∧ ¬ UnitInterval K S := by
  refine ⟨faces d, range (d+8), lower _, ?_, fun _ hf => bound hd hf,
    ⟨Icc 7 (7+d), Or.inl le_rfl, ?_⟩, chordal d, (chordal d).all (lower d) _,
    not_underclosed d, fun h => not_underclosed d h.underclosed⟩
  · intro x hx
    obtain ⟨B, hb, hi, _⟩ := initial hx
    exact lower d (singleton_subset_iff.mpr hi) hb
  · rw [Nat.card_Icc]
    omega

end TopComb.SkeletonChordal
