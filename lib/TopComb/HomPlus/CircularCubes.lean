module

public import TopComb.HomPlus.GapCubes
public import TopComb.HomPlus.TorusFrontCircular

/-!
# Two descriptions of the cubes of `Φ_{m,n,g}`

The cubical complex `Φ_{m,n,g}` of the selections of `m` of `n` points on a circle with pairwise
distance at least `g` has two descriptions in the library: by the partially ordered set of cells
`TorusFront.CircularCell m n g`, with a condition on the distances of points in different sets, and
by the collections `JoinComplex.CircularCube n g m` with the facet relation, with a condition on the
paths along the circle. For `m = 1` the second condition also concerns the path around the circle.

* `JoinComplex.circularCellEquiv`: for `n ≥ 2` and `g ≥ 1`, and `m ≥ 2` or `g < n`, the cells of the
  two descriptions are the same collections of sets.
* `JoinComplex.cubeDim_circularCellEquiv`, `JoinComplex.isCubeFacet_circularCellEquiv_iff`: the
  dimensions agree, and a cell `c` is a facet of `d` if and only if `c ≤ d` and the dimension of `c`
  is one less than the dimension of `d`.

The circle has `k + 1` points, so that `ZMod (k + 1)` and `Fin (k + 1)` are the same type.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Definition 20.13, p. 358.
-/

@[expose] public section

open Finset

namespace TopComb.JoinComplex

open TorusFront

variable {k m g : ℕ}

/-- A set is a block if and only if it consists of one point or of two points at distance `1`. -/
theorem exists_isBlock_iff (hk : 1 ≤ k) (a : Finset (Fin (k + 1))) :
    (∃ x e, IsBlock a x e) ↔
      (∃ x, a = {x}) ∨ ∃ x y : ZMod (k + 1), circDist x y = 1 ∧ a = ({x, y} : Finset _) := by
  constructor
  · rintro ⟨x, e, rfl | ⟨rfl, -⟩, rfl⟩
    · exact Or.inl ⟨e, pair_eq_singleton e⟩
    · exact Or.inr ⟨x, (x + 1 : Fin (k + 1)), (circDist_eq_one_iff (by omega)).2 (Or.inl rfl), rfl⟩
  · rintro (⟨x, rfl⟩ | ⟨x, y, h, rfl⟩)
    · exact ⟨x, x, Or.inl rfl, (pair_eq_singleton x).symm⟩
    · rcases (circDist_eq_one_iff (by omega)).1 h with rfl | rfl
      · exact ⟨x, (x + 1 : ZMod (k + 1)), Or.inr ⟨rfl, fin_add_one_ne (by omega) x⟩, rfl⟩
      · exact ⟨y, (y + 1 : ZMod (k + 1)), Or.inr ⟨rfl, fin_add_one_ne (by omega) y⟩, pair_comm _ _⟩

/-- The two distances on the circle with `k + 1` points agree. -/
theorem circularDist_eq_circDist (x y : Fin (k + 1)) :
    circularDist x y = circDist (N := k + 1) x y := min_comm _ _

/-- For at most one set the condition on the paths along the circle holds if `g < n`. -/
theorem isCircularCube_of_card_le_one (hk : 1 ≤ k) (hg : g ≤ k) {C : Finset (Finset (Fin (k + 1)))}
    (hC : #C ≤ 1) (h : ∀ a ∈ C, ∃ x e, IsBlock a x e) : IsCircularCube g C := by
  have h₁ := card_le_one.1 hC
  refine ⟨fun a ha b hb _ _ _ => h₁ a ha b hb, fun a ha => ?_⟩
  obtain ⟨x, e, hx⟩ := h a ha
  refine ⟨x, e, hx, fun b hb y hy => ?_⟩
  obtain rfl := h₁ a ha b hb
  by_cases hye : y = e
  · rw [hye, forwardDist_self]
    omega
  · have hyx := (hx.eq_or_eq hy).resolve_right hye
    have he := (hx.1.resolve_left fun h => hye (hyx.trans h.symm)).1
    have h₂ := forwardDist_eq_add_one (x := x) (y := x) (by omega)
      (fin_add_one_ne (by omega) x).symm
    rw [forwardDist_self] at h₂
    rw [hyx, he]
    omega

/-- **The conditions of the two descriptions agree.** For `n ≥ 2` and `g ≥ 1`, and `m ≥ 2` or
`g < n`, a collection of `m` sets is a cube if and only if its sets have one point or two points at
distance `1` and points in different sets have distance at least `g`. -/
theorem isCircularCube_iff_circDist (hk : 1 ≤ k) (hg : 1 ≤ g) (h : 2 ≤ m ∨ g ≤ k)
    {C : Finset (Finset (Fin (k + 1)))} (hC : #C = m) :
    IsCircularCube g C ↔
      (∀ a ∈ C, (∃ x, a = {x}) ∨ ∃ x y : ZMod (k + 1), circDist x y = 1 ∧ a = ({x, y} : Finset _)) ∧
      ∀ a ∈ C, ∀ b ∈ C, a ≠ b → ∀ x ∈ a, ∀ y ∈ b, g ≤ circDist (N := k + 1) x y := by
  simp only [← exists_isBlock_iff hk]
  by_cases hm : 2 ≤ m
  · simp only [← circularDist_eq_circDist]
    exact isCircularCube_iff_circularDist (by omega) hg (hC ▸ hm)
  · refine ⟨fun hc => ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩, fun hc => ?_⟩
    · obtain ⟨x, e, hx, -⟩ := hc.2 a ha
      exact ⟨x, e, hx⟩
    · exact (hab (card_le_one.1 (by omega) a ha b hb)).elim
    · exact isCircularCube_of_card_le_one hk (h.resolve_left hm) (by omega) hc.1

/-- **The two descriptions of `Φ_{m,n,g}` have the same cells**, for `n = k + 1 ≥ 2` and `g ≥ 1`,
and `m ≥ 2` or `g < n`: the bijection maps a cell to its collection of sets. -/
def circularCellEquiv (hk : 1 ≤ k) (hg : 1 ≤ g) (h : 2 ≤ m ∨ g ≤ k) :
    CircularCell m (k + 1) g ≃ CircularCube (k + 1) g m where
  toFun c := ⟨c.sets, (isCircularCube_iff_circDist hk hg h c.card_sets).2 ⟨c.shape, c.dist⟩,
    c.card_sets⟩
  invFun C :=
    { sets := C.1
      card_sets := C.2.2
      shape := ((isCircularCube_iff_circDist hk hg h C.2.2).1 C.2.1).1
      dist := ((isCircularCube_iff_circDist hk hg h C.2.2).1 C.2.1).2 }
  left_inv _ := rfl
  right_inv _ := rfl

variable (hk : 1 ≤ k) (hg : 1 ≤ g) (h : 2 ≤ m ∨ g ≤ k) (c d : CircularCell m (k + 1) g)

/-- The bijection maps a cell to its collection of sets. -/
@[simp] theorem circularCellEquiv_val : (circularCellEquiv hk hg h c).1 = c.sets := rfl

/-- The bijection preserves the dimension. -/
theorem cubeDim_circularCellEquiv : cubeDim (circularCellEquiv hk hg h c).1 = c.dim := rfl

/-- **The facets agree**: `c` is a facet of `d` if and only if `c ≤ d` and the dimension of `c` is
one less than the dimension of `d`. -/
theorem isCubeFacet_circularCellEquiv_iff :
    IsCubeFacet (circularCellEquiv hk hg h c).1 (circularCellEquiv hk hg h d).1 ↔
      c ≤ d ∧ c.dim + 1 = d.dim := by
  constructor
  · intro hf
    refine ⟨(CircularCell.le_iff hg).2 fun t ht => ?_,
      (hf.isCircularCube (by omega) (circularCellEquiv hk hg h d).2.1).2.2⟩
    obtain ⟨a, ha, y, w, -, hay, hc⟩ := hf
    replace hc : c.sets = insert {y} (d.sets.erase a) := hc
    rw [hc]
    by_cases hta : t = a
    · refine ⟨{y}, mem_insert_self _ _, ?_⟩
      rw [hta, hay]
      exact singleton_subset_iff.2 (mem_insert_self _ _)
    · exact ⟨t, mem_insert_of_mem (mem_erase.2 ⟨hta, ht⟩), Subset.rfl⟩
  · rintro ⟨hle, hdim⟩
    have hcard : ∀ (e : CircularCell m (k + 1) g), ∀ s ∈ e.sets, #s = 1 ∨ #s = 2 := by
      intro e s hs
      rcases e.shape s hs with ⟨x, rfl⟩ | ⟨x, y, hxy, rfl⟩
      · exact Or.inl (card_singleton x)
      · exact Or.inr (card_pair fun h => by rw [h, circDist_self] at hxy; omega)
    have hsub := (CircularCell.le_iff hg).1 hle
    obtain ⟨e, he⟩ := hle
    -- the sets of `c` with two points are sets of `d`
    have h₁ : (c.sets.filter fun s => #s = 2) ⊆ d.sets.filter fun s => #s = 2 := fun s hs => by
      obtain ⟨hs, hs₂⟩ := mem_filter.1 hs
      have h₂ := he ⟨s, hs⟩
      have h₃ := (e ⟨s, hs⟩).2
      have h₄ : s = (e ⟨s, hs⟩).1 := eq_of_subset_of_card_le h₂ (by
        have := hcard d _ h₃
        change _ ≤ #s
        omega)
      exact mem_filter.2 ⟨h₄ ▸ h₃, hs₂⟩
    -- there is one more set of `d` with two points
    obtain ⟨a, ha⟩ := card_eq_one.1 (show #((d.sets.filter fun s => #s = 2) \
        c.sets.filter fun s => #s = 2) = 1 by
      rw [card_sdiff_of_subset h₁]
      change d.dim - c.dim = 1
      omega)
    obtain ⟨ha₁, ha₂⟩ := mem_sdiff.1 (ha ▸ mem_singleton_self a)
    obtain ⟨had, ha₃⟩ := mem_filter.1 ha₁
    have hac : a ∉ c.sets := fun h => ha₂ (mem_filter.2 ⟨h, ha₃⟩)
    have h₅ : ∀ t ∈ d.sets, t ≠ a → t ∈ c.sets := fun t ht hta => by
      rcases hcard d t ht with h₆ | h₆
      · obtain ⟨s, hs, hst⟩ := hsub t ht
        have := hcard c s hs
        exact eq_of_subset_of_card_le hst (by omega) ▸ hs
      · by_contra h₇
        have : t ∈ (d.sets.filter fun s => #s = 2) \ c.sets.filter fun s => #s = 2 :=
          mem_sdiff.2 ⟨mem_filter.2 ⟨ht, h₆⟩, fun h => h₇ (mem_filter.1 h).1⟩
        rw [ha, mem_singleton] at this
        exact hta this
    obtain ⟨s, hs, hsa⟩ := hsub a had
    have hs₁ : #s = 1 := (hcard c s hs).resolve_right fun h =>
      hac (eq_of_subset_of_card_le hsa (by omega) ▸ hs)
    obtain ⟨y, rfl⟩ := card_eq_one.1 hs₁
    have hya : y ∈ a := singleton_subset_iff.1 hsa
    obtain ⟨w, hw⟩ := card_eq_one.1 (show #(a.erase y) = 1 by rw [card_erase_of_mem hya, ha₃])
    have hwa : w ≠ y := ne_of_mem_erase (hw ▸ mem_singleton_self w)
    refine ⟨a, had, y, w, hwa.symm, ?_, ?_⟩
    · exact (insert_erase hya).symm.trans (congrArg (insert y) hw)
    · change c.sets = insert {y} (d.sets.erase a)
      have hnot : ({y} : Finset (ZMod (k + 1))) ∉ d.sets.erase a := fun h =>
        ne_of_mem_erase h (CircularCell.eq_of_mem hg (mem_of_mem_erase h) had
          (mem_singleton_self y) hya)
      refine (eq_of_subset_of_card_le (insert_subset hs fun t ht =>
        h₅ t (mem_of_mem_erase ht) (ne_of_mem_erase ht)) ?_).symm
      rw [card_insert_of_notMem hnot, card_erase_add_one had, c.card_sets, d.card_sets]

end TopComb.JoinComplex
