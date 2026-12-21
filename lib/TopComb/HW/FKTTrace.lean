module

public import TopComb.HW.Trace

@[expose] public section

/-!
# Step B of Weber's theorem: collapsible traces in a convex cell (W3)

Weber's Lemmas 3 and 4 ([We67, §6]) need a
collapsible polyhedron `C` of dimension `≤ x + 1` containing a given compact polyhedron `X` of
dimension `≤ x`, inside a cell, meeting the boundary of the cell only where `X` does, and in
general position with given polyhedra. In a convex cell `B` this is the cone over `X` from a
generic interior apex (`TopComb.HW.traceGP`):

* `exists_trace_in_convex`: the cone `coneSet a X` from some `a` in the interior of `B` collapses
  onto `a`, is a compact polyhedron of dimension `≤ x + 1`, contains `X`, lies in `B`, meets the
  complement of the interior of `B` only in `X`, and meets each given `Yⱼ` only in `X`.
-/

noncomputable section

open Set

namespace TopComb.HW

/-- A cone point that is not in the interior of a convex set containing `X` and the apex (an
interior point) lies in `X`. -/
theorem mem_of_mem_coneSet_of_not_mem_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B X : Set E} (hB : Convex ℝ B) (hXB : X ⊆ B) {a : E}
    (ha : a ∈ interior B) {x : E} (hx : x ∈ coneSet a X) (hxi : x ∉ interior B) : x ∈ X := by
  obtain ⟨y, hy, t, ht, rfl⟩ := hx
  by_cases ht1 : t = 1
  · subst ht1
    simpa using hy
  · exfalso
    apply hxi
    have hpos : 0 < 1 - t := by have := ht.2; have : t < 1 := lt_of_le_of_ne ht.2 ht1; linarith
    rw [add_comm]
    exact hB.combo_interior_self_mem_interior ha (hXB hy) hpos ht.1 (by ring)

/-- **W3 (Weber's Lemmas 3–4 in a convex cell).** In a convex set `B` with nonempty interior, a
nonempty compact polyhedron `X ⊆ B` of dimension `≤ k` (`2k + 2 ≤ M`) lies in a collapsible
compact polyhedron `C = coneSet a X` of dimension `≤ k + 1`, `a ∈ int B`, with `C ⊆ B`,
`C ∖ int B ⊆ X`, and `C ∩ Yⱼ ⊆ X` for finitely many `Yⱼ` of dimension `≤ mⱼ`,
`k + mⱼ + 2 ≤ M`. -/
theorem exists_trace_in_convex {M : ℕ} {B : Set (Fin M → ℝ)} (hB : Convex ℝ B)
    (hBi : (interior B).Nonempty) {k : ℤ} {X : Set (Fin M → ℝ)} (hXp : IsCompactPolyhedron X)
    (hXne : X.Nonempty) (hXk : DimLE X k) (hk : 2 * k + 2 ≤ M) (hXB : X ⊆ B) {r : ℕ}
    (Y : Fin r → Set (Fin M → ℝ)) (m : Fin r → ℤ) (hY : ∀ j, DimLE (Y j) (m j))
    (hYk : ∀ j, k + m j + 2 ≤ M) :
    ∃ a ∈ interior B, Collapses (coneSet a X) {a} ∧ IsCompactPolyhedron (coneSet a X) ∧
      DimLE (coneSet a X) (k + 1) ∧ X ⊆ coneSet a X ∧ coneSet a X ⊆ B ∧
      coneSet a X \ interior B ⊆ X ∧ ∀ j, coneSet a X ∩ Y j ⊆ X := by
  obtain ⟨a, ha, -, hcol, hpoly, hdim, hY'⟩ :=
    traceGP M k X hXp hXne hXk hk r Y m hY hYk (interior B) isOpen_interior hBi
  refine ⟨a, ha, hcol, hpoly, hdim, fun x hx => ⟨x, hx, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩,
    ?_, fun x hx => mem_of_mem_coneSet_of_not_mem_interior hB hXB ha hx.1 hx.2, hY'⟩
  rintro _ ⟨y, hy, t, ht, rfl⟩
  exact hB (hXB hy) (interior_subset ha) ht.1 (by linarith [ht.2]) (by ring)

end TopComb.HW
