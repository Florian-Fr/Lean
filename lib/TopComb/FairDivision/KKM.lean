module

public import TopComb.FairDivision.Demand
public import TopComb.FairDivision.ClosedCover

@[expose] public section

/-!
# KKM and dual KKM covers; the strong colorful KKM theorems

The face-cover conditions are stated directly in simplex coordinates. A KKM cover selects a
positive coordinate. A dual KKM cover contains the entire opposite facet in each labelled set, so
cyclic rotation supplies the support condition of `closed_cover_matching`.

The strong colorful KKM theorem and its dual are Theorems 3.6 and 3.8 of arXiv:1701.04955
(Asada et al., *Fair division and generalizations of Sperner- and KKM-type results*), here in
their closed-cover versions; `colorful_kkm` is Gale's colorful KKM theorem (ibid., Theorem 3.3).
First needed for arXiv:1702.07325; moved here from its package `papers/1702.07325`.

The cover sets live in the ambient coordinate space `Fin (d + 1) → ℝ`, and the hypotheses
`IsClosed` are closedness there.
-/

-- Mathlib's set-valued standard simplex, as in the rest of `TopComb.FairDivision`.
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

noncomputable section

open Set
open scoped BigOperators

namespace TopComb.FairDivision

/-- The face supported on a set of labels. In particular the empty face is empty. -/
def simplexFace {d : ℕ} (I : Finset (Fin (d + 1))) : Set (Fin (d + 1) → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin (d + 1)) ∧ ∀ j, j ∉ I → x j = 0}

/-- A closed KKM cover: every face is covered by sets bearing its own labels. -/
structure IsKKMCover {d : ℕ} (C : Fin (d + 1) → Set (Fin (d + 1) → ℝ)) : Prop where
  isClosed : ∀ j, IsClosed (C j)
  face_cover : ∀ I x, x ∈ simplexFace I → ∃ j ∈ I, x ∈ C j

/-- A closed dual KKM cover: every proper face is covered by sets with labels
outside that face, and the full simplex is covered. -/
structure IsDualKKMCover {d : ℕ} (C : Fin (d + 1) → Set (Fin (d + 1) → ℝ)) : Prop where
  isClosed : ∀ j, IsClosed (C j)
  cover : ∀ x ∈ stdSimplex ℝ (Fin (d + 1)), ∃ j, x ∈ C j
  face_cover : ∀ I, I ≠ Finset.univ → ∀ x, x ∈ simplexFace I →
    ∃ j, j ∉ I ∧ x ∈ C j

/-- The face condition of a KKM cover gives an acceptable positive coordinate. -/
theorem IsKKMCover.exists_pos {d : ℕ}
    {C : Fin (d + 1) → Set (Fin (d + 1) → ℝ)} (hC : IsKKMCover C)
    {x : Fin (d + 1) → ℝ} (hx : x ∈ stdSimplex ℝ (Fin (d + 1))) :
    ∃ j, x ∈ C j ∧ 0 < x j := by
  classical
  let I : Finset (Fin (d + 1)) := Finset.univ.filter (fun j => 0 < x j)
  have hxI : x ∈ simplexFace I := by
    refine ⟨hx, ?_⟩
    intro j hj
    have hj' : x j ≤ 0 := by simpa [I] using hj
    exact le_antisymm hj' (hx.1 j)
  obtain ⟨j, hj, hCj⟩ := hC.face_cover I x hxI
  exact ⟨j, hCj, (Finset.mem_filter.mp hj).2⟩

/-- The face formulation of KKM is equivalent to the positive-coordinate
cover condition used by the matching theorem. -/
theorem isKKMCover_iff {d : ℕ}
    (C : Fin (d + 1) → Set (Fin (d + 1) → ℝ)) :
    IsKKMCover C ↔ (∀ j, IsClosed (C j)) ∧
      ∀ x ∈ stdSimplex ℝ (Fin (d + 1)), ∃ j, x ∈ C j ∧ 0 < x j := by
  constructor
  · intro hC
    exact ⟨hC.isClosed, fun _ hx => hC.exists_pos hx⟩
  · rintro ⟨hclosed, hcover⟩
    refine ⟨hclosed, ?_⟩
    intro I x hx
    obtain ⟨j, hj, hpos⟩ := hcover x hx.1
    have hjI : j ∈ I := by
      by_contra h
      exact hpos.ne' (hx.2 j h)
    exact ⟨j, hjI, hj⟩

/-- Every labelled set in a dual KKM cover contains its opposite facet. -/
theorem IsDualKKMCover.mem_of_eq_zero {d : ℕ}
    {C : Fin (d + 1) → Set (Fin (d + 1) → ℝ)} (hC : IsDualKKMCover C)
    {x : Fin (d + 1) → ℝ} (hx : x ∈ stdSimplex ℝ (Fin (d + 1)))
    {j : Fin (d + 1)} (hxj : x j = 0) : x ∈ C j := by
  classical
  have hproper : Finset.univ.erase j ≠ (Finset.univ : Finset (Fin (d + 1))) := by
    intro h
    have hj := Finset.mem_univ j
    rw [← h] at hj
    simp at hj
  have hxI : x ∈ simplexFace (Finset.univ.erase j) := by
    refine ⟨hx, ?_⟩
    intro k hk
    have hkj : k = j := by simpa using hk
    simpa [hkj] using hxj
  obtain ⟨k, hk, hCk⟩ := hC.face_cover _ hproper x hxI
  have hkj : k = j := by simpa using hk
  simpa [hkj] using hCk

/-- A dual KKM cover satisfies the cyclic support condition, including at
boundary points where more than one coordinate vanishes. -/
theorem IsDualKKMCover.exists_rotate_pos {d : ℕ} (hd : 0 < d)
    {C : Fin (d + 1) → Set (Fin (d + 1) → ℝ)} (hC : IsDualKKMCover C)
    {x : Fin (d + 1) → ℝ} (hx : x ∈ stdSimplex ℝ (Fin (d + 1))) :
    ∃ j, x ∈ C j ∧ 0 < x ((finRotate (d + 1)).symm j) := by
  by_cases hz : ∃ j, x j = 0
  · obtain ⟨k, hk, hzero⟩ := exists_pos_rotate_zero hd hx hz
    exact ⟨finRotate (d + 1) k, hC.mem_of_eq_zero hx hzero, by simpa using hk⟩
  · obtain ⟨j, hj⟩ := hC.cover x hx
    refine ⟨j, hj, lt_of_le_of_ne (hx.1 _) ?_⟩
    exact fun h => hz ⟨_, h.symm⟩

/-- The strong colorful KKM theorem (Theorem 3.6 of arXiv:1701.04955,
closed-cover version): one point supports all choices of an omitted label. -/
theorem strong_colorful_kkm {d : ℕ}
    (C : Fin d → Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    (hC : ∀ i, IsKKMCover (C i)) :
    ∃ x ∈ stdSimplex ℝ (Fin (d + 1)), ∀ j₀ : Fin (d + 1),
      ∃ σ : Fin d ≃ {j // j ≠ j₀}, ∀ i, x ∈ C i (σ i) := by
  apply closed_cover_matching d (Equiv.refl _) C (fun i => (hC i).isClosed)
  intro i x hx
  simpa using (hC i).exists_pos hx

/-- The strong dual colorful KKM theorem (Theorem 3.8 of arXiv:1701.04955,
closed-cover version). -/
theorem strong_dual_colorful_kkm {d : ℕ}
    (C : Fin d → Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    (hC : ∀ i, IsDualKKMCover (C i)) :
    ∃ x ∈ stdSimplex ℝ (Fin (d + 1)), ∀ j₀ : Fin (d + 1),
      ∃ σ : Fin d ≃ {j // j ≠ j₀}, ∀ i, x ∈ C i (σ i) := by
  apply closed_cover_matching d (finRotate (d + 1)) C (fun i => (hC i).isClosed)
  intro i x hx
  exact (hC i).exists_rotate_pos (by have := i.isLt; omega) hx

/-- The colorful KKM theorem, with one closed KKM cover per label: some point of the simplex lies
in `C i (τ i)` for a permutation `τ` (Gale's theorem; arXiv:1701.04955, Theorem 3.3). -/
theorem colorful_kkm {d : ℕ}
    (C : Fin (d + 1) → Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    (hC : ∀ i, IsKKMCover (C i)) :
    ∃ x ∈ stdSimplex ℝ (Fin (d + 1)),
      ∃ τ : Equiv.Perm (Fin (d + 1)), ∀ i, x ∈ C i (τ i) := by
  obtain ⟨x, hx, hsecret⟩ :=
    strong_colorful_kkm (fun i => C i.castSucc) (fun i => hC i.castSucc)
  obtain ⟨j, hj, _⟩ := (hC (Fin.last d)).exists_pos hx
  exact ⟨x, hx, exists_perm_of_secretive (fun i => {j | x ∈ C i j}) ⟨j, hj⟩ hsecret⟩

/-- The dual colorful KKM theorem, with one closed dual KKM cover per label. -/
theorem dual_colorful_kkm {d : ℕ}
    (C : Fin (d + 1) → Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    (hC : ∀ i, IsDualKKMCover (C i)) :
    ∃ x ∈ stdSimplex ℝ (Fin (d + 1)),
      ∃ τ : Equiv.Perm (Fin (d + 1)), ∀ i, x ∈ C i (τ i) := by
  obtain ⟨x, hx, hsecret⟩ :=
    strong_dual_colorful_kkm (fun i => C i.castSucc) (fun i => hC i.castSucc)
  obtain ⟨j, hj⟩ := (hC (Fin.last d)).cover x hx
  exact ⟨x, hx, exists_perm_of_secretive (fun i => {j | x ∈ C i j}) ⟨j, hj⟩ hsecret⟩

end TopComb.FairDivision
