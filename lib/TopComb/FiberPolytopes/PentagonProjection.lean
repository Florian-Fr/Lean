module

public import TopComb.FiberPolytopes.NoncoherentSubdivision

/-!
# The induced subdivisions for a pentagon over a segment

The pentagon `P` with the vertices `v₁ = (0, 0)`, `v₂ = (1, 1)`, `v₃ = (2, 1)`, `v₄ = (2, -1)`,
`v₅ = (1, -1)` is projected to the interval `[0, 2]` by the first coordinate.

* `TopComb.FiberPolytopes.isInduced_pentagon_iff`: **there are exactly three induced subdivisions**:
  the trivial one, the path `v₁ v₂ v₃` and the path `v₁ v₅ v₄`.
* `TopComb.FiberPolytopes.isInducedFamily_pentagon_iff`: the families of faces.
* `TopComb.FiberPolytopes.pentagon_order`: the two paths are below the trivial subdivision and are
  not comparable.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 9.1.
-/

@[expose] public section

open Module Set Convex TopComb.Subdivisions

namespace TopComb.FiberPolytopes

/-- The five vertices of the pentagon. -/
def pentagonPoints : Fin 5 → Fin 2 → ℝ :=
  ![![0, 0], ![1, 1], ![2, 1], ![2, -1], ![1, -1]]

/-- The projections of the vertices. -/
theorem firstCoordinate_pentagonPoints (i : Fin 5) :
    firstCoordinate 1 (pentagonPoints i) = ![0, 1, 2, 2, 1] i := by
  fin_cases i <;> simp [pentagonPoints]

/-- The subdivision given by the upper path `v₁ v₂ v₃`. -/
noncomputable def pentagonUpper : Subdivision fun i => firstCoordinate 1 (pentagonPoints i) :=
  regularSubdivision _ fun i => (-LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (pentagonPoints i)

/-- The subdivision given by the lower path `v₁ v₅ v₄`. -/
noncomputable def pentagonLower : Subdivision fun i => firstCoordinate 1 (pentagonPoints i) :=
  regularSubdivision _ fun i => (LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (pentagonPoints i)

theorem isCoherent_pentagonUpper : pentagonUpper.IsCoherent pentagonPoints := ⟨_, rfl⟩

theorem isCoherent_pentagonLower : pentagonLower.IsCoherent pentagonPoints := ⟨_, rfl⟩

/-- The cells of a path `0, i, j` of labels. -/
def twoStepCells (i j : Fin 5) : Finset (Finset (Fin 5)) := {{0}, {0, i}, {i}, {i, j}, {j}}

private theorem cells_of_heights {h : Fin 5 → ℝ} {i j : Fin 5}
    {S : Subdivision fun i => firstCoordinate 1 (pentagonPoints i)}
    (hS : regularSubdivision _ h = S)
    (hij : (h = ![0, -1, -1, 1, 1] ∧ i = 1 ∧ j = 2) ∨ (h = ![0, 1, 1, -1, -1] ∧ i = 4 ∧ j = 3))
    {C : Finset (Fin 5)} : C ∈ S.cells ↔ C ∈ twoStepCells i j := by
  have hdec : ∀ C : Finset (Fin 5), C ∈ twoStepCells i j ↔
      C.Nonempty ∧ (∀ k ∈ C, k = 0 ∨ k = i ∨ k = j) ∧ ¬(0 ∈ C ∧ j ∈ C) := by
    rcases hij with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> decide +kernel
  rw [← hS, mem_regularSubdivision_iff]
  simp only [firstCoordinate_pentagonPoints]
  constructor
  · rintro ⟨hne, ℓ, hℓ, hC⟩
    refine (hdec C).2 ⟨hne, ?_⟩
    obtain ⟨m, b, hmb⟩ : ∃ m b : ℝ, ∀ x, ℓ x = m * x + b := ⟨_, _, affineMap_real_apply ℓ⟩
    simp only [hmb] at hℓ hC
    rcases hij with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have h0 := hℓ 0
      have h1 := hℓ 1
      have h2 := hℓ 2
      have c0 := hC 0
      have c2 := hC 2
      have c3 := hC 3
      have c4 := hC 4
      simp at h0 h1 h2 c0 c2 c3 c4
      refine ⟨fun k hk => ?_, fun h => ?_⟩
      · fin_cases k
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd (c3.1 hk) (by linarith)
        · exact absurd (c4.1 hk) (by linarith)
      · have e0 := c0.1 h.1
        have e2 := c2.1 h.2
        linarith
    · have h0 := hℓ 0
      have h3 := hℓ 3
      have h4 := hℓ 4
      have c0 := hC 0
      have c1 := hC 1
      have c2 := hC 2
      have c3 := hC 3
      simp at h0 h3 h4 c0 c1 c2 c3
      refine ⟨fun k hk => ?_, fun h => ?_⟩
      · fin_cases k
        · exact Or.inl rfl
        · exact absurd (c1.1 hk) (by linarith)
        · exact absurd (c2.1 hk) (by linarith)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      · have e0 := c0.1 h.1
        have e2 := c3.1 h.2
        linarith
  · intro hC
    refine ⟨((hdec C).1 hC).1, ?_⟩
    simp only [twoStepCells, Finset.mem_insert, Finset.mem_singleton] at hC
    have key : ∀ m b : ℝ, (∀ k : Fin 5, m * ![0, 1, 2, 2, 1] k + b ≤ h k) →
        (∀ k : Fin 5, k ∈ C ↔ m * ![0, 1, 2, 2, 1] k + b = h k) →
          ∃ ℓ : ℝ →ᵃ[ℝ] ℝ, (∀ k : Fin 5, ℓ (![0, 1, 2, 2, 1] k) ≤ h k) ∧
            ∀ k : Fin 5, k ∈ C ↔ ℓ (![0, 1, 2, 2, 1] k) = h k := fun m b h1 h2 =>
      ⟨affineOfSlope m b, fun k => by rw [affineOfSlope_apply]; exact h1 k,
        fun k => by rw [affineOfSlope_apply]; exact h2 k⟩
    rcases hij with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases hC with rfl | rfl | rfl | rfl | rfl
    · refine key (-2) 0 ?_ ?_ <;> intro k <;> fin_cases k <;> norm_num
    · refine key (-1) 0 ?_ ?_ <;> intro k <;> fin_cases k <;> norm_num
    · refine key (-1 / 2) (-1 / 2) ?_ ?_ <;> intro k <;> fin_cases k <;> norm_num
    · refine key 0 (-1) ?_ ?_ <;> intro k <;> fin_cases k <;> norm_num
    · refine key 1 (-3) ?_ ?_ <;> intro k <;> fin_cases k <;> norm_num
    · refine key (-2) 0 ?_ ?_ <;> intro k <;> fin_cases k <;> norm_num
    · refine key (-1) 0 ?_ ?_ <;> intro k <;> fin_cases k <;> norm_num
    · refine key (-1 / 2) (-1 / 2) ?_ ?_ <;> intro k <;> fin_cases k <;> norm_num
    · refine key 0 (-1) ?_ ?_ <;> intro k <;> fin_cases k <;> norm_num
    · refine key 1 (-3) ?_ ?_ <;> intro k <;> fin_cases k <;> norm_num

/-- The cells of the upper path. -/
theorem mem_cells_pentagonUpper {C : Finset (Fin 5)} :
    C ∈ pentagonUpper.cells ↔ C ∈ twoStepCells 1 2 :=
  cells_of_heights rfl (Or.inl ⟨by
    ext i
    fin_cases i <;> simp [pentagonPoints], rfl, rfl⟩)

/-- The cells of the lower path. -/
theorem mem_cells_pentagonLower {C : Finset (Fin 5)} :
    C ∈ pentagonLower.cells ↔ C ∈ twoStepCells 4 3 :=
  cells_of_heights rfl (Or.inr ⟨by
    ext i
    fin_cases i <;> simp [pentagonPoints], rfl, rfl⟩)

/-- The cells of the trivial subdivision: the first vertex, the pentagon, and the edge over the
other end of the interval. -/
theorem mem_cells_pentagon_top {C : Finset (Fin 5)} :
    C ∈ (⊤ : Subdivision fun i => firstCoordinate 1 (pentagonPoints i)).cells ↔
      C ∈ ({{0}, Finset.univ, {2, 3}} : Finset (Finset (Fin 5))) := by
  rw [mem_cells_top_iff]
  constructor
  · rintro ⟨hne, ℓ, hℓ, hC⟩
    have hdec : ∀ C : Finset (Fin 5), (C.Nonempty ∧ (1 ∈ C → 0 ∈ C ∧ 2 ∈ C) ∧ (4 ∈ C → 1 ∈ C) ∧
        (1 ∈ C → 4 ∈ C) ∧ (2 ∈ C ↔ 3 ∈ C) ∧ (0 ∈ C ∧ 2 ∈ C → 1 ∈ C)) →
          C ∈ ({{0}, Finset.univ, {2, 3}} : Finset (Finset (Fin 5))) := by decide +kernel
    obtain ⟨m, b, hmb⟩ : ∃ m b : ℝ, ∀ x, ℓ x = m * x + b := ⟨_, _, affineMap_real_apply ℓ⟩
    simp only [firstCoordinate_pentagonPoints, hmb, Finset.mem_univ, true_and,
      forall_const] at hℓ hC
    have h0 := hℓ 0
    have h2 := hℓ 2
    have c0 := hC 0
    have c1 := hC 1
    have c2 := hC 2
    have c3 := hC 3
    have c4 := hC 4
    simp at h0 h2 c0 c1 c2 c3 c4
    refine hdec C ⟨hne, ?_, ?_, ?_, ?_, ?_⟩
    · rw [c0, c1, c2]
      exact fun h => ⟨by linarith, by linarith⟩
    · rw [c1, c4]
      exact id
    · rw [c1, c4]
      exact id
    · rw [c2, c3]
    · rw [c0, c1, c2]
      intro h
      linarith [h.1, h.2]
  · intro hC
    have key : ∀ m b : ℝ, C.Nonempty → (∀ k : Fin 5, 0 ≤ m * ![0, 1, 2, 2, 1] k + b) →
        (∀ k : Fin 5, k ∈ C ↔ m * ![0, 1, 2, 2, 1] k + b = 0) → C.Nonempty ∧
          IsCellFace (fun i => firstCoordinate 1 (pentagonPoints i)) Finset.univ C :=
      fun m b hne h1 h2 => ⟨hne, affineOfSlope m b, fun k _ => by
        simp only [affineOfSlope_apply, firstCoordinate_pentagonPoints]
        exact h1 k, fun k => by
        simp only [affineOfSlope_apply, firstCoordinate_pentagonPoints]
        exact (h2 k).trans (by simp)⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl
    · refine key 1 0 (by decide) ?_ ?_ <;> intro k <;> fin_cases k <;> norm_num
    · refine key 0 0 (by decide) ?_ ?_ <;> intro k <;> fin_cases k <;> norm_num
    · refine key (-1) 2 (by decide) ?_ ?_ <;> intro k <;> fin_cases k <;> norm_num

/-- The label set of a face of the pentagon that is not the pentagon is a point or an edge. -/
theorem mem_of_isCellFace_pentagon {C : Finset (Fin 5)}
    (hC : IsCellFace pentagonPoints Finset.univ C) (hne : C ≠ Finset.univ) :
    C ∈ ({∅, {0}, {1}, {2}, {3}, {4}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {0, 4}} :
      Finset (Finset (Fin 5))) := by
  obtain ⟨ℓ, hℓ, hC⟩ := hC
  -- the relations of the five points
  have hval : ∀ x : Fin 2 → ℝ, ℓ x =
      ℓ.linear (Pi.single 0 1) * x 0 + ℓ.linear (Pi.single 1 1) * x 1 + ℓ 0 := by
    intro x
    have h1 := ℓ.map_vadd 0 x
    have h2 : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
      ext k
      fin_cases k <;> simp
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h1
    rw [h1]
    conv_lhs => rw [h2]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  set α := ℓ.linear (Pi.single 0 1)
  set β := ℓ.linear (Pi.single 1 1)
  set δ := ℓ 0
  simp only [hval, Finset.mem_univ, true_and, forall_const] at hℓ hC
  have h0 := hℓ 0
  have h1 := hℓ 1
  have h2 := hℓ 2
  have h3 := hℓ 3
  have h4 := hℓ 4
  have c0 := hC 0
  have c1 := hC 1
  have c2 := hC 2
  have c3 := hC 3
  have c4 := hC 4
  simp [pentagonPoints] at h0 h1 h2 h3 h4 c0 c1 c2 c3 c4
  have hdec : ∀ C : Finset (Fin 5), (¬(0 ∈ C ∧ 2 ∈ C) ∧ ¬(0 ∈ C ∧ 3 ∈ C) ∧ ¬(1 ∈ C ∧ 3 ∈ C) ∧
      ¬(1 ∈ C ∧ 4 ∈ C) ∧ ¬(2 ∈ C ∧ 4 ∈ C)) →
          C ∈ ({∅, {0}, {1}, {2}, {3}, {4}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {0, 4}} :
            Finset (Finset (Fin 5))) := by decide +kernel
  have hall : (α = 0 ∧ β = 0 ∧ δ = 0) → C = Finset.univ := by
    rintro ⟨h, h', h''⟩
    refine Finset.eq_univ_of_forall fun k => (hC k).2 ?_
    rw [h, h', h'']
    ring
  refine hdec C ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [c0, c2]
    exact fun ⟨e, e'⟩ => hne (hall ⟨by linarith, by linarith, by linarith⟩)
  · rw [c0, c3]
    exact fun ⟨e, e'⟩ => hne (hall ⟨by linarith, by linarith, by linarith⟩)
  · rw [c1, c3]
    exact fun ⟨e, e'⟩ => hne (hall ⟨by linarith, by linarith, by linarith⟩)
  · rw [c1, c4]
    exact fun ⟨e, e'⟩ => hne (hall ⟨by linarith, by linarith, by linarith⟩)
  · rw [c2, c4]
    exact fun ⟨e, e'⟩ => hne (hall ⟨by linarith, by linarith, by linarith⟩)

/-- If a cell reaches from `x` to a larger number, it contains labels on both sides. -/
private theorem exists_labels {C : Finset (Fin 5)} {x y : ℝ} (hxy : x < y)
    (hx : x ∈ convexHull ℝ ((fun i => firstCoordinate 1 (pentagonPoints i)) '' (C : Set (Fin 5))))
    (hy : y ∈ convexHull ℝ ((fun i => firstCoordinate 1 (pentagonPoints i)) '' (C : Set (Fin 5)))) :
    (∃ i ∈ C, ![(0 : ℝ), 1, 2, 2, 1] i ≤ x) ∧ ∃ i ∈ C, x < ![(0 : ℝ), 1, 2, 2, 1] i := by
  constructor
  · by_contra! h
    have h1 : convexHull ℝ ((fun i => firstCoordinate 1 (pentagonPoints i)) ''
        (C : Set (Fin 5))) ⊆ Ioi x := by
      refine convexHull_min ?_ (convex_Ioi x)
      rintro _ ⟨i, hi, rfl⟩
      simp only [firstCoordinate_pentagonPoints]
      exact h i hi
    exact lt_irrefl _ (h1 hx)
  · by_contra! h
    have h1 : convexHull ℝ ((fun i => firstCoordinate 1 (pentagonPoints i)) ''
        (C : Set (Fin 5))) ⊆ Iic x := by
      refine convexHull_min ?_ (convex_Iic x)
      rintro _ ⟨i, hi, rfl⟩
      simp only [firstCoordinate_pentagonPoints]
      exact h i hi
    exact (h1 hy).not_gt hxy

/-- **The induced subdivisions for the pentagon**: the trivial subdivision and the two paths. -/
theorem isInduced_pentagon_iff {S : Subdivision fun i => firstCoordinate 1 (pentagonPoints i)} :
    S.IsInduced pentagonPoints ↔ S = ⊤ ∨ S = pentagonUpper ∨ S = pentagonLower := by
  constructor
  swap
  · rintro (rfl | rfl | rfl)
    · exact Subdivision.isInduced_top
    · exact isCoherent_pentagonUpper.isInduced
    · exact isCoherent_pentagonLower.isInduced
  intro hS
  by_cases hu : Finset.univ ∈ S.cells
  · exact Or.inl (top_le_iff.1 fun C _ => ⟨_, hu, Finset.subset_univ C⟩)
  right
  have hmem : ∀ x : ℝ, 0 ≤ x → x ≤ 2 →
      x ∈ convexHull ℝ (range fun i => firstCoordinate 1 (pentagonPoints i)) := by
    intro x h0 h2
    have h := (convex_convexHull ℝ (range fun i => firstCoordinate 1 (pentagonPoints i)))
    have h3 : (0 : ℝ) ∈ convexHull ℝ (range fun i => firstCoordinate 1 (pentagonPoints i)) :=
      subset_convexHull ℝ _ ⟨0, by simp [pentagonPoints]⟩
    have h4 : (2 : ℝ) ∈ convexHull ℝ (range fun i => firstCoordinate 1 (pentagonPoints i)) :=
      subset_convexHull ℝ _ ⟨2, by simp [pentagonPoints]⟩
    exact h.ordConnected.out h3 h4 ⟨h0, h2⟩
  -- a cell that begins at the point `x`
  have hstep : ∀ x : ℝ, 0 ≤ x → x < 2 → ∃ C ∈ S.cells, C ≠ Finset.univ ∧
      (∃ i ∈ C, ![(0 : ℝ), 1, 2, 2, 1] i ≤ x) ∧ ∃ i ∈ C, x < ![(0 : ℝ), 1, 2, 2, 1] i := by
    intro x h0 h2
    obtain ⟨C, hC, h3, ε, hε, -, h4⟩ := S.exists_mem_segment (hmem x h0 h2.le)
      (hmem 2 zero_le_two le_rfl)
    refine ⟨C, hC, fun h => hu (h ▸ hC), exists_labels ?_ h3 h4⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    nlinarith
  -- the cell over `[0, 1]` determines the label of the point over `1`
  have hglue : ∀ i j : Fin 5, ![(0 : ℝ), 1, 2, 2, 1] i = 1 → ![(0 : ℝ), 1, 2, 2, 1] j = 1 →
      {0, i} ∈ S.cells → ∀ D ∈ S.cells, j ∈ D → i ∈ D := by
    intro i j hi hj hC D hD hjD
    have h1 : {i} ∈ S.cells := by
      refine S.mem_of_isCellFace hC ⟨affineOfSlope (-1) 1, fun k hk => ?_, fun k => ?_⟩
        (Finset.singleton_nonempty i)
      · simp only [affineOfSlope_apply, firstCoordinate_pentagonPoints]
        rcases Finset.mem_insert.1 hk with rfl | hk
        · simp
        · rw [Finset.mem_singleton.1 hk, hi]
          simp
      · simp only [affineOfSlope_apply, firstCoordinate_pentagonPoints, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro rfl
          rw [hi]
          simp
        · rintro ⟨rfl | rfl, h⟩
          · simp at h
          · rfl
    have h2 := isRep_single (fun i => firstCoordinate 1 (pentagonPoints i)) i
    have h3 := isRep_single (fun i => firstCoordinate 1 (pentagonPoints i)) j
    rw [show firstCoordinate 1 (pentagonPoints j) = firstCoordinate 1 (pentagonPoints i) by
      rw [firstCoordinate_pentagonPoints, firstCoordinate_pentagonPoints, hi, hj]] at h3
    refine Finset.singleton_subset_iff.1 (Subdivision.subset_of_isRep h1 hD h2 (fun k => ?_) h3
      fun k hk => ?_)
    · by_cases h : k = i <;> simp [h]
    · by_cases h : k = j
      · exact h ▸ hjD
      · simp [h] at hk
  obtain ⟨C, hC, hCu, ⟨i, hi, hi0⟩, j, hj, hj0⟩ := hstep 0 le_rfl zero_lt_two
  obtain ⟨D, hD, hDu, ⟨k, hk, hk0⟩, l, hl, hl0⟩ := hstep 1 zero_le_one one_lt_two
  have hC' := mem_of_isCellFace_pentagon (hS C hC) hCu
  have hD' := mem_of_isCellFace_pentagon (hS D hD) hDu
  have hi' : i = 0 := by fin_cases i <;> first | rfl | (norm_num at hi0)
  have hj' : j ≠ 0 := by
    rintro rfl
    norm_num at hj0
  have hk' : k = 0 ∨ k = 1 ∨ k = 4 := by fin_cases k <;> first | decide | (norm_num at hk0)
  have hl' : l = 2 ∨ l = 3 := by fin_cases l <;> first | decide | (norm_num at hl0)
  subst hi'
  have hC2 : C = {0, 1} ∨ C = {0, 4} := by
    clear hk hl hD' hC hCu hj0 hi0
    revert C j
    decide +kernel
  have hD2 : D = {1, 2} ∨ D = {3, 4} := by
    clear hC2 hC' hi hj hD hDu hk0 hl0 hC hCu
    revert D k l
    decide +kernel
  rcases hC2 with rfl | rfl
  · have hD3 : D = {1, 2} := hD2.resolve_right fun h => by
      have := hglue 1 4 (by simp) (by simp) hC D hD (by rw [h]; decide)
      rw [h] at this
      revert this
      decide
    subst hD3
    refine Or.inl (Subdivision.eq_of_forall_exists_mem fun C' hC' => ?_)
    have h1 : ∀ C' ∈ twoStepCells 1 2, C' ⊆ {0, 1} ∨ C' ⊆ {1, 2} := by decide +kernel
    rcases h1 C' (mem_cells_pentagonUpper.1 hC') with h | h
    · exact ⟨_, mem_cells_pentagonUpper.2 (by decide), h, hC⟩
    · exact ⟨_, mem_cells_pentagonUpper.2 (by decide), h, hD⟩
  · have hD3 : D = {3, 4} := hD2.resolve_left fun h => by
      have := hglue 4 1 (by simp) (by simp) hC D hD (by rw [h]; decide)
      rw [h] at this
      revert this
      decide
    subst hD3
    refine Or.inr (Subdivision.eq_of_forall_exists_mem fun C' hC' => ?_)
    have h1 : ∀ C' ∈ twoStepCells 4 3, C' ⊆ {0, 4} ∨ C' ⊆ {3, 4} := by decide +kernel
    rcases h1 C' (mem_cells_pentagonLower.1 hC') with h | h
    · exact ⟨_, mem_cells_pentagonLower.2 (by decide), h, hC⟩
    · exact ⟨_, mem_cells_pentagonLower.2 (by decide), h, hD⟩

/-! ### The order -/

/-- The two paths are smaller than the trivial subdivision and not comparable. -/
theorem pentagon_order :
    pentagonUpper < ⊤ ∧ pentagonLower < ⊤ ∧ ¬pentagonUpper ≤ pentagonLower ∧
      ¬pentagonLower ≤ pentagonUpper := by
  have hu {S : Subdivision fun i => firstCoordinate 1 (pentagonPoints i)}
      (h : Finset.univ ∉ S.cells) : S < ⊤ := lt_top_iff_ne_top.2 fun h1 => h (by
    rw [h1]
    exact mem_cells_pentagon_top.2 (by decide))
  refine ⟨hu fun h => ?_, hu fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (mem_cells_pentagonUpper.1 h) (by decide +kernel)
  · exact absurd (mem_cells_pentagonLower.1 h) (by decide +kernel)
  · obtain ⟨D, hD, h1⟩ := h {1} (mem_cells_pentagonUpper.2 (by decide))
    have h2 : ∀ D ∈ twoStepCells 4 3, ¬({1} : Finset (Fin 5)) ⊆ D := by decide +kernel
    exact h2 D (mem_cells_pentagonLower.1 hD) h1
  · obtain ⟨D, hD, h1⟩ := h {4} (mem_cells_pentagonLower.2 (by decide))
    have h2 : ∀ D ∈ twoStepCells 1 2, ¬({4} : Finset (Fin 5)) ⊆ D := by decide +kernel
    exact h2 D (mem_cells_pentagonUpper.1 hD) h1

/-! ### The families of faces -/

private theorem faceFamily_twoStep
    {S : Subdivision fun i => firstCoordinate 1 (pentagonPoints i)} {i j : Fin 5}
    (h : ∀ C, C ∈ S.cells ↔ C ∈ twoStepCells i j) :
    faceFamily S pentagonPoints = {{pentagonPoints 0},
      segment ℝ (pentagonPoints 0) (pentagonPoints i), {pentagonPoints i},
        segment ℝ (pentagonPoints i) (pentagonPoints j), {pentagonPoints j}} := by
  have h1 : S.cells = {{0}, {0, i}, {i}, {i, j}, {j}} := by
    ext C
    simp [h, twoStepCells]
  simp only [faceFamily, h1, image_insert_eq, image_singleton, Finset.coe_singleton,
    Finset.coe_pair, convexHull_singleton, convexHull_pair]

theorem faceFamily_pentagonUpper : faceFamily pentagonUpper pentagonPoints = {{pentagonPoints 0},
    segment ℝ (pentagonPoints 0) (pentagonPoints 1), {pentagonPoints 1},
      segment ℝ (pentagonPoints 1) (pentagonPoints 2), {pentagonPoints 2}} :=
  faceFamily_twoStep fun _ => mem_cells_pentagonUpper

theorem faceFamily_pentagonLower : faceFamily pentagonLower pentagonPoints = {{pentagonPoints 0},
    segment ℝ (pentagonPoints 0) (pentagonPoints 4), {pentagonPoints 4},
      segment ℝ (pentagonPoints 4) (pentagonPoints 3), {pentagonPoints 3}} :=
  faceFamily_twoStep fun _ => mem_cells_pentagonLower

theorem faceFamily_pentagon_top :
    faceFamily (⊤ : Subdivision fun i => firstCoordinate 1 (pentagonPoints i)) pentagonPoints =
      {{pentagonPoints 0}, convexHull ℝ (range pentagonPoints),
        segment ℝ (pentagonPoints 2) (pentagonPoints 3)} := by
  have h1 : (⊤ : Subdivision fun i => firstCoordinate 1 (pentagonPoints i)).cells =
      {{0}, Finset.univ, {2, 3}} := by
    ext C
    rw [mem_cells_pentagon_top]
    simp
  simp only [faceFamily, h1, image_insert_eq, image_singleton, Finset.coe_singleton,
    Finset.coe_pair, convexHull_singleton, convexHull_pair, Finset.coe_univ, image_univ]

/-- **The families of faces of the pentagon that give a subdivision of the interval**: there are
exactly three. -/
theorem isInducedFamily_pentagon_iff {𝓕 : Set (Set (Fin 2 → ℝ))} :
    IsInducedFamily (convexHull ℝ (range pentagonPoints)) (firstCoordinate 1) 𝓕 ↔
      𝓕 = {{pentagonPoints 0}, convexHull ℝ (range pentagonPoints),
          segment ℝ (pentagonPoints 2) (pentagonPoints 3)} ∨
        𝓕 = {{pentagonPoints 0}, segment ℝ (pentagonPoints 0) (pentagonPoints 1),
          {pentagonPoints 1}, segment ℝ (pentagonPoints 1) (pentagonPoints 2),
            {pentagonPoints 2}} ∨
          𝓕 = {{pentagonPoints 0}, segment ℝ (pentagonPoints 0) (pentagonPoints 4),
            {pentagonPoints 4}, segment ℝ (pentagonPoints 4) (pentagonPoints 3),
              {pentagonPoints 3}} := by
  rw [← faceFamily_pentagon_top, ← faceFamily_pentagonUpper, ← faceFamily_pentagonLower]
  constructor
  · intro h
    have h1 := isInduced_pentagon_iff.1 (isInduced_ofInducedFamily h)
    rw [← faceFamily_ofInducedFamily h]
    rcases h1 with h1 | h1 | h1 <;> rw [h1]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact isInducedFamily_faceFamily (isInduced_pentagon_iff.2 (Or.inl rfl))
    · exact isInducedFamily_faceFamily (isInduced_pentagon_iff.2 (Or.inr (Or.inl rfl)))
    · exact isInducedFamily_faceFamily (isInduced_pentagon_iff.2 (Or.inr (Or.inr rfl)))

end TopComb.FiberPolytopes
