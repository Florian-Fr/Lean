module

public import TopComb.Convex.SimplicialFans
public import TopComb.Polytopes.FaceFans

/-!
# A complete simplicial fan that is not the face fan of a polytope

The fan `TopComb.Polytopes.twistedFan` in `ℝ³` has seven rays. The orthant is divided like a
triangle `e₀ e₁ e₂` with a smaller triangle `w₀ w₁ w₂` inside, where the three quadrilaterals
`eᵢ eᵢ₊₁ wᵢ₊₁ wᵢ` are cut by diagonals in a cyclic way. The seventh ray `(-1, -1, -1)` together with
the three edges of the outer triangle spans the remaining three cones.

* `TopComb.Polytopes.isComplete_twistedFan`, `TopComb.Polytopes.isSimplicial_twistedFan`: the fan is
  complete and simplicial.
* `TopComb.Polytopes.not_isPolytopal_twistedFan`: **it is not the face fan of a polytope**. A face
  fan carries a function `h` that is linear on the cones and strictly convex; the relations
  `wᵢ + eᵢ₊₁ = wᵢ₊₁ + eᵢ` then give `h wᵢ - h eᵢ < h wᵢ₊₁ - h eᵢ₊₁` in cyclic order.

The triangulated triangle is the standard example of a triangulation that is not regular.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Example 7.5.
-/

@[expose] public section

open Set Module

namespace TopComb.Polytopes

/-- The rays of the fan: the vectors `e₀, e₁, e₂`, then `w₀, w₁, w₂`, then `(-1, -1, -1)`. -/
def twistedRay : Fin 7 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![2, 1, 1], ![1, 2, 1], ![1, 1, 2], ![-1, -1, -1]]

/-- The maximal cones of the fan, as sets of rays. -/
def twistedTriangles : List (Finset (Fin 7)) :=
  [{3, 4, 5}, {0, 1, 3}, {1, 2, 4}, {2, 0, 5}, {3, 4, 1}, {4, 5, 2}, {5, 3, 0}, {0, 1, 6},
    {1, 2, 6}, {2, 0, 6}]

/-- The cones of the fan, as sets of rays. -/
def twistedFaces : Finset (Finset (Fin 7)) :=
  {S | ∃ T ∈ twistedTriangles, S ⊆ T}

/-- The rays as real vectors. -/
def twistedVector (i : Fin 7) : Fin 3 → ℝ := fun k => twistedRay i k

private def separators : List (Fin 3 → ℤ) :=
  [![0, 0, 0], ![0, 0, 1], ![2, -1, 0], ![-3, 1, 1], ![0, 2, -1], ![1, -4, 2], ![1, 1, -3],
    ![-1, 0, 2], ![0, 1, 0], ![1, 0, -1], ![-1, 0, 0], ![0, 1, -1], ![0, -2, 1], ![1, 0, 0],
    ![-1, 0, 1], ![1, -3, 1], ![-4, 2, 1], ![2, 1, -4], ![1, -1, 0], ![-2, 1, 0], ![1, 0, -2],
    ![-1, 1, 0], ![0, -1, 1], ![0, 1, -2], ![-2, 0, 1], ![1, -2, 0], ![1, 1, 1], ![-2, 1, 1],
    ![1, -2, 1], ![1, 1, -2], ![0, -1, 0], ![0, 0, -1], ![-1, -1, 3], ![-1, 3, -1], ![3, -1, -1]]

private theorem exists_separator : ∀ S ∈ twistedFaces, ∀ T ∈ twistedFaces, ∃ p ∈ separators,
    (∀ i ∈ S, 0 ≤ p ⬝ᵥ twistedRay i) ∧ (∀ i ∈ T, p ⬝ᵥ twistedRay i ≤ 0) ∧
      ∀ i ∈ S, p ⬝ᵥ twistedRay i = 0 → i ∈ T := by
  decide +kernel

/-- Any two cones of the fan are separated by a linear functional. -/
theorem exists_twisted_functional (S : Finset (Fin 7)) (hS : S ∈ (twistedFaces : Set (Finset _)))
    (T : Finset (Fin 7)) (hT : T ∈ (twistedFaces : Set (Finset _))) :
    ∃ ψ : Dual ℝ (Fin 3 → ℝ), (∀ i ∈ S, 0 ≤ ψ (twistedVector i)) ∧
      (∀ i ∈ T, ψ (twistedVector i) ≤ 0) ∧ ∀ i ∈ S, ψ (twistedVector i) = 0 → i ∈ T := by
  obtain ⟨p, -, h1, h2, h3⟩ := exists_separator S hS T hT
  have h : ∀ i, dotProductBilin ℝ ℝ (fun k => (p k : ℝ)) (twistedVector i) =
      ((p ⬝ᵥ twistedRay i : ℤ) : ℝ) := fun i => by
    simp [dotProduct, twistedVector]
  refine ⟨dotProductBilin ℝ ℝ fun k => (p k : ℝ), ?_⟩
  simp only [h, Int.cast_nonneg_iff, Int.cast_nonpos, Int.cast_eq_zero]
  exact ⟨h1, h2, h3⟩

/-- **A fan with seven rays that is not the face fan of a polytope** (G. M. Ziegler, *Lectures on
Polytopes*, Example 7.5). -/
def twistedFan : PolyhedralFan (Fin 3 → ℝ) :=
  .ofSeparated twistedVector twistedFaces twistedFaces.finite_toSet (by
    intro S hS T hTS
    simp only [twistedFaces, Finset.coe_filter, Finset.mem_univ, true_and] at hS ⊢
    obtain ⟨U, hU, hSU⟩ := hS
    exact ⟨U, hU, hTS.trans hSU⟩) exists_twisted_functional

theorem mem_cones_twistedFan {C : PointedCone ℝ (Fin 3 → ℝ)} :
    C ∈ twistedFan.cones ↔
      ∃ S ∈ twistedFaces, PointedCone.hull ℝ (twistedVector '' S) = C := Iff.rfl

theorem isSimplicial_twistedFan : twistedFan.IsSimplicial := PolyhedralFan.isSimplicial_ofSeparated

private theorem mem_triangle {i j k : Fin 7} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {x : Fin 3 → ℝ} (h : ({i, j, k} : Finset (Fin 7)) ∈ twistedFaces)
    (hx : x = a • twistedVector i + b • twistedVector j + c • twistedVector k) :
    ∃ C ∈ twistedFan.cones, x ∈ C := by
  refine ⟨_, ⟨_, h, rfl⟩, ?_⟩
  have key : ∀ l ∈ ({i, j, k} : Finset (Fin 7)), ∀ t : ℝ, 0 ≤ t → t • twistedVector l ∈
      PointedCone.hull ℝ (twistedVector '' ({i, j, k} : Finset (Fin 7))) := fun l hl t ht =>
    PointedCone.smul_mem _ ht (PointedCone.subset_hull ⟨l, hl, rfl⟩)
  rw [hx]
  exact add_mem (add_mem (key i (by simp) a ha) (key j (by simp) b hb)) (key k (by simp) c hc)

/-- **The fan is complete.** -/
theorem isComplete_twistedFan : twistedFan.IsComplete := by
  refine PolyhedralFan.isComplete_iff.2 fun x => ?_
  obtain ⟨a, ha⟩ : ∃ a, x 0 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, x 1 = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, x 2 = c := ⟨_, rfl⟩
  have hx : x = ![a, b, c] := by
    ext k
    fin_cases k <;> simp [ha, hb, hc]
  clear ha hb hc
  subst hx
  have hmin : (c ≤ a ∧ c ≤ b) ∨ (a ≤ b ∧ a ≤ c) ∨ (b ≤ c ∧ b ≤ a) := by
    grind
  rcases hmin with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases h3 : c ≤ 0
    · exact mem_triangle (i := 0) (j := 1) (k := 6) (a := a - c) (b := b - c) (c := -c)
        (by linarith) (by linarith) (by linarith) (by decide +kernel) (by
          ext m
          fin_cases m <;> simp [twistedVector, twistedRay])
    by_cases h4 : 2 * c ≤ a
    · exact mem_triangle (i := 0) (j := 1) (k := 3) (a := a - 2 * c) (b := b - c) (c := c)
        (by linarith) (by linarith) (by linarith) (by decide +kernel) (by
          ext m
          fin_cases m <;> simp [twistedVector, twistedRay]
          ring)
    by_cases h5 : 3 * c ≤ a + b
    · exact mem_triangle (i := 3) (j := 4) (k := 1) (a := a - c) (b := 2 * c - a)
        (c := a + b - 3 * c)
        (by linarith) (by linarith) (by linarith) (by decide +kernel) (by
          ext m
          fin_cases m <;> simp [twistedVector, twistedRay] <;> ring)
    · exact mem_triangle (i := 3) (j := 4) (k := 5) (a := a - (a + b + c) / 4)
        (b := b - (a + b + c) / 4)
        (c := c - (a + b + c) / 4)
        (by linarith) (by linarith) (by linarith) (by decide +kernel) (by
          ext m
          fin_cases m <;> simp [twistedVector, twistedRay] <;> ring)
  · by_cases h3 : a ≤ 0
    · exact mem_triangle (i := 1) (j := 2) (k := 6) (a := b - a) (b := c - a) (c := -a)
        (by linarith) (by linarith) (by linarith) (by decide +kernel) (by
          ext m
          fin_cases m <;> simp [twistedVector, twistedRay])
    by_cases h4 : 2 * a ≤ b
    · exact mem_triangle (i := 1) (j := 2) (k := 4) (a := b - 2 * a) (b := c - a) (c := a)
        (by linarith) (by linarith) (by linarith) (by decide +kernel) (by
          ext m
          fin_cases m <;> simp [twistedVector, twistedRay]
          ring)
    by_cases h5 : 3 * a ≤ b + c
    · exact mem_triangle (i := 4) (j := 5) (k := 2) (a := b - a) (b := 2 * a - b)
        (c := b + c - 3 * a)
        (by linarith) (by linarith) (by linarith) (by decide +kernel) (by
          ext m
          fin_cases m <;> simp [twistedVector, twistedRay] <;> ring)
    · exact mem_triangle (i := 3) (j := 4) (k := 5) (a := a - (a + b + c) / 4)
        (b := b - (a + b + c) / 4)
        (c := c - (a + b + c) / 4)
        (by linarith) (by linarith) (by linarith) (by decide +kernel) (by
          ext m
          fin_cases m <;> simp [twistedVector, twistedRay] <;> ring)
  · by_cases h3 : b ≤ 0
    · exact mem_triangle (i := 2) (j := 0) (k := 6) (a := c - b) (b := a - b) (c := -b)
        (by linarith) (by linarith) (by linarith) (by decide +kernel) (by
          ext m
          fin_cases m <;> simp [twistedVector, twistedRay])
    by_cases h4 : 2 * b ≤ c
    · exact mem_triangle (i := 2) (j := 0) (k := 5) (a := c - 2 * b) (b := a - b) (c := b)
        (by linarith) (by linarith) (by linarith) (by decide +kernel) (by
          ext m
          fin_cases m <;> simp [twistedVector, twistedRay]
          ring)
    by_cases h5 : 3 * b ≤ c + a
    · exact mem_triangle (i := 5) (j := 3) (k := 0) (a := c - b) (b := 2 * b - c)
        (c := c + a - 3 * b)
        (by linarith) (by linarith) (by linarith) (by decide +kernel) (by
          ext m
          fin_cases m <;> simp [twistedVector, twistedRay] <;> ring)
    · exact mem_triangle (i := 3) (j := 4) (k := 5) (a := a - (a + b + c) / 4)
        (b := b - (a + b + c) / 4)
        (c := c - (a + b + c) / 4)
        (by linarith) (by linarith) (by linarith) (by decide +kernel) (by
          ext m
          fin_cases m <;> simp [twistedVector, twistedRay] <;> ring)

private theorem notMem_cone {S : Finset (Fin 7)} {j : Fin 7} (p : Fin 3 → ℤ)
    (h : ∀ i ∈ S, 0 ≤ p ⬝ᵥ twistedRay i) (hj : p ⬝ᵥ twistedRay j < 0) :
    twistedVector j ∉ PointedCone.hull ℝ (twistedVector '' S) := by
  intro hmem
  obtain ⟨a, ha, h1⟩ := mem_hull_image_finset.1 hmem
  have h2 := congrArg (fun x => (fun k => (p k : ℝ)) ⬝ᵥ x) h1
  have h3 : ∀ i, (fun k => (p k : ℝ)) ⬝ᵥ twistedVector i = ((p ⬝ᵥ twistedRay i : ℤ) : ℝ) :=
    fun i => by simp [dotProduct, twistedVector]
  simp only [dotProduct_sum, dotProduct_smul, h3, smul_eq_mul] at h2
  have h4 : (0 : ℝ) ≤ ∑ i ∈ S, a i * ((p ⬝ᵥ twistedRay i : ℤ) : ℝ) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (Int.cast_nonneg (h i hi))
  rw [h2] at h4
  exact (Int.cast_nonneg_iff.1 h4).not_gt hj

/-- **The fan is not the face fan of a polytope.** -/
theorem not_isPolytopal_twistedFan : ¬ twistedFan.IsPolytopal := by
  intro hΦ
  obtain ⟨h, hh⟩ := hΦ.exists_height
  have key : ∀ i j k l : Fin 7, ({i, j, k} : Finset (Fin 7)) ∈ twistedFaces →
      twistedRay k + twistedRay j = twistedRay l + twistedRay i →
      twistedVector l ∉ PointedCone.hull ℝ (twistedVector '' ({i, j, k} : Finset (Fin 7))) →
      h (twistedVector k) - h (twistedVector i) < h (twistedVector l) - h (twistedVector j) := by
    intro i j k l hS hrel hl
    obtain ⟨φ, h1, h2⟩ := hh _ ⟨_, hS, rfl⟩
    have h3 := h2 (twistedVector l) (by
      rw [isComplete_twistedFan]
      trivial) hl
    have h4 : twistedVector k + twistedVector j = twistedVector l + twistedVector i := by
      ext m
      have := congrFun hrel m
      simp only [Pi.add_apply] at this
      simp only [twistedVector, Pi.add_apply]
      exact_mod_cast this
    have h5 := congrArg φ h4
    have h6 : ∀ m ∈ ({i, j, k} : Finset (Fin 7)), φ (twistedVector m) = h (twistedVector m) :=
      fun m hm => h1 _ (PointedCone.subset_hull ⟨m, hm, rfl⟩)
    rw [map_add, map_add, h6 k (by simp), h6 j (by simp), h6 i (by simp)] at h5
    linarith
  have h1 := key 0 1 3 4 (by decide +kernel) (by decide +kernel)
    (notMem_cone ![1, 0, -2] (by decide +kernel) (by decide +kernel))
  have h2 := key 1 2 4 5 (by decide +kernel) (by decide +kernel)
    (notMem_cone ![-2, 1, 0] (by decide +kernel) (by decide +kernel))
  have h3 := key 2 0 5 3 (by decide +kernel) (by decide +kernel)
    (notMem_cone ![0, -2, 1] (by decide +kernel) (by decide +kernel))
  linarith

end TopComb.Polytopes
