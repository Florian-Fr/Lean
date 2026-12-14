module

public import SecretPreferences.Multiplicity

@[expose] public section

/-!
# The example of §6

For two Sperner labelings of a triangulated triangle, §6 of arXiv:1702.07325 considers the lattice
points of `2 • Δ₂` and the point `y = (2 - 3ε, 2ε, ε)` for small `ε > 0`. The convex hulls of three
lattice points that contain `y` are exactly those of `(2,0,0)`, one of `(0,2,0)`, `(1,1,0)`, and
one of `(1,0,1)`, `(0,0,2)`, `(0,1,1)`: six choices (`example_hull_iff`, for `0 < ε < 1/3`). As
the paper explains, this translates into a statement about the two labelings: some facet has a
vertex labeled `1` twice, a vertex labeled `2` twice or `1` and `2` once, and a vertex labeled
`3` at least once (`example_labelings`; the labels `1, 2, 3` of the paper are `0, 1, 2` here).
-/

noncomputable section

-- The paper uses Mathlib's set of barycentric coordinates.
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

open Set
open scoped BigOperators Pointwise

namespace SecretPreferences

/-- The point `y = (2 - 3ε, 2ε, ε)` of §6 of arXiv:1702.07325. -/
def exampleY (ε : ℝ) : Fin 3 → ℝ := ![2 - 3 * ε, 2 * ε, ε]

/-- The lattice points of `2 • Δ₂`. -/
theorem isLatticePoint_two_cases {q : Fin 3 → ℝ} (hq : IsLatticePoint 2 q) :
    q = ![2, 0, 0] ∨ q = ![0, 2, 0] ∨ q = ![0, 0, 2] ∨ q = ![1, 1, 0] ∨ q = ![1, 0, 1] ∨
      q = ![0, 1, 1] := by
  obtain ⟨hnat, hsum⟩ := hq
  obtain ⟨a, ha⟩ := hnat 0
  obtain ⟨b, hb⟩ := hnat 1
  obtain ⟨c, hc⟩ := hnat 2
  have hq : q = ![(a : ℝ), b, c] := by
    ext i
    fin_cases i <;> simp [ha, hb, hc]
  rw [Fin.sum_univ_three, ha, hb, hc] at hsum
  have habc : a + b + c = 2 := by exact_mod_cast hsum
  have ha2 : a ≤ 2 := by omega
  have hb2 : b ≤ 2 := by omega
  have hc2 : c ≤ 2 := by omega
  rw [hq]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> first | (exfalso; omega) | norm_num

theorem mem_convexHull_three {A x z y : Fin 3 → ℝ} (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hsum : a + b + c = 1) (hy : y = a • A + b • x + c • z) :
    y ∈ convexHull ℝ ({A, x, z} : Set (Fin 3 → ℝ)) := by
  have h := Finset.centerMass_mem_convexHull (Finset.univ : Finset (Fin 3)) (w := ![a, b, c])
    (z := ![A, x, z]) (s := ({A, x, z} : Set (Fin 3 → ℝ)))
    (fun i _ => by fin_cases i <;> simp [ha, hb, hc])
    (by simp [Fin.sum_univ_three, hsum])
    (fun i _ => by fin_cases i <;> simp)
  rw [Finset.centerMass_eq_of_sum_1 _ _ (by simp [Fin.sum_univ_three, hsum])] at h
  rw [hy]
  simpa [Fin.sum_univ_three, add_assoc] using h

/-- **The example of §6 of arXiv:1702.07325.** For `0 < ε < 1/3`, a set `Q` of at most three
lattice points of `2 • Δ₂` contains `y = (2 - 3ε, 2ε, ε)` in its convex hull exactly when it
consists of `(2,0,0)`, one of `(0,2,0)`, `(1,1,0)`, and one of `(1,0,1)`, `(0,0,2)`, `(0,1,1)`. -/
theorem example_hull_iff {ε : ℝ} (hε : 0 < ε) (hε3 : ε < 1 / 3) (Q : Finset (Fin 3 → ℝ))
    (hQ : ∀ q ∈ Q, IsLatticePoint 2 q) (hcard : Q.card ≤ 3) :
    exampleY ε ∈ convexHull ℝ (Q : Set (Fin 3 → ℝ)) ↔
      ∃ x z : Fin 3 → ℝ, (x = ![0, 2, 0] ∨ x = ![1, 1, 0]) ∧
        (z = ![1, 0, 1] ∨ z = ![0, 0, 2] ∨ z = ![0, 1, 1]) ∧
        (Q : Set (Fin 3 → ℝ)) = {![2, 0, 0], x, z} := by
  classical
  constructor
  · intro hy
    obtain ⟨w, hw0, hw1, hwy⟩ := Finset.mem_convexHull'.mp hy
    have hcoord : ∀ i, ∑ q ∈ Q, w q * q i = exampleY ε i := by
      intro i
      rw [← hwy]
      simp [Finset.sum_apply]
    have hcases := fun q hq => isLatticePoint_two_cases (hQ q hq)
    -- `(2,0,0) ∈ Q`, from the first coordinate
    have hA : ![2, 0, 0] ∈ Q := by
      by_contra hA
      have hle : ∑ q ∈ Q, w q * q 0 ≤ ∑ q ∈ Q, w q := by
        refine Finset.sum_le_sum (fun q hq => ?_)
        have : q 0 ≤ 1 := by
          rcases hcases q hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd hq hA | norm_num
        nlinarith [hw0 q hq]
      rw [hcoord 0, hw1] at hle
      simp [exampleY] at hle
      linarith
    -- some point with positive third coordinate
    have hZ : ∃ z ∈ Q, 1 ≤ z 2 := by
      by_contra hZ
      push Not at hZ
      have hz0 : ∀ q ∈ Q, q 2 = 0 := by
        intro q hq
        have := hZ q hq
        rcases hcases q hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | (norm_num at this; done) | norm_num
      have h2 := hcoord 2
      rw [Finset.sum_eq_zero (fun q hq => by rw [hz0 q hq, mul_zero])] at h2
      simp [exampleY] at h2
      linarith
    -- some point other than `(2,0,0)` with third coordinate zero, using `x₁ - 2 x₂`
    have hX : ∃ x ∈ Q, x ≠ ![2, 0, 0] ∧ x 2 = 0 := by
      by_contra hX
      push Not at hX
      have hneg : ∀ q ∈ Q, w q * (q 1 - 2 * q 2) ≤ -(w q * q 2) := by
        intro q hq
        by_cases hqA : q = ![2, 0, 0]
        · subst hqA
          norm_num
        · have h2 := hX q hq hqA
          have hw := hw0 q hq
          rcases hcases q hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | (norm_num at hqA; done) | (norm_num at h2; done) | (norm_num; done) |
              (norm_num; linarith)
      have hsum : ∑ q ∈ Q, w q * (q 1 - 2 * q 2) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        have h1 := hcoord 1
        have h2 := hcoord 2
        have : ∑ q ∈ Q, w q * (2 * q 2) = 2 * ∑ q ∈ Q, w q * q 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun q _ => by ring)
        rw [this, h1, h2]
        simp [exampleY]
      have hle := Finset.sum_le_sum hneg
      rw [hsum, Finset.sum_neg_distrib, hcoord 2] at hle
      simp [exampleY] at hle
      linarith
    obtain ⟨x, hxQ, hxA, hx2⟩ := hX
    obtain ⟨z, hzQ, hz2⟩ := hZ
    have hxz : x ≠ z := fun h => by rw [h] at hx2; linarith
    have hzA : z ≠ ![2, 0, 0] := fun h => by rw [h] at hz2; norm_num at hz2
    have hsub : ({![2, 0, 0], x, z} : Finset (Fin 3 → ℝ)) ⊆ Q := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact hA
      · exact hxQ
      · exact hzQ
    have hcard3 : ({![2, 0, 0], x, z} : Finset (Fin 3 → ℝ)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hxz]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hxA, Ne.symm hzA⟩
    have hQeq : Q = {![2, 0, 0], x, z} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [hcard3]; exact hcard)).symm
    refine ⟨x, z, ?_, ?_, by rw [hQeq]; push_cast; rfl⟩
    · rcases hcases x hxQ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | (norm_num at hxA; done) | (norm_num at hx2; done) | norm_num
    · rcases hcases z hzQ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | (norm_num at hzA; done) | (norm_num at hz2; done) | norm_num
  · rintro ⟨x, z, hx, hz, hQ⟩
    rw [hQ]
    have h3 : 0 ≤ 1 - 3 * ε := by linarith
    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl | rfl
    · exact mem_convexHull_three (1 - 2 * ε) ε ε (by linarith) hε.le hε.le (by ring)
        (by ext i; fin_cases i <;> simp [exampleY] <;> ring)
    · exact mem_convexHull_three (1 - 3 / 2 * ε) ε (ε / 2) (by linarith) hε.le (by linarith)
        (by ring) (by ext i; fin_cases i <;> simp [exampleY] <;> ring)
    · exact mem_convexHull_three (1 - 3 / 2 * ε) (ε / 2) ε (by linarith) (by linarith) hε.le
        (by ring) (by ext i; fin_cases i <;> simp [exampleY] <;> ring)
    · exact mem_convexHull_three (1 - 3 * ε) (2 * ε) ε h3 (by linarith) hε.le (by ring)
        (by ext i; fin_cases i <;> simp [exampleY]; ring)
    · exact mem_convexHull_three (1 - 5 / 2 * ε) (2 * ε) (ε / 2) (by linarith) (by linarith)
        (by linarith) (by ring) (by ext i; fin_cases i <;> simp [exampleY]; ring)
    · exact mem_convexHull_three (1 - 2 * ε) ε ε (by linarith) hε.le hε.le (by ring)
        (by ext i; fin_cases i <;> simp [exampleY] <;> ring)

theorem mult_two_apply (ℓ : Fin 2 → (Fin 3 → ℝ) → Fin 3) (v : Fin 3 → ℝ) (i : Fin 3) :
    mult ℓ v i = (if ℓ 0 v = i then 1 else 0) + (if ℓ 1 v = i then 1 else 0) := by
  simp only [mult, Finset.card_filter, Fin.sum_univ_two, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]

theorem ite_add_ite_eq_two {p q : Prop} [Decidable p] [Decidable q]
    (h : (if p then (1 : ℝ) else 0) + (if q then 1 else 0) = 2) : p ∧ q := by
  split_ifs at h <;> first | (norm_num at h; done) | tauto

theorem ite_add_ite_eq_zero {p q : Prop} [Decidable p] [Decidable q]
    (h : (if p then (1 : ℝ) else 0) + (if q then 1 else 0) = 0) : ¬ p ∧ ¬ q := by
  split_ifs at h <;> first | (norm_num at h; done) | tauto

theorem one_le_ite_add_ite {p q : Prop} [Decidable p] [Decidable q]
    (h : 1 ≤ (if p then (1 : ℝ) else 0) + (if q then 1 else 0)) : p ∨ q := by
  split_ifs at h <;> first | (norm_num at h; done) | tauto

/-- **The combinatorial form of the example of §6 of arXiv:1702.07325.** For two Sperner labelings
`ℓ 0`, `ℓ 1` of a triangulation of a triangle (labels `0, 1, 2` for the paper's `1, 2, 3`), some
triangle of the triangulation has vertices `v₁, v₂, v₃` such that `v₁` is labeled `0` twice, `v₂`
is labeled `1` twice or `0` and `1` once, and `v₃` is labeled `2` at least once. -/
theorem example_labelings {T : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hfin : T.faces.Finite)
    (hspace : T.space = stdSimplex ℝ (Fin 3)) (ℓ : Fin 2 → (Fin 3 → ℝ) → Fin 3)
    (hℓ : ∀ j, IsSpernerLabeling T (ℓ j)) :
    ∃ v₁ v₂ v₃ : Fin 3 → ℝ, {v₁, v₂, v₃} ∈ T.faces ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      (ℓ 0 v₁ = 0 ∧ ℓ 1 v₁ = 0) ∧
      (ℓ 0 v₂ ≠ 2 ∧ ℓ 1 v₂ ≠ 2 ∧ (ℓ 0 v₂ = 1 ∨ ℓ 1 v₂ = 1)) ∧
      (ℓ 0 v₃ = 2 ∨ ℓ 1 v₃ = 2) := by
  classical
  have hε : (0 : ℝ) < 1 / 10 := by norm_num
  have hy : exampleY (1 / 10) ∈ ((2 : ℕ) : ℝ) • stdSimplex ℝ (Fin 3) := by
    refine Set.mem_smul_set.mpr ⟨![17 / 20, 1 / 10, 1 / 20], ⟨fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_three]
      norm_num
    · ext i
      fin_cases i <;> simp [exampleY] <;> norm_num
  obtain ⟨s, hs, hys⟩ := exists_face_mult_hull hfin hspace ℓ hℓ hy
  have hQ : ∀ q ∈ s.image (mult ℓ), IsLatticePoint 2 q := by
    intro q hq
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hq
    exact mult_isLatticePoint ℓ v
  have hcard : (s.image (mult ℓ)).card ≤ 3 :=
    Finset.card_image_le.trans (card_face_le hspace hs)
  rw [← Finset.coe_image] at hys
  obtain ⟨x, z, hx, hz, hQeq⟩ :=
    (example_hull_iff hε (by norm_num) (s.image (mult ℓ)) hQ hcard).mp hys
  have hpre : ∀ q, q ∈ ({![2, 0, 0], x, z} : Set (Fin 3 → ℝ)) → ∃ v ∈ s, mult ℓ v = q := by
    intro q hq
    rw [← hQeq, Finset.mem_coe] at hq
    exact Finset.mem_image.mp hq
  obtain ⟨v₁, hv₁, h₁⟩ := hpre _ (Set.mem_insert _ _)
  obtain ⟨v₂, hv₂, h₂⟩ := hpre x (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨v₃, hv₃, h₃⟩ := hpre z (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hx0 : x 0 ≤ 1 := by rcases hx with rfl | rfl <;> norm_num
  have hx2 : x 2 = 0 := by rcases hx with rfl | rfl <;> norm_num
  have hx1 : 1 ≤ x 1 := by rcases hx with rfl | rfl <;> norm_num
  have hz2 : 1 ≤ z 2 := by rcases hz with rfl | rfl | rfl <;> norm_num
  have hc₁ := fun i => congrFun h₁ i
  have hc₂ := fun i => congrFun h₂ i
  have hc₃ := fun i => congrFun h₃ i
  simp only [mult_two_apply] at hc₁ hc₂ hc₃
  refine ⟨v₁, v₂, v₃, T.down_closed hs ?_ (Finset.insert_nonempty _ _), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  · rintro rfl
    have := hc₁ 0
    rw [hc₂ 0] at this
    norm_num at this
    linarith
  · rintro rfl
    have := hc₁ 2
    rw [hc₃ 2] at this
    norm_num at this
    linarith
  · rintro rfl
    have := hc₂ 2
    rw [hc₃ 2, hx2] at this
    linarith
  · exact ite_add_ite_eq_two (by simpa using hc₁ 0)
  · obtain ⟨h0, h1⟩ := ite_add_ite_eq_zero ((hc₂ 2).trans hx2)
    exact ⟨h0, h1, one_le_ite_add_ite ((hc₂ 1).symm ▸ hx1)⟩
  · exact one_le_ite_add_ite ((hc₃ 2).symm ▸ hz2)

end SecretPreferences
