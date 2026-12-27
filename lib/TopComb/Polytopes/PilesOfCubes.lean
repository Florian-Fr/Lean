module

public import TopComb.Polytopes.RegularComplexes
public import Mathlib.Analysis.Convex.Strict.Extreme

/-!
# Piles of cubes

For natural numbers `z i`, `i : ι`, the pile of cubes consists of the unit cubes with integer
vertices in the box `∏ [0, z i]`, with all their faces.

* `TopComb.Polytopes.unitIntervals n`: the complex of the intervals `[k, k + 1]`, `k < n`, and their
  end points.
* `TopComb.Polytopes.pileOfCubes z`: **the pile of cubes**, the product of the complexes
  `unitIntervals (z i)`. Its cells are the nonempty faces of the unit cubes
  (`TopComb.Polytopes.mem_cells_pileOfCubes_iff`), and it subdivides the box
  (`TopComb.Polytopes.sUnion_cells_pileOfCubes`).
* `TopComb.Polytopes.vertices_pileOfCubes`, `TopComb.Polytopes.ncard_vertices_pileOfCubes`: the
  vertices are the integer points of the box, and there are `∏ (z i + 1)` of them.
* `TopComb.Polytopes.ncard_cubes_pileOfCubes`: there are `∏ z i` cubes.
* `TopComb.Polytopes.lowerComplex_pileOfCubes`: **the pile of cubes is a regular subdivision**: it
  is given by the lower faces of `conv {(v, ∑ f i (v i))}` for functions `f i` that are strictly
  convex on the natural numbers, for instance `f i x = x ^ 2`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Example 5.4.
-/

@[expose] public section

open Set Convex TopComb.GeometricPolyhedralComplex

namespace TopComb.Polytopes

/-! ### Unit intervals -/

theorem isPolytope_Icc_real {a b : ℝ} (h : a ≤ b) : IsPolytope (Icc a b) := by
  classical
  refine ⟨{a, b}, ?_⟩
  rw [Finset.coe_pair, convexHull_pair, segment_eq_Icc h]

theorem affineDim_Icc_real {a b : ℝ} (h : a < b) : affineDim (Icc a b) = 1 := by
  rw [← segment_eq_Icc h.le, affineDim_segment h.ne]

/-- The nonempty faces of an interval are the end points and the interval. -/
theorem isFace_Icc_iff {a b : ℝ} (h : a ≤ b) {F : Set ℝ} (hne : F.Nonempty) :
    IsFace (Icc a b) F ↔ F = {a} ∨ F = {b} ∨ F = Icc a b := by
  constructor
  · intro hF
    obtain ⟨g, hg, rfl⟩ := exists_affineMap_of_isFace hF
    have hg' : ∀ x, g x = g a + (x - a) * g.linear 1 := fun x => by
      have := g.map_vadd a (x - a)
      rw [vadd_eq_add, sub_add_cancel, vadd_eq_add] at this
      rw [this, add_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    obtain ⟨x₀, hx₀, h0⟩ := hne
    have hga := hg a (left_mem_Icc.2 h)
    have hgb := hg b (right_mem_Icc.2 h)
    rw [hg' x₀] at h0
    rw [hg' b] at hgb
    rcases lt_trichotomy (g.linear 1) 0 with hm | hm | hm
    · left
      have h1 : x₀ = a := by nlinarith [hx₀.1]
      subst h1
      refine Subset.antisymm (fun x hx => ?_) (by rintro x rfl; exact ⟨hx₀, by linarith⟩)
      have h2 := hx.2
      rw [hg' x] at h2
      exact le_antisymm (by nlinarith) hx.1.1
    · right; right
      refine Subset.antisymm (fun x hx => hx.1) fun x hx => ⟨hx, ?_⟩
      rw [hg' x]
      rw [hm] at h0 ⊢
      linarith
    · right; left
      have h1 : x₀ = b := by nlinarith [hx₀.2]
      subst h1
      refine Subset.antisymm (fun x hx => ?_) (by rintro x rfl; exact ⟨hx₀, by rw [hg']; exact h0⟩)
      have h2 := hx.2
      rw [hg' x] at h2
      exact le_antisymm hx.1.2 (by nlinarith)
  · have hP := isPolytope_Icc_real h
    have hext := Set.extremePoints_Icc h
    rintro (rfl | rfl | rfl)
    · exact isFace_vertex hP ⟨a, hext.symm.subset (.inl rfl)⟩
    · exact isFace_vertex hP ⟨b, hext.symm.subset (.inr rfl)⟩
    · exact isFace_self _

private theorem isFace_inter_unitInterval (k l : ℕ) :
    IsFace (Icc (k : ℝ) (k + 1)) (Icc (k : ℝ) (k + 1) ∩ Icc (l : ℝ) (l + 1)) := by
  rcases (Icc (k : ℝ) (k + 1) ∩ Icc (l : ℝ) (l + 1)).eq_empty_or_nonempty with h0 | hne
  · rw [h0]
    exact isFace_empty _
  · refine (isFace_Icc_iff (by linarith) hne).2 ?_
    obtain ⟨x, hx, hx'⟩ := hne
    have h1 : k ≤ l + 1 := by exact_mod_cast hx.1.trans hx'.2
    have h2 : l ≤ k + 1 := by exact_mod_cast hx'.1.trans hx.2
    obtain rfl | rfl | rfl : k = l + 1 ∨ l = k + 1 ∨ k = l := by omega
    · left
      push_cast
      rw [Icc_inter_Icc, sup_eq_left.2 (by linarith), inf_eq_right.2 (by linarith), Icc_self]
    · right; left
      push_cast
      rw [Icc_inter_Icc, sup_eq_right.2 (by linarith), inf_eq_left.2 (by linarith), Icc_self]
    · right; right
      rw [inter_self]

/-- **The complex of the unit intervals** `[k, k + 1]`, `k < n`, and their end points. It has no
cells for `n = 0`. -/
noncomputable def unitIntervals (n : ℕ) : GeometricPolyhedralComplex ℝ :=
  generated {P | ∃ k : ℕ, k < n ∧ P = Icc (k : ℝ) (k + 1)}
    (by rintro _ ⟨k, -, rfl⟩; exact isPolytope_Icc_real (by linarith))
    (by rintro _ ⟨k, -, rfl⟩ _ ⟨l, -, rfl⟩; exact isFace_inter_unitInterval k l)

variable {n : ℕ} {P : Set ℝ}

theorem mem_cells_unitIntervals_iff : P ∈ (unitIntervals n).cells ↔
    ∃ k : ℕ, k < n ∧ IsFace (Icc (k : ℝ) (k + 1)) P ∧ P.Nonempty := by
  constructor
  · rintro ⟨hne, _, ⟨k, hk, rfl⟩, hF⟩
    exact ⟨k, hk, hF, hne⟩
  · rintro ⟨k, hk, hF, hne⟩
    exact ⟨hne, _, ⟨k, hk, rfl⟩, hF⟩

/-- The cells are the points `k ≤ n` and the unit intervals. -/
theorem mem_cells_unitIntervals (hn : 1 ≤ n) : P ∈ (unitIntervals n).cells ↔
    (∃ k : ℕ, k ≤ n ∧ P = {(k : ℝ)}) ∨ ∃ k : ℕ, k < n ∧ P = Icc (k : ℝ) (k + 1) := by
  rw [mem_cells_unitIntervals_iff]
  constructor
  · rintro ⟨k, hk, hF, hne⟩
    rcases (isFace_Icc_iff (by linarith) hne).1 hF with rfl | rfl | rfl
    · exact .inl ⟨k, hk.le, rfl⟩
    · exact .inl ⟨k + 1, hk, by push_cast; rfl⟩
    · exact .inr ⟨k, hk, rfl⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · rcases Nat.lt_or_ge k n with h | h
      · exact ⟨k, h, (isFace_Icc_iff (by linarith) (singleton_nonempty _)).2 (.inl rfl),
          singleton_nonempty _⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hn.trans h)
        refine ⟨m, by omega,
          (isFace_Icc_iff (by linarith) (singleton_nonempty _)).2 (.inr (.inl ?_)),
          singleton_nonempty _⟩
        push_cast
        rfl
    · exact ⟨k, hk, isFace_self _, nonempty_Icc.2 (by linarith)⟩

theorem finite_cells_unitIntervals (n : ℕ) : (unitIntervals n).cells.Finite := by
  refine finite_cells_generated (((finite_lt_nat n).image
    fun k : ℕ => Icc (k : ℝ) (k + 1)).subset ?_)
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨k, hk, rfl⟩

theorem isPureOfDim_unitIntervals (n : ℕ) : (unitIntervals n).IsPureOfDim 1 :=
  isPureOfDim_generated (by rintro _ ⟨k, -, rfl⟩; exact affineDim_Icc_real (by linarith))

theorem sUnion_cells_unitIntervals (hn : 1 ≤ n) : ⋃₀ (unitIntervals n).cells = Icc 0 (n : ℝ) := by
  rw [unitIntervals, sUnion_cells_generated]
  ext x
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, h1, h2⟩
    have h3 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    exact ⟨(Nat.cast_nonneg k).trans h1, h2.trans h3⟩
  · rintro ⟨h0, h1⟩
    rcases h1.lt_or_eq with h1 | rfl
    · exact ⟨_, ⟨⌊x⌋₊, (Nat.floor_lt h0).2 h1, rfl⟩, Nat.floor_le h0, (Nat.lt_floor_add_one x).le⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      refine ⟨_, ⟨m, by omega, rfl⟩, ?_, ?_⟩ <;> push_cast <;> linarith

theorem vertices_unitIntervals (hn : 1 ≤ n) :
    (unitIntervals n).vertices = {x : ℝ | ∃ k : ℕ, k ≤ n ∧ x = k} := by
  ext x
  rw [mem_vertices_iff, mem_cells_unitIntervals hn]
  constructor
  · rintro (⟨k, hk, h⟩ | ⟨k, -, h⟩)
    · exact ⟨k, hk, singleton_injective h⟩
    · have h1 : (k : ℝ) ∈ ({x} : Set ℝ) := h.symm.subset ⟨le_rfl, by linarith⟩
      have h2 : (k : ℝ) + 1 ∈ ({x} : Set ℝ) := h.symm.subset ⟨by linarith, le_rfl⟩
      rw [mem_singleton_iff] at h1 h2
      linarith
  · rintro ⟨k, hk, rfl⟩
    exact .inl ⟨k, hk, rfl⟩

/-! ### Strictly convex functions on the natural numbers -/

/-- The secant of `φ` through `k` and `k + 1`. -/
private noncomputable def secant (φ : ℝ → ℝ) (k : ℕ) : ℝ →ᵃ[ℝ] ℝ :=
  AffineMap.lineMap (φ k) (φ (k + 1)) |>.comp (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (k : ℝ))

private theorem secant_apply (φ : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    secant φ k x = φ k + (φ (k + 1) - φ k) * (x - k) := by
  change AffineMap.lineMap (φ k) (φ (k + 1)) (x - k) = _
  rw [AffineMap.lineMap_apply]
  simp only [vsub_eq_sub, smul_eq_mul, vadd_eq_add]
  ring

variable {φ : ℝ → ℝ}

private theorem secant_le (hφ : ∀ k : ℕ, 2 * φ (k + 1) < φ k + φ (k + 2)) (k m : ℕ) :
    secant φ k m ≤ φ m ∧ (secant φ k m = φ m ↔ m = k ∨ m = k + 1) := by
  rw [secant_apply]
  have hs : ∀ j : ℕ, φ (j + 1 : ℕ) - φ j < φ (j + 1 + 1 : ℕ) - φ (j + 1 : ℕ) := fun j => by
    have := hφ j
    push_cast
    rw [show (j : ℝ) + 1 + 1 = j + 2 by ring]
    linarith
  have hk : φ ((k : ℝ) + 1) = φ (k + 1 : ℕ) := by push_cast; rfl
  rw [hk]
  -- the points to the right
  have hright : ∀ m, k + 2 ≤ m →
      φ k + (φ (k + 1 : ℕ) - φ k) * (m - k) < φ m ∧ φ (k + 1 : ℕ) - φ k < φ (m + 1 : ℕ) - φ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have h1 := hs k
      have h2 := hs (k + 1)
      refine ⟨?_, by linarith⟩
      push_cast at h1 ⊢
      rw [show (k : ℝ) + 1 + 1 = k + 2 by ring] at h1
      linarith
    | succ m hm ih =>
      have h1 := hs m
      refine ⟨?_, ih.2.trans h1⟩
      have h2 := ih.1
      have h3 := ih.2
      push_cast at h2 h3 ⊢
      linarith
  -- the points to the left
  have hleft : ∀ j m k : ℕ, m + j + 1 = k →
      φ k + (φ (k + 1 : ℕ) - φ k) * (m - k) < φ m := by
    intro j
    induction j with
    | zero =>
      rintro m _ rfl
      have h1 := hs m
      push_cast at h1 ⊢
      rw [add_zero]
      linarith
    | succ j ih =>
      rintro m _ rfl
      have h0 := ih m _ rfl
      have h1 := hs (m + j + 1)
      have h4 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      rw [show m + (j + 1) + 1 = m + j + 1 + 1 by ring]
      have h5 : (m : ℝ) - (m + j + 1 : ℕ) = -(j + 1) := by push_cast; ring
      have h6 : (m : ℝ) - (m + j + 1 + 1 : ℕ) = -(j + 2) := by push_cast; ring
      rw [h5] at h0
      rw [h6]
      nlinarith
  rcases lt_trichotomy m k with h | rfl | h
  · have h1 := hleft (k - m - 1) m k (by omega)
    exact ⟨h1.le, iff_of_false h1.ne (by omega)⟩
  · simp
  · rcases Nat.lt_or_ge (k + 1) m with h' | h'
    · have h1 := (hright m h').1
      exact ⟨h1.le, iff_of_false h1.ne (by omega)⟩
    · obtain rfl : m = k + 1 := by omega
      push_cast
      simp

/-- **Heights of the unit intervals**: a function that is strictly convex on the natural numbers. -/
theorem exists_affineMap_unitIntervals (hn : 1 ≤ n)
    (hφ : ∀ k : ℕ, 2 * φ (k + 1) < φ k + φ (k + 2)) {P : Set ℝ} (hP : P ∈ (unitIntervals n).cells) :
    ∃ ℓ : ℝ →ᵃ[ℝ] ℝ, ∀ v ∈ (unitIntervals n).vertices, ℓ v ≤ φ v ∧ (ℓ v = φ v ↔ v ∈ P) := by
  rw [vertices_unitIntervals hn]
  rcases (mem_cells_unitIntervals hn).1 hP with ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩
  · rcases k with _ | k
    · refine ⟨secant φ 0 - AffineMap.id ℝ ℝ, ?_⟩
      rintro _ ⟨m, -, rfl⟩
      have h1 := secant_le hφ 0 m
      have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      change secant φ 0 m - m ≤ _ ∧ (secant φ 0 m - m = _ ↔ _)
      refine ⟨by linarith [h1.1], fun h => ?_, fun h => ?_⟩
      · have h3 : (m : ℝ) = 0 := by linarith [h1.1]
        simpa using h3
      · have h3 : m = 0 := by simpa using h
        rw [h1.2.2 (.inl h3), h3]
        simp
    · refine ⟨(1 / 2 : ℝ) • (secant φ k + secant φ (k + 1)), ?_⟩
      rintro _ ⟨m, -, rfl⟩
      have h1 := secant_le hφ k m
      have h2 := secant_le hφ (k + 1) m
      change (1 / 2 : ℝ) * (secant φ k m + secant φ (k + 1) m) ≤ _ ∧
        ((1 / 2 : ℝ) * (secant φ k m + secant φ (k + 1) m) = _ ↔ _)
      refine ⟨by linarith [h1.1, h2.1], fun h => ?_, fun h => ?_⟩
      · have h3 := h1.2.1 (by linarith [h1.1, h2.1])
        have h4 := h2.2.1 (by linarith [h1.1, h2.1])
        rw [mem_singleton_iff, Nat.cast_inj]
        omega
      · have h3 : m = k + 1 := Nat.cast_injective (mem_singleton_iff.1 h)
        rw [h1.2.2 (.inr h3), h2.2.2 (.inl h3)]
        ring
  · refine ⟨secant φ k, ?_⟩
    rintro _ ⟨m, -, rfl⟩
    refine ⟨(secant_le hφ k m).1, (secant_le hφ k m).2.trans ?_⟩
    rw [Set.mem_Icc]
    norm_cast
    omega

/-- A strictly convex function satisfies the inequality for consecutive natural numbers. -/
theorem _root_.StrictConvexOn.two_mul_lt (h : StrictConvexOn ℝ univ φ) (k : ℕ) :
    2 * φ (k + 1) < φ k + φ (k + 2) := by
  have h1 := h.2 (mem_univ (k : ℝ)) (mem_univ ((k : ℝ) + 2)) (by linarith)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h1
  rw [show (1 / 2 : ℝ) * k + 1 / 2 * (k + 2) = k + 1 by ring] at h1
  linarith

/-! ### Piles of cubes -/

variable {ι : Type*} [Fintype ι] {z : ι → ℕ}

/-- **The pile of cubes** in the box `∏ [0, z i]`: the unit cubes with integer vertices and their
faces. -/
noncomputable def pileOfCubes (z : ι → ℕ) : GeometricPolyhedralComplex (ι → ℝ) :=
  .pi fun i => unitIntervals (z i)

/-- The unit cube `∏ [k i, k i + 1]`. -/
def latticeCube (k : ι → ℕ) : Set (ι → ℝ) := {x | ∀ i, k i ≤ x i ∧ x i ≤ k i + 1}

omit [Fintype ι] in
theorem latticeCube_eq_pi (k : ι → ℕ) :
    latticeCube k = univ.pi fun i => Icc (k i : ℝ) (k i + 1) := by
  ext x
  exact ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩

theorem isPolytope_latticeCube (k : ι → ℕ) : IsPolytope (latticeCube k) := by
  rw [latticeCube_eq_pi]
  exact isPolytope_pi fun i => isPolytope_Icc_real (by linarith)

theorem affineDim_latticeCube (k : ι → ℕ) : affineDim (latticeCube k) = Fintype.card ι := by
  rw [latticeCube_eq_pi, affineDim_pi fun i => nonempty_Icc.2 (by linarith),
    Finset.sum_congr rfl fun i _ => affineDim_Icc_real (by linarith)]
  simp

omit [Fintype ι] in
theorem latticeCube_injective : Function.Injective (latticeCube : (ι → ℕ) → Set (ι → ℝ)) := by
  have key : ∀ k l : ι → ℕ, latticeCube k = latticeCube l → ∀ i, l i ≤ k i := fun k l h i => by
    have h1 : (fun i => (k i : ℝ)) ∈ latticeCube l := h ▸ fun i => ⟨le_rfl, by linarith⟩
    exact Nat.cast_le.1 (h1 i).1
  exact fun k l h => funext fun i => (key l k h.symm i).antisymm (key k l h i)

/-- **The cells of the pile are the nonempty faces of the unit cubes** `∏ [k i, k i + 1]` with
`k i < z i`. -/
theorem mem_cells_pileOfCubes_iff {P : Set (ι → ℝ)} : P ∈ (pileOfCubes z).cells ↔
    ∃ k : ι → ℕ, (∀ i, k i < z i) ∧ IsFace (latticeCube k) P ∧ P.Nonempty := by
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    choose k hk hF hne using fun i => mem_cells_unitIntervals_iff.1 (hQ i)
    refine ⟨k, hk, ?_, univ_pi_nonempty_iff.2 hne⟩
    rw [latticeCube_eq_pi]
    exact isFace_pi hF
  · rintro ⟨k, hk, hF, hne⟩
    rw [latticeCube_eq_pi, isFace_pi_iff hne] at hF
    obtain ⟨Q, hQ, rfl⟩ := hF
    exact ⟨Q, fun i => mem_cells_unitIntervals_iff.2 ⟨k i, hk i, (hQ i).1, (hQ i).2⟩, rfl⟩

theorem finite_cells_pileOfCubes (z : ι → ℕ) : (pileOfCubes z).cells.Finite :=
  finite_cells_pi fun i => finite_cells_unitIntervals (z i)

theorem isPureOfDim_pileOfCubes (z : ι → ℕ) : (pileOfCubes z).IsPureOfDim (Fintype.card ι) := by
  have := isPureOfDim_pi fun i => isPureOfDim_unitIntervals (z i)
  rwa [show ∑ _i : ι, 1 = Fintype.card ι by simp] at this

/-- **The pile of cubes subdivides the box.** -/
theorem sUnion_cells_pileOfCubes (hz : ∀ i, 1 ≤ z i) :
    ⋃₀ (pileOfCubes z).cells = {x : ι → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ z i} := by
  rw [pileOfCubes, sUnion_cells_pi]
  ext x
  constructor
  · intro h i
    have : x i ∈ ⋃₀ (unitIntervals (z i)).cells := h i (mem_univ i)
    rwa [sUnion_cells_unitIntervals (hz i)] at this
  · intro h i _
    change x i ∈ ⋃₀ (unitIntervals (z i)).cells
    rw [sUnion_cells_unitIntervals (hz i)]
    exact h i

/-- **The vertices of the pile are the integer points of the box.** -/
theorem vertices_pileOfCubes (hz : ∀ i, 1 ≤ z i) :
    (pileOfCubes z).vertices = {x : ι → ℝ | ∀ i, ∃ m : ℕ, m ≤ z i ∧ x i = m} := by
  rw [pileOfCubes, vertices_pi]
  ext x
  constructor
  · intro h i
    have : x i ∈ (unitIntervals (z i)).vertices := h i (mem_univ i)
    rwa [vertices_unitIntervals (hz i)] at this
  · intro h i _
    change x i ∈ (unitIntervals (z i)).vertices
    rw [vertices_unitIntervals (hz i)]
    exact h i

/-- **The number of vertices of the pile** is `∏ (z i + 1)`. -/
theorem ncard_vertices_pileOfCubes (hz : ∀ i, 1 ≤ z i) :
    (pileOfCubes z).vertices.ncard = ∏ i, (z i + 1) := by
  classical
  have h1 : (pileOfCubes z).vertices =
      (fun (m : ι → ℕ) i => (m i : ℝ)) '' (Fintype.piFinset fun i => Finset.range (z i + 1)) := by
    rw [vertices_pileOfCubes hz]
    ext x
    constructor
    · intro h
      choose m hm hx using h
      exact ⟨m, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i =>
        Finset.mem_range.2 (Nat.lt_succ_of_le (hm i))), funext fun i => (hx i).symm⟩
    · rintro ⟨m, hm, rfl⟩ i
      exact ⟨m i, Nat.le_of_lt_succ (Finset.mem_range.1 (Fintype.mem_piFinset.1
        (Finset.mem_coe.1 hm) i)), rfl⟩
  rw [h1, ncard_image_of_injective, ncard_coe_finset, Fintype.card_piFinset]
  · simp
  · exact fun m m' h => funext fun i => by exact_mod_cast congrFun h i

/-- The cells of the pile of full dimension are the unit cubes. -/
theorem mem_cells_pileOfCubes_and_affineDim_iff {P : Set (ι → ℝ)} :
    P ∈ (pileOfCubes z).cells ∧ affineDim P = Fintype.card ι ↔
      ∃ k : ι → ℕ, (∀ i, k i < z i) ∧ latticeCube k = P := by
  rw [mem_cells_pileOfCubes_iff]
  constructor
  · rintro ⟨⟨k, hk, hF, hne⟩, hd⟩
    refine ⟨k, hk, (eq_of_isFace_of_affineDim_eq (isPolytope_latticeCube k).convex hF hne ?_).symm⟩
    rw [hd, affineDim_latticeCube]
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk, isFace_self _, fun i => k i, fun i => ⟨le_rfl, by linarith⟩⟩,
      affineDim_latticeCube k⟩

/-- **The pile consists of `∏ z i` cubes.** -/
theorem ncard_cubes_pileOfCubes (z : ι → ℕ) :
    {P | P ∈ (pileOfCubes z).cells ∧ affineDim P = Fintype.card ι}.ncard = ∏ i, z i := by
  classical
  have h1 : {P | P ∈ (pileOfCubes z).cells ∧ affineDim P = Fintype.card ι} =
      latticeCube '' (Fintype.piFinset fun i => Finset.range (z i) : Set (ι → ℕ)) := by
    ext P
    rw [mem_ofPred_eq, mem_cells_pileOfCubes_and_affineDim_iff]
    simp
  rw [h1, ncard_image_of_injective _ latticeCube_injective, ncard_coe_finset, Fintype.card_piFinset]
  simp

/-- **The pile of cubes consists of the projections of the lower faces** of the polytope
`conv {(v, ∑ f i (v i))}`, where `v` runs through the integer points of the box and the functions
`f i` are strictly convex on the natural numbers. -/
theorem lowerComplex_pileOfCubes (hz : ∀ i, 1 ≤ z i) {f : ι → ℝ → ℝ}
    (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2)) :
    lowerComplex (isPolytope_liftedPolytope (finite_vertices (finite_cells_pileOfCubes z))
      fun x => ∑ i, f i (x i)) = pileOfCubes z :=
  lowerComplex_liftedPolytope_pi (fun i => finite_cells_unitIntervals (z i))
    (fun i => (sUnion_cells_unitIntervals (hz i)).symm ▸ convex_Icc _ _)
    fun i _ hP => exists_affineMap_unitIntervals (hz i) (hf i) hP

/-- The function `x ^ 2` is strictly convex on the natural numbers. -/
theorem two_mul_sq_lt (k : ℕ) : 2 * ((k : ℝ) + 1) ^ 2 < (k : ℝ) ^ 2 + ((k : ℝ) + 2) ^ 2 := by
  nlinarith

/-- **The pile of cubes is a regular subdivision of the box.** -/
theorem isRegular_pileOfCubes (hz : ∀ i, 1 ≤ z i) : (pileOfCubes z).IsRegular :=
  ⟨_, _, lowerComplex_pileOfCubes hz (f := fun _ x => x ^ 2) fun _ => two_mul_sq_lt⟩

end TopComb.Polytopes
