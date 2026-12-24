module

public import TopComb.EquivariantHomotopy.Suspension.CubeSquash
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Deforming a map on a cubical grid into general position with respect to two open sets

Let `Y = Y₁ ∪ Y₂` with `(Y₁, Y₁ ∩ Y₂)` `p`-connected and `(Y₂, Y₁ ∩ Y₂)` `q`-connected, and let
`F : ℝᴺ → Y` be a map which sends every closed cube of the integral grid into `Y₁` or into `Y₂`.
Then `F` is homotopic to a map `F'` such that `F'(x) ∉ Y₂` implies that at least `p + 1`
coordinates of `x` have their fractional part in `(0, 1/2)`, and `F'(x) ∉ Y₁` implies that at
least `q + 1` coordinates have their fractional part in `(1/2, 1)`. The homotopy keeps every face
of the grid inside `Y₁`, or inside `Y₂`, if `F` maps it there, and it is constant on the faces
mapped to `Y₁ ∩ Y₂` (`TopComb.exists_grid_deformation`).

This is the main step of D. Puppe's proof of the excision theorem of Blakers and Massey
(T. tom Dieck, K. H. Kamps, D. Puppe, *Homotopietheorie*, Section 15). The homotopy is constructed
by induction over the skeleta of the grid with `TopComb.exists_homotopy_coordinates`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TauCeti
open scoped Topology.Homotopy

namespace TopComb

variable {Y : Type*} [TopologicalSpace Y] {Y₁ Y₂ : Set Y} {p q : ℕ}

/-! ### One cell -/

section Cell

variable {N : Type*} [Fintype N]

/-- `TopComb.exists_homotopy_coordinates` for a pair `(Y₁, Y₁ ∩ Y₂)` of subsets. -/
theorem exists_cell_homotopy_of_subset
    (hp : (ContinuousMap.subtypeVal ((↑) ⁻¹' Y₂ : Set Y₁)).IsNConnected p) (b : Bool)
    (f : C(N → I, Y)) (hf : ∀ y, f y ∈ Y₁) (h : I × (N → I) → Y)
    (hc : ContinuousOn h (univ ×ˢ Cube.boundary N)) (h0 : ∀ y ∈ Cube.boundary N, h (0, y) = f y)
    (hmem : ∀ t, ∀ y ∈ Cube.boundary N, h (t, y) ∈ Y₁)
    (hend : ∀ y ∈ Cube.boundary N, h (1, y) ∉ Y₂ → p + 1 ≤ halfCount b y) :
    ∃ K : C(I × (N → I), Y), (∀ y, K (0, y) = f y) ∧
      (∀ t, ∀ y ∈ Cube.boundary N, K (t, y) = h (t, y)) ∧ (∀ t y, K (t, y) ∈ Y₁) ∧
      ∀ y, K (1, y) ∉ Y₂ → p + 1 ≤ halfCount b y := by
  obtain ⟨K, hK0, hKb, hK1⟩ := exists_homotopy_coordinates hp b ⟨fun y ↦ ⟨f y, hf y⟩, by fun_prop⟩
    ⟨fun w ↦ ⟨h (w.1, w.2), hmem w.1 w.2 w.2.2⟩, Continuous.subtype_mk
      (hc.comp_continuous (by fun_prop) fun w ↦ ⟨mem_univ _, w.2.2⟩) _⟩
    (fun y ↦ Subtype.ext (h0 y y.2)) (fun y hy ↦ hend y y.2 hy)
  exact ⟨(ContinuousMap.subtypeVal Y₁).comp K, fun y ↦ congrArg Subtype.val (hK0 y),
    fun t y hy ↦ congrArg Subtype.val (hKb t ⟨y, hy⟩), fun t y ↦ (K (t, y)).2, hK1⟩

/-- The inductive step on one cell of the grid. -/
theorem exists_cell_homotopy
    (hp : (ContinuousMap.subtypeVal ((↑) ⁻¹' Y₂ : Set Y₁)).IsNConnected p)
    (hq : (ContinuousMap.subtypeVal ((↑) ⁻¹' Y₁ : Set Y₂)).IsNConnected q)
    (f : C(N → I, Y)) (hf : (∀ y, f y ∈ Y₁) ∨ ∀ y, f y ∈ Y₂) (h : I × (N → I) → Y)
    (hc : ContinuousOn h (univ ×ˢ Cube.boundary N)) (h0 : ∀ y ∈ Cube.boundary N, h (0, y) = f y)
    (hmem₁ : (∀ y, f y ∈ Y₁) → ∀ t, ∀ y ∈ Cube.boundary N, h (t, y) ∈ Y₁)
    (hmem₂ : (∀ y, f y ∈ Y₂) → ∀ t, ∀ y ∈ Cube.boundary N, h (t, y) ∈ Y₂)
    (hconst : (∀ y, f y ∈ Y₁ ∩ Y₂) → ∀ t, ∀ y ∈ Cube.boundary N, h (t, y) = f y)
    (hend₁ : ∀ y ∈ Cube.boundary N, h (1, y) ∉ Y₂ → p + 1 ≤ halfCount true y)
    (hend₂ : ∀ y ∈ Cube.boundary N, h (1, y) ∉ Y₁ → q + 1 ≤ halfCount false y) :
    ∃ K : C(I × (N → I), Y), (∀ y, K (0, y) = f y) ∧
      (∀ t, ∀ y ∈ Cube.boundary N, K (t, y) = h (t, y)) ∧
      ((∀ y, f y ∈ Y₁) → ∀ t y, K (t, y) ∈ Y₁) ∧ ((∀ y, f y ∈ Y₂) → ∀ t y, K (t, y) ∈ Y₂) ∧
      ((∀ y, f y ∈ Y₁ ∩ Y₂) → ∀ t y, K (t, y) = f y) ∧
      (∀ y, K (1, y) ∉ Y₂ → p + 1 ≤ halfCount true y) ∧
      ∀ y, K (1, y) ∉ Y₁ → q + 1 ≤ halfCount false y := by
  by_cases h₁ : ∀ y, f y ∈ Y₁ <;> by_cases h₂ : ∀ y, f y ∈ Y₂
  · exact ⟨f.comp ContinuousMap.snd, fun _ ↦ rfl,
      fun t y hy ↦ (hconst (fun y ↦ ⟨h₁ y, h₂ y⟩) t y hy).symm, fun h t y ↦ h y, fun h t y ↦ h y,
      fun _ _ _ ↦ rfl, fun y hy ↦ (hy (h₂ y)).elim, fun y hy ↦ (hy (h₁ y)).elim⟩
  · obtain ⟨K, hK0, hKb, hKm, hKe⟩ := exists_cell_homotopy_of_subset hp true f h₁ h hc h0
      (hmem₁ h₁) hend₁
    exact ⟨K, hK0, hKb, fun _ ↦ hKm, fun h ↦ (h₂ h).elim, fun h ↦ (h₂ fun y ↦ (h y).2).elim, hKe,
      fun y hy ↦ (hy (hKm _ y)).elim⟩
  · obtain ⟨K, hK0, hKb, hKm, hKe⟩ := exists_cell_homotopy_of_subset hq false f h₂ h hc h0
      (hmem₂ h₂) hend₂
    exact ⟨K, hK0, hKb, fun h ↦ (h₁ h).elim, fun _ ↦ hKm, fun h ↦ (h₁ fun y ↦ (h y).1).elim,
      fun y hy ↦ (hy (hKm _ y)).elim, hKe⟩
  · exact (hf.elim h₁ h₂).elim

end Cell

/-! ### The faces of the grid -/

section Grid

variable {ι : Type*} [Fintype ι]

/-- The closed face of the integral grid of `ℝᶥ` containing `x` in its relative interior. -/
def gridFace (x : ι → ℝ) : Set (ι → ℝ) :=
  {z | ∀ i, (Int.fract (x i) = 0 → z i = x i) ∧ (⌊x i⌋ : ℝ) ≤ z i ∧ z i ≤ ⌊x i⌋ + 1}

open Classical in
/-- The dimension of the face of `x`: the number of coordinates which are not integers. -/
def gridDim (x : ι → ℝ) : ℕ := (Finset.univ.filter fun i ↦ Int.fract (x i) ≠ 0).card

open Classical in
/-- The number of coordinates of `x` with fractional part in `halfInterval b`. -/
def fractCount (b : Bool) (x : ι → ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ Int.fract (x i) ∈ halfInterval b).card

open Classical in
/-- The characteristic map of the face with corner `a` and directions `L`. -/
def faceMap (a : ι → ℤ) (L : Finset ι) (y : L → I) : ι → ℝ :=
  fun i ↦ if h : i ∈ L then a i + (y ⟨i, h⟩ : ℝ) else a i

/-- The coordinates in the face with corner `a` and directions `L`. -/
def faceCoord (a : ι → ℤ) (L : Finset ι) (x : ι → ℝ) : L → I :=
  fun i ↦ projIcc 0 1 zero_le_one (x i - a i)

open Classical in
/-- The directions of the face of `x`. -/
def gridDir (x : ι → ℝ) : Finset ι := Finset.univ.filter fun i ↦ Int.fract (x i) ≠ 0

theorem card_gridDir (x : ι → ℝ) : (gridDir x).card = gridDim x := rfl

theorem gridDim_le (x : ι → ℝ) : gridDim x ≤ Fintype.card ι := Finset.card_le_univ _

section Face

variable (a : ι → ℤ) (L : Finset ι)

omit [Fintype ι] in
theorem continuous_faceMap : Continuous (faceMap a L) := by
  classical
  refine continuous_pi fun i ↦ ?_
  by_cases h : i ∈ L
  · simp only [faceMap, h, dite_true]
    fun_prop
  · simp only [faceMap, h, dite_false]
    fun_prop

omit [Fintype ι] in
theorem continuous_faceCoord : Continuous (faceCoord a L) :=
  continuous_pi fun i ↦ continuous_projIcc.comp (by fun_prop)

variable {a L}

omit [Fintype ι] in
theorem faceMap_of_mem (y : L → I) {i : ι} (h : i ∈ L) :
    faceMap a L y i = a i + (y ⟨i, h⟩ : ℝ) := by
  classical
  exact dite_eq_left h

omit [Fintype ι] in
theorem faceMap_of_notMem (y : L → I) {i : ι} (h : i ∉ L) : faceMap a L y i = a i := by
  classical
  exact dite_eq_right h

omit [Fintype ι] in
theorem faceCoord_faceMap (y : L → I) : faceCoord a L (faceMap a L y) = y := by
  funext i
  rw [faceCoord, faceMap_of_mem y i.2, add_sub_cancel_left]
  exact projIcc_val zero_le_one (y i)

omit [Fintype ι] in
theorem fract_faceMap_of_notMem (y : L → I) {i : ι} (h : i ∉ L) :
    Int.fract (faceMap a L y i) = 0 := by
  rw [faceMap_of_notMem y h, Int.fract_intCast]

omit [Fintype ι] in
theorem fract_faceMap_eq_zero_iff (y : L → I) {i : ι} (h : i ∈ L) :
    Int.fract (faceMap a L y i) = 0 ↔ y ⟨i, h⟩ = 0 ∨ y ⟨i, h⟩ = 1 := by
  rw [faceMap_of_mem y h, Int.fract_intCast_add]
  rcases (y ⟨i, h⟩).2.2.eq_or_lt with h1 | h1
  · rw [h1, Int.fract_one]
    exact ⟨fun _ ↦ .inr (Subtype.ext h1), fun _ ↦ rfl⟩
  · rw [Int.fract_eq_self.2 ⟨(y ⟨i, h⟩).2.1, h1⟩]
    refine ⟨fun h0 ↦ .inl (Subtype.ext h0), ?_⟩
    rintro (h0 | h0)
    · simp [h0]
    · rw [h0] at h1
      exact absurd h1 (by simp)

omit [Fintype ι] in
theorem fract_faceMap_mem_iff (y : L → I) (b : Bool) {i : ι} (h : i ∈ L) :
    Int.fract (faceMap a L y i) ∈ halfInterval b ↔ (y ⟨i, h⟩ : ℝ) ∈ halfInterval b := by
  rw [faceMap_of_mem y h, Int.fract_intCast_add]
  rcases (y ⟨i, h⟩).2.2.eq_or_lt with h1 | h1
  · rw [h1, Int.fract_one]
    exact ⟨fun h ↦ ((ne_zero_one_of_mem_halfInterval h).1 rfl).elim,
      fun h ↦ ((ne_zero_one_of_mem_halfInterval h).2 rfl).elim⟩
  · rw [Int.fract_eq_self.2 ⟨(y ⟨i, h⟩).2.1, h1⟩]

theorem fractCount_faceMap (b : Bool) (y : L → I) :
    fractCount b (faceMap a L y) = halfCount b y := by
  classical
  symm
  refine Finset.card_bij (fun i _ ↦ (i : ι)) (fun i hi ↦ ?_) (fun i _ j _ h ↦ Subtype.ext h)
    fun i hi ↦ ?_
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, (fract_faceMap_mem_iff y b i.2).2 hi.2⟩
  · rw [Finset.mem_filter] at hi
    have hL : i ∈ L := by
      by_contra h
      rw [fract_faceMap_of_notMem y h] at hi
      exact (ne_zero_one_of_mem_halfInterval hi.2).1 rfl
    exact ⟨⟨i, hL⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (fract_faceMap_mem_iff y b hL).1 hi.2⟩,
      rfl⟩

theorem gridDir_faceMap_subset (y : L → I) : gridDir (faceMap a L y) ⊆ L := fun i hi ↦ by
  classical
  by_contra h
  exact (Finset.mem_filter.1 hi).2 (fract_faceMap_of_notMem y h)

theorem gridDir_faceMap {y : L → I} (hy : y ∉ Cube.boundary L) : gridDir (faceMap a L y) = L := by
  classical
  refine (gridDir_faceMap_subset y).antisymm fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
    fun h ↦ hy ⟨⟨i, hi⟩, (fract_faceMap_eq_zero_iff y hi).1 h⟩⟩

theorem gridDim_faceMap_lt_iff {y : L → I} :
    gridDim (faceMap a L y) < L.card ↔ y ∈ Cube.boundary L := by
  classical
  constructor
  · intro h
    by_contra hy
    rw [← card_gridDir, gridDir_faceMap hy] at h
    exact lt_irrefl _ h
  · rintro ⟨i, hi⟩
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨gridDir_faceMap_subset y,
      fun h ↦ ?_⟩)
    exact (Finset.mem_filter.1 (h.ge i.2)).2 ((fract_faceMap_eq_zero_iff y i.2).2 hi)

omit [Fintype ι] in
theorem floor_faceMap {y : L → I} (hy : y ∉ Cube.boundary L) :
    (fun i ↦ ⌊faceMap a L y i⌋) = a := by
  funext i
  by_cases h : i ∈ L
  · rw [faceMap_of_mem y h, Int.floor_intCast_add, add_eq_left, Int.floor_eq_zero_iff]
    refine ⟨(y ⟨i, h⟩).2.1, (y ⟨i, h⟩).2.2.lt_of_ne fun h1 ↦ hy ⟨⟨i, h⟩, .inr (Subtype.ext h1)⟩⟩
  · rw [faceMap_of_notMem y h, Int.floor_intCast]

omit [Fintype ι] in
/-- The face of a point of a closed face is contained in the closed face. -/
theorem gridFace_faceMap_subset (y : L → I) : gridFace (faceMap a L y) ⊆ range (faceMap a L) := by
  intro z hz
  refine ⟨faceCoord a L z, ?_⟩
  funext i
  by_cases h : i ∈ L
  · rw [faceMap_of_mem _ h]
    have hmem : z i - a i ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨h0, h1, h2⟩ := hz i
      by_cases hf : Int.fract (faceMap a L y i) = 0
      · rw [h0 hf, faceMap_of_mem y h, add_sub_cancel_left]
        exact (y ⟨i, h⟩).2
      · have hne := mt (fract_faceMap_eq_zero_iff y h).2 hf
        have : ⌊faceMap a L y i⌋ = a i := by
          rw [faceMap_of_mem y h, Int.floor_intCast_add, add_eq_left, Int.floor_eq_zero_iff]
          exact ⟨(y ⟨i, h⟩).2.1, (y ⟨i, h⟩).2.2.lt_of_ne
            fun h1 ↦ hne (.inr (Subtype.ext h1))⟩
        rw [this] at h1 h2
        constructor <;> linarith
    change (a i : ℝ) + (projIcc 0 1 zero_le_one (z i - a i) : I) = z i
    rw [projIcc_of_mem _ hmem]
    ring
  · rw [faceMap_of_notMem _ h, (hz i).1 (fract_faceMap_of_notMem y h), faceMap_of_notMem y h]

theorem floor_eq_of_fract_eq_zero {t : ℝ} (ht : Int.fract t = 0) : (⌊t⌋ : ℝ) = t := by
  have := Int.floor_add_fract t
  rwa [ht, add_zero] at this

/-- A point is the image of its coordinates in its own face. -/
theorem faceMap_faceCoord_self (x : ι → ℝ) :
    faceMap (fun i ↦ ⌊x i⌋) (gridDir x) (faceCoord (fun i ↦ ⌊x i⌋) (gridDir x) x) = x := by
  classical
  funext i
  by_cases h : i ∈ gridDir x
  · rw [faceMap_of_mem _ h]
    change (⌊x i⌋ : ℝ) + (projIcc 0 1 zero_le_one (x i - ⌊x i⌋) : I) = x i
    rw [Int.self_sub_floor, projIcc_of_mem _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩]
    exact Int.floor_add_fract _
  · rw [faceMap_of_notMem _ h]
    have : Int.fract (x i) = 0 := by
      by_contra h'
      exact h (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
    exact floor_eq_of_fract_eq_zero this

theorem faceMap_mem_gridFace (x : ι → ℝ) (y : gridDir x → I) :
    faceMap (fun i ↦ ⌊x i⌋) (gridDir x) y ∈ gridFace x := by
  classical
  intro i
  by_cases h : i ∈ gridDir x
  · rw [faceMap_of_mem _ h]
    exact ⟨fun h' ↦ ((Finset.mem_filter.1 h).2 h').elim, by linarith [(y ⟨i, h⟩).2.1],
      by linarith [(y ⟨i, h⟩).2.2]⟩
  · rw [faceMap_of_notMem _ h]
    refine ⟨fun h' ↦ floor_eq_of_fract_eq_zero h', le_rfl, by linarith⟩

omit [Fintype ι] in
theorem self_mem_gridFace (x : ι → ℝ) : x ∈ gridFace x := fun _ ↦
  ⟨fun _ ↦ rfl, Int.floor_le _, (Int.lt_floor_add_one _).le⟩

end Face

/-- The closed faces of the grid form a locally finite family. -/
theorem locallyFinite_range_faceMap :
    LocallyFinite fun w : (ι → ℤ) × Finset ι ↦ range (faceMap w.1 w.2) := by
  classical
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  refine ((Set.Finite.pi' (t := fun i ↦ Icc (⌊x i⌋ - 2) (⌊x i⌋ + 2))
    fun i ↦ Set.finite_Icc _ _).prod (Set.finite_univ (α := Finset ι))).subset ?_
  rintro ⟨a, L⟩ ⟨z, ⟨y, rfl⟩, hz⟩
  refine ⟨fun i ↦ ?_, mem_univ _⟩
  have h1 : |faceMap a L y i - x i| < 1 := (dist_le_pi_dist (faceMap a L y) x i).trans_lt hz
  have h2 : (a i : ℝ) ≤ faceMap a L y i ∧ faceMap a L y i ≤ a i + 1 := by
    by_cases h : i ∈ L
    · rw [faceMap_of_mem _ h]
      constructor <;> linarith [(y ⟨i, h⟩).2.1, (y ⟨i, h⟩).2.2]
    · rw [faceMap_of_notMem _ h]
      constructor <;> linarith
  have h3 := Int.floor_le (x i)
  have h4 := Int.lt_floor_add_one (x i)
  rw [abs_lt] at h1
  constructor
  · have : ((⌊x i⌋ - 2 : ℤ) : ℝ) ≤ a i := by push_cast; linarith [h1.1, h1.2, h2.1, h2.2]
    exact_mod_cast this
  · have : (a i : ℝ) ≤ ((⌊x i⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith [h1.1, h1.2, h2.1, h2.2]
    exact_mod_cast this

/-- The points in faces of dimension less than `d`. -/
def gridSkeleton (ι : Type*) [Fintype ι] (d : ℕ) : Set (ι → ℝ) := {x | gridDim x < d}

omit [Fintype ι] in
theorem isClosed_range_faceMap (a : ι → ℤ) (L : Finset ι) : IsClosed (range (faceMap a L)) :=
  (isCompact_range (continuous_faceMap a L)).isClosed

theorem gridSkeleton_eq_iUnion (d : ℕ) : gridSkeleton ι d =
    ⋃ w : (ι → ℤ) × Finset ι, if w.2.card < d then range (faceMap w.1 w.2) else ∅ := by
  ext x
  simp only [mem_iUnion]
  constructor
  · intro hx
    refine ⟨(fun i ↦ ⌊x i⌋, gridDir x), ?_⟩
    rw [ite_eq_left (show (gridDir x).card < d from hx)]
    exact ⟨_, faceMap_faceCoord_self x⟩
  · rintro ⟨w, hw⟩
    split_ifs at hw with h
    · obtain ⟨y, rfl⟩ := hw
      exact (Finset.card_le_card (gridDir_faceMap_subset y)).trans_lt h
    · exact hw.elim

theorem isClosed_gridSkeleton (d : ℕ) : IsClosed (gridSkeleton ι d) := by
  rw [gridSkeleton_eq_iUnion]
  refine LocallyFinite.isClosed_iUnion (locallyFinite_range_faceMap.subset fun w ↦ ?_) fun w ↦ ?_
  · split_ifs
    exacts [Subset.rfl, empty_subset _]
  · split_ifs
    exacts [isClosed_range_faceMap _ _, isClosed_empty]

/-! ### The induction over the skeleta -/

/-- The state of the construction of the deformation after the faces of dimension less than `d`. -/
structure GridStage (Y₁ Y₂ : Set Y) (p q : ℕ) (F : C(ι → ℝ, Y)) (d : ℕ)
    (H : I × (ι → ℝ) → Y) : Prop where
  continuousOn : ContinuousOn H (univ ×ˢ gridSkeleton ι d)
  zero : ∀ x ∈ gridSkeleton ι d, H (0, x) = F x
  mem₁ : ∀ x ∈ gridSkeleton ι d, gridFace x ⊆ F ⁻¹' Y₁ → ∀ t, H (t, x) ∈ Y₁
  mem₂ : ∀ x ∈ gridSkeleton ι d, gridFace x ⊆ F ⁻¹' Y₂ → ∀ t, H (t, x) ∈ Y₂
  const : ∀ x ∈ gridSkeleton ι d, gridFace x ⊆ F ⁻¹' (Y₁ ∩ Y₂) → ∀ t, H (t, x) = F x
  end₁ : ∀ x ∈ gridSkeleton ι d, H (1, x) ∉ Y₂ → p + 1 ≤ fractCount true x
  end₂ : ∀ x ∈ gridSkeleton ι d, H (1, x) ∉ Y₁ → q + 1 ≤ fractCount false x

theorem GridStage.exists_succ
    (hp : (ContinuousMap.subtypeVal ((↑) ⁻¹' Y₂ : Set Y₁)).IsNConnected p)
    (hq : (ContinuousMap.subtypeVal ((↑) ⁻¹' Y₁ : Set Y₂)).IsNConnected q)
    {F : C(ι → ℝ, Y)} (hF : ∀ x, gridFace x ⊆ F ⁻¹' Y₁ ∨ gridFace x ⊆ F ⁻¹' Y₂) {d : ℕ}
    {H : I × (ι → ℝ) → Y} (hH : GridStage Y₁ Y₂ p q F d H) :
    ∃ H', GridStage Y₁ Y₂ p q F (d + 1) H' := by
  classical
  -- The homotopies on the faces of dimension `d`.
  have hcell : ∀ w : (ι → ℤ) × Finset ι, ∃ K : C(I × (w.2 → I), Y), w.2.card = d →
      (∀ y, K (0, y) = F (faceMap w.1 w.2 y)) ∧
      (∀ t, ∀ y ∈ Cube.boundary w.2, K (t, y) = H (t, faceMap w.1 w.2 y)) ∧
      ((∀ y, F (faceMap w.1 w.2 y) ∈ Y₁) → ∀ t y, K (t, y) ∈ Y₁) ∧
      ((∀ y, F (faceMap w.1 w.2 y) ∈ Y₂) → ∀ t y, K (t, y) ∈ Y₂) ∧
      ((∀ y, F (faceMap w.1 w.2 y) ∈ Y₁ ∩ Y₂) → ∀ t y, K (t, y) = F (faceMap w.1 w.2 y)) ∧
      (∀ y, K (1, y) ∉ Y₂ → p + 1 ≤ halfCount true y) ∧
      ∀ y, K (1, y) ∉ Y₁ → q + 1 ≤ halfCount false y := by
    rintro ⟨a, L⟩
    let f : C(L → I, Y) := F.comp ⟨faceMap a L, continuous_faceMap a L⟩
    by_cases hL : L.card = d
    swap
    · exact ⟨f.comp ContinuousMap.snd, fun h ↦ (hL h).elim⟩
    have hbd : ∀ y ∈ Cube.boundary L, faceMap a L y ∈ gridSkeleton ι d := fun y hy ↦ by
      have := (gridDim_faceMap_lt_iff (a := a)).2 hy
      rwa [hL] at this
    have hsub : ∀ {S : Set Y}, (∀ y, f y ∈ S) → ∀ y, gridFace (faceMap a L y) ⊆ F ⁻¹' S := by
      intro S hS y z hz
      obtain ⟨y', rfl⟩ := gridFace_faceMap_subset y hz
      exact hS y'
    have hcov : (∀ y, f y ∈ Y₁) ∨ ∀ y, f y ∈ Y₂ := by
      -- The centre of the face has the whole face as its face.
      let c : L → I := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
      have hc : c ∉ Cube.boundary L := by
        rintro ⟨i, hi | hi⟩
        · have := congrArg Subtype.val hi
          norm_num [c] at this
        · have := congrArg Subtype.val hi
          norm_num [c] at this
      have hmem : ∀ y : L → I, faceMap a L y ∈ gridFace (faceMap a L c) := fun y ↦ by
        have := faceMap_mem_gridFace (faceMap a L c) (fun i ↦ y ⟨i, gridDir_faceMap_subset c i.2⟩)
        convert this using 1
        rw [floor_faceMap hc]
        funext i
        by_cases h : i ∈ L
        · rw [faceMap_of_mem _ h, faceMap_of_mem _ (by rwa [gridDir_faceMap hc])]
        · rw [faceMap_of_notMem _ h, faceMap_of_notMem _ (by rwa [gridDir_faceMap hc])]
      rcases hF (faceMap a L c) with h | h
      · exact .inl fun y ↦ h (hmem y)
      · exact .inr fun y ↦ h (hmem y)
    obtain ⟨K, h1, h2, h3, h4, h5, h6, h7⟩ := exists_cell_homotopy hp hq f hcov
      (fun w ↦ H (w.1, faceMap a L w.2))
      (hH.continuousOn.comp (continuous_fst.prodMk
        ((continuous_faceMap a L).comp continuous_snd)).continuousOn
        fun w hw ↦ ⟨mem_univ _, hbd _ hw.2⟩)
      (fun y hy ↦ hH.zero _ (hbd y hy)) (fun h t y hy ↦ hH.mem₁ _ (hbd y hy) (hsub h y) t)
      (fun h t y hy ↦ hH.mem₂ _ (hbd y hy) (hsub h y) t)
      (fun h t y hy ↦ hH.const _ (hbd y hy) (hsub h y) t)
      (fun y hy h ↦ (fractCount_faceMap true y) ▸ hH.end₁ _ (hbd y hy) h)
      (fun y hy h ↦ (fractCount_faceMap false y) ▸ hH.end₂ _ (hbd y hy) h)
    exact ⟨K, fun _ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩
  choose K hK using hcell
  let ω : (ι → ℝ) → (ι → ℤ) × Finset ι := fun x ↦ (fun i ↦ ⌊x i⌋, gridDir x)
  let H' : I × (ι → ℝ) → Y := fun r ↦ if r.2 ∈ gridSkeleton ι d then H r
    else K (ω r.2) (r.1, faceCoord (ω r.2).1 (ω r.2).2 r.2)
  have hold : ∀ t, ∀ x ∈ gridSkeleton ι d, H' (t, x) = H (t, x) := fun t x hx ↦ ite_eq_left hx
  -- On a face of dimension `d`, the homotopy is the chosen one.
  have hnew : ∀ w : (ι → ℤ) × Finset ι, w.2.card = d → ∀ t y,
      H' (t, faceMap w.1 w.2 y) = K w (t, y) := by
    rintro ⟨a, L⟩ hL t y
    by_cases hy : y ∈ Cube.boundary L
    · rw [hold _ _ (by
        have := (gridDim_faceMap_lt_iff (a := a)).2 hy
        rwa [hL] at this)]
      exact ((hK (a, L) hL).2.1 t y hy).symm
    · have hx : faceMap a L y ∉ gridSkeleton ι d := fun h ↦ hy (gridDim_faceMap_lt_iff.1
        (hL.symm ▸ h))
      have hω : ω (faceMap a L y) = (a, L) :=
        Prod.ext (floor_faceMap hy) (gridDir_faceMap hy)
      refine (ite_eq_right hx).trans ?_
      change K (ω (faceMap a L y)) (t, faceCoord (ω (faceMap a L y)).1 (ω (faceMap a L y)).2
        (faceMap a L y)) = K (a, L) (t, y)
      rw [hω]
      change K (a, L) (t, faceCoord a L (faceMap a L y)) = _
      rw [faceCoord_faceMap]
  have hself : ∀ x ∉ gridSkeleton ι d, x ∈ gridSkeleton ι (d + 1) → (ω x).2.card = d ∧ ∀ t,
      H' (t, x) = K (ω x) (t, faceCoord (ω x).1 (ω x).2 x) := by
    intro x hx hx'
    refine ⟨?_, fun t ↦ ite_eq_right hx⟩
    change gridDim x = d
    have h1 : ¬ gridDim x < d := hx
    have h2 : gridDim x < d + 1 := hx'
    omega
  have hfaceω : ∀ {S : Set Y} {x : ι → ℝ}, gridFace x ⊆ F ⁻¹' S →
      ∀ y, F (faceMap (ω x).1 (ω x).2 y) ∈ S := fun h y ↦ h (faceMap_mem_gridFace _ y)
  have hx0 : ∀ x, faceMap (ω x).1 (ω x).2 (faceCoord (ω x).1 (ω x).2 x) = x :=
    faceMap_faceCoord_self
  refine ⟨H', ?_, fun x hx' ↦ ?_, fun x hx' hf t ↦ ?_, fun x hx' hf t ↦ ?_, fun x hx' hf t ↦ ?_,
    fun x hx' h ↦ ?_, fun x hx' h ↦ ?_⟩
  · -- Continuity: the closed faces form a locally finite closed cover.
    have hcov : (univ : Set I) ×ˢ gridSkeleton ι (d + 1) = ⋃ w : (ι → ℤ) × Finset ι,
        (univ : Set I) ×ˢ (if w.2.card < d + 1 then range (faceMap w.1 w.2) else ∅) := by
      rw [gridSkeleton_eq_iUnion, prod_iUnion]
    rw [hcov]
    refine LocallyFinite.continuousOn_iUnion ?_ (fun w ↦ ?_) fun w ↦ ?_
    · refine (locallyFinite_range_faceMap.preimage_continuous
        (continuous_snd : Continuous (Prod.snd : I × (ι → ℝ) → _))).subset fun w ↦ ?_
      rintro ⟨t, x⟩ ⟨-, hx⟩
      split_ifs at hx
      exacts [hx, hx.elim]
    · refine isClosed_univ.prod ?_
      split_ifs
      exacts [isClosed_range_faceMap _ _, isClosed_empty]
    · split_ifs with hw
      swap
      · simp
      rcases (Nat.lt_succ_iff.1 hw).lt_or_eq with hw' | hw'
      · have hsub : range (faceMap w.1 w.2) ⊆ gridSkeleton ι d := by
          rintro _ ⟨y, rfl⟩
          exact (Finset.card_le_card (gridDir_faceMap_subset y)).trans_lt hw'
        exact (hH.continuousOn.mono (prod_mono Subset.rfl hsub)).congr
          fun r hr ↦ hold r.1 r.2 (hsub hr.2)
      · have hc : Continuous fun r : I × (ι → ℝ) ↦ K w (r.1, faceCoord w.1 w.2 r.2) :=
          (K w).continuous.comp (continuous_fst.prodMk
            ((continuous_faceCoord w.1 w.2).comp continuous_snd))
        refine hc.continuousOn.congr ?_
        rintro ⟨t, _⟩ ⟨-, y, rfl⟩
        change _ = K w (t, faceCoord w.1 w.2 (faceMap w.1 w.2 y))
        rw [hnew w hw', faceCoord_faceMap]
  all_goals by_cases hx : x ∈ gridSkeleton ι d
  · rw [hold _ _ hx]
    exact hH.zero x hx
  · obtain ⟨hd, he⟩ := hself x hx hx'
    rw [he, (hK _ hd).1, hx0]
  · rw [hold _ _ hx]
    exact hH.mem₁ x hx hf t
  · obtain ⟨hd, he⟩ := hself x hx hx'
    rw [he]
    exact (hK _ hd).2.2.1 (hfaceω hf) t _
  · rw [hold _ _ hx]
    exact hH.mem₂ x hx hf t
  · obtain ⟨hd, he⟩ := hself x hx hx'
    rw [he]
    exact (hK _ hd).2.2.2.1 (hfaceω hf) t _
  · rw [hold _ _ hx]
    exact hH.const x hx hf t
  · obtain ⟨hd, he⟩ := hself x hx hx'
    rw [he, (hK _ hd).2.2.2.2.1 (hfaceω hf) t _, hx0]
  · rw [hold _ _ hx] at h
    exact hH.end₁ x hx h
  · obtain ⟨hd, he⟩ := hself x hx hx'
    rw [he] at h
    have := (hK _ hd).2.2.2.2.2.1 _ h
    rwa [← fractCount_faceMap (a := (ω x).1), hx0] at this
  · rw [hold _ _ hx] at h
    exact hH.end₂ x hx h
  · obtain ⟨hd, he⟩ := hself x hx hx'
    rw [he] at h
    have := (hK _ hd).2.2.2.2.2.2 _ h
    rwa [← fractCount_faceMap (a := (ω x).1), hx0] at this

/-- **Deformation of a map on the grid.** Let `(Y₁, Y₁ ∩ Y₂)` be `p`-connected and
`(Y₂, Y₁ ∩ Y₂)` be `q`-connected, and let `F : ℝᶥ → Y` map every face of the integral grid into
`Y₁` or into `Y₂`. There is a homotopy `H` of `F` with the following properties: a face mapped
into `Y₁` (into `Y₂`) stays in `Y₁` (in `Y₂`), a face mapped into `Y₁ ∩ Y₂` is fixed, and the end
`H₁` satisfies: if `H₁(x) ∉ Y₂`, then at least `p + 1` coordinates of `x` have fractional part in
`(0, 1/2)`; if `H₁(x) ∉ Y₁`, then at least `q + 1` coordinates have fractional part in
`(1/2, 1)`. -/
theorem exists_grid_deformation
    (hp : (ContinuousMap.subtypeVal ((↑) ⁻¹' Y₂ : Set Y₁)).IsNConnected p)
    (hq : (ContinuousMap.subtypeVal ((↑) ⁻¹' Y₁ : Set Y₂)).IsNConnected q)
    (F : C(ι → ℝ, Y)) (hF : ∀ x, gridFace x ⊆ F ⁻¹' Y₁ ∨ gridFace x ⊆ F ⁻¹' Y₂) :
    ∃ H : C(I × (ι → ℝ), Y), (∀ x, H (0, x) = F x) ∧
      (∀ x, gridFace x ⊆ F ⁻¹' Y₁ → ∀ t, H (t, x) ∈ Y₁) ∧
      (∀ x, gridFace x ⊆ F ⁻¹' Y₂ → ∀ t, H (t, x) ∈ Y₂) ∧
      (∀ x, gridFace x ⊆ F ⁻¹' (Y₁ ∩ Y₂) → ∀ t, H (t, x) = F x) ∧
      (∀ x, H (1, x) ∉ Y₂ → p + 1 ≤ fractCount true x) ∧
      ∀ x, H (1, x) ∉ Y₁ → q + 1 ≤ fractCount false x := by
  have hstage : ∀ d, ∃ H, GridStage Y₁ Y₂ p q F d H := fun d ↦ by
    induction d with
    | zero =>
      have h0 : gridSkeleton ι 0 = ∅ := eq_empty_of_forall_notMem fun x hx ↦ Nat.not_lt_zero _ hx
      refine ⟨fun r ↦ F r.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h0] <;> simp
    | succ d ih =>
      obtain ⟨H, hH⟩ := ih
      exact hH.exists_succ hp hq hF
  obtain ⟨H, hH⟩ := hstage (Fintype.card ι + 1)
  have hall : ∀ x, x ∈ gridSkeleton ι (Fintype.card ι + 1) := fun x ↦
    Nat.lt_succ_of_le (gridDim_le x)
  have hc : Continuous H := by
    rw [← continuousOn_univ]
    exact hH.continuousOn.mono fun r _ ↦ ⟨mem_univ _, hall r.2⟩
  exact ⟨⟨H, hc⟩, fun x ↦ hH.zero x (hall x), fun x ↦ hH.mem₁ x (hall x),
    fun x ↦ hH.mem₂ x (hall x), fun x ↦ hH.const x (hall x), fun x ↦ hH.end₁ x (hall x),
    fun x ↦ hH.end₂ x (hall x)⟩

end Grid

end TopComb
