module

public import TopComb.StableTorsion.CoverKernel
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Neighborhood
public import TauCeti.Topology.CWComplex.Classical.OpenCells
public import TauCeti.Topology.Homotopy.PuncturedStarConvex
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Relative cell complexes with cells of one dimension, one cell at a time

Let `Y` be a relative CW complex over `D` whose cells all have the dimension `n`. For a finite set
`F` of cells let `W_F` (`TopComb.StableTorsion.cellNbhd`) be the complement of the cores
`{‖y‖ ≤ 1/2}` of the cells outside `F`.

* The sets `W_F` are open, monotone in `F` and cover `Y`.
* The inclusion `D → W_∅` is a homotopy equivalence
  (`TopComb.StableTorsion.cellNbhdEmptyHomotopyEquiv`).
* `W_{F ∪ {i}}` is the union of `W_F` and the open cell `i`, and `W_F ∩ openCell i` is homotopy
  equivalent to the sphere `Sⁿ⁻¹` (`TopComb.StableTorsion.cellNbhdInterHomotopyEquiv`).
-/

noncomputable section

open Set Topology unitInterval TauCeti Metric Topology.RelCWComplex
open scoped Topology.Homotopy

namespace TopComb.StableTorsion

section Shell

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The points of a normed space whose norm lies in `J`. -/
def normShell (E : Type*) [NormedAddCommGroup E] (J : Set ℝ) : Set E := {y | ‖y‖ ∈ J}

/-- Rescaling between `y` and `(r / ‖y‖) • y`, at the time `t`. -/
private lemma norm_rescale {r : ℝ} (hr : 0 < r) (t : I) {y : E} (hy : 0 < ‖y‖) :
    ‖((1 - (t : ℝ)) * (r / ‖y‖) + t) • y‖ = (1 - t) * r + t * ‖y‖ := by
  have h : 0 ≤ (1 - (t : ℝ)) * (r / ‖y‖) + t :=
    add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) (div_nonneg hr.le hy.le)) t.2.1
  rw [norm_smul, Real.norm_of_nonneg h]
  field_simp

omit [NormedSpace ℝ E] in
/-- The norm is positive on a shell with positive radii. -/
lemma norm_pos_of_normShell {J : Set ℝ} (h₀ : ∀ s ∈ J, 0 < s) (y : normShell E J) :
    0 < ‖(y : E)‖ := h₀ _ y.2

/-- Radial projection has the norm `r`. -/
lemma div_norm_smul_mem_sphere {r : ℝ} (hr : 0 < r) {y : E} (hy : 0 < ‖y‖) :
    (r / ‖y‖) • y ∈ sphere (0 : E) r := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hy.le),
    div_mul_cancel₀ _ hy.ne']

/-- Radial projection of a shell to the sphere of radius `r`. -/
def shellProjection {J : Set ℝ} (h₀ : ∀ s ∈ J, 0 < s) {r : ℝ} (hr : r ∈ J) :
    C(normShell E J, sphere (0 : E) r) :=
  ⟨fun y ↦ ⟨(r / ‖(y : E)‖) • (y : E),
      div_norm_smul_mem_sphere (h₀ r hr) (norm_pos_of_normShell h₀ y)⟩,
    ((continuous_const.div continuous_subtype_val.norm fun y ↦
      (norm_pos_of_normShell h₀ y).ne').smul continuous_subtype_val).subtype_mk _⟩

/-- The inclusion of the sphere of radius `r` in a shell. -/
def shellInclusion {J : Set ℝ} {r : ℝ} (hr : r ∈ J) : C(sphere (0 : E) r, normShell E J) :=
  ⟨fun y ↦ ⟨y, show ‖(y : E)‖ ∈ J from (mem_sphere_zero_iff_norm.1 y.2).symm ▸ hr⟩, by fun_prop⟩

/-- **A spherical shell is homotopy equivalent to a sphere**: for an interval `J` of positive reals
and `r ∈ J`, radial projection is a homotopy equivalence from `{y | ‖y‖ ∈ J}` to the sphere of
radius `r`. -/
def normShellHomotopyEquiv {J : Set ℝ} (hJ : OrdConnected J) (h₀ : ∀ s ∈ J, 0 < s) {r : ℝ}
    (hr : r ∈ J) : ContinuousMap.HomotopyEquiv (normShell E J) (sphere (0 : E) r) where
  toFun := shellProjection h₀ hr
  invFun := shellInclusion hr
  left_inv := ⟨{
    toFun q := ⟨((1 - (q.1 : ℝ)) * (r / ‖(q.2 : E)‖) + q.1) • (q.2 : E), by
      change ‖_‖ ∈ J
      rw [norm_rescale (h₀ r hr) q.1 (h₀ _ q.2.2)]
      exact hJ.convex hr q.2.2 (sub_nonneg.2 q.1.2.2) q.1.2.1 (by ring)⟩
    continuous_toFun := by
      have h : Continuous fun q : I × normShell E J ↦ r / ‖(q.2 : E)‖ :=
        continuous_const.div (by fun_prop) fun q ↦ (h₀ _ q.2.2).ne'
      exact Continuous.subtype_mk (by fun_prop) _
    map_zero_left y := by ext; simp [shellProjection, shellInclusion]
    map_one_left y := by ext; simp }⟩
  right_inv := by
    have h : (shellProjection h₀ hr).comp (shellInclusion (E := E) hr) = ContinuousMap.id _ := by
      ext y
      have h : ‖(y : E)‖ = r := mem_sphere_zero_iff_norm.1 y.2
      simp [shellProjection, shellInclusion, h, (h₀ r hr).ne']
    rw [h]

/-- The shell `1/2 < ‖y‖ < 1` in the maximum norm of `ℝⁿ⁺¹` is homotopy equivalent to the unit
sphere of the Euclidean norm. -/
def halfShellHomotopyEquiv (n : ℕ) :
    ContinuousMap.HomotopyEquiv (normShell (Fin (n + 1) → ℝ) (Ioo 2⁻¹ 1))
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  let e := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toHomeomorph
  ((normShellHomotopyEquiv ordConnected_Ioo (fun s hs ↦ (by norm_num : (0 : ℝ) < 2⁻¹).trans hs.1)
      (r := 3 / 4) (by norm_num)).trans
    (normShellHomotopyEquiv ordConnected_Ioi (fun s hs ↦ hs) (J := Ioi 0)
      (show (3 / 4 : ℝ) ∈ Ioi 0 by norm_num)).symm).trans
    ((e.symm.subtype (p := (· ∈ normShell _ (Ioi 0))) (q := (· ∈ ({0}ᶜ : Set _))) fun y ↦ by
      have h : e.symm y = 0 ↔ y = 0 :=
        map_eq_zero_iff (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
          (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.injective
      simp [normShell, h]).toHomotopyEquiv.trans (complSingletonHomotopyEquivSphere 0))

end Shell

section Nbhd

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {D : Set Y} [RelCWComplex (univ : Set Y) D]
  {n : ℕ}

/-- **The neighbourhood `W_F`**: the complement of the cores `{‖y‖ ≤ 1/2}` of the `n`-cells
outside `F`. -/
def cellNbhd (F : Set (cell (univ : Set Y) n)) : Set Y :=
  (⋃ j ∈ Fᶜ, map (C := (univ : Set Y)) n j '' closedBall 0 2⁻¹)ᶜ

omit [T2Space Y] in
/-- The core of a cell lies in the open cell. -/
lemma core_subset_openCell (j : cell (univ : Set Y) n) :
    map (C := (univ : Set Y)) n j '' closedBall 0 2⁻¹ ⊆ openCell n j :=
  image_mono (closedBall_subset_ball (by norm_num))

omit [T2Space Y] in
lemma mem_cellNbhd {F : Set (cell (univ : Set Y) n)} {x : Y} :
    x ∈ cellNbhd F ↔ ∀ j ∉ F, x ∉ map (C := (univ : Set Y)) n j '' closedBall 0 2⁻¹ := by
  simp [cellNbhd]

omit [T2Space Y] in
/-- The sets `W_F` grow with `F`. -/
lemma cellNbhd_mono {F G : Set (cell (univ : Set Y) n)} (h : F ⊆ G) : cellNbhd F ⊆ cellNbhd G :=
  fun _ hx ↦ mem_cellNbhd.2 fun j hj ↦ mem_cellNbhd.1 hx j fun hF ↦ hj (h hF)

omit [T2Space Y] in
/-- Two cores of different cells are disjoint. -/
lemma eq_of_mem_openCell {i j : cell (univ : Set Y) n} {x : Y} (hi : x ∈ openCell n i)
    (hj : x ∈ openCell n j) : i = j := by
  by_contra h
  exact (disjoint_openCell_of_ne (by simpa using h)).notMem_of_mem_left hi hj

omit [T2Space Y] in
/-- `W_F ∪ openCell i = W_{F ∪ {i}}`. -/
lemma cellNbhd_union_openCell (F : Set (cell (univ : Set Y) n)) (i : cell (univ : Set Y) n) :
    cellNbhd F ∪ openCell n i = cellNbhd (insert i F) := by
  ext x
  simp only [mem_union, mem_cellNbhd]
  constructor
  · rintro (h | h) j hj hx
    · exact h j (fun hF ↦ hj (mem_insert_of_mem _ hF)) hx
    · exact hj (eq_of_mem_openCell h (core_subset_openCell j hx) ▸ mem_insert _ _)
  · intro h
    by_cases hi : x ∈ openCell n i
    · exact Or.inr hi
    · refine Or.inl fun j hj hx ↦ h j ?_ hx
      rintro (rfl | hF)
      · exact hi (core_subset_openCell _ hx)
      · exact hj hF

omit [T2Space Y] in
/-- Points of the open cell `i ∉ F` in `W_F` are the points of the outer shell of the cell. -/
lemma map_mem_cellNbhd {F : Set (cell (univ : Set Y) n)} {i : cell (univ : Set Y) n} (hi : i ∉ F)
    {y : Fin n → ℝ} (hy : ‖y‖ < 1) :
    map (C := (univ : Set Y)) n i y ∈ cellNbhd F ↔ 2⁻¹ < ‖y‖ := by
  rw [mem_cellNbhd]
  constructor
  · intro h
    by_contra hle
    exact h i hi ⟨y, mem_closedBall_zero_iff.2 (not_lt.1 hle), rfl⟩
  · rintro h j - ⟨z, hz, hzy⟩
    have hz := mem_closedBall_zero_iff.1 hz
    obtain ⟨-, rfl⟩ := (map_eq_map_iff (hz.trans_lt (by norm_num)) hy).1 hzy
    exact absurd h hz.not_gt

variable (hn : (skeletonLT (univ : Set Y) ((n + 1 : ℕ) : ℕ∞) : Set Y) = univ)

include hn in
/-- An open cell of the top dimension is open. -/
lemma isOpen_openCell_top (i : cell (univ : Set Y) n) : IsOpen (openCell n i : Set Y) := by
  have h := isOpen_preimage_val_openCell (C := (univ : Set Y)) n (S := univ) hn.ge i
  have h1 := (isOpen_univ (X := Y)).isOpenMap_subtype_val _ h
  rwa [Subtype.image_preimage_coe, univ_inter] at h1

include hn in
/-- `W_F` is open. -/
lemma isOpen_cellNbhd (F : Set (cell (univ : Set Y) n)) : IsOpen (cellNbhd F) := by
  have h : (cellNbhd F)ᶜ = (⋃ j, map (C := (univ : Set Y)) n j '' closedBall 0 2⁻¹) \
      ⋃ j ∈ F, openCell n j := by
    ext x
    simp only [mem_compl_iff, mem_cellNbhd, not_forall, not_not, mem_sdiff, mem_iUnion, not_exists]
    constructor
    · rintro ⟨j, hj, hx⟩
      exact ⟨⟨j, hx⟩, fun k hk hxk ↦
        hj (eq_of_mem_openCell (core_subset_openCell j hx) hxk ▸ hk)⟩
    · rintro ⟨⟨j, hx⟩, h⟩
      exact ⟨j, fun hj ↦ h j hj (core_subset_openCell j hx), hx⟩
  rw [← isClosed_compl_iff, h]
  exact (isClosed_iUnion_map_closedBall n (by norm_num)).sdiff
    (isOpen_biUnion fun j _ ↦ isOpen_openCell_top hn j)

omit [T2Space Y] in
/-- Each point lies in `W_F` for a finite set `F`. -/
lemma exists_mem_cellNbhd (n : ℕ) (x : Y) :
    ∃ F : Finset (cell (univ : Set Y) n), x ∈ cellNbhd (F : Set (cell (univ : Set Y) n)) := by
  by_cases h : ∃ j, x ∈ map (C := (univ : Set Y)) n j '' closedBall 0 2⁻¹
  · obtain ⟨j, hj⟩ := h
    refine ⟨{j}, mem_cellNbhd.2 fun k hk hx ↦ hk ?_⟩
    simpa using eq_of_mem_openCell (core_subset_openCell k hx) (core_subset_openCell j hj)
  · exact ⟨∅, mem_cellNbhd.2 fun k _ hx ↦ h ⟨k, hx⟩⟩

/-- `W_F ∩ openCell i` is homotopy equivalent to a sphere, for `i ∉ F`. -/
def cellNbhdInterHomotopyEquiv {n : ℕ} {F : Set (cell (univ : Set Y) (n + 1))}
    {i : cell (univ : Set Y) (n + 1)} (hi : i ∉ F) :
    ContinuousMap.HomotopyEquiv (cellNbhd F ∩ openCell (n + 1) i : Set Y)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  let e := openCellHomeomorph (C := (univ : Set Y)) (n + 1) i
  let e' : (cellNbhd F ∩ openCell (n + 1) i : Set Y) ≃ₜ
      normShell (Fin (n + 1) → ℝ) (Ioo 2⁻¹ 1) :=
    { toFun x := ⟨e.symm ⟨x, x.2.2⟩, by
        have hb := mem_ball_zero_iff.1 (e.symm ⟨x, x.2.2⟩).2
        refine ⟨(map_mem_cellNbhd hi hb).1 ?_, hb⟩
        rw [← openCellHomeomorph_apply (n + 1) i, Homeomorph.apply_symm_apply]
        exact x.2.1⟩
      invFun y := ⟨e ⟨y, mem_ball_zero_iff.2 y.2.2⟩, by
        rw [openCellHomeomorph_apply]
        exact (map_mem_cellNbhd hi y.2.2).2 y.2.1, (e _).2⟩
      left_inv x := by
        have h := congrArg Subtype.val (e.apply_symm_apply ⟨x, x.2.2⟩)
        exact Subtype.ext h
      right_inv y := by
        have h := congrArg Subtype.val (e.symm_apply_apply ⟨y, mem_ball_zero_iff.2 y.2.2⟩)
        exact Subtype.ext h
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  e'.toHomotopyEquiv.trans (halfShellHomotopyEquiv n)

/-- The part of `Y` below the dimension `n` lies in `W_F`. -/
lemma skeletonLT_subset_cellNbhd (F : Set (cell (univ : Set Y) n)) :
    (skeletonLT (univ : Set Y) (n : ℕ∞) : Set Y) ⊆ cellNbhd F := fun _ hx ↦
  mem_cellNbhd.2 fun j _ ⟨_, hy, hxy⟩ ↦
    map_notMem_skeletonLT j ((mem_closedBall_zero_iff.1 hy).trans_lt (by norm_num)) (hxy ▸ hx)

/-- The radial deformation of the cells keeps `W_∅`. -/
lemma skeletonNeighborhoodHomotopy_mem_cellNbhd (t : I)
    (x : (skeletonLT (univ : Set Y) ((n + 1 : ℕ) : ℕ∞) : Set Y)) (hx : (x : Y) ∈ cellNbhd (n := n)
      (D := D) ∅) :
    (skeletonNeighborhoodHomotopy (univ : Set Y) n (t, x) : Y) ∈ cellNbhd (n := n) (D := D) ∅ := by
  obtain hx' | ⟨j, y, hy, hxy⟩ := mem_skeletonLT_or_exists_map x.2
  · rwa [skeletonNeighborhoodHomotopy_apply_of_mem t x hx']
  rw [← hxy, map_mem_cellNbhd (notMem_empty j) hy] at hx
  rw [skeletonNeighborhoodHomotopy_map t j hy.le x hxy.symm]
  have hz := hx.trans_le (norm_le_norm_radialPush (r := 2⁻¹) (by norm_num) (by norm_num) t hy.le)
  rcases (norm_radialPush_le_one (r := 2⁻¹) t hy.le).lt_or_eq with hz1 | hz1
  · exact (map_mem_cellNbhd (notMem_empty j) hz1).2 hz
  · exact skeletonLT_subset_cellNbhd _
      (cellFrontier_subset_skeletonLT n j ⟨_, mem_sphere_zero_iff_norm.2 hz1, rfl⟩)

/-- `W_∅` lies in the neighbourhood of the lower skeleton. -/
lemma cellNbhd_empty_subset : (cellNbhd (n := n) (D := D) ∅ : Set Y) ∩
    (skeletonLT (univ : Set Y) ((n + 1 : ℕ) : ℕ∞) : Set Y) ⊆ skeletonNeighborhood univ n :=
  fun _ hx ↦ mem_skeletonNeighborhood.2 ⟨hx.2, fun j y hy h ↦
    mem_cellNbhd.1 hx.1 j (notMem_empty j) ⟨y, mem_closedBall_zero_iff.2 hy.le, h⟩⟩

include hn in
/-- If there are no cells above the dimension `n`, every point lies in the `n`-skeleton. -/
lemma mem_skeletonLT_top (x : Y) : x ∈ (skeletonLT (univ : Set Y) ((n + 1 : ℕ) : ℕ∞) : Set Y) :=
  hn.ge (mem_univ x)

/-- The retraction of `W_∅` to the lower skeleton. -/
def cellNbhdRetraction : C((cellNbhd (n := n) (D := D) ∅ : Set Y),
    (skeletonLT (univ : Set Y) (n : ℕ∞) : Set Y)) :=
  ⟨fun x ↦ ⟨skeletonNeighborhoodEndpoint (univ : Set Y) n ⟨x, mem_skeletonLT_top hn x⟩,
    skeletonNeighborhoodEndpoint_mem _
      (cellNbhd_empty_subset ⟨x.2, mem_skeletonLT_top hn x⟩)⟩, by fun_prop⟩

/-- The deformation of `W_∅` to the lower skeleton. -/
def cellNbhdHomotopy : (ContinuousMap.id (cellNbhd (n := n) (D := D) ∅ : Set Y)).Homotopy
    ((ContinuousMap.inclusion (skeletonLT_subset_cellNbhd ∅)).comp (cellNbhdRetraction hn)) where
  toFun q := ⟨skeletonNeighborhoodHomotopy (univ : Set Y) n
    (q.1, ⟨q.2, mem_skeletonLT_top hn q.2⟩), skeletonNeighborhoodHomotopy_mem_cellNbhd _ _ q.2.2⟩
  continuous_toFun := by fun_prop
  map_zero_left x := by
    have h := congrArg Subtype.val ((skeletonNeighborhoodHomotopy (univ : Set Y) n).apply_zero
      ⟨x, mem_skeletonLT_top hn x⟩)
    exact Subtype.ext h
  map_one_left x := by
    have h := congrArg Subtype.val ((skeletonNeighborhoodHomotopy (univ : Set Y) n).apply_one
      ⟨x, mem_skeletonLT_top hn x⟩)
    exact Subtype.ext h

/-- **`W_∅` deformation retracts to the lower skeleton**: the inclusion is a homotopy
equivalence. -/
def cellNbhdEmptyHomotopyEquiv : ContinuousMap.HomotopyEquiv
    (skeletonLT (univ : Set Y) (n : ℕ∞) : Set Y) (cellNbhd (n := n) (D := D) ∅ : Set Y) where
  toFun := ContinuousMap.inclusion (skeletonLT_subset_cellNbhd ∅)
  invFun := cellNbhdRetraction hn
  left_inv := by
    have h : (cellNbhdRetraction hn).comp (ContinuousMap.inclusion
        (skeletonLT_subset_cellNbhd (n := n) (D := D) ∅)) = ContinuousMap.id _ := by
      ext x
      have h := congrArg Subtype.val (skeletonNeighborhoodEndpoint_apply_of_mem
        (C := (univ : Set Y)) (n := n) ⟨x, mem_skeletonLT_top hn x⟩ x.2)
      exact h
    rw [h]
  right_inv := ⟨(cellNbhdHomotopy hn).symm⟩

end Nbhd

end TopComb.StableTorsion
