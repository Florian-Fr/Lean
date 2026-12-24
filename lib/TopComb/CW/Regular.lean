module

public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import TauCeti.Topology.CWComplex.Classical.CompactSupport
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Regular CW complexes

A CW complex (Mathlib's `CWComplex`) is *regular* if its characteristic maps are injective on the
closed balls (`TopComb.CW.IsRegularCW`). In a Hausdorff space every closed cell of a regular complex
is then a closed ball, with the open cell as interior.

The main result of this file is that **the closed cells of a regular CW complex are subcomplexes**:
an open cell that meets a closed cell is contained in it (`openCell_subset_closedCell_of_mem`). The
proof is by induction on the dimension of the closed cell. Its boundary is a sphere of dimension
`n - 1`. By invariance of domain, the boundary contains every open cell of dimension `n - 1` that it
meets, and these cells are dense in it.

## Main definitions and results

* `TopComb.CW.IsRegularCW`: regular CW complexes;
* `TopComb.CW.cellInv`: the inverse of a characteristic map, continuous on the closed cell;
* `TopComb.CW.openCell_subset_closedCell_of_mem`: closed cells are unions of open cells;
* `TopComb.CW.closedCell_injective`: in every CW complex, a cell is determined by its closure.

## References

* A. T. Lundell, S. Weingram, *The Topology of CW Complexes*, Van Nostrand, 1969, Chapter III.
-/

@[expose] public section

noncomputable section

open Set Metric Topology Function
open Topology.RelCWComplex

namespace TopComb.CW

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- A CW complex is **regular** if its characteristic maps are injective on the closed balls. -/
class IsRegularCW (C : Set X) [CWComplex C] : Prop where
  injOn (n : ℕ) (i : cell C n) : InjOn (map n i) (closedBall 0 1)

/-! ### Cells and their closures in arbitrary CW complexes -/

/-- An open cell that meets a closed cell of the same or of a smaller dimension belongs to it. -/
theorem eq_of_mem_openCell_of_mem_closedCell [T2Space X] {m n : ℕ} {i : cell C m} {j : cell C n}
    {x : X} (hx : x ∈ openCell m i) (hx' : x ∈ closedCell n j) (h : n ≤ m) :
    (⟨m, i⟩ : Σ n, cell C n) = ⟨n, j⟩ := by
  rw [← cellFrontier_union_openCell_eq_closedCell] at hx'
  rcases hx' with hx' | hx'
  · exact absurd hx (disjoint_left.mp (disjoint_skeletonLT_openCell (C := C) (by exact_mod_cast h))
      (cellFrontier_subset_skeletonLT n j hx'))
  · exact eq_of_not_disjoint_openCell (not_disjoint_iff.mpr ⟨x, hx, hx'⟩)

/-- A cell of a CW complex is determined by its closure. -/
theorem closedCell_injective [T2Space X] :
    Injective fun p : Σ n, cell C n => closedCell p.1 p.2 := by
  have key : ∀ p q : Σ n, cell C n, closedCell p.1 p.2 = closedCell q.1 q.2 → q.1 ≤ p.1 →
      p = q := by
    rintro ⟨m, i⟩ ⟨n, j⟩ h hd
    exact eq_of_mem_openCell_of_mem_closedCell (map_zero_mem_openCell m i)
      (h ▸ map_zero_mem_closedCell m i) hd
  intro p q h
  rcases le_total q.1 p.1 with hd | hd
  · exact key p q h hd
  · exact (key q p h.symm hd).symm

theorem closedCell_eq_iff [T2Space X] {p q : Σ n, cell C n} :
    closedCell p.1 p.2 = closedCell q.1 q.2 ↔ p = q := closedCell_injective.eq_iff

/-- A closed cell that is contained in another one has a smaller dimension. -/
theorem dim_lt_of_closedCell_ssubset [T2Space X] {p q : Σ n, cell C n}
    (h : closedCell p.1 p.2 ⊂ closedCell q.1 q.2) : p.1 < q.1 := by
  by_contra! hd
  exact h.ne (congrArg (fun p : Σ n, cell C n => closedCell p.1 p.2)
    (eq_of_mem_openCell_of_mem_closedCell (map_zero_mem_openCell p.1 p.2)
      (h.subset (map_zero_mem_closedCell p.1 p.2)) hd))

/-- A closed cell that is contained in another one lies in its boundary. -/
theorem closedCell_subset_cellFrontier_of_ssubset [T2Space X] {p q : Σ n, cell C n}
    (h : closedCell p.1 p.2 ⊂ closedCell q.1 q.2) :
    closedCell p.1 p.2 ⊆ cellFrontier q.1 q.2 := by
  intro x hx
  have hx' := h.subset hx
  rw [← cellFrontier_union_openCell_eq_closedCell] at hx'
  refine hx'.resolve_right fun hx' => ?_
  have hd := dim_lt_of_closedCell_ssubset h
  exact hd.ne' (congrArg Sigma.fst (eq_of_mem_openCell_of_mem_closedCell hx' hx hd.le))

/-- Every point of a CW complex lies in an open cell. -/
theorem exists_cell_mem_openCell {x : X} (hx : x ∈ C) :
    ∃ p : Σ n, cell C n, x ∈ openCell p.1 p.2 := by
  rw [← CWComplex.iUnion_openCell_eq_complex (C := C)] at hx
  obtain ⟨n, i, h⟩ := by simpa only [mem_iUnion] using hx
  exact ⟨⟨n, i⟩, h⟩

/-! ### The inverse of a characteristic map -/

variable [T2Space X] [IsRegularCW C]

/-- The inverse of the characteristic map of a cell of a regular complex. -/
def cellInv (n : ℕ) (i : cell C n) : X → (Fin n → ℝ) := invFunOn (map n i) (closedBall 0 1)

omit [T2Space X] in
theorem cellInv_map {n : ℕ} (i : cell C n) {v : Fin n → ℝ} (hv : v ∈ closedBall 0 1) :
    cellInv n i (map n i v) = v :=
  (IsRegularCW.injOn n i).leftInvOn_invFunOn hv

omit [T2Space X] [IsRegularCW C] in
theorem cellInv_mem {n : ℕ} (i : cell C n) {x : X} (hx : x ∈ closedCell n i) :
    cellInv n i x ∈ closedBall 0 1 := invFunOn_mem hx

omit [T2Space X] [IsRegularCW C] in
theorem map_cellInv {n : ℕ} (i : cell C n) {x : X} (hx : x ∈ closedCell n i) :
    map n i (cellInv n i x) = x := invFunOn_eq hx

theorem continuousOn_cellInv {n : ℕ} (i : cell C n) :
    ContinuousOn (cellInv n i) (closedCell n i) := by
  refine continuousOn_iff_isClosed.mpr fun T hT => ⟨map n i '' (T ∩ closedBall 0 1), ?_, ?_⟩
  · refine IsCompact.isClosed ?_
    exact ((isCompact_closedBall _ _).inter_left hT).image_of_continuousOn
      ((continuousOn n i).mono inter_subset_right)
  · ext x
    constructor
    · rintro ⟨h, hx⟩
      exact ⟨⟨_, ⟨h, cellInv_mem i hx⟩, map_cellInv i hx⟩, hx⟩
    · rintro ⟨⟨v, ⟨h, hv⟩, rfl⟩, hx⟩
      exact ⟨by rwa [mem_preimage, cellInv_map i hv], hx⟩

omit [T2Space X] [IsRegularCW C] in
theorem injOn_cellInv {n : ℕ} (i : cell C n) : InjOn (cellInv n i) (closedCell n i) :=
  fun x hx y hy h => by rw [← map_cellInv i hx, h, map_cellInv i hy]

omit [T2Space X] in
theorem cellInv_mem_sphere {n : ℕ} (i : cell C n) {x : X} (hx : x ∈ cellFrontier n i) :
    cellInv n i x ∈ sphere 0 1 := by
  obtain ⟨v, hv, rfl⟩ := hx
  rwa [cellInv_map i (sphere_subset_closedBall hv)]

omit [T2Space X] in
theorem cellInv_mem_ball {n : ℕ} (i : cell C n) {x : X} (hx : x ∈ openCell n i) :
    cellInv n i x ∈ ball 0 1 := by
  obtain ⟨v, hv, rfl⟩ := hx
  rwa [cellInv_map i (ball_subset_closedBall hv)]

/-! ### Closed cells are subcomplexes -/

section Normal

omit [T2Space X] in
/-- The boundary of a cell of positive dimension, parametrized by the round sphere. -/
private theorem exists_sphere_param {k : ℕ} (c : cell C (k + 1)) :
    ∃ a : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → X, Continuous a ∧ Injective a ∧
      range a = cellFrontier (k + 1) c := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (k + 1) => ℝ)
  have hL (z : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
      L.unitBallHomeomorph z ∈ sphere (0 : Fin (k + 1) → ℝ) 1 := by
    rw [← L.image_unitBallHomeomorph_sphere]
    exact mem_image_of_mem _ z.2
  refine ⟨fun z => map (k + 1) c (L.unitBallHomeomorph z), ?_, ?_, ?_⟩
  · exact (continuousOn (k + 1) c).comp_continuous
      (L.unitBallHomeomorph.continuous.comp continuous_subtype_val)
      fun z => sphere_subset_closedBall (hL z)
  · intro z z' h
    exact Subtype.ext (L.unitBallHomeomorph.injective (IsRegularCW.injOn _ c
      (sphere_subset_closedBall (hL z)) (sphere_subset_closedBall (hL z')) h))
  · rw [cellFrontier, ← L.image_unitBallHomeomorph_sphere, image_image, image_eq_range]

private theorem openCell_subset_frontier_of_mem {k : ℕ} (c : cell C (k + 1)) (e : cell C k) {y : X}
    (hy : y ∈ openCell k e) (hy' : y ∈ cellFrontier (k + 1) c) :
    openCell k e ⊆ cellFrontier (k + 1) c := by
  obtain ⟨a, ha, hai, har⟩ := exists_sphere_param c
  obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_closedCell (k + 1) c
  let F : Set X := cellFrontier k e ∪
    ⋃ (m < k + 1) (j ∈ {j ∈ (I m : Set (cell C m)) | (⟨m, j⟩ : Σ n, cell C n) ≠ ⟨k, e⟩}),
      closedCell m j
  have hF : IsClosed F := by
    refine isClosed_cellFrontier.union ((finite_lt_nat (k + 1)).isClosed_biUnion fun m _ => ?_)
    exact ((I m).finite_toSet.subset (sep_subset _ _)).isClosed_biUnion
      fun _ _ => isClosed_closedCell
  have hU : a ⁻¹' openCell k e = a ⁻¹' Fᶜ := by
    ext z
    constructor
    · rintro hz (hz' | hz')
      · exact absurd (cellFrontier_subset_skeletonLT k e hz') fun h =>
          disjoint_left.mp (disjoint_skeletonLT_openCell (C := C) le_rfl) h hz
      · simp only [mem_iUnion] at hz'
        obtain ⟨m, hm, j, ⟨-, hj⟩, hz'⟩ := hz'
        exact hj (eq_of_mem_openCell_of_mem_closedCell hz hz' (Nat.lt_succ_iff.mp hm)).symm
    · intro hz
      have h1 : a z ∈ cellFrontier (k + 1) c := har ▸ mem_range_self z
      have h2 := hI h1
      simp only [mem_iUnion] at h2
      obtain ⟨m, hm, j, hj, h2⟩ := h2
      by_cases h3 : (⟨m, j⟩ : Σ n, cell C n) = ⟨k, e⟩
      · cases h3
        rw [← cellFrontier_union_openCell_eq_closedCell] at h2
        exact h2.resolve_left fun h => hz (Or.inl h)
      · refine absurd (Or.inr ?_) hz
        simp only [mem_iUnion]
        exact ⟨m, hm, j, ⟨hj, h3⟩, h2⟩
  have hUo : IsOpen (a ⁻¹' openCell k e) := hU ▸ hF.isOpen_compl.preimage ha
  have hV : IsOpen ((fun z => cellInv k e (a z)) '' (a ⁻¹' openCell k e)) := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := ⟨by simp⟩
    refine hUo.image_of_continuousOn_of_injOn (E := EuclideanSpace ℝ (Fin k)) (F := Fin k → ℝ)
      ?_ ?_ (by simp)
    · exact (continuousOn_cellInv e).comp ha.continuousOn fun z hz =>
        openCell_subset_closedCell _ _ hz
    · exact fun z hz z' hz' h => hai (injOn_cellInv e (openCell_subset_closedCell _ _ hz)
        (openCell_subset_closedCell _ _ hz') h)
  have hVe : (fun z => cellInv k e (a z)) '' (a ⁻¹' openCell k e) =
      ball 0 1 ∩ map k e ⁻¹' cellFrontier (k + 1) c := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨cellInv_mem_ball e hz, ?_⟩
      rw [mem_preimage, map_cellInv e (openCell_subset_closedCell _ _ hz), ← har]
      exact mem_range_self z
    · rintro ⟨hv, hv'⟩
      rw [mem_preimage, ← har] at hv'
      obtain ⟨z, hz⟩ := hv'
      exact ⟨z, by rw [mem_preimage, hz]; exact mem_image_of_mem _ hv,
        by simp only [hz, cellInv_map e (ball_subset_closedBall hv)]⟩
  rw [hVe] at hV
  have hb : ball (0 : Fin k → ℝ) 1 ⊆ ball 0 1 ∩ map k e ⁻¹' cellFrontier (k + 1) c := by
    refine (convex_ball _ _).isPreconnected.subset_of_closure_inter_subset hV ?_ ?_
    · exact ⟨cellInv k e y, cellInv_mem_ball e hy, cellInv_mem_ball e hy,
        by rwa [mem_preimage, map_cellInv e (openCell_subset_closedCell _ _ hy)]⟩
    · rintro v ⟨hv, hvb⟩
      refine ⟨hvb, ?_⟩
      have hc : ContinuousWithinAt (map k e) (ball 0 1 ∩ map k e ⁻¹' cellFrontier (k + 1) c) v :=
        ((continuousOn k e) v (ball_subset_closedBall hvb)).mono
          (inter_subset_left.trans ball_subset_closedBall)
      exact isClosed_cellFrontier.closure_subset_iff.mpr (by
        rintro _ ⟨w, hw, rfl⟩
        exact hw.2) (hc.mem_closure_image hv)
  rintro _ ⟨v, hv, rfl⟩
  exact (hb hv).2

/-- The cells of codimension one in the boundary of a cell are dense in the boundary. -/
private theorem exists_mem_closedCell_of_mem_frontier {k : ℕ} (c : cell C (k + 1)) {x : X}
    (hx : x ∈ cellFrontier (k + 1) c) :
    ∃ e : cell C k, x ∈ closedCell k e ∧ (openCell k e ∩ cellFrontier (k + 1) c).Nonempty := by
  obtain ⟨a, ha, hai, har⟩ := exists_sphere_param c
  obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell (k + 1) c
  by_contra! hno
  let T : Set X :=
    ⋃ e ∈ {e ∈ (I k : Set (cell C k)) | (openCell k e ∩ cellFrontier (k + 1) c).Nonempty},
      closedCell k e
  have hT : IsClosed T := ((I k).finite_toSet.subset (sep_subset _ _)).isClosed_biUnion
    fun _ _ => isClosed_closedCell
  have hxT : x ∉ T := by
    simp only [T, mem_iUnion, not_exists]
    exact fun e he hxe => he.2.ne_empty (hno e hxe)
  let J : Type _ := {p : Σ n, cell C n // p.1 < k ∧ p.2 ∈ I p.1}
  have : Finite J := by
    have h : {p : Σ n, cell C n | p.1 < k ∧ p.2 ∈ I p.1} ⊆
        ⋃ n ∈ Iio k, Sigma.mk n '' (I n : Set (cell C n)) := by
      rintro ⟨n, i⟩ ⟨hn, hi⟩
      exact mem_biUnion hn ⟨i, hi, rfl⟩
    exact ((finite_Iio k).biUnion fun n _ => (I n).finite_toSet.image _).subset h
  let f : Option J → Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) := fun j =>
    j.elim (a ⁻¹' T) fun p => a ⁻¹' closedCell p.1.1 p.1.2
  have hf : ∀ j, IsClosed (f j) := by
    rintro (_ | p)
    · exact hT.preimage ha
    · exact isClosed_closedCell.preimage ha
  have hfU : ⋃ j, f j = univ := by
    refine eq_univ_of_forall fun z => ?_
    have h1 : a z ∈ cellFrontier (k + 1) c := har ▸ mem_range_self z
    have h2 := hI h1
    simp only [mem_iUnion] at h2
    obtain ⟨m, hm, j, hj, h2⟩ := h2
    rcases (Nat.lt_succ_iff.mp hm).lt_or_eq with hm | rfl
    · exact mem_iUnion.mpr ⟨some ⟨⟨m, j⟩, hm, hj⟩, openCell_subset_closedCell _ _ h2⟩
    · exact mem_iUnion.mpr ⟨none, mem_biUnion (show j ∈ {e ∈ (I m : Set (cell C m)) | _} from
        ⟨hj, ⟨_, h2, h1⟩⟩) (openCell_subset_closedCell _ _ h2)⟩
  obtain ⟨z₀, hz₀⟩ : x ∈ range a := har ▸ hx
  obtain ⟨z, hz, hz'⟩ := (dense_iUnion_interior_of_closed hf hfU).inter_open_nonempty _
    (hT.isOpen_compl.preimage ha) ⟨z₀, by rw [mem_preimage, hz₀]; exact hxT⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hz'
  obtain _ | ⟨⟨m, i⟩, hm, _⟩ := j
  · exact hz (interior_subset (s := a ⁻¹' T) hj)
  · obtain ⟨ι, hι⟩ : ∃ ι : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ), Injective ι :=
      finrank_le_iff_exists_linearMap.1 (by simpa using hm.le)
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := ⟨by simp⟩
    have hi {w} (hw : w ∈ interior (a ⁻¹' closedCell m i)) : a w ∈ closedCell m i :=
      interior_subset (s := a ⁻¹' closedCell m i) hw
    have ho : IsOpen ((fun z => ι (cellInv m i (a z))) '' interior (a ⁻¹' closedCell m i)) := by
      refine isOpen_interior.image_of_continuousOn_of_injOn (E := EuclideanSpace ℝ (Fin k))
        (F := Fin k → ℝ) ?_ ?_ (by simp)
      · exact (LinearMap.continuous_of_finiteDimensional ι).comp_continuousOn
          ((continuousOn_cellInv i).comp ha.continuousOn fun z hz => hi hz)
      · exact fun z hz z' hz' h => hai (injOn_cellInv i (hi hz) (hi hz') (hι h))
    have htop : LinearMap.range ι = ⊤ := by
      refine Submodule.eq_top_of_nonempty_interior' _ ⟨ι (cellInv m i (a z)), ?_⟩
      refine interior_maximal ?_ ho (mem_image_of_mem _ hj)
      rintro _ ⟨w, -, rfl⟩
      exact ⟨_, rfl⟩
    have h1 := LinearMap.finrank_range_of_inj hι
    rw [htop, finrank_top] at h1
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    exact hm.ne' h1

/-- **The closed cells of a regular CW complex are subcomplexes**: an open cell that meets a closed
cell is contained in it. -/
theorem openCell_subset_closedCell_of_mem {m n : ℕ} {d : cell C m} {c : cell C n} {x : X}
    (hd : x ∈ openCell m d) (hc : x ∈ closedCell n c) : openCell m d ⊆ closedCell n c := by
  induction n with
  | zero =>
    cases eq_of_mem_openCell_of_mem_closedCell hd hc (Nat.zero_le _)
    exact openCell_subset_closedCell _ _
  | succ k ih =>
    rw [← cellFrontier_union_openCell_eq_closedCell] at hc
    rcases hc with hc | hc
    · obtain ⟨e, hxe, y, hy, hy'⟩ := exists_mem_closedCell_of_mem_frontier c hc
      have h1 : closedCell k e ⊆ cellFrontier (k + 1) c := by
        rw [← closure_openCell_eq_closedCell]
        exact isClosed_cellFrontier.closure_subset_iff.mpr
          (openCell_subset_frontier_of_mem c e hy hy')
      exact (ih hxe).trans (h1.trans (cellFrontier_subset_closedCell _ _))
    · cases eq_of_not_disjoint_openCell (not_disjoint_iff.mpr ⟨x, hd, hc⟩)
      exact openCell_subset_closedCell _ _

/-- In a regular CW complex, a closed cell contains the closure of every open cell that it meets. -/
theorem closedCell_subset_closedCell_of_mem {m n : ℕ} {d : cell C m} {c : cell C n} {x : X}
    (hd : x ∈ openCell m d) (hc : x ∈ closedCell n c) : closedCell m d ⊆ closedCell n c := by
  rw [← closure_openCell_eq_closedCell (j := d)]
  exact isClosed_closedCell.closure_subset_iff.mpr (openCell_subset_closedCell_of_mem hd hc)

end Normal

end TopComb.CW
