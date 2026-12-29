module

public import Mathlib.Data.Sym.Card
public import TopComb.Arrangement.PlaneSegments.CellFaces
public import TopComb.Arrangement.Zaslavsky.Topology
public import TopComb.Cuttings.CuttingLowerBounds

@[expose] public section

/-!
# The number of faces of an arrangement of segments

For `n` segments in `ℂ` that are graphs, the arrangement has at most `C(n, 2) + n + 1` cells, since
each cell contains a cell of the arrangement of the lines through the segments. There are at most
`C(n, 2) + 2 n` corners, and at most `3 n` of them are on one segment. A face that is contained in
the union of the segments contains a corner, or it is determined by a segment and the first corner
on the right. So there are at most `4 n ^ 2 + 3 n + 1` faces altogether.

## Main results

* `TopComb.GraphSegment.ncard_cells_le`
* `TopComb.GraphSegment.ncard_corners_le`
* `TopComb.GraphSegment.ncard_faces_le`
-/

noncomputable section

open Set Topology Complex Filter TopComb.AffineArrangement

namespace TopComb.GraphSegment

variable {ι : Type*} {S : ι → GraphSegment} {i j : ι} {x y z v w : ℂ} {C F : Set ℂ}

/-- The affine form that vanishes on the line of the segment `T`. -/
def lineForm (T : GraphSegment) : ℂ →ᵃ[ℝ] ℝ :=
  (imLm - T.slope • reLm).toAffineMap - AffineMap.const ℝ ℂ T.intercept

theorem lineForm_apply (T : GraphSegment) (z : ℂ) : lineForm T z = z.im - T.eval z.re := by
  simp only [lineForm, FunLike.coe_sub, LinearMap.coe_toAffineMap, Pi.sub_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, imLm_coe, reLm_coe, smul_eq_mul,
    AffineMap.const_apply, eval]
  ring

/-- **The number of cells** of an arrangement of `n` segments is at most `C(n, 2) + n + 1`. -/
theorem ncard_cells_le [Fintype ι] (S : ι → GraphSegment) :
    (SetArrangement.cells (sets S)).Finite ∧
      (SetArrangement.cells (sets S)).ncard ≤
        (Fintype.card ι).choose 2 + Fintype.card ι + 1 := by
  let f : ι → ℂ →ᵃ[ℝ] ℝ := fun i => lineForm (S i)
  have hex : ∀ C ∈ SetArrangement.cells (sets S), ∃ x ∈ C, ∀ i, f i x ≠ 0 := by
    intro C hC
    have hC' := isCell_iff_mem_cells.2 hC
    obtain ⟨z, hz⟩ := hC'.nonempty
    have h1 : Continuous fun t : ℝ => z + (t : ℂ) * I := by fun_prop
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, z + (t : ℂ) * I ∈ C :=
      ((h1.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
        (hC'.isOpen.mem_nhds (by simpa using hz))
    have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, f i (z + (t : ℂ) * I) ≠ 0 := by
      refine eventually_all.2 fun i => ?_
      have h4 (t : ℝ) : f i (z + (t : ℂ) * I) = t + f i z := by
        simp only [f, lineForm_apply, add_re, add_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im,
          mul_zero, mul_one, add_zero]
        ring
      simp only [h4]
      by_cases h5 : f i z = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [h5, add_zero]
        exact ne_of_gt ht
      · have h6 : Continuous fun t : ℝ => t + f i z := by fun_prop
        exact ((h6.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_ne (by simpa using h5)
    obtain ⟨t, ht1, ht2⟩ := (h2.and h3).exists
    exact ⟨_, ht1, ht2⟩
  choose! g hg1 hg2 using hex
  have hmaps : MapsTo (fun C => signVector f (g C)) (SetArrangement.cells (sets S))
      (regions f) := fun C hC => ⟨g C, hg2 C hC, rfl⟩
  have hinj : InjOn (fun C => signVector f (g C)) (SetArrangement.cells (sets S)) := by
    intro C hC D hD h
    have h1 : faceSet f (signVector f (g C)) ⊆ C := by
      refine (isCell_iff_mem_cells.2 hC).subset (convex_faceSet f _).isPreconnected ?_
        ⟨g C, rfl, hg1 C hC⟩
      intro z hz hzS
      obtain ⟨i, hi⟩ := mem_carrier.1 hzS
      have h2 : signVector f z i = 0 := signVector_eq_zero_iff.2 (by
        simp only [f, lineForm_apply, hi.2.2, sub_self])
      rw [show signVector f z = signVector f (g C) from hz, signVector_eq_zero_iff] at h2
      exact hg2 C hC i h2
    exact SetArrangement.eq_of_mem_of_mem hC.1 hD.1 (h1 (show signVector f (g D) = _ from h.symm))
      (hg1 D hD)
  have hfin : (regions f).Finite := toFinite _
  refine ⟨Finite.of_injOn hmaps hinj hfin, (ncard_le_ncard_of_injOn _ hmaps hinj hfin).trans ?_⟩
  refine (Cuttings.ncard_regions_le_sum f).trans_eq ?_
  rw [Complex.finrank_real_complex, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right]
  ring

/-- **The number of corners** of `n` segments is at most `C(n, 2) + 2 n`. -/
theorem ncard_corners_le [Fintype ι] (S : ι → GraphSegment) :
    (corners S).ncard ≤ (Fintype.card ι).choose 2 + 2 * Fintype.card ι := by
  classical
  have hex : ∀ v ∈ corners S \ ends S, ∃ p : ι × ι, (S p.1).toSet ∩ (S p.2).toSet = {v} := by
    rintro v ⟨hv, hve⟩
    obtain ⟨i, j, h⟩ := hv.resolve_left hve
    exact ⟨(i, j), h⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : corners S = ∅ := eq_empty_of_forall_notMem fun v hv => by
      obtain ⟨i, -⟩ := mem_carrier.1 (corners_subset_carrier hv)
      exact hι.elim i
    simp [h]
  choose! g hg using hex
  let D : Set (Sym2 ι) := {e | ¬ e.IsDiag}
  have hD : D.ncard = (Fintype.card ι).choose 2 := by
    rw [← Sym2.card_subtype_not_diag, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    rfl
  have h1 : (corners S \ ends S).ncard ≤ D.ncard := by
    refine ncard_le_ncard_of_injOn (fun v => s((g v).1, (g v).2)) (fun v hv => ?_) ?_ (toFinite _)
    · -- the two segments are different
      intro hd
      have h2 : (g v).1 = (g v).2 := hd
      have h3 := hg v hv
      rw [h2, inter_self] at h3
      have h4 : (S (g v).2).point (S (g v).2).left ∈ (S (g v).2).toSet :=
        point_mem le_rfl (S _).left_le_right
      rw [h3, mem_singleton_iff] at h4
      exact hv.2 ⟨((g v).2, true), h4⟩
    · intro v hv w hw h
      have h2 : ({v} : Set ℂ) = {w} := by
        rw [← hg v hv, ← hg w hw]
        rcases Sym2.eq_iff.1 h with h' | h'
        · rw [h'.1, h'.2]
        · rw [h'.1, h'.2, inter_comm]
      exact singleton_injective h2
  have h2 := ncard_le_ncard_sdiff_add_ncard (corners S) (ends S) finite_ends
  have h3 := ncard_ends_le S
  omega

/-- At most `3 n` corners are on one segment. -/
theorem ncard_corners_inter_le [Fintype ι] (S : ι → GraphSegment) (i : ι) :
    (corners S ∩ (S i).toSet).ncard ≤ 3 * Fintype.card ι := by
  have hex : ∀ v ∈ (corners S ∩ (S i).toSet) \ ends S,
      ∃ j, v ∈ (S j).toSet ∧ (S j).slope ≠ (S i).slope := fun v hv =>
    exists_slope_ne hv.1.1 hv.2 i
  have _ : Nonempty ι := ⟨i⟩
  choose! g hg1 hg2 using hex
  have h1 : ((corners S ∩ (S i).toSet) \ ends S).ncard ≤ Fintype.card ι := by
    rw [← Nat.card_eq_fintype_card, ← ncard_univ]
    refine ncard_le_ncard_of_injOn g (fun _ _ => mem_univ _) (fun v hv w hw h => ?_) (toFinite _)
    exact eq_of_mem_of_slope_ne (hg1 v hv) hv.1.2 (h ▸ hg1 w hw) hw.1.2 (hg2 v hv)
  have h2 := ncard_le_ncard_sdiff_add_ncard (corners S ∩ (S i).toSet) (ends S) finite_ends
  have h3 := ncard_ends_le S
  omega

/-- **The number of faces** of an arrangement of `n` segments, of all dimensions together, is at
most `4 n ^ 2 + 3 n + 1`. -/
theorem ncard_faces_le [Fintype ι] (S : ι → GraphSegment) :
    (SetArrangement.faces (sets S)).Finite ∧
      (SetArrangement.faces (sets S)).ncard ≤ 4 * Fintype.card ι ^ 2 + 3 * Fintype.card ι + 1 := by
  classical
  set n := Fintype.card ι with hn
  -- the faces that contain a corner
  have hcor : (SetArrangement.face (sets S) '' corners S).ncard ≤ (corners S).ncard :=
    ncard_image_le finite_corners
  -- the faces that contain a regular point
  let P : Set (ι × ℂ) := ⋃ i, (fun v => (i, v)) '' (corners S ∩ (S i).toSet)
  have hPfin : P.Finite := finite_iUnion fun i => (finite_corners.inter_of_left _).image _
  have hP : P.ncard ≤ n * (3 * n) := by
    calc P.ncard ≤ ∑ i, ((fun v => (i, v)) '' (corners S ∩ (S i).toSet)).ncard :=
          ncard_iUnion_le_of_fintype _
      _ ≤ ∑ _i : ι, 3 * n := Finset.sum_le_sum fun i _ =>
          (ncard_image_le (finite_corners.inter_of_left _)).trans (ncard_corners_inter_le S i)
      _ = n * (3 * n) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  let G : Set (Set ℂ) := SetArrangement.face (sets S) '' {x | IsRegular S x}
  have hex : ∀ F ∈ G, ∃ p ∈ P, ∃ x ∈ F, IsRegular S x ∧ x ∈ (S p.1).toSet ∧
      IsNextCorner S p.1 x p.2 ∧ F = SetArrangement.face (sets S) x := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_carrier.1 hx.1
    obtain ⟨v, hv⟩ := exists_isNextCorner hx hi
    exact ⟨(i, v), mem_iUnion.2 ⟨i, v, ⟨hv.1, hv.2.1⟩, rfl⟩, x, SetArrangement.mem_face_self, hx,
      hi, hv, rfl⟩
  have hGP : G.Finite ∧ G.ncard ≤ P.ncard := by
    rcases G.eq_empty_or_nonempty with h | ⟨F₀, hF₀⟩
    · simp [h]
    have _ : Nonempty (ι × ℂ) := ⟨(hex F₀ hF₀).choose⟩
    choose! g hg1 hg2 using hex
    have hinj : InjOn g G := by
      intro F hF F' hF' h
      obtain ⟨x, -, hx, hxi, hxv, h1⟩ := hg2 F hF
      obtain ⟨y, -, hy, hyi, hyv, h2⟩ := hg2 F' hF'
      rw [h] at hxi hxv
      rw [h1, h2]
      exact SetArrangement.face_eq ((linked_of_isNextCorner hx hy hxi hyi hxv hyv).mem_face hy)
    exact ⟨Finite.of_injOn hg1 hinj hPfin, ncard_le_ncard_of_injOn g hg1 hinj hPfin⟩
  obtain ⟨hGfin, hG⟩ := hGP
  obtain ⟨hcfin, hcells⟩ := ncard_cells_le S
  have hsub : SetArrangement.faces (sets S) ⊆ SetArrangement.cells (sets S) ∪
      (SetArrangement.face (sets S) '' corners S ∪ G) := by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ carrier S
    · by_cases hxc : x ∈ corners S
      exacts [Or.inr (Or.inl ⟨x, hxc, rfl⟩), Or.inr (Or.inr ⟨x, ⟨hx, hxc⟩, rfl⟩)]
    · exact Or.inl (SetArrangement.face_mem_cells hx)
  have hfin := hcfin.union
    (((finite_corners (S := S)).image (SetArrangement.face (sets S))).union hGfin)
  refine ⟨hfin.subset hsub, (ncard_le_ncard hsub hfin).trans ?_⟩
  have h1 := ncard_union_le (SetArrangement.cells (sets S))
    (SetArrangement.face (sets S) '' corners S ∪ G)
  have h2 := ncard_union_le (SetArrangement.face (sets S) '' corners S) G
  have h3 := ncard_corners_le S
  have h4 : 2 * n.choose 2 ≤ n ^ 2 := by
    rw [Nat.choose_two_right, sq]
    exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  rw [← hn] at h3 hcells
  nlinarith

end TopComb.GraphSegment
