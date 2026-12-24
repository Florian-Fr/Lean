module

public import PaperLib.Topology.Dimension.InductiveDimension
public import PaperLib.Topology.Dimension.TotallyNormal
public import TauCeti.Topology.CWComplex.Classical.CompactSupport
public import TauCeti.Topology.CWComplex.Classical.Normal
public import TopComb.EquivariantHomotopy.HomotopySpheres
public import TopComb.GCW.Discrete

/-!
# The covering dimension of fixed sets in a CW complex

For a cellular action on a CW complex, the covering dimension of the fixed set of a subgroup is
read off from the cells in it. This connects condition (iv) of tom Dieck, *Transformation
Groups*, II(10.1), p. 168, with the cells of the complex.
-/

@[expose] public section

noncomputable section

open Set Topology Metric MulAction
open Topology.RelCWComplex (cell openCell closedCell map)
open scoped Pointwise

universe u

namespace TopComb

variable {T : Type u} [TopologicalSpace T] [T2Space T] [CWComplex (univ : Set T)]

/-- A union of compact subsets of the open cells is closed. -/
theorem isClosed_iUnion_of_isCompact {A : (Σ n, cell (univ : Set T) n) → Set T}
    (hA : ∀ c, IsCompact (A c)) (hAc : ∀ c, A c ⊆ openCell c.1 c.2) : IsClosed (⋃ c, A c) := by
  refine (CWComplex.closed univ _ (subset_univ _)).mpr fun n j => ?_
  have hF := TauCeti.finite_setOf_nonempty_inter_openCell_of_isCompact (C := (univ : Set T))
    (RelCWComplex.isCompact_closedCell (C := (univ : Set T)) (n := n) (i := j))
  have h : (⋃ c, A c) ∩ closedCell n j = ⋃ c ∈ {c : Σ n, cell (univ : Set T) n |
      (closedCell n j ∩ openCell c.1 c.2).Nonempty}, A c ∩ closedCell n j := by
    ext x
    simp only [mem_inter_iff, mem_iUnion, exists_prop]
    exact ⟨fun ⟨⟨c, hc⟩, hx⟩ => ⟨c, ⟨x, hx, hAc c hc⟩, hc, hx⟩,
      fun ⟨c, _, hc, hx⟩ => ⟨⟨c, hc⟩, hx⟩⟩
  rw [h]
  exact hF.isClosed_biUnion fun c _ => (hA c).isClosed.inter RelCWComplex.isClosed_closedCell

/-- The closed balls of radius `r < 1` in the cells of dimension `n`. -/
def smallBalls (T : Type u) [TopologicalSpace T] [CWComplex (univ : Set T)] (n : ℕ) (r : ℝ) :
    (Σ _ : cell (univ : Set T) n, closedBall (0 : Fin n → ℝ) r) → T := fun p => map n p.1 p.2.1

theorem isClosedEmbedding_smallBalls (n : ℕ) {r : ℝ} (hr : r < 1) :
    IsClosedEmbedding (smallBalls T n r) := by
  have hsub : closedBall (0 : Fin n → ℝ) r ⊆ ball 0 1 := closedBall_subset_ball hr
  have hc (j : cell (univ : Set T) n) : Continuous fun z : closedBall (0 : Fin n → ℝ) r =>
      map n j z.1 := ((RelCWComplex.continuousOn n j).mono
        (hsub.trans ball_subset_closedBall)).domRestrict
  refine .of_continuous_injective_isClosedMap (continuous_sigma hc) ?_ fun A hA => ?_
  · rintro ⟨i, z⟩ ⟨j, w⟩ h
    have h' : map n i z.1 = map n j w.1 := h
    obtain rfl : i = j := by
      by_contra hij
      have hw : map n j w.1 ∈ openCell n j := mem_image_of_mem _ (hsub w.2)
      exact disjoint_left.mp (RelCWComplex.disjoint_openCell_of_ne (n := n) (m := n)
        (by simpa using hij)) (mem_image_of_mem _ (hsub z.2)) (h' ▸ hw)
    rw [Subtype.ext ((map n i).injOn (by rw [RelCWComplex.source_eq]; exact hsub z.2)
      (by rw [RelCWComplex.source_eq]; exact hsub w.2) h')]
  · have h : smallBalls T n r '' A = ⋃ c : Σ m, cell (univ : Set T) m,
        {t | ∃ h : c.1 = n, ∃ z, (⟨h ▸ c.2, z⟩ : Σ _ : cell (univ : Set T) n, _) ∈ A ∧
          t = map n (h ▸ c.2) z.1} := by
      ext t
      simp only [mem_iUnion]
      constructor
      · rintro ⟨⟨j, z⟩, hz, rfl⟩
        exact ⟨⟨n, j⟩, rfl, z, hz, rfl⟩
      · rintro ⟨⟨m, j⟩, h, z, hz, rfl⟩
        exact ⟨_, hz, rfl⟩
    rw [h]
    refine isClosed_iUnion_of_isCompact (fun c => ?_) fun c => ?_
    · by_cases hcn : c.1 = n
      · obtain ⟨m, j⟩ := c
        obtain rfl : m = n := hcn
        have : {t | ∃ h : m = m, ∃ z, (⟨h ▸ j, z⟩ : Σ _ : cell (univ : Set T) m, _) ∈ A ∧
            t = map m (h ▸ j) z.1} =
              (fun z : closedBall (0 : Fin m → ℝ) r => map m j z.1) '' {z | ⟨j, z⟩ ∈ A} := by
          ext t
          exact ⟨fun ⟨_, z, hz, ht⟩ => ⟨z, hz, ht.symm⟩, fun ⟨z, hz, ht⟩ => ⟨rfl, z, hz, ht.symm⟩⟩
        rw [this]
        exact (hA.preimage continuous_sigmaMk).isCompact.image (hc j)
      · simp only [hcn, IsEmpty.exists_iff, ofPred_false, isCompact_empty]
    · obtain ⟨m, j⟩ := c
      rintro t ⟨rfl, z, -, rfl⟩
      exact mem_image_of_mem _ (hsub z.2)

/-- A closed set meeting only open cells of dimension `< k` has covering dimension `< k`. -/
theorem hasCoveringDimLT_of_cells {E : Set T} (hE : IsClosed E) {k : ℕ}
    (h : ∀ n (j : cell (univ : Set T) n), (E ∩ openCell n j).Nonempty → n < k) :
    HasCoveringDimLT E k := by
  have hcov (x : T) : ∃ n, ∃ j : cell (univ : Set T) n, x ∈ openCell n j := by
    have hx : x ∈ (univ : Set T) := trivial
    rw [← CWComplex.iUnion_openCell_eq_complex (C := (univ : Set T))] at hx
    simpa only [mem_iUnion] using hx
  rcases k with - | k
  · rw [hasCoveringDimLT_zero_iff]
    refine ⟨fun x => ?_⟩
    obtain ⟨n, j, hj⟩ := hcov x.1
    exact Nat.not_lt_zero _ (h n j ⟨x.1, x.2, hj⟩)
  have := hE.isClosedEmbedding_subtypeVal.normalSpace
  have hr (l : ℕ) : 1 - 1 / ((l : ℝ) + 1) < 1 := sub_lt_self _ (by positivity)
  refine hasCoveringDimLE_of_countable_isClosed_cover (ι := Fin (k + 1) × ℕ)
    (F := fun p => Subtype.val ⁻¹' range (smallBalls T p.1 (1 - 1 / ((p.2 : ℝ) + 1))))
    (fun p => (isClosedEmbedding_smallBalls _ (hr _)).isClosed_range.preimage
      continuous_subtype_val) (eq_univ_of_forall fun x => ?_) fun p => ?_
  · obtain ⟨n, j, z, hz, hzx⟩ := hcov x.1
    obtain ⟨l, hl⟩ := exists_nat_one_div_lt (sub_pos.mpr (mem_ball_zero_iff.mp hz))
    refine mem_iUnion.mpr ⟨(⟨n, h n j ⟨x.1, x.2, z, hz, hzx⟩⟩, l), ⟨j, z, ?_⟩, hzx⟩
    exact mem_closedBall_zero_iff.mpr (by linarith)
  · have hb : HasCoveringDimLE (Σ _ : cell (univ : Set T) p.1,
        closedBall (0 : Fin p.1 → ℝ) (1 - 1 / ((p.2 : ℝ) + 1))) k := by
      rw [← coveringDim_le_iff, coveringDim_sigma]
      exact iSup_le fun _ => coveringDim_le_iff.mpr ((isClosed_closedBall.hasCoveringDimLE
        (hasCoveringDimLE_pi_real _)).mono (Nat.lt_succ_iff.mp p.1.2))
    have he := isClosedEmbedding_smallBalls (T := T) p.1 (hr p.2)
    have hR := (he.isEmbedding.toHomeomorph.hasCoveringDimLE k).mp hb
    let f : (Subtype.val ⁻¹' range (smallBalls T p.1 (1 - 1 / ((p.2 : ℝ) + 1))) : Set E) →
        range (smallBalls T p.1 (1 - 1 / ((p.2 : ℝ) + 1))) := fun x => ⟨x.1.1, x.2⟩
    have hf : IsClosedEmbedding f := by
      refine IsClosedEmbedding.of_comp_iff (g := Subtype.val)
        he.isClosed_range.isClosedEmbedding_subtypeVal |>.mp ?_
      exact hE.isClosedEmbedding_subtypeVal.comp
        ((he.isClosed_range.preimage continuous_subtype_val).isClosedEmbedding_subtypeVal)
    exact hf.hasCoveringDimLE hR

/-- A set containing an open cell of dimension `n` has covering dimension at least `n`. -/
theorem not_hasCoveringDimLT_of_cell {E : Set T} {n : ℕ} {j : cell (univ : Set T) n}
    (h : openCell n j ⊆ E) : ¬ HasCoveringDimLT E n := fun hd => by
  have hb (z : Icc (0 : Fin n → ℝ) 1) : (1 / 2 : ℝ) • z.1 ∈ ball (0 : Fin n → ℝ) 1 := by
    have hz : ‖z.1‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
      rw [Real.norm_eq_abs, abs_of_nonneg (z.2.1 i)]
      exact z.2.2 i
    rw [mem_ball_zero_iff, norm_smul]
    norm_num
    linarith
  let f : Icc (0 : Fin n → ℝ) 1 → E := fun z => ⟨map n j ((1 / 2 : ℝ) • z.1),
    h (mem_image_of_mem _ (hb z))⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact (RelCWComplex.continuousOn n j).comp_continuous (by fun_prop)
      fun z => ball_subset_closedBall (hb z)
  have hi : Function.Injective f := fun z w hzw => by
    have h' := (map n j).injOn (by rw [RelCWComplex.source_eq]; exact hb z)
      (by rw [RelCWComplex.source_eq]; exact hb w) (congrArg Subtype.val hzw)
    exact Subtype.ext (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h')
  exact not_hasCoveringDimLT_unitCube_pi n ((hf.isClosedEmbedding hi).hasCoveringDimLT hd)

/-- The expected dimension in terms of `HasCoveringDimLT`. -/
theorem HomotopySphere.hasExpectedDimension_iff {X : Type*} [TopologicalSpace X] {k : ℕ} :
    HomotopySphere.HasExpectedDimension X k ↔
      HasCoveringDimLT X k ∧ ∀ m < k, ¬ HasCoveringDimLT X m := by
  rcases k with - | k
  · exact ⟨fun h => ⟨hasCoveringDimLT_zero_iff.mpr h, fun _ h => (Nat.not_lt_zero _ h).elim⟩,
      fun h => hasCoveringDimLT_zero_iff.mp h.1⟩
  · constructor
    · intro h
      have h' : coveringDim X = k := h
      refine ⟨coveringDim_le_iff.mp h'.le, fun m hm hlt => ?_⟩
      have := coveringDim_lt_iff.mpr (hlt.mono (Nat.lt_succ_iff.mp hm))
      exact this.ne h'
    · exact fun h => coveringDim_eq k h.1 (h.2 k (Nat.lt_succ_self k))

section Action

variable {G : Type*} [Group G] [MulAction G T] (hT : IsCellularAction G (univ : Set T))
include hT

omit [T2Space T] in
/-- An open cell is contained in a fixed set or disjoint from it. -/
theorem IsCellularAction.openCell_subset_fixedPoints {H : Subgroup G} {n : ℕ}
    {j : cell (univ : Set T) n} (h : (fixedPoints H T ∩ openCell n j).Nonempty) :
    openCell n j ⊆ fixedPoints H T := by
  obtain ⟨x, hx, hxj⟩ := h
  intro y hy g
  refine hT.eq_of_smul_openCell g.1 n j ?_ y hy
  obtain ⟨i, hi⟩ := hT.smul_openCell g.1 n j
  have hxi : x ∈ openCell n i := hi ▸ ⟨x, hxj, hx g⟩
  by_contra hne
  exact disjoint_left.mp (RelCWComplex.disjoint_openCell_of_ne (n := n) (m := n) (i := i) (j := j)
    (fun h => hne (hi.trans (by obtain rfl := eq_of_heq (Sigma.mk.inj h).2; rfl)))) hxi hxj

/-- The covering dimension of a fixed set is the maximal dimension of a cell in it. -/
theorem IsCellularAction.hasCoveringDimLT_fixedPoints_iff [ContinuousConstSMul G T]
    (H : Subgroup G) (k : ℕ) : HasCoveringDimLT (fixedPoints H T) k ↔
      ∀ n (j : cell (univ : Set T) n), openCell n j ⊆ fixedPoints H T → n < k := by
  constructor
  · intro h n j hj
    by_contra! hk
    exact not_hasCoveringDimLT_of_cell hj (h.mono hk)
  · refine fun h => hasCoveringDimLT_of_cells ?_ fun n j hj =>
      h n j (hT.openCell_subset_fixedPoints hj)
    rw [show fixedPoints H T = ⋂ g : H, {x | g.1 • x = x} by ext; simp [mem_fixedPoints]]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g.1) continuous_id

end Action

end TopComb
