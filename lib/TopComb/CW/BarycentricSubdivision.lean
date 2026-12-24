module

public import TopComb.CW.FacePoset
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# The barycentric subdivision of a regular CW complex

A regular CW complex `X` is homeomorphic to the order complex of its face poset
(`TopComb.CW.FacePoset.realizationHomeomorph`). The complex need not be finite.

The homeomorphism is defined by recursion. Let `t` be a point of the order complex, given by its
barycentric coordinates on a chain of closed cells, and let `c` be the largest cell of the chain. If
`c` is the whole chain, then `t` is sent to the centre of `c`. Otherwise the coordinates on the
smaller cells define a point `y` in the boundary of `c`, and `t` is sent to the point of the radius
from the centre of `c` to `y` whose distance to the centre is the sum of these coordinates, in the
ball that parametrizes `c`. This extends every homeomorphism of the boundary to the cone.

## Main definitions and results

* `FacePoset.value t c`: the point defined by the coordinates `t` on the closed cells below `c`;
* `FacePoset.realizationHomeomorph`: the homeomorphism;
* `FacePoset.realizationHomeomorph_vertex`: a vertex is sent to the centre of the cell;
* `FacePoset.realizationHomeomorph_mem_iff`: the closed cell `F` is the union of the simplices
  whose vertices are contained in `F`.

## References

* A. T. Lundell, S. Weingram, *The Topology of CW Complexes*, Van Nostrand, 1969, Chapter III.
-/

@[expose] public section

noncomputable section

open Set Metric Topology
open Topology.RelCWComplex
open TauCeti.AbstractSimplicialComplex (orderComplex mem_orderComplex_iff)
open AbstractSimplicialComplex

namespace TopComb.CW.FacePoset

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X]

/-! ### The mass below a cell -/

theorem finite_Iio (c : FacePoset X) : (Iio c).Finite := c.finite_Iic.subset Iio_subset_Iic_self

/-- The sum of the coordinates of the closed cells strictly below `c`. -/
def massLT (t : FacePoset X → ℝ) (c : FacePoset X) : ℝ := ∑ e ∈ c.finite_Iio.toFinset, t e

/-- The sum of the coordinates of the closed cells below `c`, with `c` included. -/
def mass (t : FacePoset X → ℝ) (c : FacePoset X) : ℝ := massLT t c + t c

theorem mass_eq_sum (t : FacePoset X → ℝ) (c : FacePoset X) :
    mass t c = ∑ e ∈ c.finite_Iic.toFinset, t e := by
  classical
  have h : c.finite_Iic.toFinset = insert c c.finite_Iio.toFinset := by
    ext e
    simp [le_iff_eq_or_lt]
  rw [h, Finset.sum_insert (by simp), mass, massLT, add_comm]

variable {t s : FacePoset X → ℝ} {c d : FacePoset X}

theorem massLT_nonneg (ht : 0 ≤ t) (c : FacePoset X) : 0 ≤ massLT t c :=
  Finset.sum_nonneg fun e _ => ht e

theorem mass_nonneg (ht : 0 ≤ t) (c : FacePoset X) : 0 ≤ mass t c :=
  add_nonneg (massLT_nonneg ht c) (ht c)

theorem massLT_eq_zero_iff (ht : 0 ≤ t) : massLT t c = 0 ↔ ∀ e < c, t e = 0 := by
  rw [massLT, Finset.sum_eq_zero_iff_of_nonneg fun e _ => ht e]
  simp

theorem massLT_pos (ht : 0 ≤ t) (hd : d < c) (h : t d ≠ 0) : 0 < massLT t c :=
  (massLT_nonneg ht c).lt_of_ne fun h' => h ((massLT_eq_zero_iff ht).mp h'.symm d hd)

theorem mass_pos (ht : 0 ≤ t) (hd : d ≤ c) (h : t d ≠ 0) : 0 < mass t c := by
  rcases hd.lt_or_eq with hd | rfl
  · exact add_pos_of_pos_of_nonneg (massLT_pos ht hd h) (ht c)
  · exact add_pos_of_nonneg_of_pos (massLT_nonneg ht d) ((ht d).lt_of_ne h.symm)

theorem massLT_congr (h : ∀ e < c, t e = s e) : massLT t c = massLT s c :=
  Finset.sum_congr rfl fun e he => h e (by simpa using he)

theorem mass_congr (h : ∀ e ≤ c, t e = s e) : mass t c = mass s c := by
  rw [mass, mass, massLT_congr fun e he => h e he.le, h c le_rfl]

theorem massLT_eq_mass (hd : d < c) (h : ∀ e < c, t e ≠ 0 → e ≤ d) : massLT t c = mass t d := by
  rw [mass_eq_sum, massLT]
  refine (Finset.sum_subset (fun e he => ?_) fun e he he' => ?_).symm
  · simp only [Finite.mem_toFinset, mem_Iic, mem_Iio] at he ⊢
    exact he.trans_lt hd
  · simp only [Finite.mem_toFinset, mem_Iic, mem_Iio] at he he'
    by_contra h'
    exact he' (h e he h')

theorem continuous_massLT (c : FacePoset X) : Continuous fun t : FacePoset X → ℝ => massLT t c :=
  continuous_finsetSum _ fun e _ => continuous_apply e

theorem continuous_mass (c : FacePoset X) : Continuous fun t : FacePoset X → ℝ => mass t c :=
  (continuous_massLT c).add (continuous_apply c)

theorem ratio_le_one (ht : 0 ≤ t) (c : FacePoset X) : massLT t c / mass t c ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right (ht c)) (mass_nonneg ht c)

/-- A chain with an element below `c` has a largest one. -/
theorem exists_isGreatest_lt (ht : IsChain (· ≤ ·) {e | t e ≠ 0}) (hd : d < c) (h : t d ≠ 0) :
    ∃ d, IsGreatest {e | e < c ∧ t e ≠ 0} d := by
  obtain ⟨m, hm⟩ := (c.finite_Iio.subset fun e he => he.1 :
    {e | e < c ∧ t e ≠ 0}.Finite).exists_maximal ⟨d, hd, h⟩
  exact ⟨m, hm.1, fun e he => (ht.total he.2 hm.1.2).elim id fun h => hm.2 he h⟩

/-! ### The recursion -/

/-- The point of the ball of `c` that belongs to the coordinates `t` on the closed cells
below `c`. -/
def coord (t : FacePoset X → ℝ) (c : FacePoset X) : Fin c.dim → ℝ :=
  open scoped Classical in
  if h : ∃ d, IsGreatest {e | e < c ∧ t e ≠ 0} d then
    (massLT t c / mass t c) • cellInv c.dim c.cell
      (RelCWComplex.map h.choose.dim h.choose.cell (coord t h.choose))
  else 0
termination_by c.dim
decreasing_by exact dim_lt_of_lt h.choose_spec.1.1

/-- The point of the closed cell `c` that belongs to the coordinates `t` on the closed cells
below `c`. -/
def value (t : FacePoset X → ℝ) (c : FacePoset X) : X :=
  RelCWComplex.map c.dim c.cell (coord t c)

theorem coord_of_isGreatest (h : IsGreatest {e | e < c ∧ t e ≠ 0} d) :
    coord t c = (massLT t c / mass t c) • cellInv c.dim c.cell (value t d) := by
  have h' : ∃ d, IsGreatest {e | e < c ∧ t e ≠ 0} d := ⟨d, h⟩
  have hd : h'.choose = d := h'.choose_spec.unique h
  rw [coord, dite_eq_left h', ← hd, value]

theorem coord_eq_zero (h : ∀ e < c, t e = 0) : coord t c = 0 := by
  rw [coord, dite_eq_right]
  rintro ⟨d, hd, -⟩
  exact hd.2 (h d hd.1)

theorem coord_congr (h : ∀ e ≤ c, t e = s e) : coord t c = coord s c := by
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    have hset : {e | e < c ∧ t e ≠ 0} = {e | e < c ∧ s e ≠ 0} := by
      ext e
      exact and_congr_right fun he => by rw [h e he.le]
    by_cases hd : ∃ d, IsGreatest {e | e < c ∧ t e ≠ 0} d
    · obtain ⟨d, hd⟩ := hd
      rw [coord_of_isGreatest hd, coord_of_isGreatest (hset ▸ hd), mass_congr h,
        massLT_congr fun e he => h e he.le, value, value,
        ih d hd.1.1 fun e he => h e (he.trans hd.1.1.le)]
    · rw [coord, dite_eq_right hd, coord, dite_eq_right (hset ▸ hd)]

theorem value_congr (h : ∀ e ≤ c, t e = s e) : value t c = value s c := by
  rw [value, coord_congr h, value]

theorem norm_coord_le (ht : 0 ≤ t) (c : FacePoset X) : ‖coord t c‖ ≤ massLT t c / mass t c := by
  have h0 := div_nonneg (massLT_nonneg ht c) (mass_nonneg ht c)
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    by_cases hd : ∃ d, IsGreatest {e | e < c ∧ t e ≠ 0} d
    · obtain ⟨d, hd⟩ := hd
      rw [coord_of_isGreatest hd, norm_smul, Real.norm_of_nonneg h0]
      refine mul_le_of_le_one_right h0 (mem_closedBall_zero_iff.mp (cellInv_mem _ ?_))
      rw [closedCell_cell]
      refine hd.1.1.le (d.closedCell_cell ▸ mem_image_of_mem _ (mem_closedBall_zero_iff.mpr ?_))
      exact (ih d hd.1.1 (div_nonneg (massLT_nonneg ht d) (mass_nonneg ht d))).trans
        (ratio_le_one ht d)
    · rwa [coord, dite_eq_right hd, norm_zero]

theorem coord_mem (ht : 0 ≤ t) (c : FacePoset X) : coord t c ∈ closedBall 0 1 :=
  mem_closedBall_zero_iff.mpr ((norm_coord_le ht c).trans (ratio_le_one ht c))

theorem value_mem (ht : 0 ≤ t) (c : FacePoset X) : value t c ∈ c.1 :=
  c.closedCell_cell ▸ mem_image_of_mem _ (coord_mem ht c)

theorem value_mem_openCell (ht : 0 ≤ t) (hc : t c ≠ 0) :
    value t c ∈ openCell c.dim c.cell := by
  refine mem_image_of_mem _ (mem_ball_zero_iff.mpr ((norm_coord_le ht c).trans_lt ?_))
  rw [div_lt_one (mass_pos ht le_rfl hc), mass]
  exact lt_add_of_pos_right _ ((ht c).lt_of_ne hc.symm)

/-- The point does not change if `d` is replaced by the largest cell below `d` with a nonzero
coordinate. -/
theorem value_eq_of_isGreatest (ht : 0 ≤ t) (h : IsGreatest {e | e ≤ d ∧ t e ≠ 0} c) :
    value t d = value t c := by
  rcases h.1.1.eq_or_lt with rfl | hcd
  · rfl
  have hd : t d = 0 := by
    by_contra hd
    exact hcd.not_ge (h.2 ⟨le_rfl, hd⟩)
  have h' : IsGreatest {e | e < d ∧ t e ≠ 0} c := ⟨⟨hcd, h.1.2⟩, fun e he => h.2 ⟨he.1.le, he.2⟩⟩
  have h1 : massLT t d / mass t d = 1 := by
    rw [mass, hd, add_zero, div_self (massLT_pos ht hcd h.1.2).ne']
  rw [value, coord_of_isGreatest h', h1, one_smul, map_cellInv]
  rw [closedCell_cell]
  exact hcd.le (value_mem ht c)

theorem coord_eq_of_forall_le (ht : 0 ≤ t) (hc : IsChain (· ≤ ·) {e | t e ≠ 0}) (hd : d < c)
    (h : ∀ e < c, t e ≠ 0 → e ≤ d) (hm : massLT t c ≠ 0) :
    coord t c = (massLT t c / mass t c) • cellInv c.dim c.cell (value t d) := by
  obtain ⟨e, he, he'⟩ : ∃ e < c, t e ≠ 0 := by
    by_contra! h'
    exact hm ((massLT_eq_zero_iff ht).mpr h')
  obtain ⟨g, hg⟩ := exists_isGreatest_lt hc he he'
  rw [coord_of_isGreatest hg, value_eq_of_isGreatest (c := g) (d := d) ht]
  exact ⟨⟨h g hg.1.1 hg.1.2, hg.1.2⟩, fun e he => hg.2 ⟨he.1.trans_lt hd, he.2⟩⟩

variable [IsRegularCW (univ : Set X)]

theorem norm_coord (ht : 0 ≤ t) (hc : IsChain (· ≤ ·) {e | t e ≠ 0}) (c : FacePoset X) :
    ‖coord t c‖ = massLT t c / mass t c := by
  by_cases h : ∃ e < c, t e ≠ 0
  · obtain ⟨e, he, he'⟩ := h
    obtain ⟨g, hg⟩ := exists_isGreatest_lt hc he he'
    rw [coord_of_isGreatest hg, norm_smul,
      Real.norm_of_nonneg (div_nonneg (massLT_nonneg ht c) (mass_nonneg ht c)),
      mem_sphere_zero_iff_norm.mp (cellInv_mem_sphere _
        (subset_cellFrontier_of_lt hg.1.1 (value_mem ht g))), mul_one]
  · push Not at h
    rw [coord_eq_zero h, (massLT_eq_zero_iff ht).mpr h, norm_zero, zero_div]

/-! ### Continuity on a simplex -/

theorem continuousOn_coord {σ : Set (FacePoset X)} (hσ : IsChain (· ≤ ·) σ) (c : FacePoset X) :
    ContinuousOn (fun t : FacePoset X → ℝ => coord t c)
      {t | 0 ≤ t ∧ {e | t e ≠ 0} ⊆ σ ∧ ∃ e ≤ c, t e ≠ 0} := by
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    by_cases h : ∃ d ∈ σ, d < c
    · obtain ⟨d', hd'⟩ := h
      obtain ⟨d, hd⟩ := (c.finite_Iio.subset fun e he => he.2 :
        {e | e ∈ σ ∧ e < c}.Finite).exists_maximal ⟨d', hd'⟩
      have hle : ∀ e ∈ σ, e < c → e ≤ d := fun e he hec =>
        (hσ.total he hd.1.1).elim id fun h => hd.2 ⟨he, hec⟩ h
      have hval : ContinuousOn (fun t : FacePoset X → ℝ => value t d)
          {t | 0 ≤ t ∧ {e | t e ≠ 0} ⊆ σ ∧ ∃ e ≤ d, t e ≠ 0} :=
        (continuousOn d.dim d.cell).comp (ih d hd.1.2) fun t ht => coord_mem ht.1 d
      rintro t₀ ⟨h0, hs, e₀, he₀, he₀'⟩
      have hm₀ := mass_pos h0 he₀ he₀'
      have hratio : ContinuousAt (fun t : FacePoset X → ℝ => massLT t c / mass t c) t₀ :=
        (continuous_massLT c).continuousAt.div (continuous_mass c).continuousAt hm₀.ne'
      rcases (massLT_nonneg h0 c).eq_or_lt with hm | hm
      · have h1 : coord t₀ c = 0 := coord_eq_zero ((massLT_eq_zero_iff h0).mp hm.symm)
        rw [ContinuousWithinAt, h1]
        refine squeeze_zero_norm' (a := fun t => massLT t c / mass t c) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with t ht using norm_coord_le ht.1 c
        · have := hratio.tendsto
          rw [← hm, zero_div] at this
          exact this.mono_left nhdsWithin_le_nhds
      · have hU : {t : FacePoset X → ℝ | 0 < massLT t c} ∈ 𝓝 t₀ :=
          (isOpen_lt continuous_const (continuous_massLT c)).mem_nhds hm
        have key : ContinuousWithinAt (fun t : FacePoset X → ℝ =>
            (massLT t c / mass t c) • cellInv c.dim c.cell (value t d))
            ({t | 0 ≤ t ∧ {e | t e ≠ 0} ⊆ σ ∧ ∃ e ≤ c, t e ≠ 0} ∩ {t | 0 < massLT t c}) t₀ := by
          have hsub : ∀ t ∈ ({t | 0 ≤ t ∧ {e | t e ≠ 0} ⊆ σ ∧ ∃ e ≤ c, t e ≠ 0} ∩
              {t | 0 < massLT t c} : Set (FacePoset X → ℝ)),
              0 ≤ t ∧ {e | t e ≠ 0} ⊆ σ ∧ ∃ e ≤ d, t e ≠ 0 := by
            rintro t ⟨⟨ht, hts, -⟩, htm⟩
            obtain ⟨e, he, he'⟩ : ∃ e < c, t e ≠ 0 := by
              by_contra! h'
              exact (ne_of_gt htm) ((massLT_eq_zero_iff ht).mpr h')
            exact ⟨ht, hts, e, hle e (hts he') he, he'⟩
          refine hratio.continuousWithinAt.smul ?_
          refine ContinuousWithinAt.comp (t := closedCell c.dim c.cell) ?_
            ((hval t₀ (hsub t₀ ⟨⟨h0, hs, e₀, he₀, he₀'⟩, hm⟩)).mono hsub) fun t ht => ?_
          · refine continuousOn_cellInv _ _ ?_
            rw [closedCell_cell]
            exact hd.1.2.le (value_mem h0 d)
          · rw [closedCell_cell]
            exact hd.1.2.le (value_mem ht.1.1 d)
        rw [continuousWithinAt_inter hU] at key
        have heq (t : FacePoset X → ℝ)
            (ht : 0 ≤ t ∧ {e | t e ≠ 0} ⊆ σ ∧ ∃ e ≤ c, t e ≠ 0) (htm : 0 < massLT t c) :
            coord t c = (massLT t c / mass t c) • cellInv c.dim c.cell (value t d) :=
          coord_eq_of_forall_le ht.1 (hσ.mono ht.2.1) hd.1.2
            (fun e he he' => hle e (ht.2.1 he') he) htm.ne'
        refine key.congr_of_eventuallyEq ?_ (heq t₀ ⟨h0, hs, e₀, he₀, he₀'⟩ hm)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU] with t ht htm
        exact heq t ht htm
    · refine (continuousOn_const (c := 0)).congr fun t ht => coord_eq_zero fun e he => ?_
      by_contra h'
      exact h ⟨e, ht.2.1 h', he⟩

theorem continuousOn_value {σ : Set (FacePoset X)} (hσ : IsChain (· ≤ ·) σ) (c : FacePoset X) :
    ContinuousOn (fun t : FacePoset X → ℝ => value t c)
      {t | 0 ≤ t ∧ {e | t e ≠ 0} ⊆ σ ∧ ∃ e ≤ c, t e ≠ 0} :=
  (continuousOn c.dim c.cell).comp (continuousOn_coord hσ c) fun _ ht => coord_mem ht.1 c

/-! ### Injectivity and surjectivity -/

/-- Coordinates that define the same point are proportional. -/
theorem eq_of_value_eq (ht : 0 ≤ t) (hs : 0 ≤ s) (htc : IsChain (· ≤ ·) {e | t e ≠ 0})
    (hsc : IsChain (· ≤ ·) {e | s e ≠ 0}) (hc : t c ≠ 0) (hd : s d ≠ 0)
    (h : value t c = value s d) :
    c = d ∧ ∀ e ≤ c, t e / mass t c = s e / mass s c := by
  induction c using WellFoundedLT.induction generalizing d with
  | ind c ih =>
    have hcd : c = d := by
      rw [← carrier_eq_of_mem (value_mem_openCell ht hc), h,
        carrier_eq_of_mem (value_mem_openCell hs hd)]
    subst hcd
    refine ⟨rfl, ?_⟩
    have hco : coord t c = coord s c :=
      IsRegularCW.injOn c.dim c.cell (coord_mem ht c) (coord_mem hs c) h
    have hr : massLT t c / mass t c = massLT s c / mass s c := by
      rw [← norm_coord ht htc, ← norm_coord hs hsc, hco]
    have hmt := mass_pos ht le_rfl hc
    have hms := mass_pos hs le_rfl hd
    intro e he
    rcases he.eq_or_lt with rfl | he
    · have h1 : t e = mass t e - massLT t e := by rw [mass]; ring
      have h2 : s e = mass s e - massLT s e := by rw [mass]; ring
      rw [h1, h2, sub_div, sub_div, hr, div_self hmt.ne', div_self hms.ne']
    rcases (massLT_nonneg ht c).eq_or_lt with hm | hm
    · have hm' : massLT s c = 0 := by
        rw [← hm, zero_div] at hr
        exact (div_eq_zero_iff.mp hr.symm).resolve_right hms.ne'
      rw [(massLT_eq_zero_iff ht).mp hm.symm e he, (massLT_eq_zero_iff hs).mp hm' e he, zero_div,
        zero_div]
    · have hm' : 0 < massLT s c := by
        have := div_pos hm hmt
        rw [hr] at this
        exact (div_pos_iff_of_pos_right hms).mp this
      have hex {t : FacePoset X → ℝ} (ht : 0 ≤ t) (htc : IsChain (· ≤ ·) {e | t e ≠ 0})
          (hm : 0 < massLT t c) : ∃ g, IsGreatest {e | e < c ∧ t e ≠ 0} g := by
        obtain ⟨e, he, he'⟩ : ∃ e < c, t e ≠ 0 := by
          by_contra! h'
          exact hm.ne' ((massLT_eq_zero_iff ht).mpr h')
        exact exists_isGreatest_lt htc he he'
      obtain ⟨g, hg⟩ := hex ht htc hm
      obtain ⟨g', hg'⟩ := hex hs hsc hm'
      have hv : value t g = value s g' := by
        rw [coord_of_isGreatest hg, coord_of_isGreatest hg', ← hr] at hco
        have := smul_right_injective _ (div_pos hm hmt).ne' hco
        refine injOn_cellInv c.cell ?_ ?_ this
        · rw [closedCell_cell]
          exact hg.1.1.le (value_mem ht g)
        · rw [closedCell_cell]
          exact hg'.1.1.le (value_mem hs g')
      obtain ⟨rfl, hp⟩ := ih g hg.1.1 hg.1.2 hg'.1.2 hv
      have hmt' := massLT_eq_mass hg.1.1 fun e he he' => hg.2 ⟨he, he'⟩
      have hms' := massLT_eq_mass hg.1.1 fun e he he' => hg'.2 ⟨he, he'⟩
      by_cases hle : e ≤ g
      · have h1 := hp e hle
        rw [← hmt', ← hms'] at h1
        calc t e / mass t c = t e / massLT t c * (massLT t c / mass t c) := by
              field_simp
          _ = s e / massLT s c * (massLT s c / mass s c) := by rw [h1, hr]
          _ = s e / mass s c := by field_simp
      · have h1 : t e = 0 := by
          by_contra h'
          exact hle (hg.2 ⟨he, h'⟩)
        have h2 : s e = 0 := by
          by_contra h'
          exact hle (hg'.2 ⟨he, h'⟩)
        rw [h1, h2, zero_div, zero_div]

/-- Every point is defined by coordinates with a given sum. -/
theorem exists_value_eq {x : X} (hx : x ∈ openCell c.dim c.cell) {M : ℝ} (hM : 0 < M) :
    ∃ t : FacePoset X → ℝ, 0 ≤ t ∧ IsChain (· ≤ ·) {e | t e ≠ 0} ∧ t c ≠ 0 ∧
      (∀ e, t e ≠ 0 → e ≤ c) ∧ mass t c = M ∧ value t c = x := by
  classical
  induction c using WellFoundedLT.induction generalizing x M with
  | ind c ih =>
    set v := cellInv c.dim c.cell x with hv
    have hvb : ‖v‖ < 1 := mem_ball_zero_iff.mp (cellInv_mem_ball _ hx)
    have hvx : RelCWComplex.map c.dim c.cell v = x :=
      map_cellInv _ (openCell_subset_closedCell _ _ hx)
    by_cases hv0 : v = 0
    · have h0 : ∀ e < c, (Pi.single c M : FacePoset X → ℝ) e = 0 := fun e he =>
        Pi.single_eq_of_ne he.ne _
      have hsupp : ∀ e, (Pi.single c M : FacePoset X → ℝ) e ≠ 0 → e = c := fun e he => by
        by_contra h'
        exact he (Pi.single_eq_of_ne h' _)
      have hnn : (0 : FacePoset X → ℝ) ≤ Pi.single c M := Pi.single_nonneg.mpr hM.le
      refine ⟨Pi.single c M, hnn, ?_, by simpa using hM.ne', fun e he => (hsupp e he).le, ?_, ?_⟩
      · exact (Set.subsingleton_of_forall_eq c hsupp).isChain
      · rw [mass, (massLT_eq_zero_iff hnn).mpr h0, zero_add, Pi.single_eq_same]
      · rw [value, coord_eq_zero h0, ← hv0, hvx]
    · have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      set u := ‖v‖⁻¹ • v with hu
      have hus : u ∈ sphere 0 1 := by
        rw [mem_sphere_zero_iff_norm, hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
      set y := RelCWComplex.map c.dim c.cell u with hy
      have hyc : y ∈ cellFrontier c.dim c.cell := mem_image_of_mem _ hus
      have hlt : carrier y < c := by
        refine lt_of_le_of_ne (mem_iff_carrier_le.mp ?_) fun h => ?_
        · exact c.closedCell_cell ▸ cellFrontier_subset_closedCell _ _ hyc
        · have h1 : y ∈ openCell c.dim c.cell := h ▸ mem_openCell_carrier y
          exact disjoint_left.mp (disjoint_skeletonLT_openCell (C := (univ : Set X)) le_rfl)
            (cellFrontier_subset_skeletonLT _ _ hyc) h1
      obtain ⟨t, ht, htc, htne, htle, htm, htv⟩ := ih (carrier y) hlt (mem_openCell_carrier y)
        (mul_pos hr hM)
      set s : FacePoset X → ℝ := Function.update t c ((1 - ‖v‖) * M) with hs
      have hsc : s c = (1 - ‖v‖) * M := Function.update_self ..
      have hsne {e} (he : e ≠ c) : s e = t e := Function.update_of_ne he ..
      have hpos : 0 < (1 - ‖v‖) * M := mul_pos (sub_pos.mpr hvb) hM
      have hs0 : 0 ≤ s := fun e => by
        by_cases he : e = c
        · rw [he, hsc]; exact hpos.le
        · rw [hsne he]; exact ht e
      have hssupp (e) (he : s e ≠ 0) (hec : e ≠ c) : t e ≠ 0 := by rwa [hsne hec] at he
      have hsle : ∀ e, s e ≠ 0 → e ≤ c := fun e he => by
        by_cases hec : e = c
        · exact hec.le
        · exact (htle e (hssupp e he hec)).trans hlt.le
      have hg : IsGreatest {e | e < c ∧ s e ≠ 0} (carrier y) :=
        ⟨⟨hlt, by rwa [hsne hlt.ne]⟩, fun e he => htle e (hssupp e he.2 he.1.ne)⟩
      have hmLT : massLT s c = ‖v‖ * M := by
        rw [massLT_eq_mass hlt fun e he he' => hg.2 ⟨he, he'⟩, ← htm]
        exact mass_congr fun e he => hsne (he.trans_lt hlt).ne
      have hm : mass s c = M := by
        rw [mass, hmLT, hsc]
        ring
      refine ⟨s, hs0, ?_, by rw [hsc]; exact hpos.ne', hsle, hm, ?_⟩
      · intro e he e' he' hne
        by_cases hec : e = c
        · exact Or.inr (hec ▸ hsle e' he')
        by_cases hec' : e' = c
        · exact Or.inl (hec' ▸ hsle e he)
        exact htc (hssupp e he hec) (hssupp e' he' hec') hne
      · have h1 : value s (carrier y) = y := by
          exact (value_congr fun e he => hsne (he.trans_lt hlt).ne).trans htv
        rw [value, coord_of_isGreatest hg, h1, hm, hmLT, hy,
          cellInv_map _ (sphere_subset_closedBall hus), hu, mul_div_cancel_right₀ _ hM.ne',
          smul_smul, mul_inv_cancel₀ hr.ne', one_smul, hvx]

/-! ### The homeomorphism -/

omit [T2Space X] [IsRegularCW (univ : Set X)] in
theorem exists_isGreatest_support (x : (orderComplex (FacePoset X)).Realization) :
    ∃ c, IsGreatest {e | x.1 e ≠ 0} c := by
  obtain ⟨hne, hc⟩ := mem_orderComplex_iff.mp (support_mem _ x)
  obtain ⟨c, hcm⟩ := x.1.support.exists_maximal hne
  refine ⟨c, Finsupp.mem_support_iff.mp hcm.1, fun e he => ?_⟩
  have he' : e ∈ x.1.support := Finsupp.mem_support_iff.mpr he
  exact (hc.total he' hcm.1).elim id fun h => hcm.2 he' h

/-- The largest closed cell with a nonzero coordinate. -/
def top (x : (orderComplex (FacePoset X)).Realization) : FacePoset X :=
  (exists_isGreatest_support x).choose

omit [T2Space X] [IsRegularCW (univ : Set X)] in
theorem isGreatest_top (x : (orderComplex (FacePoset X)).Realization) :
    IsGreatest {e | x.1 e ≠ 0} (top x) := (exists_isGreatest_support x).choose_spec

omit [T2Space X] [IsRegularCW (univ : Set X)] in
theorem isChain_support (x : (orderComplex (FacePoset X)).Realization) :
    IsChain (· ≤ ·) {e | x.1 e ≠ 0} :=
  (mem_orderComplex_iff.mp (support_mem _ x)).2.mono fun _ he => Finsupp.mem_support_iff.mpr he

omit [IsRegularCW (univ : Set X)] in
theorem mass_eq_one (x : (orderComplex (FacePoset X)).Realization)
    (h : ∀ e, x.1 e ≠ 0 → e ≤ c) : mass x.1 c = 1 := by
  rw [mass_eq_sum, ← Realization.sum_eq_one _ x, Finsupp.sum]
  refine (Finset.sum_subset (fun e he => ?_) fun e _ he => Finsupp.notMem_support_iff.mp he).symm
  simpa using h e (Finsupp.mem_support_iff.mp he)

/-- The point of a regular CW complex with the given barycentric coordinates. -/
def realizationMap (x : (orderComplex (FacePoset X)).Realization) : X := value x.1 (top x)

omit [IsRegularCW (univ : Set X)] in
theorem realizationMap_mem_openCell (x : (orderComplex (FacePoset X)).Realization) :
    realizationMap x ∈ openCell (top x).dim (top x).cell :=
  value_mem_openCell (Realization.nonneg _ x) (isGreatest_top x).1

omit [IsRegularCW (univ : Set X)] in
theorem realizationMap_eq (x : (orderComplex (FacePoset X)).Realization)
    (h : ∀ e, x.1 e ≠ 0 → e ≤ c) : realizationMap x = value x.1 c :=
  (value_eq_of_isGreatest (Realization.nonneg _ x)
    ⟨⟨h _ (isGreatest_top x).1, (isGreatest_top x).1⟩, fun _ he => (isGreatest_top x).2 he.2⟩).symm

/-- The closed cell `F` is the union of the simplices with vertices below `F`. -/
theorem realizationMap_mem_iff (x : (orderComplex (FacePoset X)).Realization) (F : FacePoset X) :
    realizationMap x ∈ F.1 ↔ ∀ e, x.1 e ≠ 0 → e ≤ F := by
  rw [mem_iff_carrier_le, carrier_eq_of_mem (realizationMap_mem_openCell x)]
  exact ⟨fun h e he => ((isGreatest_top x).2 he).trans h, fun h => h _ (isGreatest_top x).1⟩

theorem continuous_realizationMap :
    Continuous (realizationMap : (orderComplex (FacePoset X)).Realization → X) := by
  refine continuous_iff_faceInclusion.mpr fun σ => ?_
  obtain ⟨hne, hσ⟩ := mem_orderComplex_iff.mp σ.2
  obtain ⟨c, hcm⟩ := σ.1.exists_maximal hne
  have hle : ∀ e ∈ σ.1, e ≤ c := fun e he =>
    (hσ.total he hcm.1).elim id fun h => hcm.2 he h
  have hsupp (p : StandardSimplex σ.1) : {e | p.1 e ≠ 0} ⊆ (σ.1 : Set (FacePoset X)) :=
    fun e he => StandardSimplex.support_subset p (Finsupp.mem_support_iff.mpr he)
  have h1 : realizationMap ∘ faceInclusion _ σ = fun p : StandardSimplex σ.1 => value p.1 c := by
    funext p
    have h2 := realizationMap_eq (c := c) (faceInclusion _ σ p) fun e he => by
      rw [faceInclusion_val] at he
      exact hle e (hsupp p he)
    rwa [faceInclusion_val] at h2
  rw [h1]
  refine (continuousOn_value hσ c).comp_continuous (f := fun p : StandardSimplex σ.1 =>
    (p.1 : FacePoset X → ℝ)) continuous_induced_dom fun p => ?_
  refine ⟨StandardSimplex.nonneg p, hsupp p, ?_⟩
  have h3 := (isGreatest_top (faceInclusion _ σ p)).1
  rw [mem_ofPred_eq, faceInclusion_val] at h3
  exact ⟨_, hle _ (hsupp p h3), h3⟩

theorem realizationMap_injective :
    Function.Injective (realizationMap : (orderComplex (FacePoset X)).Realization → X) := by
  intro x y h
  obtain ⟨h1, h2⟩ := eq_of_value_eq (Realization.nonneg _ x) (Realization.nonneg _ y)
    (isChain_support x) (isChain_support y) (isGreatest_top x).1 (isGreatest_top y).1 h
  have hy : ∀ e, y.1 e ≠ 0 → e ≤ top x := fun e he => h1 ▸ (isGreatest_top y).2 he
  refine Subtype.ext (Finsupp.ext fun e => ?_)
  by_cases he : e ≤ top x
  · have := h2 e he
    rwa [mass_eq_one x fun e he => (isGreatest_top x).2 he, mass_eq_one y hy, div_one,
      div_one] at this
  · rw [not_ne_iff.mp fun h => he ((isGreatest_top x).2 h), not_ne_iff.mp fun h => he (hy e h)]

theorem realizationMap_surjective :
    Function.Surjective (realizationMap : (orderComplex (FacePoset X)).Realization → X) := by
  intro x
  obtain ⟨t, ht, htc, htne, htle, htm, htv⟩ := exists_value_eq (mem_openCell_carrier x) one_pos
  have hfin : {e | t e ≠ 0}.Finite := (carrier x).finite_Iic.subset htle
  let f : FacePoset X →₀ ℝ := Finsupp.ofSupportFinite t hfin
  have hsum : f.sum (fun _ r => r) = 1 := by
    rw [← htm, mass_eq_sum, Finsupp.sum]
    refine Finset.sum_subset (fun e he => ?_) fun e _ he => Finsupp.notMem_support_iff.mp he
    simpa using htle e (Finsupp.mem_support_iff.mp he)
  have hmem : f.support ∈ orderComplex (FacePoset X) :=
    mem_orderComplex_iff.mpr ⟨⟨_, Finsupp.mem_support_iff.mpr htne⟩,
      htc.mono fun e he => Finsupp.mem_support_iff.mp he⟩
  refine ⟨⟨f, TauCeti.mem_standardGeometricComplex_space_iff.mpr ⟨ht, hsum, hmem⟩⟩, ?_⟩
  rw [realizationMap_eq (c := carrier x) _ htle]
  exact htv

theorem isClosedMap_realizationMap :
    IsClosedMap (realizationMap : (orderComplex (FacePoset X)).Realization → X) := by
  intro A hA
  refine (CWComplex.closed (univ : Set X) _ (subset_univ _)).mpr fun n i => ?_
  let c : FacePoset X := mk i
  let B : Set (orderComplex (FacePoset X)).Realization :=
    ⋃ σ ∈ {σ : TauCeti.SetLike.Face (orderComplex (FacePoset X)) | σ.1 ⊆ c.finite_Iic.toFinset},
      range (faceInclusion _ σ)
  have hB : IsCompact B := by
    refine Set.Finite.isCompact_biUnion ?_ fun σ _ => isCompact_range (continuous_faceInclusion _ σ)
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    refine (Finset.finite_toSet c.finite_Iic.toFinset.powerset).subset ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr hσ)
  have hBA : realizationMap '' A ∩ closedCell n i = realizationMap '' (A ∩ B) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      refine ⟨x, ⟨hx, mem_biUnion (x := AbstractSimplicialComplex.carrier _ x) ?_ ?_⟩, rfl⟩
      · intro e he
        rw [carrier_val] at he
        simpa using (realizationMap_mem_iff x c).mp hy e (Finsupp.mem_support_iff.mp he)
      · exact ⟨⟨x.1, mem_convexHull_carrier _ x⟩, Subtype.ext (faceInclusion_val _ _ _)⟩
    · rintro ⟨x, ⟨hx, hxB⟩, rfl⟩
      refine ⟨mem_image_of_mem _ hx, (realizationMap_mem_iff x c).mpr fun e he => ?_⟩
      obtain ⟨σ, hσ, p, rfl⟩ := mem_iUnion₂.mp hxB
      rw [faceInclusion_val] at he
      simpa using hσ (StandardSimplex.support_subset p (Finsupp.mem_support_iff.mpr he))
  rw [hBA]
  exact ((hB.inter_left hA).image continuous_realizationMap).isClosed

variable (X) in
/-- **A regular CW complex is homeomorphic to the order complex of its face poset.** -/
def realizationHomeomorph : (orderComplex (FacePoset X)).Realization ≃ₜ X :=
  (Equiv.ofBijective _
    ⟨realizationMap_injective, realizationMap_surjective⟩).toHomeomorphOfContinuousClosed
      continuous_realizationMap isClosedMap_realizationMap

theorem realizationHomeomorph_apply (x : (orderComplex (FacePoset X)).Realization) :
    realizationHomeomorph X x = realizationMap x := rfl

/-- A closed cell `F` is the union of the simplices whose vertices are contained in `F`. -/
theorem realizationHomeomorph_mem_iff (x : (orderComplex (FacePoset X)).Realization)
    (F : FacePoset X) : realizationHomeomorph X x ∈ F.1 ↔ ∀ e, x.1 e ≠ 0 → e ≤ F :=
  realizationMap_mem_iff x F

/-- The vertex `F` of the order complex is sent to the centre of the cell. -/
theorem realizationHomeomorph_vertex (F : FacePoset X) :
    realizationHomeomorph X (vertex _ F) = RelCWComplex.map F.dim F.cell 0 := by
  classical
  have h (e) (he : (vertex (orderComplex (FacePoset X)) F).1 e ≠ 0) : e = F := by
    by_contra h'
    rw [vertex_val, Finsupp.single_apply, ite_eq_right (Ne.symm h')] at he
    exact he rfl
  rw [realizationHomeomorph_apply, realizationMap_eq (c := F) _ fun e he => (h e he).le, value,
    coord_eq_zero fun e he => not_ne_iff.mp fun h' => he.ne (h e h')]

end TopComb.CW.FacePoset
