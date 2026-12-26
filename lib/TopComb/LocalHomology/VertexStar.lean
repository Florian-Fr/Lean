module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
public import TopComb.Nerve.Polyhedron

/-!
# The star of a vertex in coordinates

Let `K` be a simplicial complex on a finite set `ι`. Its polyhedron `TopComb.Nerve.Poly K` is
homeomorphic to the subspace `TopComb.LocalHomology.coordSpace K` of `ι → ℝ` of the barycentric
coordinates. This file describes the star of a vertex `v` in these coordinates.

* `TopComb.LocalHomology.polyHomeomorphCoordSpace`: the homeomorphism.
* `TopComb.LocalHomology.starHomeomorph`: the points `x` with `0 < x v < 1` form a space that is
  homeomorphic to `|link K v| × ℝ`. A point of the link and a real number `r` correspond to the
  point of the segment to `v` that divides it in the ratio `exp r`.
* `TopComb.LocalHomology.contractibleSpace_openStar`: the open star `{x | 0 < x v}` is contractible.
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex

namespace TopComb.LocalHomology

variable {ι : Type*} [Fintype ι]

/-- The set of the coordinates of a point that are not zero. -/
def carrier (f : ι → ℝ) : Finset ι :=
  haveI := Classical.decPred fun v => f v ≠ 0
  Finset.univ.filter fun v => f v ≠ 0

@[simp]
theorem mem_carrier {f : ι → ℝ} {v : ι} : v ∈ carrier f ↔ f v ≠ 0 := by simp [carrier]

theorem carrier_coe (x : ι →₀ ℝ) : carrier (x : ι → ℝ) = x.support := by
  ext v
  simp

/-- The polyhedron of `K` in barycentric coordinates. -/
def coordSpace (K : PreAbstractSimplicialComplex ι) : Set (ι → ℝ) :=
  {f | (∀ v, 0 ≤ f v) ∧ ∑ v, f v = 1 ∧ carrier f ∈ K}

variable {K : PreAbstractSimplicialComplex ι}

theorem range_poly_coe :
    range (fun x : Nerve.Poly K => (x.1.1 : ι → ℝ)) = coordSpace K := by
  classical
  ext f
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun v => AbstractSimplicialComplex.Realization.nonneg _ x.1 v, ?_, ?_⟩
    · have := AbstractSimplicialComplex.Realization.sum_eq_one _ x.1
      rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
    · rw [carrier_coe]
      exact x.2
  · rintro ⟨h0, h1, h2⟩
    let y : ι →₀ ℝ := Finsupp.equivFunOnFinite.symm f
    have hy : y.support = carrier f := by
      ext v
      simp [y]
    refine ⟨⟨⟨y, ?_⟩, ?_⟩, rfl⟩
    · refine AbstractSimplicialComplex.mem_realization_iff.mpr ⟨carrier f,
        AbstractSimplicialComplex.mem_top_iff.mpr (K.isRelLowerSet_faces h2).1, ?_⟩
      rw [Finset.coe_image]
      refine _root_.AbstractSimplicialComplex.mem_standardSimplex_iff.mpr ⟨h0, ?_, hy.subset⟩
      rwa [Finsupp.sum_fintype _ _ fun _ => rfl]
    · change y.support ∈ K
      rwa [hy]

theorem isEmbedding_poly_coe : IsEmbedding fun x : Nerve.Poly K => (x.1.1 : ι → ℝ) :=
  ((⊤ : AbstractSimplicialComplex ι).isClosedEmbedding_realization_coe
    (Set.toFinite _)).isEmbedding.comp IsEmbedding.subtypeVal

variable (K) in
/-- The polyhedron of a finite complex is homeomorphic to the space of the barycentric
coordinates. -/
def polyHomeomorphCoordSpace : Nerve.Poly K ≃ₜ coordSpace K :=
  isEmbedding_poly_coe.toHomeomorph.trans (Homeomorph.setCongr range_poly_coe)

@[simp]
theorem polyHomeomorphCoordSpace_coe (x : Nerve.Poly K) :
    (polyHomeomorphCoordSpace K x : ι → ℝ) = x.1.1 := rfl

theorem carrier_polyHomeomorphCoordSpace (x : Nerve.Poly K) :
    carrier (polyHomeomorphCoordSpace K x : ι → ℝ) = x.1.1.support := carrier_coe _

theorem carrier_nonempty (x : coordSpace K) : (carrier x.1).Nonempty :=
  (K.isRelLowerSet_faces x.2.2.2).1

theorem coord_le_one (x : coordSpace K) (v : ι) : x.1 v ≤ 1 :=
  (Finset.single_le_sum (f := x.1) (fun w _ => x.2.1 w) (Finset.mem_univ v)).trans_eq x.2.2.1

variable [DecidableEq ι]

/-- A coordinate is equal to `1` if and only if the point is the vertex. -/
theorem eq_one_iff (x : coordSpace K) (v : ι) : x.1 v = 1 ↔ x.1 = Pi.single v 1 := by
  refine ⟨fun h => funext fun w => ?_, fun h => by rw [h, Pi.single_eq_same]⟩
  rcases eq_or_ne w v with rfl | hw
  · rw [h, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hw]
    have h1 := Finset.add_sum_erase Finset.univ x.1 (Finset.mem_univ v)
    rw [x.2.2.1, h, add_eq_left] at h1
    exact (Finset.sum_eq_zero_iff_of_nonneg fun w _ => x.2.1 w).mp h1 w
      (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)

theorem lt_one_iff (x : coordSpace K) (v : ι) : x.1 v < 1 ↔ carrier x.1 ≠ {v} := by
  rw [lt_iff_le_and_ne, and_iff_right (coord_le_one x v), ne_eq, eq_one_iff, not_iff_not]
  constructor
  · intro h
    ext w
    rw [mem_carrier, h, Finset.mem_singleton]
    by_cases hw : w = v <;> simp [hw]
  · intro h
    refine (eq_one_iff x v).mp ?_
    have h1 : ∑ w ∈ {v}, x.1 w = ∑ w, x.1 w :=
      Finset.sum_subset (Finset.subset_univ _) fun w _ hw => by
        rw [← h, mem_carrier, not_not] at hw
        exact hw
    rwa [Finset.sum_singleton, x.2.2.1] at h1

variable {v : ι}

theorem coord_eq_zero_of_link (y : coordSpace (link K {v})) : y.1 v = 0 := by
  by_contra h
  exact Finset.disjoint_singleton_right.mp (mem_link.mp y.2.2.2).2.1 (mem_carrier.mpr h)

/-- The point that divides the segment from `y` to the vertex `v` in the ratio `s`. -/
def rayPoint (v : ι) (y : ι → ℝ) (s : ℝ) : ι → ℝ :=
  fun w => (y w + if w = v then s else 0) / (1 + s)

theorem carrier_rayPoint (y : coordSpace (link K {v})) {s : ℝ} (hs : 0 < s) :
    carrier (rayPoint v y.1 s) = insert v (carrier y.1) := by
  ext w
  have h1 : (1 + s) ≠ 0 := by positivity
  rw [mem_carrier, Finset.mem_insert, mem_carrier, rayPoint, ne_eq, div_eq_zero_iff,
    or_iff_left h1]
  by_cases hw : w = v
  · subst hw
    simp [coord_eq_zero_of_link y, hs.ne']
  · simp [hw]

theorem rayPoint_mem (y : coordSpace (link K {v})) {s : ℝ} (hs : 0 < s) :
    rayPoint v y.1 s ∈ coordSpace K := by
  have h1 : 0 < 1 + s := by positivity
  refine ⟨fun w => div_nonneg (add_nonneg (y.2.1 w) ?_) h1.le, ?_, ?_⟩
  · split_ifs <;> simp [hs.le]
  · simp only [rayPoint]
    rw [← Finset.sum_div, Finset.sum_add_distrib, y.2.2.1, Finset.sum_ite_eq' Finset.univ v,
      ite_eq_left (Finset.mem_univ v), div_self h1.ne']
  · rw [carrier_rayPoint y hs, Finset.insert_eq, Finset.union_comm]
    exact (mem_link.mp y.2.2.2).2.2

theorem rayPoint_self (y : coordSpace (link K {v})) (s : ℝ) :
    rayPoint v y.1 s v = s / (1 + s) := by
  simp [rayPoint, coord_eq_zero_of_link y]

/-- The projection of a point of the star of `v` from `v` to the link. -/
def linkPoint (v : ι) (x : ι → ℝ) : ι → ℝ := fun w => if w = v then 0 else x w / (1 - x v)

theorem carrier_linkPoint {x : coordSpace K} (h : x.1 v < 1) :
    carrier (linkPoint v x.1) = (carrier x.1).erase v := by
  ext w
  have : 1 - x.1 v ≠ 0 := (sub_pos.mpr h).ne'
  by_cases hw : w = v <;> simp [linkPoint, hw, this]

theorem linkPoint_mem {x : coordSpace K} (h0 : 0 < x.1 v) (h1 : x.1 v < 1) :
    linkPoint v x.1 ∈ coordSpace (link K {v}) := by
  have h2 := sub_pos.mpr h1
  refine ⟨fun w => ?_, ?_, ?_⟩
  · unfold linkPoint
    split_ifs
    · exact le_rfl
    · exact div_nonneg (x.2.1 w) h2.le
  · have h3 := Finset.add_sum_erase Finset.univ (linkPoint v x.1) (Finset.mem_univ v)
    have hsum : ∑ w ∈ Finset.univ.erase v, linkPoint v x.1 w =
        ∑ w ∈ Finset.univ.erase v, x.1 w / (1 - x.1 v) :=
      Finset.sum_congr rfl fun w hw => ite_eq_right (Finset.ne_of_mem_erase hw)
    have hself : linkPoint v x.1 v = 0 := ite_eq_left rfl
    rw [← h3, hself, zero_add, hsum, ← Finset.sum_div, div_eq_one_iff_eq h2.ne', eq_sub_iff_add_eq',
      Finset.add_sum_erase _ _
      (Finset.mem_univ v), x.2.2.1]
  · rw [carrier_linkPoint h1]
    have hv : v ∈ carrier x.1 := mem_carrier.mpr h0.ne'
    refine mem_link_nonempty.mpr ⟨?_, by simp, ?_⟩
    · rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.erase_eq_empty_iff, not_or]
      exact ⟨(carrier_nonempty x).ne_empty, (lt_one_iff x v).mp h1⟩
    · rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hv]
      exact x.2.2.2

variable (K v) in
/-- **The punctured star of a vertex.** The points with `0 < x v < 1` form a space homeomorphic to
`|link K v| × ℝ`. -/
def starHomeomorph : coordSpace (link K {v}) × ℝ ≃ₜ
    {x : coordSpace K // 0 < x.1 v ∧ x.1 v < 1} where
  toFun p := ⟨⟨rayPoint v p.1.1 (Real.exp p.2), rayPoint_mem p.1 (Real.exp_pos _)⟩, by
    have h := Real.exp_pos p.2
    change 0 < rayPoint v p.1.1 (Real.exp p.2) v ∧ rayPoint v p.1.1 (Real.exp p.2) v < 1
    rw [rayPoint_self, div_lt_one (by positivity)]
    exact ⟨by positivity, by linarith⟩⟩
  invFun x := (⟨linkPoint v x.1.1, linkPoint_mem x.2.1 x.2.2⟩,
    Real.log (x.1.1 v / (1 - x.1.1 v)))
  left_inv := by
    rintro ⟨y, r⟩
    have h := Real.exp_pos r
    have h1 : 1 + Real.exp r ≠ 0 := by positivity
    have h2 : 1 - Real.exp r / (1 + Real.exp r) = 1 / (1 + Real.exp r) := by
      field_simp
      ring
    refine Prod.ext (Subtype.ext (funext fun w => ?_)) ?_
    · change linkPoint v (rayPoint v y.1 (Real.exp r)) w = y.1 w
      by_cases hw : w = v
      · rw [linkPoint, ite_eq_left hw, hw, coord_eq_zero_of_link y]
      · rw [linkPoint, ite_eq_right hw, rayPoint_self, h2, rayPoint, ite_eq_right hw, add_zero]
        field_simp
    · change Real.log (rayPoint v y.1 (Real.exp r) v / (1 - rayPoint v y.1 (Real.exp r) v)) = r
      rw [rayPoint_self, h2]
      have : Real.exp r / (1 + Real.exp r) / (1 / (1 + Real.exp r)) = Real.exp r := by field_simp
      rw [this, Real.log_exp]
  right_inv := by
    rintro ⟨x, h0, h1⟩
    have h2 := sub_pos.mpr h1
    refine Subtype.ext (Subtype.ext (funext fun w => ?_))
    change rayPoint v (linkPoint v x.1) (Real.exp (Real.log (x.1 v / (1 - x.1 v)))) w = x.1 w
    rw [Real.exp_log (div_pos h0 h2)]
    have h3 : 1 + x.1 v / (1 - x.1 v) = 1 / (1 - x.1 v) := by
      field_simp
      ring
    rw [rayPoint, h3]
    by_cases hw : w = v
    · subst hw
      rw [linkPoint, ite_eq_left rfl, ite_eq_left rfl, zero_add]
      field_simp
    · rw [linkPoint, ite_eq_right hw, ite_eq_right hw, add_zero]
      field_simp
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun w => ?_) _) _
    refine Continuous.div ?_ (by fun_prop) fun p => by positivity
    have : Continuous fun p : coordSpace (link K {v}) × ℝ => p.1.1 w :=
      (continuous_apply w).comp (continuous_subtype_val.comp continuous_fst)
    refine this.add ?_
    split_ifs <;> fun_prop
  continuous_invFun := by
    have h (w : ι) : Continuous fun x : {x : coordSpace K // 0 < x.1 v ∧ x.1 v < 1} => x.1.1 w :=
      (continuous_apply w).comp (continuous_subtype_val.comp continuous_subtype_val)
    have h1 (x : {x : coordSpace K // 0 < x.1 v ∧ x.1 v < 1}) : 1 - x.1.1 v ≠ 0 :=
      (sub_pos.mpr x.2.2).ne'
    refine Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun w => ?_) _) ?_
    · change Continuous fun x : {x : coordSpace K // 0 < x.1 v ∧ x.1 v < 1} =>
        if w = v then 0 else x.1.1 w / (1 - x.1.1 v)
      split_ifs
      · exact continuous_const
      · exact (h w).div (continuous_const.sub (h v)) h1
    · exact ((h v).div (continuous_const.sub (h v)) h1).log fun x =>
        (div_pos x.2.1 (sub_pos.mpr x.2.2)).ne'

theorem carrier_starHomeomorph (p : coordSpace (link K {v}) × ℝ) :
    carrier (starHomeomorph K v p).1.1 = insert v (carrier p.1.1) :=
  carrier_rayPoint p.1 (Real.exp_pos _)

variable (K v) in
/-- The inclusion of `|link K v| × ℝ` as the punctured open star of `v` is an open embedding. -/
theorem isOpenEmbedding_starHomeomorph :
    IsOpenEmbedding fun p : coordSpace (link K {v}) × ℝ => (starHomeomorph K v p).1 := by
  refine (IsOpen.isOpenEmbedding_subtypeVal (s := {x : coordSpace K | 0 < x.1 v ∧ x.1 v < 1})
    ?_).comp (starHomeomorph K v).isOpenEmbedding
  have h : Continuous fun x : coordSpace K => x.1 v :=
    (continuous_apply v).comp continuous_subtype_val
  exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

/-- The vertex `v` as a point of the polyhedron. -/
def vertexPoint (hv : {v} ∈ K) : coordSpace K :=
  ⟨Pi.single v 1, fun w => by by_cases h : w = v <;> simp [h], by simp, by
    have : carrier (Pi.single v (1 : ℝ) : ι → ℝ) = {v} := by
      ext w
      by_cases h : w = v <;> simp [h]
    rwa [this]⟩

omit [DecidableEq ι] in
theorem singleton_mem_of_coord_pos {x : coordSpace K} (h : 0 < x.1 v) : {v} ∈ K :=
  (K.isRelLowerSet_faces x.2.2.2).2 (Finset.singleton_subset_iff.mpr (mem_carrier.mpr h.ne'))
    (Finset.singleton_nonempty v)

/-- **The open star of a vertex is contractible.** -/
theorem contractibleSpace_openStar (hv : {v} ∈ K) :
    ContractibleSpace {x : coordSpace K // 0 < x.1 v} := by
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨⟨vertexPoint hv, by simp [vertexPoint]⟩, ⟨?_⟩⟩
  have key (t : unitInterval) (x : {x : coordSpace K // 0 < x.1 v}) :
      0 < (1 - (t : ℝ)) * x.1.1 v + t := by
    have h0 := t.2.1
    have h1 := t.2.2
    have hx := x.2
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      linarith
    · nlinarith
  have hmem (t : unitInterval) (x : {x : coordSpace K // 0 < x.1 v}) :
      (fun w => (1 - (t : ℝ)) * x.1.1 w + if w = v then (t : ℝ) else 0) ∈ coordSpace K := by
    refine ⟨fun w => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (x.1.2.1 w)) ?_, ?_, ?_⟩
    · split_ifs
      exacts [t.2.1, le_rfl]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, x.1.2.2.1, Finset.sum_ite_eq' Finset.univ v,
        ite_eq_left (Finset.mem_univ v)]
      ring
    · refine (K.isRelLowerSet_faces x.1.2.2.2).2 (fun w hw => ?_) ⟨v, ?_⟩
      · rw [mem_carrier] at hw ⊢
        rintro h
        by_cases hwv : w = v
        · exact x.2.ne' (hwv ▸ h)
        · rw [h, ite_eq_right hwv] at hw
          simp at hw
      · rw [mem_carrier]
        simpa using (key t x).ne'
  exact
    { toFun := fun q => ⟨⟨_, hmem q.1 q.2⟩, by simpa using key q.1 q.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun w => ?_) _) _
        have h1 : Continuous fun q : unitInterval × {x : coordSpace K // 0 < x.1 v} => q.2.1.1 w :=
          (continuous_apply w).comp (continuous_subtype_val.comp
            (continuous_subtype_val.comp continuous_snd))
        have h2 : Continuous fun q : unitInterval × {x : coordSpace K // 0 < x.1 v} =>
          (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
        refine ((continuous_const.sub h2).mul h1).add ?_
        split_ifs
        exacts [h2, continuous_const]
      map_zero_left := fun x => by
        refine Subtype.ext (Subtype.ext (funext fun w => ?_))
        simp
      map_one_left := fun x => by
        refine Subtype.ext (Subtype.ext (funext fun w => ?_))
        simp [vertexPoint, Pi.single_apply] }

end TopComb.LocalHomology
