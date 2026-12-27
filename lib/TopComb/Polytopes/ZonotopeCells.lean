module

public import TopComb.OrientedMatroid.VectorConfigurations
public import TopComb.OrientedMatroid.FacePoset
public import TopComb.Polytope.Image
public import TopComb.Polytopes.Facets
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-!
# The faces of a centered zonotope and the covectors of its vectors

For a finite family `v` of vectors in a real vector space, a center `z` and a sign vector `X`, the
*cell* `zonotopeCell v z X` consists of the points `z + ∑ i, c i • v i` with coefficients between
`-1` and `1` such that `c i = X i` where `X i` is not zero. The cell of `X = 0` is the zonotope with
the center `z`. The cells are defined for all sign vectors, so they also describe the tiles of
zonotopal tilings.

* `Polytopes.zonotopeCell_eq_add`: the cell is the sum of the point `z + ∑ i, X i • v i` and of the
  segments `[-v i, v i]` with `X i = 0`.
* `Polytopes.setOf_isMaxOn_zonotopeCell`: the points of the zonotope at which a linear form `φ` is
  largest form the cell of the signs of the numbers `φ (v i)`.
* `Polytopes.isFace_zonotope_iff`: the nonempty faces of the zonotope are the cells of the covectors
  of `v`.
* `Polytopes.zonotopeFaceOrderIso`: **the nonempty faces of a zonotope, ordered by inclusion,
  correspond to the covectors of its vectors with the opposite of the conformal order.**
* `Polytopes.affineDim_zonotopeCell`: the dimension of a cell is the rank of the vectors `v i` with
  `X i = 0`.
* `Polytopes.isFacet_zonotope_iff`, `Polytopes.mem_extremePoints_zonotope_iff`,
  `Polytopes.isEdge_zonotope_iff`: the facets belong to the cocircuits, the vertices to the maximal
  covectors, and the edges to the covectors whose zeros have rank one.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 7.3.
-/

@[expose] public section

open Set Module Convex
open scoped TopComb.SignVector Pointwise

namespace TopComb.Polytopes

section Algebra

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

/-- **The cell of a sign vector** in the zonotope with the center `z`: the points
`z + ∑ i, c i • v i` with coefficients between `-1` and `1`, such that `c i = X i` where `X i` is
not zero. For `X = 0` it is the zonotope itself. -/
def zonotopeCell (v : ι → E) (z : E) (X : ι → SignType) : Set E :=
  {x | ∃ c : ι → ℝ, (∀ i, -1 ≤ c i ∧ c i ≤ 1) ∧ (∀ i, X i ≠ 0 → c i = X i) ∧
    x = z + ∑ i, c i • v i}

/-- The sign vector of the values of a linear form on a family of vectors. -/
noncomputable def signsOf (v : ι → E) (φ : E →ₗ[ℝ] ℝ) : ι → SignType :=
  fun i => SignType.sign (φ (v i))

variable {v : ι → E} {z : E} {X Y : ι → SignType} {φ ψ : E →ₗ[ℝ] ℝ}

omit [Fintype ι] in
theorem signsOf_mem_covectors [Finite ι] (v : ι → E) (φ : E →ₗ[ℝ] ℝ) :
    signsOf v φ ∈ (OrientedMatroid.ofVectors ℝ v).covectors := ⟨φ, fun _ => rfl⟩

omit [Fintype ι] in
theorem exists_signsOf_eq [Finite ι] (hX : X ∈ (OrientedMatroid.ofVectors ℝ v).covectors) :
    ∃ φ : E →ₗ[ℝ] ℝ, signsOf v φ = X := hX.imp fun _ h => funext h

theorem coe_signType_mem (s : SignType) : -1 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1 := by
  rcases SignType.trichotomy s with rfl | rfl | rfl <;> norm_num

/-- The zonotope is the cell of the sign vector zero. -/
theorem zonotopeCell_zero (v : ι → E) (z : E) :
    zonotopeCell v z 0 = {x | ∃ c : ι → ℝ, (∀ i, -1 ≤ c i ∧ c i ≤ 1) ∧ x = z + ∑ i, c i • v i} := by
  ext x
  exact ⟨fun ⟨c, hc, _, h⟩ => ⟨c, hc, h⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, fun i hi => absurd rfl hi, h⟩⟩

/-- The center of a cell. -/
theorem center_mem_zonotopeCell (v : ι → E) (z : E) (X : ι → SignType) :
    z + ∑ i, (X i : ℝ) • v i ∈ zonotopeCell v z X :=
  ⟨fun i => X i, fun _ => coe_signType_mem _, fun _ _ => rfl, rfl⟩

theorem zonotopeCell_nonempty (v : ι → E) (z : E) (X : ι → SignType) :
    (zonotopeCell v z X).Nonempty := ⟨_, center_mem_zonotopeCell v z X⟩

/-- A larger sign vector has a smaller cell. -/
theorem zonotopeCell_anti (v : ι → E) (z : E) (h : X ≤ₛ Y) :
    zonotopeCell v z Y ⊆ zonotopeCell v z X := by
  rintro _ ⟨c, hc, hcY, rfl⟩
  exact ⟨c, hc, fun i hi => (hcY i (h i hi ▸ hi)).trans (by rw [h i hi]), rfl⟩

theorem zonotopeCell_subset_zonotope (v : ι → E) (z : E) (X : ι → SignType) :
    zonotopeCell v z X ⊆ zonotopeCell v z 0 := zonotopeCell_anti v z (SignVector.zero_conforms X)

/-- A cell is centrally symmetric with respect to its center. -/
theorem sub_mem_zonotopeCell {x : E} (hx : x ∈ zonotopeCell v z X) :
    (2 : ℝ) • (z + ∑ i, (X i : ℝ) • v i) - x ∈ zonotopeCell v z X := by
  obtain ⟨c, hc, hcX, rfl⟩ := hx
  refine ⟨fun i => 2 * X i - c i, fun i => ?_, fun i hi => ?_, ?_⟩
  · by_cases hi : X i = 0
    · have := hc i
      simp only [hi, SignType.coe_zero, mul_zero, zero_sub]
      constructor <;> linarith
    · have := coe_signType_mem (X i)
      simp only [hcX i hi]
      constructor <;> linarith
  · simp only [hcX i hi]
    ring
  · simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
    module

theorem mem_segment_neg_iff {w x : E} :
    x ∈ segment ℝ (-w) w ↔ ∃ c : ℝ, (-1 ≤ c ∧ c ≤ 1) ∧ x = c • w := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨2 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by module⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨(c + 1) / 2, ⟨by linarith [hc.1], by linarith [hc.2]⟩, by module⟩

/-- **A cell as a sum**: the sum of a point, with one summand `± v i` for every nonzero sign, and of
the segments `[-v i, v i]` for the elements with the sign zero (G. M. Ziegler, *Lectures on
Polytopes*, Section 7.3). -/
theorem zonotopeCell_eq_add (v : ι → E) (z : E) (X : ι → SignType) :
    zonotopeCell v z X = {z + ∑ i with X i ≠ 0, (X i : ℝ) • v i} +
      ∑ i with X i = 0, segment ℝ (-v i) (v i) := by
  classical
  have hsum : ∀ c : ι → ℝ, ∑ i, c i • v i =
      ∑ i with X i ≠ 0, c i • v i + ∑ i with X i = 0, c i • v i := fun c => by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  ext x
  rw [singleton_add, mem_image]
  constructor
  · rintro ⟨c, hc, hcX, rfl⟩
    refine ⟨∑ i with X i = 0, c i • v i, (mem_finsetSum _ _ _).2 ⟨fun i => c i • v i,
      fun {i} _ => mem_segment_neg_iff.2 ⟨c i, hc i, rfl⟩, rfl⟩, ?_⟩
    rw [hsum c, add_assoc]
    congr 2
    exact Finset.sum_congr rfl fun i hi => by rw [hcX i (Finset.mem_filter.1 hi).2]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨g, hg, rfl⟩ := (mem_finsetSum _ _ _).1 hy
    have hg' : ∀ i, ∃ c : ℝ, X i = 0 → (-1 ≤ c ∧ c ≤ 1) ∧ g i = c • v i := fun i => by
      by_cases hi : X i = 0
      · obtain ⟨c, hc⟩ := mem_segment_neg_iff.1 (hg (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩))
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose c hc using hg'
    refine ⟨fun i => if X i = 0 then c i else X i, fun i => ?_, fun i hi => ite_eq_right hi, ?_⟩
    · dsimp only
      split_ifs with hi
      exacts [(hc i hi).1, coe_signType_mem _]
    · rw [hsum, add_assoc]
      congr 2
      · exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_filter.1 hi).2]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := (Finset.mem_filter.1 hi).2
        rw [ite_eq_left hi', (hc i hi').2]

/-- **Cells and the cube**: the cell of a sign vector is the image of the face of the cube with the
same signs. For covectors this face is the whole preimage in the cube, see
`mem_zonotopeCell_iff_of_mem_covectors`. -/
theorem zonotopeCell_eq_image (v : ι → E) (z : E) (X : ι → SignType) :
    zonotopeCell v z X = (fun c : ι → ℝ => z + ∑ i, c i • v i) ''
      {c | (∀ i, -1 ≤ c i ∧ c i ≤ 1) ∧ ∀ i, X i ≠ 0 → c i = X i} := by
  ext x
  exact ⟨fun ⟨c, hc, hcX, h⟩ => ⟨c, ⟨hc, hcX⟩, h.symm⟩, fun ⟨c, hc, h⟩ => ⟨c, hc.1, hc.2, h.symm⟩⟩

/-! ### Linear forms on a zonotope -/

private theorem mul_le_abs_aux {c a : ℝ} (hc : -1 ≤ c ∧ c ≤ 1) : c * a ≤ |a| :=
  (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg a) (abs_le.2 hc))

private theorem mul_eq_abs_iff_aux {c a : ℝ} : c * a = |a| ↔ a ≠ 0 → c = SignType.sign a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [abs_of_neg h, sign_neg h, SignType.coe_neg_one]
    exact ⟨fun h' _ => mul_right_cancel₀ h.ne (h'.trans (neg_one_mul a).symm),
      fun h' => by rw [h' h.ne, neg_one_mul]⟩
  · simp
  · rw [abs_of_pos h, sign_pos h, SignType.coe_one]
    exact ⟨fun h' _ => mul_right_cancel₀ h.ne' (h'.trans (one_mul a).symm),
      fun h' => by rw [h' h.ne', one_mul]⟩

theorem apply_zonotope_point (c : ι → ℝ) :
    φ (z + ∑ i, c i • v i) = φ z + ∑ i, c i * φ (v i) := by
  simp only [map_add, map_sum, map_smul, smul_eq_mul]

/-- The largest value of a linear form on the zonotope is `φ z + ∑ i, |φ (v i)|`. -/
theorem apply_le_of_mem_zonotope {x : E} (hx : x ∈ zonotopeCell v z 0) :
    φ x ≤ φ z + ∑ i, |φ (v i)| := by
  obtain ⟨c, hc, -, rfl⟩ := hx
  rw [apply_zonotope_point]
  gcongr with i
  exact mul_le_abs_aux (hc i)

/-- The points at which a linear form takes its largest value on the zonotope: `c i` is the sign of
`φ (v i)` where this number is not zero. -/
theorem apply_eq_iff_of_coefficients {c : ι → ℝ} (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) :
    φ (z + ∑ i, c i • v i) = φ z + ∑ i, |φ (v i)| ↔
      ∀ i, signsOf v φ i ≠ 0 → c i = signsOf v φ i := by
  rw [apply_zonotope_point, add_right_inj,
    Finset.sum_eq_sum_iff_of_le fun i _ => mul_le_abs_aux (hc i)]
  simp only [Finset.mem_univ, true_implies, mul_eq_abs_iff_aux, signsOf, ne_eq, sign_eq_zero_iff]

theorem mem_zonotopeCell_signsOf {x : E} :
    x ∈ zonotopeCell v z (signsOf v φ) ↔
      x ∈ zonotopeCell v z 0 ∧ φ x = φ z + ∑ i, |φ (v i)| := by
  constructor
  · rintro ⟨c, hc, hcX, rfl⟩
    exact ⟨⟨c, hc, fun i hi => absurd rfl hi, rfl⟩, (apply_eq_iff_of_coefficients hc).2 hcX⟩
  · rintro ⟨⟨c, hc, -, rfl⟩, h⟩
    exact ⟨c, hc, (apply_eq_iff_of_coefficients hc).1 h, rfl⟩

/-- **The preimage of a face in the cube**: a point `z + ∑ i, c i • v i` with coefficients between
`-1` and `1` lies in the cell of a covector `X` if and only if `c i = X i` where `X i` is not zero.
So the sign vector of a face of the zonotope is the sign vector of its preimage in the cube
(G. M. Ziegler, *Lectures on Polytopes*, p. 203). -/
theorem mem_zonotopeCell_iff_of_mem_covectors
    (hX : X ∈ (OrientedMatroid.ofVectors ℝ v).covectors) {c : ι → ℝ}
    (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) :
    z + ∑ i, c i • v i ∈ zonotopeCell v z X ↔ ∀ i, X i ≠ 0 → c i = X i := by
  obtain ⟨φ, rfl⟩ := exists_signsOf_eq hX
  rw [mem_zonotopeCell_signsOf, apply_eq_iff_of_coefficients hc]
  exact and_iff_right ⟨c, hc, fun i hi => absurd rfl hi, rfl⟩

/-- **Inclusion of cells** of covectors is the reversed conformal order; the first sign vector may
be arbitrary. -/
theorem zonotopeCell_subset_iff (hY : Y ∈ (OrientedMatroid.ofVectors ℝ v).covectors) :
    zonotopeCell v z X ⊆ zonotopeCell v z Y ↔ Y ≤ₛ X := by
  refine ⟨fun h i hi => ?_, zonotopeCell_anti v z⟩
  have h1 := (mem_zonotopeCell_iff_of_mem_covectors hY fun i => coe_signType_mem (X i)).1
    (h (center_mem_zonotopeCell v z X)) i hi
  have h2 : ∀ a b : SignType, (a : ℝ) = b → b = a := by
    intro a b hab
    rcases SignType.trichotomy a with rfl | rfl | rfl <;>
      rcases SignType.trichotomy b with rfl | rfl | rfl <;> first | rfl | (norm_num at hab)
  exact h2 _ _ h1

theorem zonotopeCell_injOn (v : ι → E) (z : E) :
    InjOn (zonotopeCell v z) (OrientedMatroid.ofVectors ℝ v).covectors := fun _ hX _ hY h =>
  ((zonotopeCell_subset_iff hX).1 h.ge).antisymm ((zonotopeCell_subset_iff hY).1 h.le)

/-- **The face of a linear form**: the points of the zonotope at which `φ` is largest. -/
theorem setOf_isMaxOn_zonotopeCell (v : ι → E) (z : E) (φ : E →ₗ[ℝ] ℝ) :
    {x ∈ zonotopeCell v z 0 | ∀ y ∈ zonotopeCell v z 0, φ y ≤ φ x} =
      zonotopeCell v z (signsOf v φ) := by
  have h0 := mem_zonotopeCell_signsOf.1 (center_mem_zonotopeCell v z (signsOf v φ))
  ext x
  rw [mem_zonotopeCell_signsOf]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, le_antisymm (apply_le_of_mem_zonotope hx) (h0.2 ▸ h _ h0.1)⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun y hy => h ▸ apply_le_of_mem_zonotope hy⟩

/-! ### The dimension of a cell -/

theorem vectorSpan_zonotopeCell (v : ι → E) (z : E) (X : ι → SignType) :
    vectorSpan ℝ (zonotopeCell v z X) = Submodule.span ℝ (v '' SignVector.zeros X) := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨c, -, hcX, rfl⟩, _, ⟨d, -, hdX, rfl⟩, rfl⟩
    change z + ∑ i, c i • v i - (z + ∑ i, d i • v i) ∈ _
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← sub_smul]
    by_cases hi : X i = 0
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [hcX i hi, hdX i hi, sub_self, zero_smul]
      exact Submodule.zero_mem _
  · rintro _ ⟨i, hi, rfl⟩
    have h1 : z + ∑ j, ((X j : ℝ) + Pi.single (M := fun _ => ℝ) i 1 j) • v j ∈
        zonotopeCell v z X := by
      refine ⟨_, fun j => ?_, fun j hj => ?_, rfl⟩
      · by_cases hj : j = i
        · subst hj
          rw [Pi.single_eq_same, show X j = 0 from hi]
          norm_num
        · rw [Pi.single_eq_of_ne hj, add_zero]
          exact coe_signType_mem _
      · rw [Pi.single_eq_of_ne fun h : j = i => hj (by rw [h]; exact hi), add_zero]
    have h2 := vsub_mem_vectorSpan ℝ h1 (center_mem_zonotopeCell v z X)
    rw [vsub_eq_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, add_zero, sub_self])
        (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, add_smul, one_smul,
      add_sub_cancel_left] at h2
    exact h2

/-- The rank of a set of elements in the oriented matroid of a configuration is the dimension of the
span of its vectors. -/
theorem rk_ofVectors {ι E : Type*} [Finite ι] [AddCommGroup E] [Module ℝ E] (v : ι → E)
    (A : Set ι) :
    (OrientedMatroid.ofVectors ℝ v).rk A = finrank ℝ (Submodule.span ℝ (v '' A)) := by
  obtain ⟨I, hI⟩ := (OrientedMatroid.ofVectors ℝ v).toMatroid.exists_isBasis A
  have h1 : LinearIndepOn ℝ v I := OrientedMatroid.indep_toMatroid_ofVectors.1 hI.indep
  have := Fintype.ofFinite I
  have hspan : Submodule.span ℝ (v '' A) = Submodule.span ℝ (v '' I) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (image_mono hI.subset))
    rintro _ ⟨e, he, rfl⟩
    by_contra he'
    have heI : e ∉ I := fun h => he' (Submodule.subset_span ⟨e, h, rfl⟩)
    have h2 : LinearIndepOn ℝ v (insert e I) := h1.insert he'
    exact heI (hI.eq_of_subset_indep (OrientedMatroid.indep_toMatroid_ofVectors.2 h2)
      (subset_insert e I) (insert_subset he hI.subset) ▸ mem_insert e I)
  have h2 : finrank ℝ (Submodule.span ℝ (v '' I)) = Fintype.card I := by
    rw [image_eq_range]
    exact finrank_span_eq_card h1
  have h3 := hI.encard_eq_eRk
  rw [← OrientedMatroid.coe_rk, encard_eq_coe_toFinset_card, toFinset_card] at h3
  rw [hspan, h2]
  exact_mod_cast h3.symm

/-- **The dimension of a cell** is the rank of the vectors with the sign zero. -/
theorem affineDim_zonotopeCell (v : ι → E) (z : E) (X : ι → SignType) :
    affineDim (zonotopeCell v z X) = (OrientedMatroid.ofVectors ℝ v).rk (SignVector.zeros X) := by
  rw [affineDim_def, vectorSpan_zonotopeCell, rk_ofVectors]

/-- The dimension of a zonotope is the rank of its vectors. -/
theorem affineDim_zonotope (v : ι → E) (z : E) :
    affineDim (zonotopeCell v z 0) = (OrientedMatroid.ofVectors ℝ v).rank := by
  rw [affineDim_zonotopeCell, SignVector.zeros_zero, OrientedMatroid.rk_univ]

end Algebra

section Faces

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ι → E} {z : E}
  {X Y : ι → SignType} {F : Set E}

/-- Every cell is a polytope. -/
theorem isPolytope_zonotopeCell (v : ι → E) (z : E) (X : ι → SignType) :
    IsPolytope (zonotopeCell v z X) := by
  classical
  -- a cell is an affine image of the zonotope of the vectors with the sign zero
  let c₀ : E := z + ∑ i with X i ≠ 0, (X i : ℝ) • v i - ∑ i with X i = 0, v i
  have h : zonotopeCell v z X =
      (fun x => x + c₀) ''
        zonotope (Finset.univ.filter fun i => X i = 0) fun i => (2 : ℝ) • v i := by
    have hsum : ∀ c : ι → ℝ, ∑ i, c i • v i =
        ∑ i with X i ≠ 0, c i • v i + ∑ i with X i = 0, c i • v i := fun c => by
      rw [add_comm, Finset.sum_filter_add_sum_filter_not]
    ext x
    constructor
    · rintro ⟨c, hc, hcX, rfl⟩
      refine ⟨_, ⟨fun i => (c i + 1) / 2, fun i _ => ?_, rfl⟩, ?_⟩
      · have := hc i
        constructor <;> linarith
      · have h1 : ∑ i with X i = 0, ((c i + 1) / 2) • (2 : ℝ) • v i =
            ∑ i with X i = 0, c i • v i + ∑ i with X i = 0, v i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by module
        have h2 : ∑ i with X i ≠ 0, c i • v i = ∑ i with X i ≠ 0, (X i : ℝ) • v i :=
          Finset.sum_congr rfl fun i hi => by rw [hcX i (Finset.mem_filter.1 hi).2]
        dsimp only [c₀]
        rw [h1, hsum c, h2]
        abel
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      refine ⟨fun i => if X i = 0 then 2 * c i - 1 else X i, fun i => ?_,
        fun i hi => ite_eq_right hi, ?_⟩
      · dsimp only
        split_ifs with hi
        · have := hc i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
          constructor <;> linarith
        · exact coe_signType_mem _
      · have h1 : ∑ i with X i = 0, (if X i = 0 then 2 * c i - 1 else (X i : ℝ)) • v i =
            ∑ i with X i = 0, c i • (2 : ℝ) • v i - ∑ i with X i = 0, v i := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i hi => by
            rw [ite_eq_left (Finset.mem_filter.1 hi).2]
            module
        have h2 : ∑ i with X i ≠ 0, (if X i = 0 then 2 * c i - 1 else (X i : ℝ)) • v i =
            ∑ i with X i ≠ 0, (X i : ℝ) • v i :=
          Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_filter.1 hi).2]
        dsimp only [c₀]
        rw [hsum, h1, h2]
        abel
  rw [h]
  exact (isPolytope_zonotope _ _).translate c₀

variable [FiniteDimensional ℝ E]

/-- The cell of a covector is a face of the zonotope. -/
theorem isFace_zonotopeCell (z : E) (hX : X ∈ (OrientedMatroid.ofVectors ℝ v).covectors) :
    IsFace (zonotopeCell v z 0) (zonotopeCell v z X) := by
  obtain ⟨φ, rfl⟩ := exists_signsOf_eq hX
  exact fun _ => ⟨LinearMap.toContinuousLinearMap φ, (setOf_isMaxOn_zonotopeCell v z φ).symm⟩

/-- **The nonempty faces of a zonotope** are the cells of the covectors of its vectors (G. M.
Ziegler, *Lectures on Polytopes*, Corollary 7.17). -/
theorem isFace_zonotope_iff (hF : F.Nonempty) :
    IsFace (zonotopeCell v z 0) F ↔
      ∃ X ∈ (OrientedMatroid.ofVectors ℝ v).covectors, F = zonotopeCell v z X := by
  constructor
  · intro h
    obtain ⟨φ, rfl⟩ := h hF
    exact ⟨_, signsOf_mem_covectors v φ.toLinearMap, setOf_isMaxOn_zonotopeCell v z φ.toLinearMap⟩
  · rintro ⟨X, hX, rfl⟩
    exact isFace_zonotopeCell z hX

/-- **The face poset of a zonotope.** The nonempty faces of the zonotope of the vectors `v i` with
the center `z`, ordered by inclusion, correspond to the covectors of `v` with the opposite of the
conformal order. The covector `X` corresponds to the face `zonotopeCell v z X`, see
`coe_zonotopeFaceOrderIso_symm` (G. M. Ziegler, *Lectures on Polytopes*, Corollary 7.17). -/
noncomputable def zonotopeFaceOrderIso (v : ι → E) (z : E) :
    {F : FaceLattice (zonotopeCell v z 0) // F ≠ ⊥} ≃o
      (OrientedMatroid.ofVectors ℝ v).Covectorᵒᵈ :=
  OrderIso.symm <| RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun X => ⟨⟨zonotopeCell v z (OrderDual.ofDual X).1,
          isFace_zonotopeCell z (OrderDual.ofDual X).2⟩,
        FaceLattice.ne_bot_iff.2 (zonotopeCell_nonempty v z _)⟩)
      fun _ Y => zonotopeCell_subset_iff (OrderDual.ofDual Y).2)
    fun F => by
      obtain ⟨X, hX, h⟩ := (isFace_zonotope_iff (FaceLattice.ne_bot_iff.1 F.2)).1 F.1.2
      exact ⟨OrderDual.toDual ⟨X, hX⟩, Subtype.ext (Subtype.ext h.symm)⟩

@[simp]
theorem coe_zonotopeFaceOrderIso_symm (X : (OrientedMatroid.ofVectors ℝ v).Covector) :
    (((zonotopeFaceOrderIso v z).symm (OrderDual.toDual X)).1.1 : Set E) =
      zonotopeCell v z X.1 := rfl

/-- The covector of a face describes the face. -/
theorem zonotopeCell_zonotopeFaceOrderIso (F : {F : FaceLattice (zonotopeCell v z 0) // F ≠ ⊥}) :
    zonotopeCell v z (OrderDual.ofDual (zonotopeFaceOrderIso v z F)).1 = F.1.1 := by
  have h := coe_zonotopeFaceOrderIso_symm (z := z) (OrderDual.ofDual (zonotopeFaceOrderIso v z F))
  rw [OrderDual.toDual_ofDual, OrderIso.symm_apply_apply] at h
  exact h.symm

/-! ### Facets, edges and vertices -/

omit [FiniteDimensional ℝ E] [Fintype ι] in
/-- The cocircuits are the covectors of corank one. -/
theorem _root_.TopComb.OrientedMatroid.mem_cocircuits_iff_corank {E : Type*} [Finite E]
    {M : OrientedMatroid E} {X : E → SignType} (hX : X ∈ M.covectors) :
    X ∈ M.cocircuits ↔ M.corank X = 1 := by
  have h1 : X ∈ M.cocircuits ↔ (⊥ : M.Covector) ⋖ ⟨X, hX⟩ := by
    rw [bot_covBy_iff]
    constructor
    · rintro ⟨-, h0, h⟩
      refine ⟨OrientedMatroid.Covector.ne_bot_iff.2 h0, fun Y hY => ?_⟩
      by_contra hY0
      exact hY.ne (OrientedMatroid.Covector.ext
        (h Y.1 Y.2 (OrientedMatroid.Covector.ne_bot_iff.1 hY0) hY.le))
    · rintro ⟨h0, h⟩
      refine ⟨hX, OrientedMatroid.Covector.ne_bot_iff.1 h0, fun Y hY hY0 hYX => ?_⟩
      by_contra hne
      have h2 := h ⟨Y, hY⟩ (OrientedMatroid.Covector.lt_iff.2 ⟨hYX, hne⟩)
      exact hY0 (congrArg OrientedMatroid.Covector.val h2)
  rw [h1, OrientedMatroid.covBy_iff_corank]
  simp

/-- **Facets of a zonotope** correspond to the cocircuits of its vectors (G. M. Ziegler, *Lectures
on Polytopes*, Corollary 7.17). -/
theorem isFacet_zonotope_iff :
    IsFacet (zonotopeCell v z 0) F ↔
      ∃ X ∈ (OrientedMatroid.ofVectors ℝ v).cocircuits, F = zonotopeCell v z X := by
  have key : ∀ X ∈ (OrientedMatroid.ofVectors ℝ v).covectors,
      (IsFacet (zonotopeCell v z 0) (zonotopeCell v z X) ↔
        X ∈ (OrientedMatroid.ofVectors ℝ v).cocircuits) := by
    intro X hX
    have h1 := (OrientedMatroid.ofVectors ℝ v).corank_add_rk X
    rw [OrientedMatroid.mem_cocircuits_iff_corank hX, isFacet_iff, affineDim_zonotope,
      affineDim_zonotopeCell]
    refine ⟨fun h => by omega, fun h => ⟨isFace_zonotopeCell z hX, zonotopeCell_nonempty v z X,
      fun h' => ?_, by omega⟩⟩
    have h2 := congrArg affineDim h'
    rw [affineDim_zonotope, affineDim_zonotopeCell] at h2
    omega
  constructor
  · intro h
    obtain ⟨X, hX, rfl⟩ := (isFace_zonotope_iff h.2.1).1 h.1
    exact ⟨X, (key X hX).1 h, rfl⟩
  · rintro ⟨X, hX, rfl⟩
    exact (key X hX.1).2 hX

omit [FiniteDimensional ℝ E] in
/-- The cell of a sign vector is a point if and only if all vectors with the sign zero are zero. -/
theorem zonotopeCell_eq_singleton_iff :
    zonotopeCell v z X = {z + ∑ i, (X i : ℝ) • v i} ↔ ∀ i, X i = 0 → v i = 0 := by
  constructor
  · intro h i hi
    have h1 : v i ∈ vectorSpan ℝ (zonotopeCell v z X) := by
      rw [vectorSpan_zonotopeCell]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    rw [h, vectorSpan_singleton] at h1
    exact (Submodule.mem_bot ℝ).1 h1
  · refine fun h => (Subset.antisymm ?_ (singleton_subset_iff.2 (center_mem_zonotopeCell v z X)))
    rintro _ ⟨c, -, hcX, rfl⟩
    rw [mem_singleton_iff, add_right_inj]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : X i = 0
    · rw [h i hi, smul_zero, smul_zero]
    · rw [hcX i hi]

/-- **Vertices of a zonotope** correspond to the maximal covectors of its vectors (G. M. Ziegler,
*Lectures on Polytopes*, Corollary 7.17). -/
theorem mem_extremePoints_zonotope_iff {x : E} :
    x ∈ (zonotopeCell v z 0).extremePoints ℝ ↔
      ∃ X ∈ (OrientedMatroid.ofVectors ℝ v).topes, zonotopeCell v z X = {x} := by
  have key : ∀ X ∈ (OrientedMatroid.ofVectors ℝ v).covectors,
      (X ∈ (OrientedMatroid.ofVectors ℝ v).topes ↔ affineDim (zonotopeCell v z X) = 0) := by
    intro X hX
    have h1 := (OrientedMatroid.ofVectors ℝ v).corank_add_rk X
    rw [OrientedMatroid.mem_topes_iff_corank hX, affineDim_zonotopeCell]
    omega
  rw [← isFace_singleton_iff (isPolytope_zonotopeCell v z 0),
    isFace_zonotope_iff (singleton_nonempty x)]
  constructor
  · rintro ⟨X, hX, h⟩
    exact ⟨X, (key X hX).2 (by rw [← h, affineDim_singleton]), h.symm⟩
  · rintro ⟨X, hX, h⟩
    exact ⟨X, hX.1, h.symm⟩

/-- **Edges of a zonotope** correspond to the covectors whose zeros have rank one. -/
theorem isEdge_zonotope_iff :
    IsEdge (zonotopeCell v z 0) F ↔ ∃ X ∈ (OrientedMatroid.ofVectors ℝ v).covectors,
      (OrientedMatroid.ofVectors ℝ v).rk (SignVector.zeros X) = 1 ∧ F = zonotopeCell v z X := by
  rw [isEdge_iff, isKFace_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨X, hX, rfl⟩ := (isFace_zonotope_iff h2).1 h1
    exact ⟨X, hX, by rw [← affineDim_zonotopeCell v z, h3], rfl⟩
  · rintro ⟨X, hX, h, rfl⟩
    exact ⟨isFace_zonotopeCell z hX, zonotopeCell_nonempty v z X, by
      rw [affineDim_zonotopeCell, h]⟩

end Faces

end TopComb.Polytopes
