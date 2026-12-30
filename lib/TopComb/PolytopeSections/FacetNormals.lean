module

public import TopComb.PolytopeSections.SlicingArrangements
public import TopComb.Polytopes.FacetInequalities
public import TopComb.Polytopes.PolarDuality

/-!
# Directions and the outer normal vectors of the facets of a polytope

Let `P` be a polytope with interior points in a Euclidean space. Each facet of `P` has an outer
normal vector, which is unique up to a positive factor. The hyperplanes orthogonal to the normal
vectors form a central arrangement; the signs `sign ⟪n, u⟫` describe the cell of the arrangement
that contains `u`.

* `TopComb.PolytopeSections.IsFacetNormal`: `n` is an outer normal vector of the facet `F` of `P`.
* `TopComb.PolytopeSections.exists_facetNormals`: `P` is given by one inequality for each facet.
* `TopComb.PolytopeSections.SameFacetSigns`: two vectors `u` and `u'` lie in the same cell.
* `TopComb.PolytopeSections.isFacetNormal_iff_polar`: if `0` is an interior point of `P`, the outer
  normal vectors are the positive multiples of the vertices of the polar polytope `P°`.
* `TopComb.PolytopeSections.sameFacetSigns_iff_polar`,
  `TopComb.PolytopeSections.sameFacetSigns_iff_signVector`: in this case the cells are those of the
  arrangement of the hyperplanes orthogonal to the vertices of `P°`.
* `TopComb.PolytopeSections.sameFacetSigns_of_isPreconnected`: two vectors in a connected set that
  meets none of these hyperplanes, for example in an open chamber, lie in the same cell.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Section 2.3.
-/

@[expose] public section

open Set Convex TopComb.Polytopes InnerProductSpace
open scoped RealInnerProductSpace

namespace TopComb.PolytopeSections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P F : Set E} {n u u' : E}

/-- The vector `n` is an outer normal vector of the facet `F` of `P`: `F` is a facet, and it is the
set of the points of `P` at which `⟪n, x⟫` is maximal. -/
def IsFacetNormal (P F : Set E) (n : E) : Prop :=
  IsFacet P F ∧ F = {x ∈ P | ∀ z ∈ P, ⟪n, z⟫ ≤ ⟪n, x⟫}

/-- The vectors `u` and `u'` lie in the same cell of the central arrangement of the hyperplanes
orthogonal to the normal vectors of the facets of `P`: the numbers `⟪n, u⟫` and `⟪n, u'⟫` have the
same sign for each outer normal vector `n` of a facet. -/
def SameFacetSigns (P : Set E) (u u' : E) : Prop :=
  ∀ F n, IsFacetNormal P F n → SignType.sign ⟪n, u'⟫ = SignType.sign ⟪n, u⟫

theorem SameFacetSigns.symm (h : SameFacetSigns P u u') : SameFacetSigns P u' u :=
  fun F n hn => (h F n hn).symm

theorem SameFacetSigns.pos_iff (h : SameFacetSigns P u u') (hn : IsFacetNormal P F n) :
    0 < ⟪n, u'⟫ ↔ 0 < ⟪n, u⟫ := by
  rw [← sign_eq_one_iff, h F n hn, sign_eq_one_iff]

theorem SameFacetSigns.neg_iff (h : SameFacetSigns P u u') (hn : IsFacetNormal P F n) :
    ⟪n, u'⟫ < 0 ↔ ⟪n, u⟫ < 0 := by
  rw [← sign_eq_neg_one_iff, h F n hn, sign_eq_neg_one_iff]

theorem SameFacetSigns.eq_zero_iff (h : SameFacetSigns P u u') (hn : IsFacetNormal P F n) :
    ⟪n, u'⟫ = 0 ↔ ⟪n, u⟫ = 0 := by
  rw [← sign_eq_zero_iff, h F n hn, sign_eq_zero_iff]

/-- The value of an outer normal vector on its facet. -/
theorem IsFacetNormal.exists_eq (h : IsFacetNormal P F n) :
    ∃ c, F = {x ∈ P | ⟪n, x⟫ = c} ∧ ∀ x ∈ P, ⟪n, x⟫ ≤ c := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨y, hy⟩ := h1.2.1
  have hy' := hy
  rw [h2] at hy'
  refine ⟨⟪n, y⟫, ?_, hy'.2⟩
  conv_lhs => rw [h2]
  ext x
  exact and_congr_right fun hx => ⟨fun h => le_antisymm (hy'.2 x hx) (h y hy'.1),
    fun h z hz => (hy'.2 z hz).trans_eq h.symm⟩

theorem isFacetNormal_of_eq {c : ℝ} (hF : IsFacet P F) (h : F = {x ∈ P | ⟪n, x⟫ = c})
    (hle : ∀ x ∈ P, ⟪n, x⟫ ≤ c) : IsFacetNormal P F n := by
  refine ⟨hF, ?_⟩
  obtain ⟨y, hy⟩ := hF.2.1
  rw [h] at hy
  conv_lhs => rw [h]
  ext x
  exact and_congr_right fun hx => ⟨fun h z hz => (hle z hz).trans_eq h.symm,
    fun h => le_antisymm (hle x hx) (hy.2.symm.trans_le (h y hy.1))⟩

theorem IsFacetNormal.smul (h : IsFacetNormal P F n) {t : ℝ} (ht : 0 < t) :
    IsFacetNormal P F (t • n) := by
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [real_inner_smul_left, mul_le_mul_iff_right₀ ht]

theorem IsFacetNormal.ne_zero (h : IsFacetNormal P F n) : n ≠ 0 := by
  rintro rfl
  exact h.1.2.2.1 (h.2.trans (by simp))

variable [FiniteDimensional ℝ E]

/-- **The facet inequalities**: a polytope with interior points is given by one inequality
`⟪n F, x⟫ ≤ c F` for each facet `F`, where `n F` is an outer normal vector of `F`. -/
theorem exists_facetNormals (hP : IsPolytope P) (hint : (interior P).Nonempty) :
    ∃ (n : {F // IsFacet P F} → E) (c : {F // IsFacet P F} → ℝ),
      (∀ F, IsFacetNormal P F.1 (n F)) ∧ (∀ F, F.1 = {x ∈ P | ⟪n F, x⟫ = c F}) ∧
        P = {x | ∀ F, ⟪n F, x⟫ ≤ c F} := by
  have hpoly := (isCompactPolyhedron_iff_nonempty_and_isPolytope.2
    ⟨hint.mono interior_subset, hP⟩).isConvexPolyhedron
  obtain ⟨l, c, h1, h2⟩ := exists_facet_inequalities_of_interior hpoly hint
  have hl (F) (x : E) : ⟪(toDual ℝ E).symm (l F), x⟫ = l F x := by simp
  have h1' (F) : F.1 = {x ∈ P | ⟪(toDual ℝ E).symm (l F), x⟫ = c F} := by
    simpa only [hl] using h1 F
  have h2' : P = {x | ∀ F, ⟪(toDual ℝ E).symm (l F), x⟫ ≤ c F} := by simpa only [hl] using h2
  refine ⟨fun F => (toDual ℝ E).symm (l F), c, fun F => isFacetNormal_of_eq F.2 (h1' F) ?_,
    h1', h2'⟩
  intro x hx
  rw [h2'] at hx
  exact hx F

/-- Each facet of a polytope with interior points has an outer normal vector. -/
theorem exists_isFacetNormal (hP : IsPolytope P) (hint : (interior P).Nonempty)
    (hF : IsFacet P F) : ∃ n, IsFacetNormal P F n := by
  obtain ⟨n, -, h, -⟩ := exists_facetNormals hP hint
  exact ⟨n ⟨F, hF⟩, h ⟨F, hF⟩⟩

/-! ### The vertices of the polar polytope -/

/-- **The outer normal vectors and the polar polytope**: let `0` be an interior point of `P`. A
vector is an outer normal vector of a facet of `P` if and only if it is a positive multiple of a
vertex of `P°`. -/
theorem isFacetNormal_iff_polar [Nontrivial E] (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    (∃ F, IsFacetNormal P F n) ↔
      ∃ w ∈ (oneSidedPolar P).extremePoints ℝ, ∃ t : ℝ, 0 < t ∧ n = t • w := by
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨c, hc, hle⟩ := hF.exists_eq
    obtain ⟨a, ha, -, huniq⟩ := existsUnique_facet_normal (B := innerₗ E) hP h0 hF.1
    -- the maximum of `⟪n, x⟫` is positive
    have hc0 : 0 < c := by
      have h1 : 0 ≤ c := by simpa using hle 0 (interior_subset h0)
      refine h1.lt_of_ne fun h2 => ?_
      obtain ⟨t, ht, ht0⟩ : ∃ t : ℝ, t • n ∈ P ∧ 0 < t := by
        have h3 : Filter.Tendsto (fun t : ℝ => t • n) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
          have : Continuous fun t : ℝ => t • n := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        exact ((h3.eventually (mem_interior_iff_mem_nhds.1 h0)).and self_mem_nhdsWithin).exists
      have h4 := hle _ ht
      rw [real_inner_smul_right, ← h2] at h4
      exact absurd h4 (not_le.2 (mul_pos ht0 (real_inner_self_pos.2 hF.ne_zero)))
    have h1 : c⁻¹ • n = a := by
      refine huniq _ (fun x hx => ?_) fun x hx => ?_
      · rw [innerₗ_apply_apply, real_inner_smul_right, real_inner_comm, inv_mul_le_one₀ hc0]
        exact hle x hx
      · rw [hc] at hx
        rw [innerₗ_apply_apply, real_inner_smul_right, real_inner_comm, hx.2,
          inv_mul_cancel₀ hc0.ne']
    refine ⟨a, by rwa [oneSidedPolar_eq_innerₗ], c, hc0, ?_⟩
    rw [← h1, smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
  · rintro ⟨w, hw, t, ht, rfl⟩
    have hpol := isPolytope_oneSidedPolar hP h0
    have h1 := (isFace_singleton_iff hpol).2 hw
    let K : (FaceLattice (oneSidedPolar P))ᵒᵈ := OrderDual.toDual ⟨{w}, h1⟩
    set G := (dualFaceOrderIso hP h0).symm K with hG
    have h2 : Convex.dualFace (oneSidedPolar P) G.1 = {w} := by
      rw [← coe_dualFaceOrderIso hP h0, hG, OrderIso.apply_symm_apply]
      rfl
    have h3 : IsFacet P G.1 := (dualFace_eq_singleton_iff hP h0 Module.finrank_pos G.2).1
      ⟨w, hw, h2⟩
    have h4 : G.1 = {x ∈ P | ⟪w, x⟫ = 1} := by
      rw [hG, coe_dualFaceOrderIso_symm]
      ext x
      simp [K, Convex.dualFace_def]
    refine ⟨G.1, (isFacetNormal_of_eq h3 h4 fun x hx => ?_).smul ht⟩
    rw [real_inner_comm]
    exact mem_oneSidedPolar.1 hw.1 x hx

/-- **The cells in terms of the polar polytope**: if `0` is an interior point of `P`, then `u` and
`u'` lie in the same cell if and only if `⟪w, u⟫` and `⟪w, u'⟫` have the same sign for each vertex
`w` of the polar polytope `P°`. -/
theorem sameFacetSigns_iff_polar (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    SameFacetSigns P u u' ↔ ∀ w ∈ (oneSidedPolar P).extremePoints ℝ,
      SignType.sign ⟪w, u'⟫ = SignType.sign ⟪w, u⟫ := by
  cases subsingleton_or_nontrivial E
  · rw [Subsingleton.elim u' u]
    exact iff_of_true (fun _ _ _ => rfl) fun _ _ => rfl
  constructor
  · intro h w hw
    obtain ⟨F, hF⟩ := (isFacetNormal_iff_polar hP h0).2 ⟨w, hw, 1, one_pos, (one_smul ℝ w).symm⟩
    exact h F w hF
  · intro h F n hn
    obtain ⟨w, hw, t, ht, rfl⟩ := (isFacetNormal_iff_polar hP h0).1 ⟨F, hn⟩
    rw [real_inner_smul_left, real_inner_smul_left, sign_mul, sign_mul, h w hw]

/-- If `0` is an interior point of `P`, then `u` and `u'` lie in the same cell if and only if the
hyperplanes `uᗮ` and `u'ᗮ` give the vertices of the polar polytope `P°` the same signs. -/
theorem sameFacetSigns_iff_vertexSigns (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    SameFacetSigns P u u' ↔
      vertexSigns (oneSidedPolar P) (innerₗ E u') 0 =
        vertexSigns (oneSidedPolar P) (innerₗ E u) 0 := by
  rw [sameFacetSigns_iff_polar hP h0]
  simp only [funext_iff, vertexSigns_apply, sub_zero, innerₗ_apply_apply, Subtype.forall,
    real_inner_comm]

/-- If `0` is an interior point of `P`, the cells are the cells of the central arrangement of the
polar polytope `P°`. -/
theorem sameFacetSigns_iff_signVector (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    SameFacetSigns P u u' ↔
      AffineArrangement.signVector (centralArrangement (oneSidedPolar P) 0) u' =
        AffineArrangement.signVector (centralArrangement (oneSidedPolar P) 0) u := by
  rw [sameFacetSigns_iff_vertexSigns hP h0, signVector_centralArrangement_eq_iff]
  simp only [inner_zero_right, neg_zero]

/-- **Chambers**: let `0` be an interior point of `P`. Two vectors in a connected set that contains
no vector orthogonal to a vertex of the polar polytope `P°` lie in the same cell. The open chambers
of the central arrangement of `P°` are the maximal sets of this kind. -/
theorem sameFacetSigns_of_isPreconnected (hP : IsPolytope P) (h0 : 0 ∈ interior P) {C : Set E}
    (hC : IsPreconnected C)
    (hw : ∀ u ∈ C, ∀ w ∈ (oneSidedPolar P).extremePoints ℝ, ⟪w, u⟫ ≠ 0) (hu : u ∈ C)
    (hu' : u' ∈ C) : SameFacetSigns P u u' := by
  refine (sameFacetSigns_iff_polar hP h0).2 fun w hw' => ?_
  have h1 := hC.image (fun u => ⟪w, u⟫) (by fun_prop)
  have h2 : (0 : ℝ) ∉ (fun u => ⟪w, u⟫) '' C := by
    rintro ⟨v, hv, h⟩
    exact hw v hv w hw' h
  have key {a b : E} (ha : a ∈ C) (hb : b ∈ C) (h3 : ⟪w, a⟫ < 0) (h4 : 0 < ⟪w, b⟫) : False :=
    h2 (h1.ordConnected.out (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) ⟨h3.le, h4.le⟩)
  rcases (hw u hu w hw').lt_or_gt with h3 | h3 <;> rcases (hw u' hu' w hw').lt_or_gt with h4 | h4
  · rw [sign_neg h3, sign_neg h4]
  · exact (key hu hu' h3 h4).elim
  · exact (key hu' hu h4 h3).elim
  · rw [sign_pos h3, sign_pos h4]

end TopComb.PolytopeSections
