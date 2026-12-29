module

public import TopComb.Polytopes.AffineIsomorphism
public import TopComb.Polytopes.CentralSymmetry
public import TopComb.Polytopes.Crosspolytopes
public import TopComb.Polytopes.FaceDictionary

/-!
# Centrally symmetric polytopes with few vertices

A centrally symmetric polytope of dimension `d` has at least `2 d` vertices, and equality holds only
for the crosspolytopes.

* `TopComb.Polytopes.two_mul_affineDim_le_ncard_extremePoints`: the bound.
* `TopComb.Polytopes.affinelyIsomorphic_crosspolytope`: **a centrally symmetric polytope of
  dimension `d` with `2 d` vertices is affinely isomorphic to the crosspolytope**.
* `TopComb.Polytopes.affinelyIsomorphic_crosspolytope_iff`: the converse is included.
* `TopComb.Polytopes.ncard_facets_crosspolytope`: the crosspolytope has `2 ^ n` facets.
-/

@[expose] public section

open Set Convex TopComb.Polytope
open scoped Pointwise

namespace TopComb.Polytopes

/-! ### Vertices and facets of the crosspolytope -/

/-- The crosspolytope has `2 n` vertices. -/
theorem ncard_extremePoints_crosspolytope {n : ℕ} (hn : 1 ≤ n) :
    ((crosspolytope n).extremePoints ℝ).ncard = 2 * n := by
  rw [← ncard_corank_one_eq (isPolytope_cube n) (isPolytope_crosspolytope n)
    (isCombinatoriallyPolar_cube n), setOf_corank_one_eq (by rw [affineDim_cube]; exact hn),
    ncard_facets_cube]

/-- The crosspolytope has `2 ^ n` facets. -/
theorem ncard_facets_crosspolytope {n : ℕ} (hn : 1 ≤ n) :
    {F | IsFacet (crosspolytope n) F}.ncard = 2 ^ n := by
  rw [← setOf_corank_one_eq (by rw [affineDim_crosspolytope]; exact hn),
    ncard_corank_one_eq (isPolytope_crosspolytope n) (isPolytope_cube n)
      (isCombinatoriallyPolar_cube n).symm, ncard_extremePoints_cube]

theorem isCentrallySymmetric_crosspolytope (n : ℕ) : IsCentrallySymmetric (crosspolytope n) :=
  ⟨0, isCenter_iff.2 fun x hx => by
    rw [add_zero, zero_sub]
    exact neg_mem_crosspolytope hx⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {c : E}

/-- The reflection in a center maps vertices to vertices. -/
theorem IsCenter.sub_mem_extremePoints (h : IsCenter P c) {v : E} (hv : v ∈ P.extremePoints ℝ) :
    c + c - v ∈ P.extremePoints ℝ := by
  rw [isCenter_iff] at h
  rw [mem_extremePoints_iff_left] at hv ⊢
  refine ⟨h v hv.1, fun x hx y hy hxy => ?_⟩
  have h1 : v ∈ openSegment ℝ (c + c - x) (c + c - y) := by
    obtain ⟨a, b, ha, hb, hab, h2⟩ := hxy
    refine ⟨a, b, ha, hb, hab, ?_⟩
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, h2, sub_sub_cancel]
  rw [← hv.2 _ (h x hx) _ (h y hy) h1, sub_sub_cancel]

theorem IsCenter.mem (hP : Convex ℝ P) (hne : P.Nonempty) (h : IsCenter P c) : c ∈ P := by
  obtain ⟨x, hx⟩ := hne
  have h1 := hP hx (isCenter_iff.1 h x hx) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  rwa [← smul_add, add_sub_cancel, ← two_smul ℝ c, smul_smul, one_div,
    inv_mul_cancel₀ two_ne_zero, one_smul] at h1

/-- The vertices of a polytope with the center `c` contain the points `c ± u i` for `dim P` linearly
independent vectors `u i`. -/
private theorem exists_vectors (hP : IsPolytope P) (hne : P.Nonempty) (h : IsCenter P c) :
    ∃ b : Set E, LinearIndependent ℝ ((↑) : b → E) ∧ b.Finite ∧ b.ncard = affineDim P ∧
      Disjoint b (-b) ∧ b ∪ -b ⊆ (fun v => v - c) '' P.extremePoints ℝ := by
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℝ ((fun v => v - c) '' P.extremePoints ℝ)
  have hfin : b.Finite := (hP.extremePoints_finite.image _).subset hb
  have hcP := h.mem hP.convex hne
  have h1 : Submodule.span ℝ ((fun v => v - c) '' P.extremePoints ℝ) = vectorSpan ℝ P := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact vsub_mem_vectorSpan ℝ hv.1 hcP
    · conv_lhs => rw [hP.convexHull_extremePoints, Polytope.vectorSpan_convexHull]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨v, hv, w, hw, rfl⟩
      have h2 := Submodule.sub_mem _ (Submodule.subset_span (R := ℝ) (mem_image_of_mem
        (fun v => v - c) hv)) (Submodule.subset_span (mem_image_of_mem (fun v => v - c) hw))
      simpa using h2
  refine ⟨b, hli, hfin, ?_, ?_, union_subset hb ?_⟩
  · have := hfin.fintype
    rw [affineDim, ← h1, ← hspan, finrank_span_set_eq_card hli, ncard_eq_toFinset_card']
  · classical
    rw [Set.disjoint_left]
    intro x hx hx'
    have h0 : x ≠ 0 := fun h0 => hli.ne_zero ⟨x, hx⟩ h0
    have h2 : (⟨x, hx⟩ : b) ≠ ⟨-x, hx'⟩ := fun h2 => by
      have h3 : x = -x := congrArg Subtype.val h2
      have h4 : (2 : ℝ) • x = 0 := by rw [two_smul, eq_neg_iff_add_eq_zero.1 h3]
      exact h0 ((smul_eq_zero.1 h4).resolve_left two_ne_zero)
    have h3 := linearIndependent_iff'.1 hli {⟨x, hx⟩, ⟨-x, hx'⟩} (fun _ => 1) (by
      rw [Finset.sum_pair h2]
      simp) ⟨x, hx⟩ (by simp)
    exact one_ne_zero h3
  · intro x hx
    obtain ⟨v, hv, hvx⟩ := hb hx
    refine ⟨c + c - v, h.sub_mem_extremePoints hv, ?_⟩
    have h2 : v - c = -x := hvx
    rw [← neg_neg x, ← h2]
    beta_reduce
    abel

/-- A centrally symmetric polytope of dimension `d` has at least `2 d` vertices. -/
theorem two_mul_affineDim_le_ncard_extremePoints (hP : IsPolytope P)
    (hs : IsCentrallySymmetric P) : 2 * affineDim P ≤ (P.extremePoints ℝ).ncard := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨c, hc⟩ := hs
  obtain ⟨b, -, hfin, hcard, hdis, hsub⟩ := exists_vectors hP hne hc
  have h1 := ncard_le_ncard hsub (hP.extremePoints_finite.image _)
  rwa [ncard_image_of_injective _ sub_left_injective, ncard_union_eq hdis hfin hfin.neg,
    ncard_neg, hcard, ← two_mul] at h1

/-- **Centrally symmetric polytopes with the smallest number of vertices**: a nonempty centrally
symmetric polytope of dimension `d` with `2 d` vertices is affinely isomorphic to the crosspolytope
of dimension `d`. Lemma 4.2 of arXiv:2606.31640. -/
theorem affinelyIsomorphic_crosspolytope (hP : IsPolytope P) (hne : P.Nonempty)
    (hs : IsCentrallySymmetric P) (hn : (P.extremePoints ℝ).ncard = 2 * affineDim P) :
    AffinelyIsomorphic (crosspolytope (affineDim P)) P := by
  obtain ⟨c, hc⟩ := hs
  obtain ⟨b, hli, hfin, hcard, hdis, hsub⟩ := exists_vectors hP hne hc
  have h1 : b ∪ -b = (fun v => v - c) '' P.extremePoints ℝ := by
    refine eq_of_subset_of_ncard_le hsub ?_ (hP.extremePoints_finite.image _)
    rw [ncard_image_of_injective _ sub_left_injective, ncard_union_eq hdis hfin hfin.neg,
      ncard_neg, hcard, hn, two_mul]
  have hd : 1 ≤ affineDim P := by
    obtain ⟨v, hv, -⟩ := exists_extremePoint_mem hP (isFace_self P) hne
    have := (ncard_pos hP.extremePoints_finite).2 ⟨v, hv⟩
    omega
  have := hfin.fintype
  have hcard' : Fintype.card b = affineDim P := by
    rw [← hcard, ncard_eq_toFinset_card', toFinset_card]
  let e : Fin (affineDim P) ≃ b := (Fintype.equivFinOfCardEq hcard').symm
  let f := combinationMap c fun i => (e i : E)
  have hf : Function.Injective f := by
    intro x y hxy
    rw [combinationMap_apply, combinationMap_apply, add_left_inj] at hxy
    exact (linearIndependent_iff_injective_fintypeLinearCombination.1 (hli.comp e e.injective)) hxy
  have h2 : f '' crosspolytope (affineDim P) = P := by
    rw [crosspolytope_eq_convexHull hd, AffineMap.image_convexHull]
    conv_rhs => rw [hP.convexHull_extremePoints]
    congr 1
    rw [image_union, ← range_comp, ← range_comp]
    have h3 : P.extremePoints ℝ = (fun x => x + c) '' (b ∪ -b) := by
      rw [h1, image_image]
      simp
    rw [h3, image_union]
    congr 1
    · ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨e i, (e i).2, by simp [f]⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨e.symm ⟨x, hx⟩, by simp [f]⟩
    · ext x
      have h4 (i : Fin (affineDim P)) : f (-Pi.single i 1) = -(e i : E) + c := by
        rw [← Pi.single_neg]
        simp [f]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨-(e i : E), by simp, (h4 i).symm⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨e.symm ⟨-x, hx⟩, ?_⟩
        rw [Function.comp_apply, h4]
        simp
  have h3 := affinelyIsomorphic_image (P := crosspolytope (affineDim P)) hf.injOn
  rwa [h2] at h3

variable [FiniteDimensional ℝ E]

/-- **A characterization of the crosspolytopes**: a nonempty polytope of dimension `d` is affinely
isomorphic to the crosspolytope of dimension `d` if and only if it is centrally symmetric and has
`2 d` vertices, for `d ≥ 1`. -/
theorem affinelyIsomorphic_crosspolytope_iff (hP : IsPolytope P) (hd : 1 ≤ affineDim P) :
    AffinelyIsomorphic (crosspolytope (affineDim P)) P ↔
      IsCentrallySymmetric P ∧ (P.extremePoints ℝ).ncard = 2 * affineDim P := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨f, hf⟩ := h
      rw [← hf.image_eq]
      exact (isCentrallySymmetric_crosspolytope _).image f
    · obtain ⟨e⟩ := h.nonempty_orderIso (convex_crosspolytope _)
      rw [← faceCount_zero_eq hP, ← faceCount_eq_of_orderIso (isPolytope_crosspolytope _) hP e,
        faceCount_zero_eq (isPolytope_crosspolytope _), ncard_extremePoints_crosspolytope hd]
  · rintro ⟨hs, hn⟩
    refine affinelyIsomorphic_crosspolytope hP ?_ hs hn
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd

end TopComb.Polytopes
