module

public import TopComb.Polytopes.CombinatorialPolarity
public import TopComb.Polytopes.GaleDiagrams
public import TopComb.Polytopes.PascalRealizations
public import TopComb.Polytopes.PolarDuality

/-!
# The Gale diagram of the polar of Pascal's polytope

The polar polytope of `pascalPolytope` has dimension five, `10` vertices and `12` facets. Its Gale
diagram is the vector configuration of G. M. Ziegler, *Lectures on Polytopes*, p. 175. The vectors
have the numbers `0, …, 9` instead of `1, …, 10`.

## Main results

* `oneSidedPolar_pascalPolytope`, `convexIndependent_pascalPolar`: the polar polytope.
* `ncard_facets_pascalPolar`: it has twelve facets.
* `isGaleDiagram_pascalPolar`: the Gale diagram.
* `isFaceSet_pascalPolar`, `affineDim_pascalPolar_triangle`: the points `7`, `8`, `9` are the
  vertices of a face, which is a triangle.
* `isGaleDiagram_pascalHexagonPoints`: without the vectors `7`, `8`, `9` one gets a Gale diagram of
  a hexagon and the common point of its long diagonals.
* `nonneg_circuits_pascalGale`: the twelve positive circuits.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 6.23.
-/

@[expose] public section

noncomputable section

open Set Convex TopComb.VectorConfiguration TopComb.OrientedMatroid Module
open scoped RealInnerProductSpace

namespace TopComb.Polytopes

/-! ### The polar polytope -/

/-- The vertices of the polar polytope. -/
def pascalPolar (j : Fin 10) : EuclideanSpace ℝ (Fin 5) :=
  (pascalBound j : ℝ)⁻¹ • pascalNormalVector j

private theorem inner_pascalPolar (j : Fin 10) (x : EuclideanSpace ℝ (Fin 5)) :
    ⟪x, pascalPolar j⟫ = (pascalBound j : ℝ)⁻¹ * ⟪pascalNormalVector j, x⟫ := by
  rw [pascalPolar, inner_smul_right, real_inner_comm]

private theorem pascalPolytope_eq_polar :
    pascalPolytope = {x | ∀ a ∈ range pascalPolar, ⟪x, a⟫ ≤ 1} := by
  rw [pascalPolytope_eq]
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, forall_mem_range]
  refine forall_congr' fun j => ?_
  rw [inner_pascalPolar, inv_mul_le_iff₀ (pascalBound_pos j), mul_one]

/-- The polar polytope. -/
theorem oneSidedPolar_pascalPolytope :
    InnerProductSpace.oneSidedPolar pascalPolytope = convexHull ℝ (range pascalPolar) := by
  conv_lhs => rw [pascalPolytope_eq_polar]
  exact InnerProductSpace.oneSidedPolar_setOf_forall_le_one (finite_range _) (range_nonempty _)
    (pascalPolytope_eq_polar ▸ isPolytope_pascalPolytope.isBounded)

/-- The ten points are the vertices of the polar polytope. -/
theorem convexIndependent_pascalPolar : ConvexIndependent ℝ pascalPolar := by
  refine (convexIndependent_iff_isFaceSet_singleton (x := pascalPolar)).2 fun j => ?_
  let f : EuclideanSpace ℝ (Fin 5) →ᵃ[ℝ] ℝ :=
    -(functionalSub (innerSL ℝ (pascalFacetPoint j)) 1 : EuclideanSpace ℝ (Fin 5) →ᵃ[ℝ] ℝ)
  have hf : ∀ k, f (pascalPolar k) = 1 - ⟪pascalFacetPoint j, pascalPolar k⟫ := fun k => neg_sub _ _
  refine ⟨fun k => SignType.sign (f (pascalPolar k)),
    mem_covectors_pointMatroid.2 ⟨f, fun _ => rfl⟩, fun k => ?_, Set.ext fun k => ?_⟩
  · rw [sign_nonneg_iff, hf, sub_nonneg, inner_pascalPolar, inv_mul_le_iff₀ (pascalBound_pos k),
      mul_one]
    exact inner_pascalFacetPoint_le j k
  · rw [SignVector.mem_zeros, sign_eq_zero_iff, hf, sub_eq_zero, eq_comm, inner_pascalPolar,
      inv_mul_eq_iff_eq_mul₀ (pascalBound_pos k).ne', mul_one, inner_pascalFacetPoint_eq_iff]
    rfl

theorem affineSpan_pascalPolar : affineSpan ℝ (range pascalPolar) = ⊤ := by
  have h := InnerProductSpace.zero_mem_interior_oneSidedPolar isPolytope_pascalPolytope.isBounded
  rw [oneSidedPolar_pascalPolytope] at h
  exact affineSpan_eq_top_of_nonempty_interior ⟨0, h⟩

/-- Combinatorially polar polytopes: the facets of one correspond to the vertices of the other. -/
theorem IsCombinatoriallyPolar.ncard_facets {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Set E} {Q : Set F} (h : IsCombinatoriallyPolar P Q) (hP : IsPolytope P)
    (hQ : IsPolytope Q) (hd : 1 ≤ affineDim Q) :
    {G | IsFacet Q G}.ncard = (P.extremePoints ℝ).ncard := by
  obtain ⟨e⟩ := h
  symm
  refine ncard_congr (fun v hv => (OrderDual.ofDual (e ⟨{v}, (isFace_singleton_iff hP).2 hv⟩)).1)
    (fun v hv => (isFacet_orderIso_dual_iff hP hQ hd e _).2 ⟨v, hv, rfl⟩) (fun v w hv hw h => ?_)
    fun G hG => ?_
  · exact singleton_injective
      (congrArg Subtype.val (e.injective (OrderDual.ofDual.injective (Subtype.ext h))))
  · have h1 : e (e.symm (OrderDual.toDual ⟨G, hG.1⟩)) = OrderDual.toDual ⟨G, hG.1⟩ :=
      e.apply_symm_apply _
    obtain ⟨v, hv, h2⟩ := (isFacet_orderIso_dual_iff hP hQ hd e
      (e.symm (OrderDual.toDual ⟨G, hG.1⟩))).1 (by rw [h1]; exact hG)
    refine ⟨v, hv, ?_⟩
    have h3 : (⟨{v}, (isFace_singleton_iff hP).2 hv⟩ : FaceLattice P) =
        e.symm (OrderDual.toDual ⟨G, hG.1⟩) := Subtype.ext h2.symm
    rw [h3, h1]
    rfl

/-- The polar polytope has twelve facets. -/
theorem ncard_facets_pascalPolar :
    {G | IsFacet (convexHull ℝ (range pascalPolar)) G}.ncard = 12 := by
  have h : IsCombinatoriallyPolar pascalPolytope (convexHull ℝ (range pascalPolar)) := by
    rw [← oneSidedPolar_pascalPolytope]
    exact ⟨InnerProductSpace.dualFaceOrderIso isPolytope_pascalPolytope
      zero_mem_interior_pascalPolytope⟩
  have hQ := isPolytope_convexHull_range pascalPolar
  rw [h.ncard_facets isPolytope_pascalPolytope hQ
    (by rw [← h.affineDim_eq isPolytope_pascalPolytope hQ, affineDim_pascalPolytope]; norm_num),
    ncard_extremePoints_pascalPolytope]

/-! ### The Gale diagram -/

/-- **The vector configuration of p. 175** of G. M. Ziegler, *Lectures on Polytopes*: the center of
a triangular prism, its six vertices, and the centers of its three quadrilaterals; the first
coordinate is the sign. -/
def pascalGale : Fin 10 → Fin 4 → ℝ :=
  ![![-1, -1, -2, -2], ![1, 2, 0, 0], ![1, 2, 0, 6], ![1, 2, 6, 0], ![1, 0, 0, 0], ![1, 0, 0, 6],
    ![1, 0, 6, 0], ![-1, -1, 0, -3], ![-1, -1, -3, -3], ![-1, -1, -3, 0]]

/-- The values of the functionals at the multiples of a family of vectors with coordinates. -/
private theorem mem_values_smul_iff {n m : ℕ} {g : Fin n → Fin m → ℝ} {c l : Fin n → ℝ} :
    l ∈ values ℝ (fun j => c j • g j) ↔ ∃ y : Fin m → ℝ, ∀ j, c j * ∑ k, y k * g j k = l j := by
  rw [mem_values]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨fun k => φ (Pi.single k 1), fun j => ?_⟩
    rw [← hφ, map_smul, smul_eq_mul, φ.pi_apply_eq_sum_univ (g j)]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    have h : (fun i => if k = i then (1 : ℝ) else 0) = Pi.single k 1 := by
      ext i
      simp [Pi.single_apply, eq_comm]
    rw [smul_eq_mul, mul_comm, h]
  · rintro ⟨y, hy⟩
    refine ⟨∑ k, y k • LinearMap.proj k, fun j => ?_⟩
    rw [← hy, map_smul, smul_eq_mul]
    simp

/-- **The Gale diagram** of the polar polytope. -/
theorem isGaleDiagram_pascalPolar : IsGaleDiagram pascalPolar pascalGale := by
  let c : Fin 10 → ℝ := ![6, 3, 3, 3, 3, 3, 3, 4, 4, 4]
  refine ⟨c, fun j => by fin_cases j <;> simp [c], ?_⟩
  ext l
  have h1 := mem_values_smul_iff (g := pascalGale) (c := c) (l := l)
  have h2 : l ∈ dependences ℝ (fun j => ((1 : ℝ), pascalPolar j)) ↔
      ∑ j, l j = 0 ∧ ∀ i, ∑ j, l j * ((pascalBound j : ℝ)⁻¹ * pascalNormal j i) = 0 := by
    rw [mem_dependences_one_prod]
    refine and_congr_right fun _ => ?_
    rw [PiLp.ext_iff]
    refine forall_congr' fun i => ?_
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  rw [h1, h2]
  constructor
  · rintro ⟨y, hy⟩
    simp only [← hy]
    refine ⟨?_, fun i => ?_⟩
    · simp [Fin.sum_univ_succ, c, pascalGale]
      ring
    · fin_cases i <;> simp [Fin.sum_univ_succ, c, pascalGale, pascalNormal, pascalBound] <;> ring
  · rintro ⟨h3, h4⟩
    have e0 := h4 0
    have e1 := h4 1
    have e2 := h4 2
    have e3 := h4 3
    have e4 := h4 4
    simp [Fin.sum_univ_succ, pascalNormal, pascalBound] at h3 e0 e1 e2 e3 e4
    refine ⟨![l 4 / 3, (l 1 - l 4) / 6, (l 6 - l 4) / 18, (l 5 - l 4) / 18], fun j => ?_⟩
    fin_cases j <;> simp [Fin.sum_univ_succ, c, pascalGale] <;> linarith

/-- A hexagon and the common point of its long diagonals, which has the number `0`. In cyclic order
the vertices have the numbers `1, 5, 3, 4, 2, 6`. -/
def pascalHexagonPoints : Fin 7 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[0, -1], !₂[-1, 1], !₂[1, 0], !₂[0, 1], !₂[1, -1], !₂[-1, 0]]

/-- **The first seven vectors** are a Gale diagram of a hexagon and the common point of its long
diagonals. -/
theorem isGaleDiagram_pascalHexagonPoints : IsGaleDiagram pascalHexagonPoints
    fun j : Fin 7 => pascalGale (Fin.castLE (by decide) j) := by
  let c : Fin 7 → ℝ := ![6, 1, 1, 1, 1, 1, 1]
  refine ⟨c, fun j => by fin_cases j <;> simp [c], ?_⟩
  ext l
  have h1 := mem_values_smul_iff (g := fun j : Fin 7 => pascalGale (Fin.castLE (by decide) j))
    (c := c) (l := l)
  have h2 : l ∈ dependences ℝ (fun j => ((1 : ℝ), pascalHexagonPoints j)) ↔
      ∑ j, l j = 0 ∧ ∀ i, ∑ j, l j * pascalHexagonPoints j i = 0 := by
    rw [mem_dependences_one_prod]
    refine and_congr_right fun _ => ?_
    rw [PiLp.ext_iff]
    refine forall_congr' fun i => ?_
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  rw [h1, h2]
  constructor
  · rintro ⟨y, hy⟩
    simp only [← hy]
    refine ⟨?_, fun i => ?_⟩
    · simp [Fin.sum_univ_succ, c, pascalGale]
      ring
    · fin_cases i <;> simp [Fin.sum_univ_succ, c, pascalGale, pascalHexagonPoints] <;> ring
  · rintro ⟨h3, h4⟩
    have e0 := h4 0
    have e1 := h4 1
    simp [Fin.sum_univ_succ, pascalHexagonPoints] at h3 e0 e1
    refine ⟨![l 4, (l 1 - l 4) / 2, (l 6 - l 4) / 6, (l 5 - l 4) / 6], fun j => ?_⟩
    fin_cases j <;> simp [Fin.sum_univ_succ, c, pascalGale] <;> linarith

/-! ### Faces and positive circuits -/

/-- **Faces of the polar polytope from points of the polytope**: the vertices of the polar polytope
on the hyperplane of a point `w` of `pascalPolytope` are the vertices on a face. -/
theorem isFaceSet_pascalPolar {w : EuclideanSpace ℝ (Fin 5)}
    (hw : ∀ j, ⟪pascalNormalVector j, w⟫ ≤ pascalBound j) :
    (pointMatroid pascalPolar).IsFaceSet {j | ⟪pascalNormalVector j, w⟫ = pascalBound j} := by
  let f : EuclideanSpace ℝ (Fin 5) →ᵃ[ℝ] ℝ :=
    -(functionalSub (innerSL ℝ w) 1 : EuclideanSpace ℝ (Fin 5) →ᵃ[ℝ] ℝ)
  have hf : ∀ k, f (pascalPolar k) = 1 - ⟪w, pascalPolar k⟫ := fun k => neg_sub _ _
  refine ⟨fun k => SignType.sign (f (pascalPolar k)),
    mem_covectors_pointMatroid.2 ⟨f, fun _ => rfl⟩, fun k => ?_, Set.ext fun k => ?_⟩
  · rw [sign_nonneg_iff, hf, sub_nonneg, inner_pascalPolar, inv_mul_le_iff₀ (pascalBound_pos k),
      mul_one]
    exact hw k
  · rw [SignVector.mem_zeros, sign_eq_zero_iff, hf, sub_eq_zero, eq_comm, inner_pascalPolar,
      inv_mul_eq_iff_eq_mul₀ (pascalBound_pos k).ne', mul_one]
    rfl

/-- The points `7`, `8`, `9` are the vertices of a face of the polar polytope. -/
theorem isFaceSet_pascalPolar_triangle :
    (pointMatroid pascalPolar).IsFaceSet ({7, 8, 9} : Set (Fin 10)) := by
  have hv : ∀ j, ⟪pascalNormalVector j, (!₂[0, 0, -1, -1, -1] : EuclideanSpace ℝ (Fin 5))⟫ =
      ((![-3, -1, -1, -1, -1, -1, -1, 1, 1, 1] j : ℤ) : ℝ) := by
    intro j
    rw [inner_pascalNormalVector]
    fin_cases j <;> simp [Fin.sum_univ_five, pascalNormal]
    norm_num
  have h1 : ∀ j, (![-3, -1, -1, -1, -1, -1, -1, 1, 1, 1] : Fin 10 → ℤ) j ≤ pascalBound j ∧
      (![-3, -1, -1, -1, -1, -1, -1, 1, 1, 1] j = pascalBound j ↔ j = 7 ∨ j = 8 ∨ j = 9) := by
    decide
  convert isFaceSet_pascalPolar (w := !₂[0, 0, -1, -1, -1]) fun j => ?_ using 1
  · ext j
    exact (h1 j).2.symm.trans (by rw [mem_ofPred_eq, hv, Int.cast_inj])
  · rw [hv]
    exact_mod_cast (h1 j).1

/-- The face with the vertices `7`, `8`, `9` is a triangle. -/
theorem affineDim_pascalPolar_triangle :
    affineDim (convexHull ℝ (pascalPolar '' {7, 8, 9})) = 2 := by
  have h1 := finrank_span_image_one_prod (J := ({7, 8, 9} : Set (Fin 10))) ⟨7, by simp⟩ pascalPolar
  have h2 := finrank_span_eq_card (linearIndependent_one_prod_of_convexIndependent
    convexIndependent_pascalPolar (i := 7) (j := 8) (k := 9) (by decide) (by decide) (by decide))
  have h3 : (fun i => ((1 : ℝ), pascalPolar i)) '' {7, 8, 9} =
      range ![((1 : ℝ), pascalPolar 7), (1, pascalPolar 8), (1, pascalPolar 9)] := by
    simp only [image_insert_eq, image_singleton, Matrix.range_cons, Matrix.range_empty, union_empty,
      singleton_union]
  rw [h3, h2, Fintype.card_fin] at h1
  omega

private theorem slack_check : (∀ a, ∃ j, pascalSlack j a ≠ 0) ∧
    ∀ a b, (∀ j, pascalSlack j a = 0 → pascalSlack j b = 0) → a = b := by decide +kernel

private theorem isFaceSet_slack (a : Fin 12) :
    (pointMatroid pascalPolar).IsFaceSet {j | pascalSlack j a = 0} := by
  convert isFaceSet_pascalPolar (w := pascalPoints a) fun j => ?_ using 1
  · ext j
    rw [mem_ofPred_eq, mem_ofPred_eq, inner_pascalPoints, sub_eq_self, Int.cast_eq_zero]
  · rw [inner_pascalPoints, sub_le_self_iff]
    exact_mod_cast pascalSlack_nonneg j a

/-- Every proper face set of the polar polytope is contained in one of the twelve sets that come
from the vertices of `pascalPolytope`. -/
private theorem exists_subset_slack {J : Set (Fin 10)}
    (hJ : (pointMatroid pascalPolar).IsFaceSet J) (hne : J ≠ univ) :
    ∃ a, J ⊆ {j | pascalSlack j a = 0} := by
  obtain ⟨X, hX, h0, rfl⟩ := hJ
  obtain ⟨f, hf⟩ := mem_covectors_pointMatroid.1 hX
  have hf0 : ∀ j, 0 ≤ f (pascalPolar j) := fun j => sign_nonneg_iff.1 (hf j ▸ h0 j)
  have hz : ∀ j, j ∈ SignVector.zeros X ↔ f (pascalPolar j) = 0 := fun j => by
    rw [SignVector.mem_zeros, ← hf, sign_eq_zero_iff]
  -- the functional has the form `c - ⟪u, x⟫` with `0 < c`
  let u := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 5))).symm
    (LinearMap.toContinuousLinearMap f.linear)
  have hu : ∀ x, f x = ⟪u, x⟫ + f 0 := fun x => by
    rw [InnerProductSpace.toDual_symm_apply]
    simpa using f.map_vadd 0 x
  have hfb : ∀ j, pascalBound j * f (pascalPolar j) =
      ⟪pascalNormalVector j, u⟫ + pascalBound j * f 0 := fun j => by
    rw [hu, inner_pascalPolar, mul_add, mul_inv_cancel_left₀ (pascalBound_pos j).ne']
  have hsum := Finset.sum_congr rfl fun (j : Fin 10) (_ : j ∈ Finset.univ) =>
    congrArg ((![1, 1, 1, 1, 1, 1, 1, 3, 3, 3] : Fin 10 → ℝ) j * ·) (hfb j)
  have hc : 0 < f 0 := by
    have hpos : ∃ j, 0 < f (pascalPolar j) := by
      by_contra! h
      exact hne (eq_univ_of_forall fun j => (hz j).2 ((h j).antisymm (hf0 j)))
    have h1 : 0 < ∑ j, (![1, 1, 1, 1, 1, 1, 1, 3, 3, 3] : Fin 10 → ℝ) j *
        (pascalBound j * f (pascalPolar j)) := by
      have h2 : ∀ j, 0 < (![1, 1, 1, 1, 1, 1, 1, 3, 3, 3] : Fin 10 → ℝ) j := fun j => by
        fin_cases j <;> simp
      obtain ⟨j, hj⟩ := hpos
      exact Finset.sum_pos' (fun k _ => mul_nonneg (h2 k).le
        (mul_nonneg (pascalBound_pos k).le (hf0 k))) ⟨j, Finset.mem_univ j,
          mul_pos (h2 j) (mul_pos (pascalBound_pos j) hj)⟩
    rw [hsum] at h1
    simp only [inner_pascalNormalVector] at h1
    simp [Fin.sum_univ_succ, pascalNormal, pascalBound] at h1
    linarith
  -- the point `w` of the polytope
  let w := -((f 0)⁻¹ • u)
  have hw : ∀ j, f 0 * (pascalBound j - ⟪pascalNormalVector j, w⟫) =
      pascalBound j * f (pascalPolar j) := fun j => by
    rw [hfb, inner_neg_right, inner_smul_right, sub_neg_eq_add, mul_add,
      mul_inv_cancel_left₀ hc.ne']
    ring
  have hwP : w ∈ pascalPolytope := by
    rw [pascalPolytope_eq]
    intro j
    have h1 : 0 ≤ f 0 * (pascalBound j - ⟪pascalNormalVector j, w⟫) :=
      hw j ▸ mul_nonneg (pascalBound_pos j).le (hf0 j)
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h1 hc)
  by_contra! h
  classical
  let K := Finset.univ.filter (· ∈ SignVector.zeros X)
  let n := ∑ j ∈ K, pascalNormalVector j
  have hn : ∀ x, ⟪n, x⟫ = ∑ j ∈ K, ⟪pascalNormalVector j, x⟫ := fun x => sum_inner _ _ _
  have h2 : pascalPolytope ⊆ {x | ⟪n, x⟫ < ∑ j ∈ K, (pascalBound j : ℝ)} := by
    refine convexHull_min ?_ (convex_halfSpace_lt
      ⟨inner_add_right _, fun c x => inner_smul_right _ x c⟩ _)
    rintro _ ⟨a, rfl⟩
    obtain ⟨j, hj, hj'⟩ := not_subset.1 (h a)
    rw [mem_ofPred_eq, hn]
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩, ?_⟩
    · rw [inner_pascalPoints, sub_le_self_iff]
      exact_mod_cast pascalSlack_nonneg k a
    · rw [inner_pascalPoints, sub_lt_self_iff]
      exact_mod_cast (pascalSlack_nonneg j a).lt_of_ne fun h3 => hj' h3.symm
  have h4 : ⟪n, w⟫ < ∑ j ∈ K, (pascalBound j : ℝ) := h2 hwP
  refine h4.ne ?_
  rw [hn]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h3 := hw j
  rw [(hz j).1 (Finset.mem_filter.1 hj).2, mul_zero] at h3
  exact (sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hc.ne')).symm

/-- **The positive circuits** of the Gale diagram: their supports are the twelve sets of the numbers
of the inequalities that are strict at one of the points `pascalPoints a`. -/
theorem nonneg_circuits_pascalGale :
    {J | ∃ C ∈ (ofVectors ℝ pascalGale).circuits, (∀ j, 0 ≤ C j) ∧ {j | C j ≠ 0} = J} =
      range fun a => {j | pascalSlack j a ≠ 0} := by
  have hne : ∀ a, {j | pascalSlack j a = 0} ≠ univ := fun a h => by
    obtain ⟨j, hj⟩ := slack_check.1 a
    exact hj (eq_univ_iff_forall.1 h j)
  have key : ∀ J, Maximal (fun J => (pointMatroid pascalPolar).IsFaceSet J ∧ J ≠ univ) J ↔
      ∃ a, {j | pascalSlack j a = 0} = J := by
    intro J
    constructor
    · intro h
      obtain ⟨a, ha⟩ := exists_subset_slack h.prop.1 h.prop.2
      exact ⟨a, (h.eq_of_subset ⟨isFaceSet_slack a, hne a⟩ ha).symm⟩
    · rintro ⟨a, rfl⟩
      refine ⟨⟨isFaceSet_slack a, hne a⟩, fun K hK hle => ?_⟩
      obtain ⟨b, hb⟩ := exists_subset_slack hK.1 hK.2
      obtain rfl := slack_check.2 a b fun j hj => hb (hle hj)
      exact hb
  ext J
  constructor
  · rintro ⟨C, hC, h0, rfl⟩
    obtain ⟨a, ha⟩ := (key _).1 (isGaleDiagram_pascalPolar.maximal_isFaceSet_iff.2 ⟨C, hC, h0, rfl⟩)
    exact ⟨a, congrArg compl ha⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨C, hC, h0, h1⟩ := isGaleDiagram_pascalPolar.maximal_isFaceSet_iff.1 ((key _).2 ⟨a, rfl⟩)
    exact ⟨C, hC, h0, congrArg compl h1⟩

end TopComb.Polytopes
