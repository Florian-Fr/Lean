module

public import TopComb.CubeColorings.ConeSections
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Convex.Combination

/-!
# Generic fibres of degenerate simplex maps

Let `w_0, …, w_{j+1}` be points of an affine space whose affine hull has the dimension `j`, and let
`f` be the affine map from the simplex of dimension `j + 1` that maps the vertices to these points.
A point `y` of the image of `f` that is not in the images of the faces of codimension two lies in
the images of exactly two facets. This is Lemma 5.3 of H. Wu and N. Yang, arXiv:2607.19276.

## Main definitions

* `TopComb.CubeColorings.simplexMap`: the affine map `f`, on the set
  `TopComb.CubeColorings.coordSimplex`.
* `TopComb.CubeColorings.facetImage`, `TopComb.CubeColorings.codimTwoImage`: the images `F_i` of the
  facets, and the union of the images of the faces of codimension two.

## Main results

* `TopComb.CubeColorings.facetImage_subset_codimTwoImage`: equation (5) of arXiv:2607.19276.
* `TopComb.CubeColorings.ncard_facetImage_of_notMem_codimTwoImage`: Lemma 5.3 of arXiv:2607.19276.
-/

@[expose] public section

open Module Set

namespace TopComb.CubeColorings

variable {j : ℕ} {E P : Type*} [AddCommGroup E] [Module ℝ E] [AddTorsor E P]

/-- The standard simplex `Δ` with `n` vertices, the set of the points of `ℝⁿ` with nonnegative
coordinates of sum `1`. -/
def coordSimplex (n : ℕ) : Set (Fin n → ℝ) := {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1}

theorem single_mem_coordSimplex {n : ℕ} (i : Fin n) : Pi.single i 1 ∈ coordSimplex n :=
  ⟨fun k => by by_cases h : k = i <;> simp [h], by simp⟩

theorem convex_coordSimplex (n : ℕ) : Convex ℝ (coordSimplex n) := by
  intro s hs t ht a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hs.1 i)) (mul_nonneg hb (ht.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hs.2, ht.2, mul_one, hab]

/-- The affine map `t ↦ ∑ i, t i • w i` from the standard simplex to an affine space. It is defined
for all `t`, and used for the points of the simplex. -/
noncomputable def simplexMap {n : ℕ} (w : Fin n → P) (t : Fin n → ℝ) : P :=
  Finset.univ.affineCombination ℝ w t

/-- The image `F_i` of the facet `t i = 0` of the standard simplex. -/
noncomputable def facetImage {n : ℕ} (w : Fin n → P) (i : Fin n) : Set P :=
  simplexMap w '' {t ∈ coordSimplex n | t i = 0}

/-- The image of the union of the faces of codimension two of the standard simplex. -/
noncomputable def codimTwoImage {n : ℕ} (w : Fin n → P) : Set P :=
  simplexMap w '' {t ∈ coordSimplex n | ∃ i k, i ≠ k ∧ t i = 0 ∧ t k = 0}

theorem simplexMap_eq {n : ℕ} (w : Fin n → P) (b : P) {t : Fin n → ℝ} (ht : ∑ i, t i = 1) :
    simplexMap w t = (∑ i, t i • (w i -ᵥ b)) +ᵥ b := by
  rw [simplexMap, Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ ht b,
    Finset.weightedVSubOfPoint_apply]

theorem simplexMap_comp_succAbove {n : ℕ} (w : Fin (n + 1) → P) (i : Fin (n + 1))
    {t : Fin (n + 1) → ℝ} (ht : ∑ i, t i = 1) (hi : t i = 0) :
    simplexMap (w ∘ i.succAbove) (t ∘ i.succAbove) = simplexMap w t := by
  have ht' : ∑ k, (t ∘ i.succAbove) k = 1 := by
    rwa [Fin.sum_univ_succAbove _ i, hi, zero_add] at ht
  rw [simplexMap_eq w (w i) ht, simplexMap_eq _ (w i) ht', Fin.sum_univ_succAbove _ i, hi,
    zero_smul, zero_add]
  rfl

/-- The set `F_i` is the image of the standard simplex under the map for the other points. -/
theorem facetImage_eq {n : ℕ} (w : Fin (n + 1) → P) (i : Fin (n + 1)) :
    facetImage w i = simplexMap (w ∘ i.succAbove) '' coordSimplex n := by
  ext y
  constructor
  · rintro ⟨t, ⟨ht, hi⟩, rfl⟩
    refine ⟨t ∘ i.succAbove, ⟨fun k => ht.1 _, ?_⟩, simplexMap_comp_succAbove w i ht.2 hi⟩
    have h := ht.2
    rwa [Fin.sum_univ_succAbove _ i, hi, zero_add] at h
  · rintro ⟨t, ht, rfl⟩
    have h1 : ∑ k, (i.insertNth 0 t : Fin (n + 1) → ℝ) k = 1 := by
      simpa [Fin.sum_univ_succAbove _ i] using ht.2
    refine ⟨i.insertNth 0 t, ⟨⟨fun k => ?_, h1⟩, by simp⟩, ?_⟩
    · cases k using Fin.succAboveCases i with
      | x => simp
      | p k => simpa using ht.1 k
    · rw [← simplexMap_comp_succAbove w i h1 (by simp)]
      congr 1
      ext k
      simp

/-- For points of a vector space the image of the standard simplex is the convex hull. -/
theorem simplexMap_image_coordSimplex {n : ℕ} (w : Fin n → E) :
    simplexMap w '' coordSimplex n = convexHull ℝ (range w) := by
  have h : ∀ t : Fin n → ℝ, ∑ i, t i = 1 → simplexMap w t = ∑ i, t i • w i := fun t ht => by
    rw [simplexMap, Finset.affineCombination_eq_linear_combination _ _ _ ht]
  refine Subset.antisymm ?_ (convexHull_min ?_ ?_)
  · rintro _ ⟨t, ht, rfl⟩
    rw [h t ht.2]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => ht.1 i) ht.2
      fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩
  · rintro _ ⟨i, rfl⟩
    classical
    exact ⟨Pi.single i 1, single_mem_coordSimplex i, by
      rw [h _ (single_mem_coordSimplex i).2]; simp [Pi.single_apply]⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ a b ha hb hab
    have hm := convex_coordSimplex n hs ht ha hb hab
    refine ⟨_, hm, ?_⟩
    rw [h _ hm.2, h _ hs.2, h _ ht.2, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    simp [add_smul, mul_smul]

/-- For points of a vector space, `F_i = conv {w k | k ≠ i}`. -/
theorem facetImage_eq_convexHull {n : ℕ} (w : Fin (n + 1) → E) (i : Fin (n + 1)) :
    facetImage w i = convexHull ℝ (range (w ∘ i.succAbove)) := by
  rw [facetImage_eq, simplexMap_image_coordSimplex]

/-- A point of `F_i` outside the images of the faces of codimension two exists only if the points
`w k` with `k ≠ i` are affinely independent. -/
theorem affineIndependent_of_mem_facetImage {w : Fin (j + 2) → P} {y : P} (hy : y ∉ codimTwoImage w)
    {i : Fin (j + 2)} (hi : y ∈ facetImage w i) : AffineIndependent ℝ (w ∘ i.succAbove) := by
  obtain ⟨t, ⟨ht, hti⟩, rfl⟩ := hi
  rw [affineIndependent_iff_of_fintype]
  intro η hη hη0
  by_contra! hne
  let ξ : Fin (j + 2) → ℝ := i.insertNth 0 η
  have hξi : ξ i = 0 := by simp [ξ]
  have hξk : ∀ k, ξ (i.succAbove k) = η k := fun k => by simp [ξ]
  have hξs : ∑ k, ξ k = 0 := by rw [Fin.sum_univ_succAbove _ i, hξi, zero_add]; simpa [hξk] using hη
  have hξ0 : ∑ k, ξ k • (w k -ᵥ w i) = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hη (w i),
      Finset.weightedVSubOfPoint_apply] at hη0
    rw [Fin.sum_univ_succAbove _ i, hξi, zero_smul, zero_add]
    simpa [hξk] using hη0
  obtain ⟨m, hm⟩ := hne
  have h2 : ∃ i, 0 < ξ i := by
    by_contra! h
    exact hm ((hξk m).symm.trans ((Finset.sum_eq_zero_iff_of_nonpos fun k _ => h k).1 hξs _
      (Finset.mem_univ _)))
  have h3 : ∃ i, ξ i < 0 := by
    by_contra! h
    exact hm ((hξk m).symm.trans ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => h k).1 hξs _
      (Finset.mem_univ _)))
  obtain ⟨p, q, hp0, hq0, h, ⟨k, hk, hkp⟩, -⟩ :=
    exists_segment t ξ ht.1 h2 h3
  have hs : ∑ l, (t l + ξ l * p) = 1 := by
    rw [Finset.sum_add_distrib, ht.2, ← Finset.sum_mul, hξs, zero_mul, add_zero]
  refine hy ⟨fun l => t l + ξ l * p, ⟨⟨(h p).2 ⟨le_rfl, hp0.trans hq0⟩, hs⟩, i, k, ?_, ?_, hkp⟩, ?_⟩
  · rintro rfl
    exact hk.ne' hξi
  · change t i + ξ i * p = 0
    rw [hti, hξi, zero_mul, zero_add]
  · rw [simplexMap_eq w (w i) hs, simplexMap_eq w (w i) ht.2]
    congr 1
    simp only [add_smul, Finset.sum_add_distrib, mul_comm _ p, mul_smul, ← Finset.smul_sum, hξ0,
      smul_zero, add_zero]

/-- The dimension of the image of the standard simplex is that of the affine hull of the points. -/
theorem vectorSpan_simplexMap_image {n : ℕ} (w : Fin n → P) :
    vectorSpan ℝ (simplexMap w '' coordSimplex n) = vectorSpan ℝ (range w) := by
  classical
  refine le_antisymm ?_ (vectorSpan_mono ℝ ?_)
  · rw [← direction_affineSpan ℝ (range w), ← direction_affineSpan ℝ (_ '' _)]
    refine AffineSubspace.direction_le (affineSpan_le.2 ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact affineCombination_mem_affineSpan ht.2 w
  · rintro _ ⟨i, rfl⟩
    exact ⟨Pi.single i 1, single_mem_coordSimplex i,
      Finset.univ.affineCombination_of_eq_one_of_eq_zero _ _ (Finset.mem_univ i) (by simp)
        fun k _ hk => by simp [hk]⟩

/-- **The images of the facets of low dimension** (equation (5) of arXiv:2607.19276): if the
dimension of `F_i` is less than `j`, then `F_i` is contained in the union of the images of the
faces of codimension two. -/
theorem facetImage_subset_codimTwoImage {w : Fin (j + 2) → P} {i : Fin (j + 2)}
    (h : finrank ℝ (vectorSpan ℝ (facetImage w i)) < j) : facetImage w i ⊆ codimTwoImage w := by
  intro y hy
  by_contra hy'
  rw [facetImage_eq, vectorSpan_simplexMap_image,
    (affineIndependent_of_mem_facetImage hy' hy).finrank_vectorSpan (Fintype.card_fin _)] at h
  exact lt_irrefl _ h

/-- **Generic fibres of a degenerate simplex map** (Lemma 5.3 of arXiv:2607.19276, with `j + 1` in
place of `j`). Let `w_0, …, w_{j+1}` be points of an affine space whose affine hull has the
dimension `j`, and let `f` be the affine map from the simplex of dimension `j + 1` that maps the
vertices to these points. Let `y` be a point outside the images of the faces with at most `j`
vertices. If `y` is in the image of `f`, then exactly two of the images `F_i` of the facets contain
`y`; otherwise none contains `y`. In both cases the number of the indices `i` for which `F_i`
contains `y` and has the dimension `j` is zero modulo two. -/
theorem ncard_facetImage_of_notMem_codimTwoImage {w : Fin (j + 2) → P}
    (hw : finrank ℝ (vectorSpan ℝ (range w)) = j) {y : P} (hy : y ∉ codimTwoImage w) :
    (y ∈ simplexMap w '' coordSimplex (j + 2) → {i | y ∈ facetImage w i}.ncard = 2) ∧
    (y ∉ simplexMap w '' coordSimplex (j + 2) → ∀ i, y ∉ facetImage w i) ∧
    ({i | y ∈ facetImage w i ∧
      finrank ℝ (vectorSpan ℝ (facetImage w i)) = j}.ncard : ZMod 2) = 0 := by
  have hn : y ∉ simplexMap w '' coordSimplex (j + 2) → ∀ i, y ∉ facetImage w i :=
    fun h i hi => h (let ⟨t, ht, h⟩ := hi; ⟨t, ht.1, h⟩)
  have h2 : y ∈ simplexMap w '' coordSimplex (j + 2) →
      {i | y ∈ facetImage w i}.ncard = 2 := by
    intro hyf
    -- the points as vectors `(1, w i - w 0)`
    let v : Fin (j + 2) → ℝ × E := fun i => (1, w i -ᵥ w 0)
    have hv : ∀ t : Fin (j + 2) → ℝ, ∑ i, t i • v i = (∑ i, t i, ∑ i, t i • (w i -ᵥ w 0)) :=
      fun t => by simp [v, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    have key : ∀ t : Fin (j + 2) → ℝ, ∑ i, t i • v i = (1, y -ᵥ w 0) ↔
        ∑ i, t i = 1 ∧ simplexMap w t = y := fun t => by
      rw [hv, Prod.mk.injEq]
      refine and_congr_right fun ht => ?_
      rw [simplexMap_eq w (w 0) ht]
      exact ⟨fun h => by rw [h, vsub_vadd], fun h => by rw [← h, vadd_vsub]⟩
    have hspan : Submodule.span ℝ (range v) =
        (⊤ : Submodule ℝ ℝ).prod (vectorSpan ℝ (range w)) := by
      rw [vectorSpan_range_eq_span_range_vsub_right ℝ w 0]
      refine le_antisymm (Submodule.span_le.2 ?_) ?_
      · rintro _ ⟨i, rfl⟩
        exact ⟨trivial, Submodule.subset_span ⟨i, rfl⟩⟩
      · rintro ⟨a, u⟩ ⟨-, hu⟩
        obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hu
        have h1 : ((a, ∑ i, c i • (w i -ᵥ w 0)) : ℝ × E) =
            ∑ i, c i • v i + (a - ∑ i, c i) • v 0 := by
          rw [hv]
          simp [v]
        rw [h1]
        exact add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨i, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    have hrank : finrank ℝ (Submodule.span ℝ (range v)) + 1 = Fintype.card (Fin (j + 2)) := by
      have := finiteDimensional_vectorSpan_range ℝ w
      have h1 : (⊤ : Submodule ℝ ℝ).prod (vectorSpan ℝ (range w)) = LinearMap.range
          ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (vectorSpan ℝ (range w)).subtype) := by
        rw [LinearMap.range_prodMap, LinearMap.range_id, Submodule.range_subtype]
      rw [hspan, h1, LinearMap.finrank_range_of_inj
        (Prod.map_injective.2 ⟨Function.injective_id, Subtype.val_injective⟩), finrank_prod, hw,
        finrank_self, Fintype.card_fin]
      omega
    have h0 : 0 ∉ convexHull ℝ (range v) := fun h => by
      have h1 : convexHull ℝ (range v) ⊆ {z | z.1 = 1} := by
        refine convexHull_min (by rintro _ ⟨i, rfl⟩; rfl) ?_
        exact (convex_singleton (1 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ E)
      exact zero_ne_one (h1 h)
    obtain ⟨t, ht, hty⟩ := hyf
    obtain ⟨i, k, hik, h⟩ := exists_two_facets_of_mem_cone hrank h0 (y := (1, y -ᵥ w 0))
      (mem_hull_range_iff.2 ⟨t, ht.1, (key t).2 ⟨ht.2, hty⟩⟩) fun t ht h i k hi hk => by
        by_contra hik
        obtain ⟨h1, h2⟩ := (key t).1 h
        exact hy ⟨t, ⟨⟨ht, h1⟩, i, k, hik, hi, hk⟩, h2⟩
    rw [ncard_eq_two]
    refine ⟨i, k, hik, Set.ext fun m => ?_⟩
    rw [mem_insert_iff, mem_singleton_iff, ← h m]
    constructor
    · rintro ⟨t, ⟨ht, hm⟩, h⟩
      exact ⟨t, ht.1, (key t).2 ⟨ht.2, h⟩, hm⟩
    · rintro ⟨t, ht, h, hm⟩
      obtain ⟨h1, h2⟩ := (key t).1 h
      exact ⟨t, ⟨⟨ht, h1⟩, hm⟩, h2⟩
  refine ⟨h2, hn, ?_⟩
  have h3 : {i | y ∈ facetImage w i ∧ finrank ℝ (vectorSpan ℝ (facetImage w i)) = j} =
      {i | y ∈ facetImage w i} := by
    refine Set.ext fun i => and_iff_left_of_imp fun hi => ?_
    rw [facetImage_eq, vectorSpan_simplexMap_image]
    exact (affineIndependent_of_mem_facetImage hy hi).finrank_vectorSpan (Fintype.card_fin _)
  rw [h3]
  by_cases h : y ∈ simplexMap w '' coordSimplex (j + 2)
  · rw [h2 h]
    rfl
  · have h4 : {i | y ∈ facetImage w i} = ∅ := Set.eq_empty_of_forall_notMem (hn h)
    rw [h4, ncard_empty, Nat.cast_zero]

end TopComb.CubeColorings
