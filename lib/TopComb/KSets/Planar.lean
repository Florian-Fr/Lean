module

public import TopComb.Incidences.KSets
public import TopComb.KSets.Counting
public import TopComb.KSets.OrientationForms
import Mathlib.Tactic.FinCases

/-!
# k-sets and k-facets in the plane

For a finite set `X` in the plane, `TopComb.Incidences.kSets X k` is the set of the subsets of `X`
with `k` elements that are cut off by a line, and `TopComb.Incidences.directedKEdges X k` is the set
of the pairs `(p, q)` of different points of `X` such that exactly `k` points of `X` lie to the left
of the directed line from `p` to `q`. These notions agree with the `k`-sets and the `k`-facets of
`X` as a set of points of a space of dimension two: the pair `(p, q)` corresponds to the set
`{p, q}` with the left side of the directed line as the positive side.

## Main results

* `TopComb.KSets.isSide_pair_iff`: the sides of two points `p`, `q` are the left and the right side
  of the directed line from `p` to `q`.
* `TopComb.KSets.ncard_kFacets_plane`: **the number of `k`-facets of `X` is the number of directed
  `k`-edges**.
* `TopComb.KSets.ncard_kSets_plane`: the number of `k`-sets.
* `TopComb.KSets.ncard_kFacets_plane_le`: the bound of Dey for families of points.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.1.
* T. K. Dey, *Improved bounds for planar k-sets and related problems*, Discrete Comput. Geom. 19
  (1998), 373–382.
-/

@[expose] public section

noncomputable section

open Module Finset EuclideanSpace TopComb.Incidences

namespace TopComb.KSets

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {X : Finset ℝ²} {k : ℕ} {p q r : ℝ²}

/-- The signed area is the determinant of the matrix with the rows `(p, 1)`, `(q, 1)`, `(r, 1)`. -/
theorem orientationForm_plane (p q r : ℝ²) : orientationForm ![p, q] r = signedArea p q r := by
  have h : bordered ![p, q] (appendOne r) = !![p 0, p 1, 1; q 0, q 1, 1; r 0, r 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [orientationForm_apply, h, Matrix.det_fin_three, signedArea]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val]
  ring

theorem signedArea_swap (p q r : ℝ²) : signedArea q p r = -signedArea p q r := by
  unfold signedArea
  ring

/-- **The two sides of two points in the plane** are the left side and the right side of the
directed line through the points. -/
theorem isSide_pair_iff (hpq : p ≠ q) {H : Set ℝ²} : IsSide {p, q} H ↔
    H = {r | 0 < signedArea p q r} ∨ H = {r | 0 < signedArea q p r} := by
  have h1 : AffineIndependent ℝ ![p, q] := affineIndependent_of_ne ℝ hpq
  have h2 := isSide_range_iff two_pos h1 (H := H)
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union] at h2
  simp only [orientationForm_plane] at h2
  simpa only [signedArea_swap p q, Left.neg_pos_iff] using h2

private theorem left_ne_right (hpq : p ≠ q) :
    {r | 0 < signedArea p q r} ≠ {r | 0 < signedArea q p r} := by
  have h1 : AffineIndependent ℝ ![p, q] := affineIndependent_of_ne ℝ hpq
  have h2 := setOf_pos_ne_setOf_neg ((linear_orientationForm_ne_zero_iff two_pos).2 h1)
  simp only [orientationForm_plane] at h2
  simpa only [signedArea_swap p q, Left.neg_pos_iff] using h2

/-- **The `k`-facets of a finite set in the plane are the directed `k`-edges**: the directed
`k`-edge `(p, q)` is the set `{p, q}` with the left side of the directed line from `p` to `q`. -/
theorem ncard_kFacets_plane (X : Finset ℝ²) (k : ℕ) :
    (kFacets ((↑) : X → ℝ²) k).ncard = #(directedKEdges X k) := by
  classical
  have hcount : ∀ p q : ℝ², {x | x ∈ X ∧ x ∈ {r | 0 < signedArea p q r}}.ncard =
      #{r ∈ X | 0 < signedArea p q r} := fun p q => by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  rw [ncard_kFacets_coe, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun e _ => ({e.1, e.2}, {r | 0 < signedArea e.1 e.2 r}))
    ?_ ?_ ?_
  · rintro ⟨p, q⟩ h
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 (mem_coe.1 h)
    obtain ⟨hp, hq⟩ := mem_product.1 h1
    refine ⟨insert_subset hp (singleton_subset_iff.2 hq), ?_, ?_, (hcount p q).trans ?_⟩
    · rw [finrank_euclideanSpace_fin]
      exact card_pair h2
    · rw [coe_pair]
      exact (isSide_pair_iff h2).2 (.inl rfl)
    · convert h3
  · rintro ⟨p, q⟩ ⟨p', q'⟩ h - he
    obtain ⟨-, h2, -⟩ := mem_filter.1 (mem_coe.1 h)
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 he
    have h5 : ({p, q} : Set ℝ²) = {p', q'} := by
      rw [← coe_pair, ← coe_pair]
      exact congrArg _ h3
    rcases Set.pair_eq_pair_iff.1 h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h4 (left_ne_right h2)
  · rintro ⟨T, H⟩ ⟨h1, h2, h3, h4⟩
    rw [finrank_euclideanSpace_fin] at h2
    obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 h2
    simp only [coe_pair] at h3
    have hp : p ∈ X := h1 (by simp)
    have hq : q ∈ X := h1 (by simp)
    rcases (isSide_pair_iff hpq).1 h3 with rfl | rfl
    · refine ⟨(p, q), mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨hp, hq⟩, hpq, ?_⟩), rfl⟩
      convert (hcount p q).symm.trans h4
    · refine ⟨(q, p), mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨hq, hp⟩, hpq.symm, ?_⟩), ?_⟩
      · convert (hcount q p).symm.trans h4
      · exact Prod.ext (pair_comm q p) rfl

/-- **The `k`-sets of a finite set in the plane** are the subsets with `k` elements that are cut off
by a line. -/
theorem ncard_kSets_plane (X : Finset ℝ²) (k : ℕ) :
    (kSets ((↑) : X → ℝ²) k).ncard = #(Incidences.kSets X k) := by
  classical
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun S _ => S.map (Function.Embedding.subtype _)) (fun S hS => ?_)
    (fun S T _ _ h => map_injective _ h) fun S hS => ?_
  · obtain ⟨h1, f, -, h2⟩ := mem_kSets_iff.1 hS
    refine mem_coe.2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨fun x hx => ?_, (card_map _).trans h1⟩,
      -f.linear, f 0, ?_⟩)
    · obtain ⟨y, -, rfl⟩ := mem_map.1 hx
      exact y.2
    · ext x
      have h4 : f x = f.linear x + f 0 := by
        have := f.linear_apply_vsub x 0
        simp only [vsub_eq_sub, sub_zero] at this
        linarith
      simp only [mem_map, Function.Embedding.subtype_apply, Subtype.exists, exists_and_right,
        exists_eq_right, mem_filter, LinearMap.neg_apply]
      constructor
      · rintro ⟨h5, h6⟩
        exact ⟨h5, by linarith [(h2 _).1 h6]⟩
      · rintro ⟨h5, h6⟩
        exact ⟨h5, (h2 _).2 (by simp only; linarith)⟩
  · obtain ⟨h1, f, c, h2⟩ := mem_filter.1 (mem_coe.1 hS)
    obtain ⟨hSX, h1⟩ := mem_powersetCard.1 h1
    have h3 : (univ.filter fun x : X => f x < c).map (Function.Embedding.subtype _) = S := by
      ext x
      rw [h2]
      simp [and_comm]
    refine ⟨univ.filter fun x : X => f x < c, mem_kSets_iff_exists.2 ⟨?_, ?_⟩, h3⟩
    · rw [← h1, ← h3, card_map]
    · refine ⟨AffineMap.const ℝ _ c - f.toAffineMap, fun x => ?_⟩
      simp

/-- **The bound of Dey** for families of `n` points in general position in the plane: at most
`8 (k + 1)^(1/3) n` facets have exactly `k` points on the positive side. -/
theorem ncard_kFacets_plane_le {ι : Type*} [Finite ι] {p : ι → ℝ²} (hp : InGeneralPosition p)
    (k : ℕ) : ((kFacets p k).ncard : ℝ) ≤ 8 * ((k : ℝ) + 1) ^ (1 / 3 : ℝ) * Nat.card ι := by
  classical
  have := Fintype.ofFinite ι
  have hinj := hp.injective two_pos
  let X : Finset ℝ² := univ.image p
  let e : ι ≃ X := Equiv.ofBijective (fun i => ⟨p i, mem_image_of_mem _ (mem_univ i)⟩)
    ⟨fun i j h => hinj (congrArg Subtype.val h), fun x => by
      obtain ⟨i, -, hi⟩ := mem_image.1 x.2
      exact ⟨i, Subtype.ext hi⟩⟩
  have he : ((↑) : X → ℝ²) ∘ e = p := rfl
  have h1 : #X = Nat.card ι := by
    rw [card_image_of_injective _ hinj, card_univ, Nat.card_eq_fintype_card]
  rw [← he, ncard_kFacets_comp_equiv, ncard_kFacets_plane, ← h1]
  refine card_directedKEdges_le (fun x hx y hy z hz hxy hxz hyz h => ?_) k
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  obtain ⟨j, -, rfl⟩ := mem_image.1 hy
  obtain ⟨l, -, rfl⟩ := mem_image.1 hz
  have h2 : Function.Injective ![i, j, l] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have h3 := (hp.comp_injective h2).affineIndependent_of_card_le (by simp)
  refine affineIndependent_iff_not_collinear_set.1 ?_ h
  convert h3 using 1
  funext a
  fin_cases a <;> rfl

end TopComb.KSets
