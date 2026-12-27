module

public import TopComb.Polytopes.FacetInequalities
public import TopComb.Polytope.Simplex
public import TopComb.KSets.Counting

/-!
# The 0-facets are the facets of the convex hull

Let `p i` be at least `d + 1` points in general position in `ℝ^d`, `d ≥ 1`. The convex hull of `d`
of the points is a facet of the convex hull of all points if and only if no point is on one of the
two sides of the hyperplane through the `d` points. So the `0`-facets correspond to the facets of
the convex hull. (For exactly `d` points both orientations of the only simplex are `0`-facets.)

## Main results

* `TopComb.KSets.isFacet_iff_exists_mem_kFacets`: **the facets of the convex hull are the convex
  hulls of the `0`-facets**.
* `TopComb.KSets.ncard_kFacets_zero`: the number of `0`-facets is the number of facets.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.1.
-/

@[expose] public section

open Module Finset EuclideanSpace Convex

namespace TopComb.KSets

variable {ι : Type*} {d : ℕ} {p : ι → EuclideanSpace ℝ (Fin d)} {T : Finset ι}

/-- The part of the convex hull of finitely many points in a supporting hyperplane is the convex
hull of the points in the hyperplane. -/
theorem convexHull_range_inter_zero {V : Type*} [AddCommGroup V] [Module ℝ V] [Finite ι]
    {p : ι → V} {g : V →ᵃ[ℝ] ℝ} (h : ∀ i, g (p i) ≤ 0) :
    {x ∈ convexHull ℝ (Set.range p) | g x = 0} = convexHull ℝ (p '' {i | g (p i) = 0}) := by
  classical
  have := Fintype.ofFinite ι
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ ?_)
  · rintro x ⟨hx, h0⟩
    rw [convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s, w, hw, h1, rfl⟩ := hx
    rw [Finset.map_affineCombination _ _ _ h1, affineCombination_eq_linear_combination _ _ _ h1]
      at h0
    have h2 := (sum_eq_zero_iff_of_nonpos fun i hi =>
      mul_nonpos_of_nonneg_of_nonpos (hw i hi) (h i)).1 h0
    have h3 : ∀ i ∈ s, w i ≠ 0 → g (p i) = 0 := fun i hi h4 =>
      (mul_eq_zero.1 (h2 i hi)).resolve_left h4
    rw [affineCombination_eq_linear_combination _ _ _ h1, ← sum_filter_of_ne
      (p := fun i => g (p i) = 0) fun i hi h4 => h3 i hi fun h5 => h4 (by rw [h5, zero_smul])]
    rw [← sum_filter_of_ne h3] at h1
    refine (convex_convexHull ℝ _).sum_mem (fun i hi => hw i (mem_filter.1 hi).1) h1 fun i hi => ?_
    exact subset_convexHull ℝ _ ⟨i, (mem_filter.1 hi).2, rfl⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, hi⟩
  · exact (convex_convexHull ℝ _).inter
      ((convex_singleton (0 : ℝ)).affine_preimage g)

/-- `d + 1` or more points in general position span the whole space. -/
theorem affineDim_range (hp : InGeneralPosition p) [Finite ι] (hn : d < Nat.card ι) :
    affineDim (Set.range p) = d := by
  have := Fintype.ofFinite ι
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := d + 1) (by
    rwa [card_univ, ← Nat.card_eq_fintype_card])
  have h1 := (hp s hs.le).finrank_vectorSpan (n := d) (by rw [Fintype.card_coe, hs])
  have h2 := Submodule.finrank_mono (vectorSpan_mono ℝ (Set.range_comp_subset_range
    ((↑) : s → ι) p))
  have h3 := Submodule.finrank_le (vectorSpan ℝ (Set.range p))
  rw [finrank_euclideanSpace_fin] at h3
  change finrank ℝ (vectorSpan ℝ (Set.range fun i : s => p i)) ≤ _ at h2
  rw [affineDim_def]
  omega

theorem affineDim_image_add_one (hp : InGeneralPosition p) (hT : #T ≤ d) (h0 : T.Nonempty) :
    affineDim (p '' T) + 1 = #T := by
  have h1 : p '' T = Set.range fun i : T => p i := by
    ext x
    simp
  have := h0.to_subtype
  rw [affineDim_def, h1, (hp T (by omega)).finrank_vectorSpan_add_one, Fintype.card_coe]

/-- If an affine form is not positive on the points and vanishes exactly at `d` of them, then these
points span a facet of the convex hull. -/
private theorem isFacet_of_form [Finite ι] (hd : 0 < d) (hp : InGeneralPosition p)
    (hn : d < Nat.card ι) (hT : #T = d) {g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ}
    (h : ∀ i, g (p i) ≤ 0) (h0 : ∀ i, g (p i) = 0 ↔ i ∈ T) :
    IsFacet (convexHull ℝ (Set.range p)) (convexHull ℝ (p '' T)) := by
  have h1 : convexHull ℝ (p '' T) = {x ∈ convexHull ℝ (Set.range p) | g x = 0} := by
    rw [convexHull_range_inter_zero h]
    congr 2
    ext i
    exact (h0 i).symm
  have hT0 : T.Nonempty := card_pos.1 (hT ▸ hd)
  have h2 : affineDim (convexHull ℝ (p '' T)) + 1 = affineDim (convexHull ℝ (Set.range p)) := by
    rw [Polytope.affineDim_convexHull, Polytope.affineDim_convexHull, affineDim_range hp hn,
      affineDim_image_add_one hp hT.le hT0, hT]
  refine ⟨?_, (hT0.coe_sort.elim fun i => ⟨p i, subset_convexHull ℝ _ ⟨i, i.2, rfl⟩⟩), fun h3 => ?_,
    h2⟩
  · rw [h1]
    refine Polytopes.isFace_setOf_eq_zero ⟨g, g.continuous_of_finiteDimensional⟩ fun x hx => ?_
    exact convexHull_min (t := {x | g x ≤ 0}) (by rintro _ ⟨i, rfl⟩; exact h i)
      ((convex_Iic (0 : ℝ)).affine_preimage g) hx
  · rw [h3] at h2
    omega

/-- **The facets of the convex hull are the `0`-facets**: for at least `d + 1` points in general
position in `ℝ^d`, `d ≥ 1`, a set is a facet of the convex hull of the points if and only if it is
the convex hull of the points of a `0`-facet. -/
theorem isFacet_iff_exists_mem_kFacets [Finite ι] (hd : 0 < d) (hp : InGeneralPosition p)
    (hn : d < Nat.card ι) {Q : Set (EuclideanSpace ℝ (Fin d))} :
    IsFacet (convexHull ℝ (Set.range p)) Q ↔
      ∃ F ∈ kFacets p 0, Q = convexHull ℝ (p '' F.1) := by
  have := Fintype.ofFinite ι
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨l, c, h5, h6⟩ := Polytopes.exists_functional_of_isFace h1 h2
    let g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ := (Polytopes.functionalSub l c).toAffineMap
    have hg : ∀ x, g x = l x - c := fun x => rfl
    have hle : ∀ i, g (p i) ≤ 0 := fun i =>
      sub_nonpos.2 (h5 _ (subset_convexHull ℝ _ ⟨i, rfl⟩))
    let T : Finset ι := univ.filter fun i => g (p i) = 0
    have hT : ∀ i, i ∈ T ↔ g (p i) = 0 := fun i => mem_filter_univ i
    have h7 : Q = convexHull ℝ (p '' T) := by
      have h8 : (T : Set ι) = {i | g (p i) = 0} := Set.ext hT
      rw [h8, ← convexHull_range_inter_zero hle, h6]
      ext x
      exact and_congr_right fun _ => sub_eq_zero.symm
    have hg0 : g.linear ≠ 0 := fun h0 => by
      refine h3 (h1.subset.antisymm fun x hx => ?_)
      obtain ⟨y, hy⟩ := h2
      have h8 := g.linear_apply_vsub x y
      rw [h0, LinearMap.zero_apply, vsub_eq_sub, hg, hg] at h8
      rw [h6] at hy ⊢
      exact ⟨hx, by linarith [hy.2]⟩
    have h8 : #T ≤ d := card_le_of_forall_apply_eq_zero hp hg0 fun i hi => (hT i).1 hi
    have h9 : T.Nonempty := by
      by_contra h0
      rw [not_nonempty_iff_eq_empty.1 h0, coe_empty, Set.image_empty, convexHull_empty] at h7
      exact Set.not_nonempty_empty (h7 ▸ h2)
    have h10 := affineDim_image_add_one hp h8 h9
    rw [h7, Polytope.affineDim_convexHull, Polytope.affineDim_convexHull,
      affineDim_range hp hn] at h4
    refine ⟨(T, {x | 0 < g x}), (mem_kFacets_iff hp (by omega) hg0 fun i hi => (hT i).1 hi).2
      (.inl ⟨rfl, ?_⟩), h7⟩
    rw [Set.ncard_eq_zero (Set.toFinite _)]
    exact Set.eq_empty_iff_forall_notMem.2 fun i hi => (hle i).not_gt hi
  · rintro ⟨⟨T, H⟩, hF, rfl⟩
    have hT : #T = d := card_of_mem_kFacets hF
    obtain ⟨f, hf, h⟩ := exists_sideForm hd hp hT
    have h0 : ∀ i, f (p i) = 0 ↔ i ∈ T := fun i => apply_eq_zero_iff hp hT hf h
    rcases (mem_kFacets_iff hp hT hf h).1 hF with ⟨-, h1⟩ | ⟨-, h1⟩ <;>
      rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem] at h1
    · exact isFacet_of_form hd hp hn hT (fun i => not_lt.1 (h1 i)) h0
    · refine isFacet_of_form (g := -f) hd hp hn hT (fun i => ?_) fun i => ?_
      · rw [neg_apply]
        exact neg_nonpos.2 (not_lt.1 (h1 i))
      · rw [neg_apply, neg_eq_zero, h0]

private theorem eq_of_convexHull_eq (hd : 0 < d) (hp : InGeneralPosition p) {S T : Finset ι}
    (hS : #S = d) (hT : #T = d) (h : convexHull ℝ (p '' S) = convexHull ℝ (p '' T)) : S = T := by
  obtain ⟨f, hf, h0⟩ := exists_sideForm hd hp hT
  refine eq_of_subset_of_card_le (fun i hi => (apply_eq_zero_iff hp hT hf h0).1 ?_) (by omega)
  have h1 : p i ∈ convexHull ℝ (p '' T) := h ▸ subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  exact convexHull_min (t := f ⁻¹' {0}) (by rintro _ ⟨j, hj, rfl⟩; exact h0 j hj)
    ((convex_singleton (0 : ℝ)).affine_preimage f) h1

/-- `d` points span a facet of the convex hull if and only if they are a `0`-facet with one of the
two orientations. -/
theorem isFacet_convexHull_iff [Finite ι] (hd : 0 < d) (hp : InGeneralPosition p)
    (hn : d < Nat.card ι) (hT : #T = d) :
    IsFacet (convexHull ℝ (Set.range p)) (convexHull ℝ (p '' T)) ↔
      ∃ H, (T, H) ∈ kFacets p 0 := by
  rw [isFacet_iff_exists_mem_kFacets hd hp hn]
  constructor
  · rintro ⟨⟨S, H⟩, hF, h⟩
    refine ⟨H, ?_⟩
    rwa [eq_of_convexHull_eq hd hp hT (card_of_mem_kFacets hF) h]
  · rintro ⟨H, hF⟩
    exact ⟨_, hF, rfl⟩

/-- **The number of `0`-facets** of at least `d + 1` points in general position is the number of the
facets of the convex hull. -/
theorem ncard_kFacets_zero [Finite ι] (hd : 0 < d) (hp : InGeneralPosition p)
    (hn : d < Nat.card ι) : (kFacets p 0).ncard =
      {Q | IsFacet (convexHull ℝ (Set.range p)) Q}.ncard := by
  refine Set.ncard_congr (fun F _ => convexHull ℝ (p '' F.1))
    (fun F hF => (isFacet_iff_exists_mem_kFacets hd hp hn).2 ⟨F, hF, rfl⟩) ?_ fun Q hQ => ?_
  · rintro ⟨S, G⟩ ⟨T, H⟩ hF hF' h
    have hT : #T = d := card_of_mem_kFacets hF'
    obtain rfl : S = T := eq_of_convexHull_eq hd hp (card_of_mem_kFacets hF) hT h
    obtain ⟨f, hf, h0⟩ := exists_sideForm hd hp hT
    have h1 := ncard_pos_add_ncard_neg hp hT hf h0
    rcases (mem_kFacets_iff hp hT hf h0).1 hF with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
      rcases (mem_kFacets_iff hp hT hf h0).1 hF' with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rw [h2, h4]
    · omega
    · omega
    · rw [h2, h4]
  · obtain ⟨F, hF, rfl⟩ := (isFacet_iff_exists_mem_kFacets hd hp hn).1 hQ
    exact ⟨F, hF, rfl⟩

end TopComb.KSets
