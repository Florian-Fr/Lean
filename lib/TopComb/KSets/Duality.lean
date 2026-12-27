module

public import TopComb.Arrangement.Levels.LastCoordinate
public import TopComb.KSets.Counting

/-!
# k-sets, k-facets and levels in the dual arrangement

Let `p i` be `n` points of `ℝ^(d+1)`. Their dual hyperplanes form an arrangement, in which the level
of a point `q` is the number of the points `p i` above the dual hyperplane of `q`. So the regions of
the arrangement describe the ways to divide the points by a nonvertical hyperplane, and the vertices
describe the hyperplanes through `d + 1` of the points.

The points are assumed to be in general position, and also their projections to the first `d`
coordinates; the second condition means that no vertical hyperplane contains `d + 1` of the points.
It is not needed for `k`-sets.

## Main results

* `TopComb.KSets.isGeneralPosition_verticalForm`: the dual arrangement is simple.
* `TopComb.KSets.mem_kSets_iff_region`: **the `k`-sets are the sets of points above a hyperplane
  dual to a region of level `k`, and the sets of points below a hyperplane dual to a region of level
  `n - k`**.
* `TopComb.KSets.ncard_kSets_le_ncard_regions`, `TopComb.KSets.ncard_regions_le_ncard_kSets`.
* `TopComb.KSets.mem_kFacets_iff_vertex`: **the `k`-facets are the vertices of level `k`, with the
  upper side as the positive side, and the vertices of level `n - k - (d + 1)`, with the lower
  side**.
* `TopComb.KSets.ncard_kFacets_eq_ncard_vertices`: the numbers.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.1.
-/

@[expose] public section

open Module Finset EuclideanSpace TopComb.AffineArrangement TopComb.Vertical

namespace TopComb.KSets

noncomputable section

variable {ι : Type*} {d k : ℕ} {p : ι → EuclideanSpace ℝ (Fin (d + 1))}
  {q : EuclideanSpace ℝ (Fin (d + 1))}

/-! ### The dual arrangement -/

/-- The value of the form of the dual hyperplane is symmetric in the two points. -/
theorem verticalForm_comm (p q : EuclideanSpace ℝ (Fin (d + 1))) :
    verticalForm p q = verticalForm q p := by
  rw [verticalForm_apply, verticalForm_apply, heightOver_comm]

theorem linear_verticalForm_up (p : EuclideanSpace ℝ (Fin (d + 1))) :
    (verticalForm p).linear (up d) = 1 := by
  change (heightForm (splitLast d p)).linear (splitLast d (up d)) = 1
  have h : splitLast d (up d) = (0, 1) := by
    refine Prod.ext ?_ (by simp [splitLast_apply])
    ext i
    simp [splitLast_apply, Fin.castSucc_ne_last]
  rw [h, linear_heightForm_apply]
  simp

theorem linear_verticalForm_ne_zero (p : EuclideanSpace ℝ (Fin (d + 1))) :
    (verticalForm p).linear ≠ 0 := fun h0 => by
  have := linear_verticalForm_up p
  rw [h0, LinearMap.zero_apply] at this
  exact zero_ne_one this

theorem verticalForm_pos_iff {p : EuclideanSpace ℝ (Fin (d + 1))} :
    0 < verticalForm p q ↔ Vertical.IsAbove q (dual p) := by
  rw [← hyperplane_verticalForm, isAbove_hyperplane (by simp [linear_verticalForm_up]),
    linear_verticalForm_up, mul_one]

theorem verticalForm_eq_zero_iff {p : EuclideanSpace ℝ (Fin (d + 1))} :
    verticalForm p q = 0 ↔ q ∈ dual p := by
  rw [← hyperplane_verticalForm, mem_hyperplane]

theorem verticalForm_neg_iff {p : EuclideanSpace ℝ (Fin (d + 1))} :
    verticalForm p q < 0 ↔ Vertical.IsBelow q (dual p) := by
  rw [(isNonvertical_dual p).isBelow_iff, ← verticalForm_pos_iff, ← verticalForm_eq_zero_iff,
    not_lt, ← ne_eq, lt_iff_le_and_ne]

/-- Every affine form that is not constant in the vertical direction is a multiple of the form of
the dual hyperplane of a point. -/
theorem exists_eq_mul_verticalForm {g : EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ}
    (hg : g.linear (up d) ≠ 0) : ∃ q, ∀ x, g x = g.linear (up d) * verticalForm q x := by
  let c := g.linear (up d)
  let e : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) := fun i => EuclideanSpace.single i 1
  refine ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun j => -g.linear (e j.castSucc) / c)
    (g 0 / c)), fun x => ?_⟩
  have h1 : g x = g.linear x + g 0 := by
    have := g.linear_apply_vsub x 0
    simp only [vsub_eq_sub, sub_zero] at this
    linarith
  have h2 : g.linear x = ∑ i, x i * g.linear (e i) := by
    have h3 : x = ∑ i, x i • e i := by
      ext j
      simp [e, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h3]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have hc : c ≠ 0 := hg
  rw [h1, h2, Fin.sum_univ_castSucc, verticalForm_apply, heightOver, splitLast_apply,
    splitLast_apply, PiLp.inner_apply]
  change _ = c * _
  have h4 : ∑ i : Fin d, x i.castSucc * g.linear (e i.castSucc) =
      -(c * ∑ i : Fin d, -g.linear (e i.castSucc) / c * x i.castSucc) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [h4]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, RCLike.inner_apply, conj_trivial]
  have h5 : c * (g 0 / c) = g 0 := mul_div_cancel₀ _ hc
  have h6 : g.linear (e (Fin.last d)) = c := rfl
  simp only [mul_comm (x _)] at *
  rw [h6]
  linear_combination -h5

/-- The affine forms of the dual hyperplanes of the points `p i`. -/
abbrev dualForms (p : ι → EuclideanSpace ℝ (Fin (d + 1))) :
    ι → EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ := fun i => verticalForm (p i)

/-- **The dual arrangement is simple** if the points are in general position and no vertical
hyperplane contains `d + 1` of them, that is, if also the projections to the first `d` coordinates
are in general position. -/
theorem isGeneralPosition_verticalForm (hp : InGeneralPosition p)
    (hp' : InGeneralPosition fun i => (splitLast d (p i)).1) :
    IsGeneralPosition (dualForms p) := by
  have h := isGeneralPosition_heightForm (p := fun i => splitLast d (p i))
    (fun t ht => hp' t (by rwa [finrank_euclideanSpace_fin] at ht))
    (fun t ht => (hp t (by rw [ht, finrank_euclideanSpace_fin])).map'
      (splitLast d).toLinearMap.toAffineMap (splitLast d).injective)
  exact h.comp_affineEquiv (splitLast d).toAffineEquiv

variable [Fintype ι]

theorem level_dualForms (p : ι → EuclideanSpace ℝ (Fin (d + 1)))
    (q : EuclideanSpace ℝ (Fin (d + 1))) :
    level (dualForms p) (up d) q = {i | 0 < verticalForm q (p i)}.ncard := by
  rw [level, ← Set.ncard_coe_finset]
  congr 1
  ext i
  rw [mem_coe, mem_below, linear_verticalForm_up, mul_one, verticalForm_comm]
  rfl

theorem level_neg_dualForms (p : ι → EuclideanSpace ℝ (Fin (d + 1)))
    (q : EuclideanSpace ℝ (Fin (d + 1))) :
    level (dualForms p) (-up d) q = {i | verticalForm q (p i) < 0}.ncard := by
  rw [level, ← Set.ncard_coe_finset]
  congr 1
  ext i
  rw [mem_coe, mem_below, map_neg, linear_verticalForm_up, mul_neg, mul_one, neg_pos,
    verticalForm_comm]
  rfl

/-! ### k-sets and regions -/

theorem faceLevel_dualForms (σ : ι → SignType) :
    faceLevel (dualForms p) (up d) σ = {i | σ i = 1}.ncard := by
  rw [faceLevel, ← Set.ncard_coe_finset]
  congr 1
  ext i
  simp only [linear_verticalForm_up, sign_one, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq,
    and_iff_right_iff_imp]
  rintro h
  simp [h]

theorem faceLevel_neg_dualForms (σ : ι → SignType) :
    faceLevel (dualForms p) (-up d) σ = {i | σ i = -1}.ncard := by
  rw [faceLevel, ← Set.ncard_coe_finset]
  congr 1
  ext i
  simp only [map_neg, linear_verticalForm_up, sign_neg (neg_one_lt_zero (R := ℝ)), coe_filter,
    mem_univ, true_and, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  rintro h
  simp [h]

/-- The regions of level `n - k` are the regions with `k` hyperplanes above them. -/
theorem faceLevel_add_faceLevel_neg {σ : ι → SignType} (hσ : ∀ i, σ i ≠ 0) :
    faceLevel (dualForms p) (up d) σ + faceLevel (dualForms p) (-up d) σ = Fintype.card ι := by
  rw [faceLevel_dualForms, faceLevel_neg_dualForms, ← Set.ncard_union_eq
    (Set.disjoint_left.2 fun i (h : σ i = 1) (h' : σ i = -1) => by rw [h] at h'; cases h')]
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  congr 1
  ext i
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rcases SignType.trichotomy (σ i) with h | h | h
  exacts [.inr h, absurd h (hσ i), .inl h]

/-- **The `k`-sets and the regions of the dual arrangement**: a set of `k` points is a `k`-set if
and only if it consists of the points above the dual hyperplane of `q` for the points `q` of a
region of level `k`, or of the points below the dual hyperplane of `q` for the points `q` of a
region of level `n - k`. Here `σ i` is the sign of `p i` with respect to the dual hyperplane of
`q`. -/
theorem mem_kSets_iff_region {S : Finset ι} : S ∈ kSets p k ↔
    (∃ σ ∈ regions (dualForms p), faceLevel (dualForms p) (up d) σ = k ∧ ∀ i, i ∈ S ↔ σ i = 1) ∨
    ∃ σ ∈ regions (dualForms p), faceLevel (dualForms p) (-up d) σ = k ∧
      ∀ i, i ∈ S ↔ σ i = -1 := by
  have hcard : ∀ {P : ι → Prop}, (∀ i, i ∈ S ↔ P i) → {i | P i}.ncard = #S := fun {P} h => by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    exact (h i).symm
  constructor
  · intro hS
    obtain ⟨h1, f, -, h2⟩ := mem_kSets_iff.1 hS
    obtain ⟨g, hg, h3⟩ := exists_strict_form p f (v := up d) (by simp)
    obtain ⟨q, hq⟩ := exists_eq_mul_verticalForm hg
    have h4 : ∀ i, g (p i) ≠ 0 ∧ (i ∈ S ↔ 0 < g (p i)) := fun i => by
      by_cases hi : i ∈ S
      · have h5 := (h3 i).1 ((h2 i).1 hi)
        exact ⟨h5.ne', by simp [hi, h5]⟩
      · have h5 := (h3 i).2 (not_lt.1 (mt (h2 i).2 hi))
        exact ⟨h5.ne, by simp [hi, h5.le]⟩
    have h5 : signVector (dualForms p) q ∈ regions (dualForms p) := by
      refine ⟨q, fun i h0 => (h4 i).1 ?_, rfl⟩
      rw [hq, verticalForm_comm, h0, mul_zero]
    rcases lt_or_gt_of_ne hg with hc | hc
    · have h6 : ∀ i, i ∈ S ↔ signVector (dualForms p) q i = -1 := fun i => by
        rw [(h4 i).2, hq, signVector, sign_eq_neg_one_iff, verticalForm_comm]
        exact ⟨fun h => (mul_pos_iff.1 h).elim (fun h' => absurd h'.1 hc.asymm) (·.2),
          fun h => mul_pos_of_neg_of_neg hc h⟩
      exact .inr ⟨_, h5, by rw [faceLevel_neg_dualForms, hcard h6, h1], h6⟩
    · have h6 : ∀ i, i ∈ S ↔ signVector (dualForms p) q i = 1 := fun i => by
        rw [(h4 i).2, hq, signVector, sign_eq_one_iff, verticalForm_comm]
        exact mul_pos_iff_of_pos_left hc
      exact .inl ⟨_, h5, by rw [faceLevel_dualForms, hcard h6, h1], h6⟩
  · rintro (⟨σ, ⟨q, -, rfl⟩, h1, h2⟩ | ⟨σ, ⟨q, -, rfl⟩, h1, h2⟩)
    · rw [faceLevel_dualForms, hcard h2] at h1
      refine mem_kSets_iff.2 ⟨h1, verticalForm q, linear_verticalForm_ne_zero q, fun i => ?_⟩
      rw [h2, sign_eq_one_iff, verticalForm_comm]
    · rw [faceLevel_neg_dualForms, hcard h2] at h1
      refine mem_kSets_iff.2 ⟨h1, -verticalForm q, by
        simpa using linear_verticalForm_ne_zero q, fun i => ?_⟩
      rw [h2, sign_eq_neg_one_iff, verticalForm_comm]
      simp

private theorem injOn_filter {ε : SignType} (hε : ε ≠ 0) :
    Set.InjOn (fun σ : ι → SignType => univ.filter fun i => σ i = ε) {σ | ∀ i, σ i ≠ 0} := by
  intro σ hσ τ hτ h
  funext i
  have h1 := Finset.ext_iff.1 h i
  simp only [mem_filter_univ] at h1
  have h2 := hσ i
  have h3 := hτ i
  clear h hσ hτ
  generalize σ i = a at *
  generalize τ i = b at *
  revert a b ε
  decide

/-- **The number of `k`-sets** is at most the number of regions of level `k` or `n - k` of the dual
arrangement. A set that is cut off from above and from below belongs to two regions. -/
theorem ncard_kSets_le_ncard_regions (p : ι → EuclideanSpace ℝ (Fin (d + 1))) (k : ℕ) :
    (kSets p k).ncard ≤ {σ ∈ regions (dualForms p) | faceLevel (dualForms p) (up d) σ = k}.ncard +
      {σ ∈ regions (dualForms p) | faceLevel (dualForms p) (-up d) σ = k}.ncard := by
  classical
  have h : kSets p k ⊆ (fun σ : ι → SignType => univ.filter fun i => σ i = 1) ''
      {σ ∈ regions (dualForms p) | faceLevel (dualForms p) (up d) σ = k} ∪
        (fun σ : ι → SignType => univ.filter fun i => σ i = -1) ''
          {σ ∈ regions (dualForms p) | faceLevel (dualForms p) (-up d) σ = k} := by
    intro S hS
    rcases mem_kSets_iff_region.1 hS with ⟨σ, h1, h2, h3⟩ | ⟨σ, h1, h2, h3⟩
    · exact .inl ⟨σ, ⟨h1, h2⟩, by ext i; simp [h3]⟩
    · exact .inr ⟨σ, ⟨h1, h2⟩, by ext i; simp [h3]⟩
  exact ((Set.ncard_le_ncard h (Set.toFinite _)).trans (Set.ncard_union_le _ _)).trans
    (Nat.add_le_add (Set.ncard_image_le (Set.toFinite _)) (Set.ncard_image_le (Set.toFinite _)))

/-- Different regions of level `k` belong to different `k`-sets. -/
theorem ncard_regions_le_ncard_kSets (p : ι → EuclideanSpace ℝ (Fin (d + 1))) (k : ℕ) :
    {σ ∈ regions (dualForms p) | faceLevel (dualForms p) (up d) σ = k}.ncard ≤ (kSets p k).ncard ∧
    {σ ∈ regions (dualForms p) | faceLevel (dualForms p) (-up d) σ = k}.ncard ≤
      (kSets p k).ncard := by
  classical
  constructor
  · refine Set.ncard_le_ncard_of_injOn (fun σ => univ.filter fun i => σ i = 1) (fun σ hσ => ?_)
      ((injOn_filter one_ne_zero).mono fun σ hσ => (mem_regions_iff.1 hσ.1).2) (Set.toFinite _)
    exact mem_kSets_iff_region.2 (.inl ⟨σ, hσ.1, hσ.2, fun i => by simp⟩)
  · refine Set.ncard_le_ncard_of_injOn (fun σ => univ.filter fun i => σ i = -1) (fun σ hσ => ?_)
      ((injOn_filter (by decide)).mono fun σ hσ => (mem_regions_iff.1 hσ.1).2) (Set.toFinite _)
    exact mem_kSets_iff_region.2 (.inr ⟨σ, hσ.1, hσ.2, fun i => by simp⟩)

/-! ### k-facets and vertices -/

/-- **The `k`-facets and the vertices of the dual arrangement**: the vertex `v` on the dual
hyperplanes of the points with the indices in `T` is the dual point of the hyperplane through these
points. With the upper side `T` is a `k`-facet if `v` has level `k`, and with the lower side `T` is
a `k`-facet if there are `k` hyperplanes above `v`, that is, if `v` has level `n - k - (d + 1)`. -/
theorem mem_kFacets_iff_vertex (hp : InGeneralPosition p)
    (hp' : InGeneralPosition fun i => (splitLast d (p i)).1) {T : Finset ι}
    {H : Set (EuclideanSpace ℝ (Fin (d + 1)))} : (T, H) ∈ kFacets p k ↔
      ∃ v, (zeroIndices (dualForms p) v).card = d + 1 ∧ zeroIndices (dualForms p) v = T ∧
        (H = {x | Vertical.IsAbove x (dual v)} ∧ level (dualForms p) (up d) v = k ∨
          H = {x | Vertical.IsBelow x (dual v)} ∧ level (dualForms p) (-up d) v = k) := by
  have hf := isGeneralPosition_verticalForm hp hp'
  have key : ∀ v, (zeroIndices (dualForms p) v).card = d + 1 → zeroIndices (dualForms p) v = T →
      ((T, H) ∈ kFacets p k ↔
        H = {x | Vertical.IsAbove x (dual v)} ∧ level (dualForms p) (up d) v = k ∨
        H = {x | Vertical.IsBelow x (dual v)} ∧ level (dualForms p) (-up d) v = k) := by
    rintro v hv rfl
    rw [mem_kFacets_iff hp hv (linear_verticalForm_ne_zero v) fun i hi => by
      rw [verticalForm_comm]
      exact mem_zeroIndices (f := dualForms p) |>.1 hi, level_dualForms, level_neg_dualForms]
    simp only [verticalForm_pos_iff, verticalForm_neg_iff]
  constructor
  · intro h
    have hT : #T = d + 1 := card_of_mem_kFacets h
    obtain ⟨v, hv⟩ := ((hf T).1 (by rw [hT, finrank_euclideanSpace_fin])).1
    have h1 : T ⊆ zeroIndices (dualForms p) v := fun i hi =>
      mem_zeroIndices.2 ((mem_flat.1 hv).2 i hi)
    have h2 := hf.card_le (mem_flat_zeroIndices (f := dualForms p) (x := v))
    rw [finrank_euclideanSpace_fin] at h2
    have h3 := (eq_of_subset_of_card_le h1 (by omega)).symm
    have h4 : (zeroIndices (dualForms p) v).card = d + 1 := by rw [h3, hT]
    exact ⟨v, h4, h3, (key v h4 h3).1 h⟩
  · rintro ⟨v, h1, h2, h3⟩
    exact (key v h1 h2).2 h3

/-- **The number of `k`-facets** is the number of the vertices of level `k` plus the number of the
vertices with `k` hyperplanes above them. -/
theorem ncard_kFacets_eq_ncard_vertices (hp : InGeneralPosition p)
    (hp' : InGeneralPosition fun i => (splitLast d (p i)).1) (k : ℕ) : (kFacets p k).ncard =
      {v | (zeroIndices (dualForms p) v).card = d + 1 ∧ level (dualForms p) (up d) v = k}.ncard +
      {v | (zeroIndices (dualForms p) v).card = d + 1 ∧
        level (dualForms p) (-up d) v = k}.ncard := by
  have hf := isGeneralPosition_verticalForm hp hp'
  have hfin : {v | (zeroIndices (dualForms p) v).card = d + 1}.Finite := by
    have := hf.finite_vertices
    rwa [finrank_euclideanSpace_fin] at this
  have hinj : Set.InjOn (zeroIndices (dualForms p))
      {v | (zeroIndices (dualForms p) v).card = d + 1} := fun v hv w hw h =>
    hf.eq_of_zeroIndices (by rw [finrank_euclideanSpace_fin]; exact hv) fun i hi => by
      rwa [← mem_zeroIndices, ← h, mem_zeroIndices]
  let U := (fun v => (zeroIndices (dualForms p) v, {x | Vertical.IsAbove x (dual v)})) ''
    {v | (zeroIndices (dualForms p) v).card = d + 1 ∧ level (dualForms p) (up d) v = k}
  let W := (fun v => (zeroIndices (dualForms p) v, {x | Vertical.IsBelow x (dual v)})) ''
    {v | (zeroIndices (dualForms p) v).card = d + 1 ∧ level (dualForms p) (-up d) v = k}
  have h1 : kFacets p k = U ∪ W := by
    ext ⟨T, H⟩
    rw [mem_kFacets_iff_vertex hp hp']
    constructor
    · rintro ⟨v, h1, rfl, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
      exacts [.inl ⟨v, ⟨h1, h2⟩, rfl⟩, .inr ⟨v, ⟨h1, h2⟩, rfl⟩]
    · rintro (⟨v, ⟨h1, h2⟩, h3⟩ | ⟨v, ⟨h1, h2⟩, h3⟩) <;> obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
      exacts [⟨v, h1, h4, .inl ⟨h5.symm, h2⟩⟩, ⟨v, h1, h4, .inr ⟨h5.symm, h2⟩⟩]
  have hU : U.ncard = _ := Set.InjOn.ncard_image fun v hv w hw h =>
    hinj hv.1 hw.1 (Prod.ext_iff.1 h).1
  have hW : W.ncard = _ := Set.InjOn.ncard_image fun v hv w hw h =>
    hinj hv.1 hw.1 (Prod.ext_iff.1 h).1
  rw [h1, ← hU, ← hW]
  have hUf : U.Finite := (hfin.subset (Set.sep_subset _ _)).image _
  have hWf : W.Finite := (hfin.subset (Set.sep_subset _ _)).image _
  refine Set.ncard_union_eq (Set.disjoint_left.2 ?_) hUf hWf
  rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h
  obtain rfl : w = v := hinj hw.1 hv.1 h2
  refine setOf_pos_ne_setOf_neg (linear_verticalForm_ne_zero w) ?_
  simp only [verticalForm_pos_iff, verticalForm_neg_iff]
  exact h3.symm

/-- The vertices with `k` hyperplanes above them are the vertices of level `n - k - (d + 1)`. -/
theorem level_neg_eq_iff {v : EuclideanSpace ℝ (Fin (d + 1))}
    (hv : (zeroIndices (dualForms p) v).card = d + 1) :
    level (dualForms p) (-up d) v = k ↔
      level (dualForms p) (up d) v + k + (d + 1) = Fintype.card ι := by
  have : level (dualForms p) (up d) v + (zeroIndices (dualForms p) v).card +
      level (dualForms p) (-up d) v = Fintype.card ι :=
    (isNonvertical_verticalForm p).level_add_card_add_level v
  rw [hv] at this
  omega

end

end TopComb.KSets
