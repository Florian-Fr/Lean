module

public import LecturesOnDiscreteGeometry.Chapter11.PlanarKSets
public import TopComb.Arrangement.Levels.AverageLevel
public import TopComb.KSets.HullFacets
public import TopComb.KSets.LevelBounds
public import TopComb.KSets.Planar

/-!
# Chapter 11: k-sets and k-facets in every dimension

J. Matoušek, *Lectures on Discrete Geometry*, Section 11.1, pp. 265–267 and 272.

The points are given as a family `p`, with values in `ℝ^d = EuclideanSpace ℝ (Fin d)`. A finite set
`X` is the family `((↑) : X → ℝ^d)`. General position, `InGeneralPosition p`, means that any at most
`d + 1` of the points are affinely independent. The set `kSets p k` consists of the sets of `k`
indices whose points are cut off by an open half-space. The set `kFacets p k` consists of the pairs
of a set `T` of `d` indices and an open side `H` of a hyperplane through the points of `T`, such
that `H` contains exactly `k` of the points. The set `halvingFacets p` consists of the sets `T` for
which both sides contain the same number of points; they have no orientation. The numbers
`maxKFacets d n k` and `maxHalvingFacets d n` are `KFAC_d(n, k)` and `HFAC_d(n)`.

For the duality the dimension is `d + 1` and the last coordinate is the height. The arrangement
`dualForms p` consists of the dual hyperplanes of the points, `regions` are its cells, given by
their sign vectors, `faceLevel` is the level of a cell, and `level` the level of a point.
-/

public section

open Finset Module EuclideanSpace TopComb TopComb.AffineArrangement TopComb.KSets

namespace LecturesOnDiscreteGeometry

variable {ι : Type*} {d n k : ℕ}

/-! ### Definitions -/

/-- **Definition of a `k`-set** (p. 265). For a finite set `X` in `ℝ^d` the elements of
`kSets X k` correspond to the subsets of the form `X ∩ H` with `k` points, where `H` is an open
half-space. -/
theorem page_265_k_sets (X : Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    (kSets ((↑) : X → EuclideanSpace ℝ (Fin d)) k).ncard =
      {S : Finset (EuclideanSpace ℝ (Fin d)) | #S = k ∧
        ∃ f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, f.linear ≠ 0 ∧
          (S : Set (EuclideanSpace ℝ (Fin d))) = ↑X ∩ {x | 0 < f x}}.ncard := by
  rw [ncard_kSets_coe]
  congr 1
  ext S
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨f, hf, rfl⟩, h⟩
    exact ⟨f, hf, h⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨_, ⟨f, hf, rfl⟩, h⟩

/-- **Definition of a `k`-facet** (pp. 265–266). For points in general position in `ℝ^d` and a set
`T` of `d` of them there is a hyperplane `f = 0` through the points of `T`. It contains no other
point, and the two orientations of `T` are the sides `f > 0` and `f < 0`. A side makes `T` a
`k`-facet if it contains exactly `k` points. -/
theorem page_266_k_facets (hd : 0 < d) {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : InGeneralPosition p) {T : Finset ι} (hT : #T = d) :
    ∃ f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, f.linear ≠ 0 ∧ (∀ i, f (p i) = 0 ↔ i ∈ T) ∧
      ∀ H k, (T, H) ∈ kFacets p k ↔ (H = {x | 0 < f x} ∧ {i | 0 < f (p i)}.ncard = k) ∨
        (H = {x | f x < 0} ∧ {i | f (p i) < 0}.ncard = k) := by
  obtain ⟨f, hf, h⟩ := exists_sideForm hd hp hT
  exact ⟨f, hf, fun i => apply_eq_zero_iff hp hT hf h, fun H k => mem_kFacets_iff hp hT hf h⟩

/-- **The orientation by determinants** (p. 266). For affinely independent points `a_1, …, a_d` let
`orientationForm a x` be the determinant of the matrix with the rows `(a_1, 1), …, (a_d, 1),
(x, 1)`. The two sides of the hyperplane through these points are given by its sign. -/
theorem page_266_orientation (hd : 0 < d) {a : Fin d → EuclideanSpace ℝ (Fin d)}
    (ha : AffineIndependent ℝ a) {H : Set (EuclideanSpace ℝ (Fin d))} :
    IsSide (Set.range a) H ↔
      H = {x | 0 < orientationForm a x} ∨ H = {x | orientationForm a x < 0} :=
  isSide_range_iff hd ha

/-- **`k`-sets and `k`-edges in the plane** (pp. 265–266). For a finite set in the plane the number
of `k`-facets is the number of the directed `k`-edges, and the number of `k`-sets is the number of
the `k`-point subsets that are cut off by a line. General position is not needed. -/
theorem page_266_plane (X : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    (kFacets ((↑) : X → EuclideanSpace ℝ (Fin 2)) k).ncard = #(Incidences.directedKEdges X k) ∧
    (kSets ((↑) : X → EuclideanSpace ℝ (Fin 2)) k).ncard = #(Incidences.kSets X k) :=
  ⟨ncard_kFacets_plane X k, ncard_kSets_plane X k⟩

/-- **Halving facets** (p. 266). For `n` points in general position there are halving facets only if
`n = 2 k + d` for some `k`. Then a set of `d` points is a halving facet if and only if it is a
`k`-facet with both orientations, and there are twice as many `k`-facets as halving facets. -/
theorem page_266_halving_facets [Finite ι] (hd : 0 < d) {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : InGeneralPosition p) :
    ((halvingFacets p).Nonempty → ∃ k, Nat.card ι = 2 * k + d) ∧
    ∀ k, Nat.card ι = 2 * k + d →
      (∀ T, T ∈ halvingFacets p ↔ #T = d ∧ ∀ H, IsSide (p '' T) H → (T, H) ∈ kFacets p k) ∧
      (∀ F ∈ kFacets p k, F.1 ∈ halvingFacets p) ∧
      2 * (halvingFacets p).ncard = (kFacets p k).ncard :=
  ⟨fun ⟨_, hT⟩ => exists_of_mem_halvingFacets hp hT, fun _ hk =>
    ⟨fun _ => mem_halvingFacets_iff hd hp hk, fun _ hF => mem_halvingFacets_of_mem_kFacets hp hk hF,
      two_mul_ncard_halvingFacets hp hk⟩⟩

private theorem ncard_eq_card_filter (X : Finset (EuclideanSpace ℝ (Fin 2)))
    (P : EuclideanSpace ℝ (Fin 2) → Prop) [DecidablePred P] :
    {i : X | P i}.ncard = #{r ∈ X | P r} := by
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext r
  simp [and_comm]

/-- **Halving edges in the plane** (p. 266). For two points `p`, `q` of a finite set in the plane
the pair is a halving facet if and only if it is a halving edge. -/
theorem page_266_halving_edges {X : Finset (EuclideanSpace ℝ (Fin 2))} (p q : X) (hpq : p ≠ q) :
    ({p, q} : Finset X) ∈ halvingFacets ((↑) : X → EuclideanSpace ℝ (Fin 2)) ↔
      s((p : EuclideanSpace ℝ (Fin 2)), (q : EuclideanSpace ℝ (Fin 2))) ∈ halvingEdges X := by
  classical
  have hne : (p : EuclideanSpace ℝ (Fin 2)) ≠ q := fun h => hpq (Subtype.ext h)
  have h1 : s((p : EuclideanSpace ℝ (Fin 2)), (q : EuclideanSpace ℝ (Fin 2))) ∈ halvingEdges X ↔
      #{r ∈ X | 0 < Incidences.signedArea p q r} = #{r ∈ X | Incidences.signedArea p q r < 0} := by
    simp only [halvingEdges, mem_image, mem_filter, mem_product, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨-, -, h⟩, h2⟩
      rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · convert h
      · simp only [KSets.signedArea_swap (p : EuclideanSpace ℝ (Fin 2)) q, neg_pos,
          neg_lt_zero] at h
        convert h.symm
    · exact fun h => ⟨p, q, ⟨⟨p.2, q.2⟩, hne, by convert h⟩, rfl⟩
  have h2 : ∀ f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, f.linear ≠ 0 →
      (∀ i ∈ ({p, q} : Finset X), f i = 0) →
        ({x | 0 < f x} = {r | 0 < Incidences.signedArea p q r} ∧
          {x | f x < 0} = {r | Incidences.signedArea p q r < 0}) ∨
        ({x | 0 < f x} = {r | Incidences.signedArea p q r < 0} ∧
          {x | f x < 0} = {r | 0 < Incidences.signedArea p q r}) := by
    intro f hf h
    have h3 : ∀ x ∈ ({(p : EuclideanSpace ℝ (Fin 2)), ↑q} : Set _), f x = 0 := by
      rintro x (rfl | rfl)
      exacts [h p (by simp), h q (by simp)]
    have h4 := (isSide_pair_iff hne).1 ⟨f, hf, h3, rfl⟩
    have h5 := (isSide_pair_iff hne).1 ⟨-f, by simpa using hf, fun x hx => by
      rw [neg_apply, h3 x hx, neg_zero], rfl⟩
    have h6 := setOf_pos_ne_setOf_neg hf
    simp only [neg_apply, KSets.signedArea_swap (p : EuclideanSpace ℝ (Fin 2)) q, neg_pos] at h4 h5
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5
    · exact absurd (h4.trans h5.symm) h6
    · exact .inl ⟨h4, h5⟩
    · exact .inr ⟨h4, h5⟩
    · exact absurd (h4.trans h5.symm) h6
  have h7 : ∀ A B : Set (EuclideanSpace ℝ (Fin 2)), A = B →
      {i : X | (i : EuclideanSpace ℝ (Fin 2)) ∈ A}.ncard = {i : X | ↑i ∈ B}.ncard := by
    rintro A _ rfl
    rfl
  rw [h1, ← ncard_eq_card_filter, ← ncard_eq_card_filter]
  constructor
  · rintro ⟨-, f, hf, h, h3⟩
    rcases h2 f hf h with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact (h7 _ _ h4).symm.trans (h3.trans (h7 _ _ h5))
    · exact (h7 _ _ h5).symm.trans (h3.symm.trans (h7 _ _ h4))
  · intro h
    obtain ⟨f, hf, h3, -⟩ := (isSide_pair_iff hne).2 (.inl rfl)
    have h4 : ∀ i ∈ ({p, q} : Finset X), f i = 0 := by
      intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · exact h3 _ (by simp)
      · rw [mem_singleton.1 hi]
        exact h3 _ (by simp)
    refine ⟨by rw [card_pair hpq, finrank_euclideanSpace_fin], f, hf, h4, ?_⟩
    rcases h2 f hf h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact (h7 _ _ h5).trans (h.trans (h7 _ _ h6).symm)
    · exact (h7 _ _ h5).trans (h.symm.trans (h7 _ _ h6).symm)

/-- **The `0`-facets are the facets of the convex hull** (p. 266). Let `X` be a set of at least
`d + 1` points in general position in `ℝ^d`. The facets of the convex hull of `X` are the convex
hulls of the `0`-facets of `X`, and different `0`-facets have different convex hulls. -/
theorem page_266_zero_facets (hd : 0 < d) {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : InGeneralPosition ((↑) : X → EuclideanSpace ℝ (Fin d))) (hn : d < #X) :
    (∀ Q, Convex.IsFacet (convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin d)))) Q ↔
      ∃ F ∈ kFacets ((↑) : X → EuclideanSpace ℝ (Fin d)) 0, Q = convexHull ℝ ((↑) '' (F.1 : Set X)))
    ∧ (kFacets ((↑) : X → EuclideanSpace ℝ (Fin d)) 0).ncard =
      {Q | Convex.IsFacet (convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin d)))) Q}.ncard := by
  have h1 : Set.range ((↑) : X → EuclideanSpace ℝ (Fin d)) = X := Subtype.range_coe
  have hn' : d < Nat.card X := by rwa [Nat.card_eq_fintype_card, Fintype.card_coe]
  have h2 := @isFacet_iff_exists_mem_kFacets _ _ _ _ hd hX hn'
  have h3 := ncard_kFacets_zero hd hX hn'
  rw [h1] at h2 h3
  exact ⟨fun Q => h2, h3⟩

/-! ### The maximal numbers -/

/-- **The numbers `KFAC_d(n, k)` and `HFAC_d(n)`** (pp. 266–267). They are the largest numbers of
`k`-facets and of halving facets of `n` points in general position in `ℝ^d`, and they are attained.
If `n - d` is even and not negative, then `HFAC_d(n) = KFAC_d(n, (n - d) / 2) / 2`. -/
theorem page_266_maximal_numbers (d n : ℕ) :
    (∀ k, (∀ p : Fin n → EuclideanSpace ℝ (Fin d), InGeneralPosition p →
        (kFacets p k).ncard ≤ maxKFacets d n k) ∧
      ∃ p : Fin n → EuclideanSpace ℝ (Fin d), InGeneralPosition p ∧
        (kFacets p k).ncard = maxKFacets d n k) ∧
    ((∀ p : Fin n → EuclideanSpace ℝ (Fin d), InGeneralPosition p →
        (halvingFacets p).ncard ≤ maxHalvingFacets d n) ∧
      ∃ p : Fin n → EuclideanSpace ℝ (Fin d), InGeneralPosition p ∧
        (halvingFacets p).ncard = maxHalvingFacets d n) ∧
    (d ≤ n → Even (n - d) → 2 * maxHalvingFacets d n = maxKFacets d n ((n - d) / 2)) := by
  refine ⟨fun k => ⟨fun p hp => by simpa using ncard_kFacets_le_maxKFacets hp k,
    exists_ncard_kFacets_eq d n k⟩, ⟨fun p hp => by
      simpa using ncard_halvingFacets_le_maxHalvingFacets hp,
    exists_ncard_halvingFacets_eq d n⟩, fun hn h => ?_⟩
  obtain ⟨k, hk⟩ := h
  obtain rfl : n = 2 * k + d := by omega
  rw [two_mul_maxHalvingFacets]
  congr 1
  omega

/-- **General position is the extremal case for `k`-sets** (p. 266). Any finitely many points in
`ℝ^d` can be moved by less than `ε` into general position without loss of a `k`-set. So the largest
number of `k`-sets of `n` points is attained by points in general position. -/
theorem page_266_perturbation [Finite ι] (p : ι → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    (∃ q : ι → EuclideanSpace ℝ (Fin d), InGeneralPosition q ∧ (∀ i, dist (q i) (p i) < ε) ∧
      ∀ k, kSets p k ⊆ kSets q k) ∧
    ∀ n k, ∃ q : Fin n → EuclideanSpace ℝ (Fin d), InGeneralPosition q ∧
      ∀ p : Fin n → EuclideanSpace ℝ (Fin d), (kSets p k).ncard ≤ (kSets q k).ncard :=
  ⟨exists_perturbation p hε, exists_max_kSets d⟩

/-! ### Duality -/

/-- **`k`-sets and cells** (p. 266). Let `p_i` be `n` points in `ℝ^D`, `D = d + 1`. A set `S` is a
`k`-set if and only if it consists of the points above the dual hyperplanes of the points of a cell
of level `k`, or of the points below the dual hyperplanes of the points of a cell of level `n - k`.
Different cells of level `k` give different `k`-sets, and so do different cells of level `n - k`,
but a `k`-set can belong to one cell of each kind. -/
theorem page_266_k_sets_and_cells [Fintype ι] (p : ι → EuclideanSpace ℝ (Fin (d + 1)))
    (hk : k ≤ Fintype.card ι) :
    (∀ S, S ∈ kSets p k ↔
      (∃ σ ∈ regions (dualForms p), faceLevel (dualForms p) (Vertical.up d) σ = k ∧
        ∀ i, i ∈ S ↔ σ i = 1) ∨
      ∃ σ ∈ regions (dualForms p),
        faceLevel (dualForms p) (Vertical.up d) σ = Fintype.card ι - k ∧ ∀ i, i ∈ S ↔ σ i = -1) ∧
    {σ ∈ regions (dualForms p) | faceLevel (dualForms p) (Vertical.up d) σ = k}.ncard ≤
      (kSets p k).ncard ∧
    {σ ∈ regions (dualForms p) |
      faceLevel (dualForms p) (Vertical.up d) σ = Fintype.card ι - k}.ncard ≤
      (kSets p k).ncard ∧
    (kSets p k).ncard ≤
      {σ ∈ regions (dualForms p) | faceLevel (dualForms p) (Vertical.up d) σ = k}.ncard +
      {σ ∈ regions (dualForms p) |
        faceLevel (dualForms p) (Vertical.up d) σ = Fintype.card ι - k}.ncard := by
  have h : ∀ σ ∈ regions (dualForms p), (faceLevel (dualForms p) (-Vertical.up d) σ = k ↔
      faceLevel (dualForms p) (Vertical.up d) σ = Fintype.card ι - k) := fun σ hσ => by
    have := faceLevel_add_faceLevel_neg (p := p) (mem_regions_iff.1 hσ).2
    omega
  have h1 : {σ ∈ regions (dualForms p) |
      faceLevel (dualForms p) (Vertical.up d) σ = Fintype.card ι - k} =
      {σ ∈ regions (dualForms p) | faceLevel (dualForms p) (-Vertical.up d) σ = k} :=
    Set.ext fun σ => and_congr_right fun hσ => (h σ hσ).symm
  refine ⟨fun S => ?_, (ncard_regions_le_ncard_kSets p k).1, ?_, ?_⟩
  · rw [mem_kSets_iff_region]
    refine or_congr Iff.rfl (exists_congr fun σ => and_congr_right fun hσ => ?_)
    rw [h σ hσ]
  · rw [h1]
    exact (ncard_regions_le_ncard_kSets p k).2
  · rw [h1]
    exact ncard_kSets_le_ncard_regions p k

/-- **`k`-facets and vertices** (p. 266). Let `p_i` be `n` points in general position in `ℝ^D`,
`D = d + 1`, such that no vertical hyperplane contains `D` of them. Then the dual arrangement is
simple, and the `k`-facets correspond to the vertices of level `k`, oriented upwards, and the
vertices of level `n - k - D`, oriented downwards. Here the vertex `v` is the dual point of the
hyperplane of the `k`-facet. -/
theorem page_266_k_facets_and_vertices [Fintype ι] {p : ι → EuclideanSpace ℝ (Fin (d + 1))}
    (hp : InGeneralPosition p) (hp' : InGeneralPosition fun i => (Vertical.splitLast d (p i)).1)
    (k : ℕ) :
    IsGeneralPosition (dualForms p) ∧
    (∀ T H, (T, H) ∈ kFacets p k ↔
      ∃ v, (zeroIndices (dualForms p) v).card = d + 1 ∧ zeroIndices (dualForms p) v = T ∧
        (H = {x | Vertical.IsAbove x (Vertical.dual v)} ∧
            level (dualForms p) (Vertical.up d) v = k ∨
          H = {x | Vertical.IsBelow x (Vertical.dual v)} ∧
            level (dualForms p) (Vertical.up d) v + k + (d + 1) = Fintype.card ι)) ∧
    (kFacets p k).ncard =
      {v | (zeroIndices (dualForms p) v).card = d + 1 ∧
        level (dualForms p) (Vertical.up d) v = k}.ncard +
      {v | (zeroIndices (dualForms p) v).card = d + 1 ∧
        level (dualForms p) (Vertical.up d) v + k + (d + 1) = Fintype.card ι}.ncard := by
  refine ⟨isGeneralPosition_verticalForm hp hp', fun T H => ?_, ?_⟩
  · rw [mem_kFacets_iff_vertex hp hp']
    refine exists_congr fun v => and_congr_right fun hv => and_congr_right fun _ => ?_
    rw [level_neg_eq_iff hv]
  · rw [ncard_kFacets_eq_ncard_vertices hp hp']
    congr 2
    exact Set.ext fun v => and_congr_right fun hv => level_neg_eq_iff hv

/-- **Good coordinates** (p. 266). The assumption that no vertical hyperplane contains `D` of the
points holds after a linear change of coordinates. -/
theorem page_266_coordinates [Finite ι] {p : ι → EuclideanSpace ℝ (Fin (d + 1))}
    (hp : InGeneralPosition p) :
    ∃ A : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      InGeneralPosition (fun i => A (p i)) ∧
        InGeneralPosition fun i => (Vertical.splitLast d (A (p i))).1 :=
  exists_linearEquiv_inGeneralPosition hp

/-! ### Bounds -/

/-- **The number of `k`-sets is controlled by the numbers of `j`-facets** (p. 267). For a set `X` of
`n ≥ 1` points in general position in `ℝ^d` the number of `k`-sets is at most `2 d n^(d-1)` plus the
sum of `KFAC(X, k - j)` for `0 ≤ j < d`, `j ≤ k`. -/
theorem page_267_k_sets_by_k_facets [Finite ι] [Nonempty ι] (hd : 0 < d)
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : InGeneralPosition p) (k : ℕ) :
    (kSets p k).ncard ≤ 2 * d * Nat.card ι ^ (d - 1) +
      ∑ j ∈ range d with j ≤ k, (kFacets p (k - j)).ncard := by
  have h1 := ncard_kSets_le_sum_ncard_kFacets hd hp k
  have h2 : ∑ i ∈ range d, (Nat.card ι).choose i ≤ d * Nat.card ι ^ (d - 1) := by
    refine (sum_le_card_nsmul _ _ _ fun i hi => (Nat.choose_le_pow _ _).trans
      (Nat.pow_le_pow_right Nat.card_pos (Nat.le_sub_one_of_lt (mem_range.1 hi)))).trans ?_
    rw [card_range, smul_eq_mul]
  have h3 : {j ∈ range d | j ≤ k} = range (min d (k + 1)) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [h3]
  linarith

/-- **The bound from Clarkson's theorem** (p. 267). There are at most
`12 n ^ ⌊d/2⌋ (k + 1) ^ ⌈d/2⌉` `k`-facets, for all `d`, `n` and `k`. -/
theorem page_267_upper_bound (d n k : ℕ) :
    maxKFacets d n k ≤ 12 * n ^ (d / 2) * (k + 1) ^ ((d + 1) / 2) := by
  rw [show (d + 1) / 2 = d - d / 2 by omega]
  exact maxKFacets_le_pow d n k

/-- **The average level** (p. 267). A simple arrangement of `n ≥ D` hyperplanes in `ℝ^D`,
`D = d + 1`, has `C(n, D)` vertices, and all levels are between `0` and `n - D`. The average of the
numbers of the vertices of these levels is `C(n, D - 1) / D`, and the average over the levels
`0, …, n` is at most `n ^ (D - 1)`. -/
theorem page_267_average_level (f : Fin n → EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ)
    (hf : IsGeneralPosition f) (hn : d + 1 ≤ n) :
    ∑ k ∈ range (n - d), {v | (zeroIndices f v).card = d + 1 ∧
      level f (Vertical.up d) v = k}.ncard = n.choose (d + 1) ∧
    (d + 1) * ∑ k ∈ range (n - d), {v | (zeroIndices f v).card = d + 1 ∧
      level f (Vertical.up d) v = k}.ncard = (n - d) * n.choose d ∧
    ∑ k ∈ range (n + 1), {v | (zeroIndices f v).card = d + 1 ∧
      level f (Vertical.up d) v = k}.ncard ≤ (n + 1) * n ^ d := by
  have h1 := hf.sum_ncard_vertices_level (Vertical.up d) (m := n - d) (by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
    omega)
  have h2 := hf.mul_sum_ncard_vertices_level (Vertical.up d) (by simp) (by simpa using hn)
  have h3 := hf.sum_ncard_vertices_level (Vertical.up d) (m := n + 1) (by
    rw [Fintype.card_fin]
    omega)
  simp only [finrank_euclideanSpace_fin, Fintype.card_fin] at h1 h2 h3
  rw [show n - (d + 1) + 1 = n - d by omega, Nat.add_sub_cancel] at h2
  refine ⟨h1, h2, h3.trans_le ((Nat.choose_le_pow n _).trans ?_)⟩
  rw [pow_succ, mul_comm]
  gcongr
  omega

/-- **The average number of `k`-facets** (p. 267). For `n ≥ d` points in general position in `ℝ^d`
the sum of `KFAC(X, k)` over `k = 0, …, n - d` is `2 C(n, d)`, and the average is
`2 C(n, d - 1) / d`. -/
theorem page_267_average_k_facets [Finite ι] (hd : 0 < d) {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : InGeneralPosition p) (hn : d ≤ Nat.card ι) :
    ∑ k ∈ range (Nat.card ι - d + 1), (kFacets p k).ncard = 2 * (Nat.card ι).choose d ∧
    d * ∑ k ∈ range (Nat.card ι - d + 1), (kFacets p k).ncard =
      2 * (Nat.card ι - d + 1) * (Nat.card ι).choose (d - 1) :=
  ⟨sum_ncard_kFacets hd hp (by omega), mul_sum_ncard_kFacets hd hp hn⟩

/-! ### Exercises -/

/-- **Exercise 11.1.1** (p. 272). The numbers of `k`-facets are controlled by the numbers of halving
facets: `KFAC_d(n, k) ≤ 2 HFAC_d(2 n + d)` for all `d`, `n` and `k`. -/
theorem exercise_11_1_1 (d n k : ℕ) :
    maxKFacets d n k ≤ 2 * maxHalvingFacets d (2 * n + d) :=
  maxKFacets_le_two_mul d n k

/-- **Exercise 11.1.2, first part** (p. 272). In a simple arrangement every vertex is the topmost
point of exactly one cell. The height is a linear form `l` that is not constant on any edge
direction, as in `IsGenericHeight`; the last coordinate can be replaced by such a form. -/
theorem exercise_11_1_2_topmost (f : Fin n → EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ)
    (hf : IsGeneralPosition f) :
    (∃ l : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] ℝ, IsGenericHeight f l ∧ 0 < l (Vertical.up d)) ∧
    ∀ l : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] ℝ, IsGenericHeight f l →
      ∀ v, (zeroIndices f v).card = d + 1 →
        ∃! σ, σ ∈ regions f ∧ v ∈ closedFace f σ ∧ ∀ y ∈ closedFace f σ, l y ≤ l v := by
  refine ⟨exists_isGenericHeight_pos f fun h => ?_, fun l hl v hv => ?_⟩
  · have := KSets.linear_verticalForm_up (0 : EuclideanSpace ℝ (Fin (d + 1)))
    rw [h, map_zero] at this
    exact zero_ne_one this
  · simpa using hl.neg.existsUnique_region hf (v := v) (by rwa [finrank_euclideanSpace_fin])

/-- **Exercise 11.1.2, second part** (p. 272). For points in general position in `ℝ^d` the number of
`k`-facets is at most twice the sum of the numbers of `j`-sets for `k ≤ j ≤ k + d - 1`. -/
theorem exercise_11_1_2 [Finite ι] (hd : 0 < d) {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : InGeneralPosition p) (k : ℕ) :
    (kFacets p k).ncard ≤ 2 * ∑ j ∈ Icc k (k + d - 1), (kSets p j).ncard := by
  have h1 : Icc k (k + d - 1) = Ico k (k + d) := by
    ext j
    simp only [mem_Icc, mem_Ico]
    omega
  rw [h1, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact ncard_kFacets_le_sum_ncard_kSets hd hp k

end LecturesOnDiscreteGeometry
