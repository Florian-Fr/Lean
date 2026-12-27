module

public import TopComb.Arrangement.Levels.LastCoordinate
public import TopComb.Arrangement.Levels.LevelSurface
public import TopComb.VoronoiDiagrams.FarthestPoints

/-!
# Voronoi diagrams of higher order

For a set `T` of `k` of the `n` sites `p i` let `nearestSetRegion p T` be the set of the points `x`
for which the sites of `T` are `k` nearest sites. These regions form the Voronoi diagram of order
`k`. For `k = 1` it is the Voronoi diagram, and for `k = n - 1` it is the farthest-point diagram.

In the arrangement of the lifted hyperplanes `e(p i)` in `E × ℝ`, the hyperplanes of the `k` nearest
sites of `x` are the `k` highest ones above `x`. So the diagram of order `k` can be read off from
the level `n - k`. The level of a point is the number of the hyperplanes that lie strictly below it.

## Main definitions

* `nearestSetRegion p T`: the points for which the sites of `T` are nearest.
* `siteForm p`: the affine form `t - (2 ⟪p, x⟫ - ‖p‖ ^ 2)` of the lifted hyperplane of `p`.
* `cellSign T`, `facetSign T i`: the sign vector of the cell below the hyperplanes of `T` and above
  the others, and the sign vector of its upper facet on the hyperplane of `i ∈ T`.

## Main results

* `nearestSetRegion_eq_iUnion`: **the region of a set `T` of `k ≥ 1` sites is the union of the
  projections of the sets of the points on the hyperplanes of the sites in `T` that lie on or below
  the hyperplanes of the other sites of `T` and on or above the remaining ones**; such a set is a
  closed facet of level `n - k` if one of its points satisfies these conditions strictly.
* `levelSurface_eq_iUnion`: these sets, for all `T`, cover the surface of level `n - k`.
* `interior_nearestSetRegion_eq`: **the interior of the region is the projection of the cell of
  level `n - k` below the hyperplanes of `T` and above all others**.
* `iUnion_nearestSetRegion`: the regions of order `k ≤ n` cover the space.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 5.7, Bibliography and remarks.
-/

@[expose] public section

open Set Module TopComb.AffineArrangement
open scoped RealInnerProductSpace

namespace TopComb.VoronoiDiagrams

variable {ι : Type*}

/-- The points `x` for which no site outside of `T` is nearer than a site of `T`. If `T` has `k`
elements, then this is the region of `T` in the Voronoi diagram of order `k`. -/
def nearestSetRegion {X : Type*} [PseudoMetricSpace X] (p : ι → X) (T : Finset ι) : Set X :=
  {x | ∀ i ∈ T, ∀ j ∉ T, dist x (p i) ≤ dist x (p j)}

/-- The diagram of order one is the Voronoi diagram. -/
theorem nearestSetRegion_singleton {X : Type*} [PseudoMetricSpace X] (p : ι → X) (i : ι) :
    nearestSetRegion p {i} = voronoiRegion p i := by
  ext x
  simp only [nearestSetRegion, Finset.mem_singleton, forall_eq, mem_ofPred_eq, voronoiRegion]
  refine forall_congr' fun j => ⟨fun h => ?_, fun h _ => h⟩
  by_cases hj : j = i
  · rw [hj]
  · exact h hj

/-- For `n` sites the diagram of order `n - 1` is the farthest-point diagram: the region of the set
of all sites but one is the farthest-point region of this site. -/
theorem nearestSetRegion_compl_singleton {X : Type*} [PseudoMetricSpace X] [Fintype ι]
    [DecidableEq ι] (p : ι → X) (i : ι) :
    nearestSetRegion p (Finset.univ.erase i) = farthestRegion p i := by
  ext x
  simp only [nearestSetRegion, Finset.mem_erase, Finset.mem_univ, and_true, not_not,
    forall_eq, mem_ofPred_eq, farthestRegion]
  refine forall_congr' fun j => ⟨fun h => ?_, fun h _ => h⟩
  by_cases hj : j = i
  · rw [hj]
  · exact h hj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : ι → E} {T : Finset ι}
  {i : ι} {x : E} {z : E × ℝ}

/-- The affine form `(x, t) ↦ t - (2 ⟪p, x⟫ - ‖p‖ ^ 2)` of the lifted hyperplane of a site. -/
noncomputable def siteForm (p : E) : E × ℝ →ᵃ[ℝ] ℝ := heightForm ((2 : ℝ) • p, ‖p‖ ^ 2)

theorem siteForm_apply (p : E) (z : E × ℝ) : siteForm p z = z.2 - liftedForm p 0 z.1 := by
  rw [siteForm, heightForm_apply, heightOver, liftedForm_apply]
  simp only [inner_smul_left, conj_trivial]
  ring

/-- The zero set of the form is the lifted hyperplane. -/
theorem hyperplane_siteForm (p : E) : {z | siteForm p z = 0} = liftedHyperplane p 0 := by
  ext z
  rw [mem_ofPred_eq, siteForm_apply, SetLike.mem_coe, mem_liftedHyperplane, sub_eq_zero]

theorem isNonvertical_siteForm (p : ι → E) :
    AffineArrangement.IsNonvertical (fun i => siteForm (p i)) (0, 1) :=
  isNonvertical_heightForm _

private theorem slope_siteForm (p : E) : (siteForm p).linear (0, 1) = 1 := by
  rw [siteForm, linear_heightForm_apply]
  simp

theorem mem_nearestSetRegion_iff_liftedForm : x ∈ nearestSetRegion p T ↔
    ∀ i ∈ T, ∀ j ∉ T, liftedForm (p j) 0 x ≤ liftedForm (p i) 0 x := by
  refine forall₂_congr fun i _ => forall₂_congr fun j _ => ?_
  rw [liftedForm_le_iff, sub_zero, sub_zero, sq_le_sq₀ dist_nonneg dist_nonneg]

open scoped Classical in
/-- The signs of the forms on the cell of the points that lie strictly below the hyperplanes of `T`
and strictly above the other hyperplanes. -/
noncomputable def cellSign (T : Finset ι) (j : ι) : SignType := if j ∈ T then -1 else 1

open scoped Classical in
/-- The signs of the forms on the facet of the points on the hyperplane of `i` that lie strictly
below the other hyperplanes of `T` and strictly above the hyperplanes that do not belong to `T`. -/
noncomputable def facetSign (T : Finset ι) (i j : ι) : SignType :=
  if j = i then 0 else if j ∈ T then -1 else 1

theorem mem_faceSet_cellSign : z ∈ faceSet (fun i => siteForm (p i)) (cellSign T) ↔
    (∀ i ∈ T, z.2 < liftedForm (p i) 0 z.1) ∧ ∀ j ∉ T, liftedForm (p j) 0 z.1 < z.2 := by
  have h : z ∈ faceSet (fun i => siteForm (p i)) (cellSign T) ↔
      ∀ j, SignType.sign (siteForm (p j) z) = cellSign T j := funext_iff
  rw [h, ← forall_and]
  refine forall_congr' fun j => ?_
  by_cases hj : j ∈ T
  · simp [cellSign, hj, sign_eq_neg_one_iff, siteForm_apply]
  · simp [cellSign, hj, sign_eq_one_iff, siteForm_apply]

theorem mem_closedFace_facetSign (hi : i ∈ T) :
    z ∈ closedFace (fun i => siteForm (p i)) (facetSign T i) ↔ z.2 = liftedForm (p i) 0 z.1 ∧
      (∀ j ∈ T, z.2 ≤ liftedForm (p j) 0 z.1) ∧ ∀ j ∉ T, liftedForm (p j) 0 z.1 ≤ z.2 := by
  rw [mem_closedFace_iff]
  simp only [siteForm_apply, sub_ne_zero]
  constructor
  · intro h
    have h0 : z.2 = liftedForm (p i) 0 z.1 := by
      by_contra hne
      have := h i hne
      rw [facetSign, ite_eq_left rfl, sign_eq_zero_iff, sub_eq_zero] at this
      exact hne this
    refine ⟨h0, fun j hj => ?_, fun j hj => ?_⟩
    · by_contra hlt
      have h1 := h j (not_le.1 hlt).ne'
      rw [sign_pos (sub_pos.2 (not_le.1 hlt)), facetSign] at h1
      split_ifs at h1
    · by_contra hlt
      have h1 := h j (not_le.1 hlt).ne
      have hji : j ≠ i := fun h => hj (h ▸ hi)
      rw [sign_neg (sub_neg.2 (not_le.1 hlt)), facetSign, ite_eq_right hji, ite_eq_right hj] at h1
      exact absurd h1 (by decide)
  · rintro ⟨h0, h1, h2⟩ j hj
    have hji : j ≠ i := fun h => hj (h ▸ h0)
    rw [facetSign, ite_eq_right hji]
    by_cases hjT : j ∈ T
    · rw [ite_eq_left hjT, sign_eq_neg_one_iff, sub_neg]
      exact (h1 j hjT).lt_of_ne hj
    · rw [ite_eq_right hjT, sign_eq_one_iff, sub_pos]
      exact (h2 j hjT).lt_of_ne' hj

variable [Fintype ι]

/-- The cell below the hyperplanes of `k` sites and above the others has the level `n - k`. -/
theorem faceLevel_cellSign (p : ι → E) (T : Finset ι) :
    faceLevel (fun i => siteForm (p i)) (0, 1) (cellSign T) = Fintype.card ι - T.card := by
  classical
  rw [faceLevel, ← Finset.card_compl]
  congr 1
  ext j
  simp only [slope_siteForm, sign_one, Finset.mem_filter_univ, Finset.mem_compl, cellSign]
  split_ifs with h <;> simp [h]

/-- The facet of `i ∈ T` has the level `n - k`, for a set `T` of `k` sites. -/
theorem faceLevel_facetSign (p : ι → E) (hi : i ∈ T) :
    faceLevel (fun i => siteForm (p i)) (0, 1) (facetSign T i) = Fintype.card ι - T.card := by
  classical
  rw [faceLevel, ← Finset.card_compl]
  congr 1
  ext j
  simp only [slope_siteForm, sign_one, Finset.mem_filter_univ, Finset.mem_compl, facetSign]
  by_cases hj : j = i
  · simp [hj, hi]
  · by_cases hjT : j ∈ T <;> simp [hj, hjT]

omit [Fintype ι] in
/-- **The Voronoi diagram of order `k` and the level `n - k`** (J. Matoušek, *Lectures on Discrete
Geometry*, p. 122): the region of a nonempty set `T` of `k` sites is the union, over all `i ∈ T`, of
the projections of the sets of the points on the lifted hyperplane of `p i` that lie on or below the
hyperplanes of the other sites of `T` and on or above the remaining ones. -/
theorem nearestSetRegion_eq_iUnion (p : ι → E) (hT : T.Nonempty) : nearestSetRegion p T =
    ⋃ i ∈ T, Prod.fst '' closedFace (fun i => siteForm (p i)) (facetSign T i) := by
  ext x
  rw [mem_nearestSetRegion_iff_liftedForm]
  simp only [mem_iUnion, exists_prop]
  constructor
  · intro h
    obtain ⟨i, hi, hmin⟩ := T.exists_min_image (fun i => liftedForm (p i) 0 x) hT
    exact ⟨i, hi, (x, liftedForm (p i) 0 x),
      (mem_closedFace_facetSign hi).2 ⟨rfl, hmin, fun j hj => h i hi j hj⟩, rfl⟩
  · rintro ⟨i, hi, z, hz, rfl⟩ k hk j hj
    obtain ⟨-, h1, h2⟩ := (mem_closedFace_facetSign hi).1 hz
    exact (h2 j hj).trans (h1 k hk)

/-- **The surface of level `n - k`** is the union of the sets that belong to the sets `T` of `k`
sites as in `nearestSetRegion_eq_iUnion`, for `1 ≤ k ≤ n`. -/
theorem levelSurface_eq_iUnion (p : ι → E) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card ι) :
    levelSurface (fun i => siteForm (p i)) (0, 1) (Fintype.card ι - k) =
      ⋃ T ∈ {T : Finset ι | T.card = k}, ⋃ i ∈ T,
        closedFace (fun i => siteForm (p i)) (facetSign T i) := by
  classical
  have hb : ∀ (z : E × ℝ) j, j ∈ below (fun i => siteForm (p i)) (0, 1) z ↔
      liftedForm (p j) 0 z.1 < z.2 := fun z j => by
    rw [mem_below, slope_siteForm, mul_one, siteForm_apply, sub_pos]
  have h0 : ∀ (z : E × ℝ) j, j ∈ zeroIndices (fun i => siteForm (p i)) z ↔
      z.2 = liftedForm (p j) 0 z.1 := fun z j => by
    rw [mem_zeroIndices, siteForm_apply, sub_eq_zero]
  ext z
  simp only [mem_iUnion, exists_prop, mem_ofPred_eq, mem_levelSurface, level]
  constructor
  · rintro ⟨h1, h2⟩
    set B := below (fun i => siteForm (p i)) (0, 1) z
    set Z := zeroIndices (fun i => siteForm (p i)) z
    have hBZ : Disjoint B Z := disjoint_zeroIndices_below.symm
    have h3 := Finset.card_compl (B ∪ Z)
    have h4 := Finset.card_compl B
    rw [Finset.card_union_of_disjoint hBZ] at h3
    obtain ⟨T, hT1, hT2, hT⟩ := Finset.exists_subsuperset_card_eq (n := k)
      (Finset.compl_subset_compl.2 (Finset.subset_union_left (s₁ := B) (s₂ := Z)))
      (by omega) (by omega)
    obtain ⟨i, hi, hi'⟩ : ∃ i ∈ T, i ∉ (B ∪ Z)ᶜ := Finset.exists_mem_notMem_of_card_lt_card
      (by omega)
    have hiB : i ∉ B := Finset.mem_compl.1 (hT2 hi)
    have hiZ : i ∈ Z := by
      rw [Finset.mem_compl, not_not, Finset.mem_union] at hi'
      exact hi'.resolve_left hiB
    refine ⟨T, hT, i, hi, (mem_closedFace_facetSign hi).2 ⟨(h0 z i).1 hiZ, fun j hj => ?_,
      fun j hj => ?_⟩⟩
    · exact not_lt.1 (mt (hb z j).2 (Finset.mem_compl.1 (hT2 hj)))
    · have h5 : j ∈ B ∪ Z := by
        by_contra h
        exact hj (hT1 (Finset.mem_compl.2 h))
      rcases Finset.mem_union.1 h5 with h | h
      · exact ((hb z j).1 h).le
      · exact ((h0 z j).1 h).ge
  · rintro ⟨T, hT, i, hi, hz⟩
    obtain ⟨h1, h2, h3⟩ := (mem_closedFace_facetSign hi).1 hz
    have h4 : below (fun i => siteForm (p i)) (0, 1) z ⊆ Tᶜ := fun j hj =>
      Finset.mem_compl.2 fun hjT => ((hb z j).1 hj).not_ge (h2 j hjT)
    have h5 : insert i Tᶜ ⊆ below (fun i => siteForm (p i)) (0, 1) z ∪
        zeroIndices (fun i => siteForm (p i)) z := by
      intro j hj
      rw [Finset.mem_union, hb, h0]
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact .inr h1
      · exact (h3 j (Finset.mem_compl.1 hj)).lt_or_eq.imp_right Eq.symm
    have h6 := Finset.card_le_card h4
    have h7 := (Finset.card_le_card h5).trans (Finset.card_union_le _ _)
    rw [Finset.card_insert_of_notMem (by simpa using hi)] at h7
    rw [Finset.card_compl, hT] at h6 h7
    exact ⟨h6, by omega⟩

/-- **The regions of the Voronoi diagram of order `k` cover the space**, for `k ≤ n`. -/
theorem iUnion_nearestSetRegion (p : ι → E) {k : ℕ} (hkn : k ≤ Fintype.card ι) :
    ⋃ T ∈ {T : Finset ι | T.card = k}, nearestSetRegion p T = univ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine eq_univ_of_forall fun x => mem_iUnion₂.2 ⟨∅, Finset.card_empty, fun i hi => ?_⟩
    simp at hi
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨t, ht, -⟩ := (isNonvertical_siteForm p).existsUnique_mem_levelSurface
    (show Fintype.card ι - k < Fintype.card ι by omega) (x, 0)
  rw [levelSurface_eq_iUnion p hk hkn] at ht
  simp only [mem_iUnion, exists_prop] at ht ⊢
  obtain ⟨T, hT, i, hi, h⟩ := ht
  refine ⟨T, hT, ?_⟩
  rw [nearestSetRegion_eq_iUnion p ⟨i, hi⟩]
  exact mem_iUnion₂.2 ⟨i, hi, _, h, by simp⟩

/-- For different sites the interior of the region of `T` consists of the points for which every
site of `T` is strictly nearer than every other site. -/
theorem interior_nearestSetRegion (hp : Function.Injective p) (T : Finset ι) :
    interior (nearestSetRegion p T) = {x | ∀ i ∈ T, ∀ j ∉ T, dist x (p i) < dist x (p j)} := by
  classical
  apply Subset.antisymm
  · intro x hx i hi j hj
    have hij : p i ≠ p j := fun h => hj (hp h ▸ hi)
    refine (interior_subset hx i hi j hj).lt_of_ne fun h => ?_
    -- a small step from `x` in the direction from `p i` to `p j` leaves the region
    have hc : Filter.Tendsto (fun s : ℝ => x + s • (p j - p i)) (nhds 0) (nhds x) := by
      have : Continuous fun s : ℝ => x + s • (p j - p i) := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨s, hs, hs0⟩ := (((hc.eventually (mem_interior_iff_mem_nhds.1 hx)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have h1 := (mem_nearestSetRegion_iff_liftedForm.1 hs) i hi j hj
    have h2 : liftedForm (p j) 0 x = liftedForm (p i) 0 x := by
      have h3 := sq_norm_sub_liftedForm (p i) 0 x
      have h4 := sq_norm_sub_liftedForm (p j) 0 x
      rw [h] at h3
      linarith
    rw [liftedForm_apply, liftedForm_apply] at h1 h2
    simp only [inner_add_right, inner_smul_right] at h1
    have h5 : 0 < ⟪p j - p i, p j - p i⟫ := real_inner_self_pos.2 (sub_ne_zero.2 hij.symm)
    rw [inner_sub_left] at h5
    have hs0' : 0 < s := hs0
    nlinarith
  · have h1 : IsOpen {x | ∀ i ∈ T, ∀ j ∈ Tᶜ, dist x (p i) < dist x (p j)} := by
      have h2 : {x | ∀ i ∈ T, ∀ j ∈ Tᶜ, dist x (p i) < dist x (p j)} =
          ⋂ i ∈ T, ⋂ j ∈ Tᶜ, {x | dist x (p i) < dist x (p j)} := by
        ext x
        simp
      rw [h2]
      exact isOpen_biInter_finset fun i _ => isOpen_biInter_finset fun j _ =>
        isOpen_lt (by fun_prop) (by fun_prop)
    simp only [Finset.mem_compl] at h1
    have h2 : {x | ∀ i ∈ T, ∀ j ∉ T, dist x (p i) < dist x (p j)} ⊆ nearestSetRegion p T :=
      fun x hx i hi j hj => (hx i hi j hj).le
    exact interior_maximal h2 h1

/-- **The interior of a region of the Voronoi diagram of order `k`** is the projection of the cell
of the arrangement of the lifted hyperplanes that lies below the hyperplanes of `T` and above all
other hyperplanes. By `faceLevel_cellSign` this cell has the level `n - k`. -/
theorem interior_nearestSetRegion_eq (hp : Function.Injective p) (T : Finset ι) :
    interior (nearestSetRegion p T) =
      Prod.fst '' faceSet (fun i => siteForm (p i)) (cellSign T) := by
  classical
  rw [interior_nearestSetRegion hp]
  ext x
  have h0 : x ∈ {x | ∀ i ∈ T, ∀ j ∉ T, dist x (p i) < dist x (p j)} ↔
      ∀ i ∈ T, ∀ j ∉ T, liftedForm (p j) 0 x < liftedForm (p i) 0 x := by
    refine forall₂_congr fun i _ => forall₂_congr fun j _ => ?_
    rw [← not_le, ← not_le, liftedForm_le_iff, sub_zero, sub_zero,
      sq_le_sq₀ dist_nonneg dist_nonneg]
  rw [h0]
  constructor
  · intro h
    obtain ⟨t, h1, h2⟩ : ∃ t, (∀ i ∈ T, t < liftedForm (p i) 0 x) ∧
        ∀ j ∉ T, liftedForm (p j) 0 x < t := by
      obtain ⟨t, h2, h1⟩ := Order.exists_between_finsets (α := ℝ)
        (Tᶜ.image fun j => liftedForm (p j) 0 x) (T.image fun i => liftedForm (p i) 0 x) (by
          simp only [Finset.mem_image, Finset.mem_compl, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂]
          exact fun j hj i hi => h i hi j hj)
      exact ⟨t, fun i hi => h1 _ (Finset.mem_image_of_mem _ hi),
        fun j hj => h2 _ (Finset.mem_image_of_mem _ (Finset.mem_compl.2 hj))⟩
    exact ⟨(x, t), mem_faceSet_cellSign.2 ⟨h1, h2⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩ i hi j hj
    obtain ⟨h1, h2⟩ := mem_faceSet_cellSign.1 hz
    exact (h2 j hj).trans (h1 i hi)

end TopComb.VoronoiDiagrams
