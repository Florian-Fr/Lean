module

public import TopComb.Polytopes.LiftedPileNumbers
public import TopComb.Polytopes.DiagramRealizations
public import TopComb.Polytopes.NeighborlyDiagrams

/-!
# The facets and a Schlegel diagram of a lifted pile of cubes

Let `P` be the lifted pile over the box `∏ [0, z i]` in `ℝᵈ` (`TopComb.Polytopes.liftedPile`), and
assume that `z i ≥ 2` for at least two indices `i`.

* `TopComb.Polytopes.pileCubeFace`, `pileTopFace`, `pileSideFace`: the lower facets, one for each
  cube of the pile, the upper facet, and the `2 * d` vertical facets.
* `TopComb.Polytopes.isFacet_liftedPile_iff`: **these are the facets**, and
  `TopComb.Polytopes.ncard_facets_liftedPile`: **their number is `∏ z i + 2 * d + 1`.**
* `TopComb.Polytopes.bijOn_pileCubeFace`, `bijOn_pileTopFace`: the projection maps the lower facets
  to the cubes of the pile and the upper facet to the box.
* `TopComb.Polytopes.affinelyIsomorphic_pileSideFace`: **a vertical facet is affinely isomorphic to
  a lifted pile over a box of dimension `d - 1`.**
* `TopComb.Polytopes.exists_isSchlegel_liftedPile`: **the lifted pile has a Schlegel diagram in `ℝᵈ`
  based on the upper facet.** It has `∏ z i + 2 * d` cells of dimension `d`, and it contains a
  subcomplex that is isomorphic to the pile of cubes.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Example 5.5.
-/

@[expose] public section

open Set Convex TopComb.GeometricPolyhedralComplex

namespace TopComb.Polytopes

variable {ι : Type*} [Fintype ι] {z : ι → ℕ} {f : ι → ℝ → ℝ}

/-- The lower face of the lifted pile over the cube `∏ [k i, k i + 1]`. -/
def pileCubeFace (f : ι → ℝ → ℝ) (k : ι → ℕ) : Set ((ι → ℝ) × ℝ) :=
  convexHull ℝ (pilePoint f '' labelBox fun i => {k i, k i + 1})

/-- The upper face of the lifted pile over the whole box. -/
def pileTopFace (z : ι → ℕ) (f : ι → ℝ → ℝ) : Set ((ι → ℝ) × ℝ) :=
  convexHull ℝ (pilePoint f '' labelBox fun i => {0, z i})

/-- The labels of the vertical face `x i = a`. -/
def pileSideLabel [DecidableEq ι] (z : ι → ℕ) (i : ι) (a : ℕ) : ι → Finset ℕ :=
  Function.update (fun j => Finset.range (z j + 1)) i {a}

/-- The vertical face of the lifted pile over the face `x i = a` of the box, where `a` is `0` or
`z i`. -/
def pileSideFace [DecidableEq ι] (z : ι → ℕ) (f : ι → ℝ → ℝ) (i : ι) (a : ℕ) :
    Set ((ι → ℝ) × ℝ) :=
  convexHull ℝ (pilePoint f '' labelBox (pileSideLabel z i a))

omit [Fintype ι] in
theorem isLowerLabel_cube {k : ι → ℕ} (hk : ∀ i, k i < z i) (i : ι) :
    IsLowerLabel (z i) {k i, k i + 1} := .inr ⟨k i, hk i, rfl⟩

omit [Fintype ι] in
theorem isSideLabel_pileSideLabel [DecidableEq ι] {i : ι} {a : ℕ} (ha : a = 0 ∨ a = z i) (j : ι) :
    IsSideLabel (z j) (pileSideLabel z i a j) := by
  rcases eq_or_ne j i with rfl | hj
  · rw [pileSideLabel, Function.update_self]
    exact ha.imp (fun h => by rw [h]) fun h => .inl (by rw [h])
  · rw [pileSideLabel, Function.update_of_ne hj]
    exact .inr (.inr rfl)

variable (hz : ∀ i, 1 ≤ z i) (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2))

theorem freeCoords_pileSideLabel [DecidableEq ι] (hz : ∀ i, 1 ≤ z i) (i : ι) (a : ℕ) :
    freeCoords (pileSideLabel z i a) = Finset.univ.erase i := by
  ext j
  rw [mem_freeCoords, Finset.mem_erase, pileSideLabel]
  rcases eq_or_ne j i with rfl | hj
  · simp
  · rw [Function.update_of_ne hj, Finset.card_range]
    have := hz j
    exact iff_of_true (by omega) ⟨hj, Finset.mem_univ j⟩

include hz hf

/-- **The facets of the lifted pile**: the lower facets over the cubes, the upper facet, and the
vertical facets over the facets of the box. -/
theorem isFacet_liftedPile_iff [DecidableEq ι] (hw : ∀ i, ∃ j ≠ i, 2 ≤ z j) (hw' : ∃ i, 2 ≤ z i)
    {F : Set ((ι → ℝ) × ℝ)} : IsFacet (liftedPile z f) F ↔
      (∃ k : ι → ℕ, (∀ i, k i < z i) ∧ F = pileCubeFace f k) ∨ F = pileTopFace z f ∨
        ∃ i, F = pileSideFace z f i 0 ∨ F = pileSideFace z f i (z i) := by
  have hd := affineDim_liftedPile hz hf hw'
  rw [← isKFace_iff_isFacet hd, isKFace_iff, ← and_assoc, isFace_liftedPile_iff hz hf]
  constructor
  · rintro ⟨⟨A, hA, rfl⟩, hdA⟩
    have hall : (freeCoords A).card = Fintype.card ι → ∀ i, 2 ≤ (A i).card := fun h i =>
      mem_freeCoords.1 (Finset.card_eq_iff_eq_univ _ |>.1 h ▸ Finset.mem_univ i)
    rcases hA with hA | hA | hA
    · rw [affineDim_face_of_isLowerLabel hz hf hA] at hdA
      have h1 : ∀ i, ∃ k < z i, A i = {k, k + 1} := fun i =>
        (hA i).resolve_left fun ⟨k, _, h'⟩ => by
          have := hall hdA i
          rw [h', Finset.card_singleton] at this
          omega
      choose k hk hkA using h1
      refine .inl ⟨k, hk, ?_⟩
      rw [pileCubeFace, ← funext hkA]
    · rw [affineDim_face_of_isUpperLabel hz hf hA] at hdA
      refine .inr (.inl ?_)
      have h1 : A = fun i => {0, z i} := funext fun i => by
        have h2 := hall hdA i
        rcases hA i with h | h | h
        · simp [h] at h2
        · simp [h] at h2
        · exact h
      rw [pileTopFace, ← h1]
    · by_cases hw2 : ∃ i ∈ freeCoords A, 2 ≤ z i
      · rw [affineDim_face_of_isSideLabel hf hA hw2] at hdA
        have h1 : (freeCoords A)ᶜ.card = 1 := by
          rw [Finset.card_compl]
          omega
        obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
        have hfree : ∀ j, j ≠ i → A j = Finset.range (z j + 1) := fun j hj => by
          have h2 : j ∈ freeCoords A := by
            by_contra h3
            have h4 := Finset.mem_compl.2 h3
            rw [hi] at h4
            exact hj (Finset.mem_singleton.1 h4)
          rw [mem_freeCoords] at h2
          rcases hA j with h | h | h
          · simp [h] at h2
          · simp [h] at h2
          · exact h
        have hAi : ∀ a, A i = {a} → A = pileSideLabel z i a := fun a ha => funext fun j => by
          rcases eq_or_ne j i with rfl | hj
          · rw [pileSideLabel, Function.update_self, ha]
          · rw [pileSideLabel, Function.update_of_ne hj, hfree j hj]
        have h5 : ¬ 2 ≤ (A i).card := by
          rw [← mem_freeCoords, ← Finset.mem_compl, hi]
          exact Finset.mem_singleton_self i
        refine .inr (.inr ⟨i, ?_⟩)
        rcases hA i with h | h | h
        · exact .inl (by rw [pileSideFace, ← hAi _ h])
        · exact .inr (by rw [pileSideFace, ← hAi _ h])
        · rw [h, Finset.card_range] at h5
          have := hz i
          omega
      · -- a vertical face that is a lower face does not have dimension `d`
        exfalso
        have hlow := (wide_iff_not_lower hz (.inr hA)).not.1 hw2
        rw [not_not] at hlow
        rw [affineDim_face_of_isLowerLabel hz hf hlow] at hdA
        obtain ⟨i, hi⟩ := hw'
        exact hw2 ⟨i, mem_freeCoords.2 (hall hdA i), hi⟩
  · rintro (⟨k, hk, rfl⟩ | rfl | ⟨i, h⟩)
    · refine ⟨⟨_, .inl (isLowerLabel_cube hk), rfl⟩, ?_⟩
      rw [pileCubeFace, affineDim_face_of_isLowerLabel hz hf (isLowerLabel_cube hk),
        ← Finset.card_univ]
      congr 1
      exact Finset.eq_univ_of_forall fun i => mem_freeCoords.2 (Finset.card_pair (by omega)).ge
    · have hA : ∀ i, IsUpperLabel (z i) ({0, z i} : Finset ℕ) := fun i => .inr (.inr rfl)
      refine ⟨⟨_, .inr (.inl hA), rfl⟩, ?_⟩
      rw [pileTopFace, affineDim_face_of_isUpperLabel hz hf hA, ← Finset.card_univ]
      congr 1
      refine Finset.eq_univ_of_forall fun i => mem_freeCoords.2 (Finset.card_pair ?_).ge
      have := hz i
      omega
    · obtain ⟨a, ha, rfl⟩ : ∃ a, (a = 0 ∨ a = z i) ∧ F = pileSideFace z f i a := by
        rcases h with rfl | rfl
        exacts [⟨0, .inl rfl, rfl⟩, ⟨z i, .inr rfl, rfl⟩]
      have hA := isSideLabel_pileSideLabel (z := z) (i := i) ha
      refine ⟨⟨_, .inr (.inr hA), rfl⟩, ?_⟩
      obtain ⟨j, hj, hzj⟩ := hw i
      have h1 := freeCoords_pileSideLabel hz i a
      rw [pileSideFace, affineDim_face_of_isSideLabel hf hA
        ⟨j, h1 ▸ Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩, hzj⟩, h1,
        Finset.card_erase_add_one (Finset.mem_univ i), Finset.card_univ]

/-- **The number of the facets of the lifted pile** if `z i ≥ 2` for at least one `i`; here `u` is
the number of the `i` with `z i = 1`. -/
theorem ncard_facets_liftedPile_add (hw : ∃ i, 2 ≤ z i) :
    {F | IsFacet (liftedPile z f) F}.ncard +
        2 * (Finset.univ.filter fun i => z i = 1).card.choose (Fintype.card ι - 1) =
      ∏ i, z i + 2 * Fintype.card ι + 1 := by
  classical
  have hd := affineDim_liftedPile hz hf hw
  have hι : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨hw.choose⟩
  have hu : (Finset.univ.filter fun i => z i = 1).card < Fintype.card ι := by
    obtain ⟨i, hi⟩ := hw
    refine Finset.card_lt_univ_of_notMem (x := i) fun h => ?_
    have := (Finset.mem_filter.1 h).2
    omega
  have h1 := card_wideSets_add hz (Fintype.card ι)
  have h2 := card_wideSets_add hz (Fintype.card ι - 1)
  rw [Nat.choose_eq_zero_of_lt hu, Nat.choose_self] at h1
  rw [Nat.choose_symm_of_eq_add (show Fintype.card ι = Fintype.card ι - 1 + 1 by omega),
    Nat.choose_one_right] at h2
  rw [← faceCount_eq_ncard_isFacet hd, faceCount_liftedPile hz hf, ite_eq_right hι.ne',
    ← Finset.card_univ, Finset.powersetCard_self, Finset.sum_singleton, Finset.card_univ,
    Nat.sub_self, pow_zero, show Fintype.card ι - (Fintype.card ι - 1) = 1 by omega, pow_one]
  simp only [Finset.mem_univ, ite_true]
  omega

/-- **The number of the facets of the lifted pile** is `∏ z i + 2 * d + 1` if `z i ≥ 2` for at least
two indices `i`. -/
theorem ncard_facets_liftedPile (hw : ∀ i, ∃ j ≠ i, 2 ≤ z j) (hw' : ∃ i, 2 ≤ z i) :
    {F | IsFacet (liftedPile z f) F}.ncard = ∏ i, z i + 2 * Fintype.card ι + 1 := by
  classical
  have h := ncard_facets_liftedPile_add hz hf hw'
  have hu : (Finset.univ.filter fun i => z i = 1).card < Fintype.card ι - 1 := by
    obtain ⟨i, hi⟩ := hw'
    obtain ⟨j, hj, hzj⟩ := hw i
    have h1 : (Finset.univ.filter fun i => z i = 1) ⊆ (Finset.univ.erase i).erase j := by
      intro l hl
      have := (Finset.mem_filter.1 hl).2
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, Finset.mem_univ l⟩⟩ <;> rintro rfl <;>
        omega
    have h2 := Finset.card_le_card h1
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at h2
    have h3 : 2 ≤ Fintype.card ι := by
      rw [← Finset.card_univ, ← Finset.card_pair hj]
      exact Finset.card_le_card (Finset.subset_univ _)
    omega
  rw [Nat.choose_eq_zero_of_lt hu] at h
  omega

/-! ### The shapes of the facets -/

omit hz hf in
/-- The projection is injective on a face that is not vertical. -/
private theorem injOn_fst_face {c : ι → ℝ} {s : ℝ} (hs : s ≠ 0) {A : ι → Finset ℕ}
    (hA : ∀ i, maxSet (fun m => c i * m + s * f i m) (z i) = A i) :
    InjOn Prod.fst (convexHull ℝ (pilePoint f '' labelBox A)) := by
  intro x hx y hy hxy
  rw [← (setOf_max_eq_convexHull c s hA).1] at hx hy
  have h2 := (hx.2 y hy.1).antisymm (hy.2 x hx.1)
  rw [pileFunctional_apply, pileFunctional_apply, hxy, add_right_inj] at h2
  exact Prod.ext hxy (mul_left_cancel₀ hs h2).symm

/-- **A lower facet projects onto a cube of the pile.** -/
theorem bijOn_pileCubeFace {k : ι → ℕ} (hk : ∀ i, k i < z i) :
    BijOn Prod.fst (pileCubeFace f k) (latticeCube k) := by
  choose c hc using fun i =>
    exists_maxSet_eq_of_isLowerLabel (hz i) (hf i) (isLowerLabel_cube hk i)
  have h1 := (injOn_fst_face (by norm_num) hc).bijOn_image
  suffices h : Prod.fst '' convexHull ℝ (pilePoint f '' labelBox fun i => {k i, k i + 1}) =
      latticeCube k by rwa [h] at h1
  rw [fst_image_convexHull_labelBox, latticeCube_eq_pi]
  refine congrArg _ (funext fun i => ?_)
  rw [Finset.coe_pair, image_pair, convexHull_pair, segment_eq_Icc (by push_cast; linarith)]
  push_cast
  rfl

/-- **The upper facet projects onto the box.** -/
theorem bijOn_pileTopFace :
    BijOn Prod.fst (pileTopFace z f) {x | ∀ i, 0 ≤ x i ∧ x i ≤ z i} := by
  choose c hc using fun i =>
    exists_maxSet_eq_of_isUpperLabel (hz i) (hf i) (A := {0, z i}) (.inr (.inr rfl))
  have h1 := (injOn_fst_face one_ne_zero hc).bijOn_image
  suffices h : Prod.fst '' convexHull ℝ (pilePoint f '' labelBox fun i => {0, z i}) =
      {x : ι → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ z i} by rwa [h] at h1
  rw [fst_image_convexHull_labelBox]
  ext x
  simp only [mem_univ_pi, mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  rw [Finset.coe_pair, image_pair, convexHull_pair, segment_eq_Icc (by simp), Set.mem_Icc]
  simp

omit hz hf in
/-- **A vertical facet is a lifted pile over a box of smaller dimension**: the vertical face over
the face `x i = a` of the box is affinely isomorphic to the lifted pile for the other
coordinates. -/
theorem affinelyIsomorphic_pileSideFace [DecidableEq ι] (i : ι) (a : ℕ) :
    AffinelyIsomorphic (liftedPile (fun j : {j // j ≠ i} => z j) fun j => f j)
      (pileSideFace z f i a) := by
  -- the maps `(y, t) ↦ (y with the coordinate a, t + f i a)` and back
  let u : (({j // j ≠ i} → ℝ) × ℝ) →ₗ[ℝ] (ι → ℝ) × ℝ :=
    { toFun := fun p => (fun j => if h : j ≠ i then p.1 ⟨j, h⟩ else 0, p.2)
      map_add' := fun p q => Prod.ext (funext fun j => by
        by_cases h : j = i <;> simp [h]) rfl
      map_smul' := fun r p => Prod.ext (funext fun j => by
        by_cases h : j = i <;> simp [h]) rfl }
  let w : ((ι → ℝ) × ℝ) →ₗ[ℝ] ({j // j ≠ i} → ℝ) × ℝ :=
    { toFun := fun p => (fun j => p.1 j, p.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g : (({j // j ≠ i} → ℝ) × ℝ) →ᵃ[ℝ] (ι → ℝ) × ℝ :=
    u.toAffineMap + AffineMap.const ℝ _ (Pi.single i (a : ℝ), f i a)
  let g' : ((ι → ℝ) × ℝ) →ᵃ[ℝ] ({j // j ≠ i} → ℝ) × ℝ :=
    w.toAffineMap - AffineMap.const ℝ _ (0, f i a)
  have hg : ∀ m : {j // j ≠ i} → ℕ, g (pilePoint (fun j : {j // j ≠ i} => f j) m) =
      pilePoint f fun j => if h : j ≠ i then m ⟨j, h⟩ else a := by
    intro m
    refine Prod.ext (funext fun j => ?_) ?_
    · change (if h : j ≠ i then ((m ⟨j, h⟩ : ℕ) : ℝ) else 0) +
        Pi.single (M := fun _ => ℝ) i (a : ℝ) j = ((if h : j ≠ i then m ⟨j, h⟩ else a : ℕ) : ℝ)
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [hj]
    · change ∑ j : {j // j ≠ i}, f j (m j) + f i a =
        ∑ j, f j ((if h : j ≠ i then m ⟨j, h⟩ else a : ℕ) : ℝ)
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i, add_comm]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [j.2]
  have hg' : ∀ m : ι → ℕ, m i = a →
      g' (pilePoint f m) = pilePoint (fun j : {j // j ≠ i} => f j) fun j => m j := by
    intro m hm
    refine Prod.ext (funext fun j => ?_) ?_
    · change (m j : ℝ) - 0 = m j
      rw [sub_zero]
    · change ∑ j, f j (m j) - f i a = ∑ j : {j // j ≠ i}, f j (m j)
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i, hm, add_sub_cancel_left]
  have hlabel : ∀ m : ι → ℕ, m ∈ labelBox (pileSideLabel z i a) ↔
      m i = a ∧ ∀ j, j ≠ i → m j ≤ z j := by
    intro m
    constructor
    · intro h
      refine ⟨by simpa [pileSideLabel] using h i, fun j hj => ?_⟩
      have := h j
      rwa [pileSideLabel, Function.update_of_ne hj, Finset.mem_range, Nat.lt_succ_iff] at this
    · rintro ⟨h, h'⟩ j
      rcases eq_or_ne j i with rfl | hj
      · simpa [pileSideLabel] using h
      · rw [pileSideLabel, Function.update_of_ne hj, Finset.mem_range, Nat.lt_succ_iff]
        exact h' j hj
  have hext : ∀ m : ι → ℕ, m i = a → (fun j => if _ : j ≠ i then m j else a) = m :=
    fun m hm => funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp [hm]
      · simp [hj]
  refine affinelyIsomorphic_convexHull_of_invOn g g' ?_ ?_ ?_ ?_
  · rintro _ ⟨m, hm, rfl⟩
    refine ⟨_, (hlabel _).2 ⟨by simp, fun j hj => ?_⟩, (hg m).symm⟩
    rw [dite_eq_left hj]
    exact hm ⟨j, hj⟩
  · rintro _ ⟨m, hm, rfl⟩
    obtain ⟨h1, h2⟩ := (hlabel m).1 hm
    exact ⟨_, fun j => h2 j j.2, (hg' m h1).symm⟩
  · rintro _ ⟨m, -, rfl⟩
    rw [hg, hg' _ (by simp)]
    congr 1
    funext j
    simp [j.2]
  · rintro _ ⟨m, hm, rfl⟩
    obtain ⟨h1, -⟩ := (hlabel m).1 hm
    rw [hg' m h1, hg, hext m h1]

/-! ### The Schlegel diagram -/

/-- The lower faces of the lifted pile project onto the cells of the pile. -/
theorem lowerComplex_liftedPile (hP : IsPolytope (liftedPile z f)) :
    lowerComplex hP = pileOfCubes z := by
  have key : ∀ {Q} (_ : Q = liftedPolytope (pileOfCubes z).vertices fun x => ∑ i, f i (x i))
      (hQ : IsPolytope Q), lowerComplex hQ = pileOfCubes z := by
    rintro _ rfl hQ
    exact lowerComplex_pileOfCubes hz hf
  exact key (liftedPile_eq_liftedPolytope hz f) hP

/-- **The Schlegel diagram of the lifted pile based on the upper facet.** If `z i ≥ 2` for at least
two indices `i`, then there is a Schlegel diagram `Γ` in `ℝᵈ` with the face lattice of the lifted
pile, whose base corresponds to the upper facet. It has `∏ z i + 2 * d` cells of dimension `d`. The
cells that correspond to the lower faces form a subcomplex that is isomorphic to the pile of
cubes: an order embedding `ψ` of the cells of the pile, with an image that is closed under faces. -/
theorem exists_isSchlegel_liftedPile (hw : ∀ i, ∃ j ≠ i, 2 ≤ z j) (hw' : ∃ i, 2 ≤ z i) :
    ∃ Γ : GeometricPolyhedralComplex (ι → ℝ), Γ.IsSchlegel ∧ Γ.IsDiagram (Fintype.card ι) ∧
      {C ∈ Γ.cells | affineDim C = Fintype.card ι}.ncard = ∏ i, z i + 2 * Fintype.card ι ∧
      ∃ φ : DiagramLattice Γ ≃o FaceLattice (liftedPile z f),
        (φ DiagramLattice.base).1 = pileTopFace z f ∧
        ∃ ψ : (pileOfCubes z).cells ↪o Γ.cells, IsLowerSet (range ψ) ∧
          ∀ C, IsLowerFace (liftedPile z f) (φ (cellElement (ψ C).2)).1 ∧
            Prod.fst '' (φ (cellElement (ψ C).2)).1 = C.1 := by
  classical
  have hP := isPolytope_liftedPile z f
  have hd := affineDim_liftedPile hz hf hw'
  have htop : IsFacet (liftedPile z f) (pileTopFace z f) :=
    (isFacet_liftedPile_iff hz hf hw hw').2 (.inr (.inl rfl))
  obtain ⟨Γ, hΓ, hdΓ, φ, hφ⟩ := exists_isSchlegel_of_isFacet (E := ι → ℝ) hP htop
    (by rw [hd, Module.finrank_fintype_fun_eq_card])
  have hD := hΓ.isDiagram
  rw [show affineDim (⋃₀ Γ.cells) = Fintype.card ι by omega] at hD
  refine ⟨Γ, hΓ, hD, ?_, φ, hφ, ?_⟩
  · have h1 := hD.ncard_cells_add_one_of_latticeIso hP (by omega) φ
    rw [ncard_facets_liftedPile hz hf hw hw'] at h1
    omega
  -- the image of a lower face is not the whole box
  have hbox : ∀ {G}, IsLowerFace (liftedPile z f) G → ¬ pileTopFace z f ⊆ G := by
    intro G hG hsub
    have h1 : Prod.fst '' G ∈ (pileOfCubes z).cells := by
      rw [← lowerComplex_liftedPile hz hf hP]
      exact ⟨G, hG, rfl⟩
    obtain ⟨k, hk, hF, -⟩ := mem_cells_pileOfCubes_iff.1 h1
    have h2 : {x : ι → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ z i} ⊆ latticeCube k := by
      rw [← (bijOn_pileTopFace hz hf).image_eq]
      exact (image_mono hsub).trans hF.subset
    obtain ⟨i, hi⟩ := hw'
    have h3 := (h2 (fun i => ⟨le_rfl, Nat.cast_nonneg _⟩ : (0 : ι → ℝ) ∈ _) i).1
    have h4 := (h2 (fun i => ⟨Nat.cast_nonneg _, le_rfl⟩ : (fun i => (z i : ℝ)) ∈ _) i).2
    rw [Pi.zero_apply] at h3
    have h5 : ((z i : ℕ) : ℝ) ≤ 1 := by linarith
    have h6 : z i ≤ 1 := by exact_mod_cast h5
    omega
  have hcell : ∀ G : Set ((ι → ℝ) × ℝ), IsLowerFace (liftedPile z f) G →
      ∃ (H : Set (ι → ℝ)) (hH : H ∈ Γ.cells), (φ (cellElement hH)).1 = G := by
    intro G hG
    have h1 : φ (φ.symm ⟨G, hG.1⟩) = ⟨G, hG.1⟩ := φ.apply_symm_apply _
    cases hx : φ.symm ⟨G, hG.1⟩ with
    | ofFace H =>
      rw [hx] at h1
      have hH : H.1 ∈ Γ.cells := H.2.resolve_left fun h0 => by
        have h2 : H = ⊥ := Subtype.ext h0
        rw [h2, ← DiagramLattice.bot_eq, φ.map_bot] at h1
        exact hG.2.1.ne_empty (congrArg Subtype.val h1).symm
      exact ⟨H.1, hH, congrArg Subtype.val h1⟩
    | base =>
      rw [hx] at h1
      exact (hbox hG (hφ ▸ (congrArg Subtype.val h1).subset)).elim
    | top =>
      rw [hx, ← DiagramLattice.top_eq, φ.map_top] at h1
      have h2 : liftedPile z f = G := congrArg Subtype.val h1
      exact (hbox hG (htop.1.subset.trans h2.subset)).elim
  have hlow : ∀ C : (pileOfCubes z).cells, ∃ G, IsLowerFace (liftedPile z f) G ∧
      Prod.fst '' G = C.1 := by
    rintro ⟨C, hC⟩
    rw [← lowerComplex_liftedPile hz hf hP] at hC
    exact hC
  choose G hG hGC using hlow
  choose H hH hHG using fun C => hcell (G C) (hG C)
  have hinj := injOn_fst_lowerFaceComplex hP
  have hGle : ∀ C D, G C ⊆ G D ↔ C ≤ D := fun C D => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · change C.1 ⊆ D.1
      rw [← hGC C, ← hGC D]
      exact image_mono h
    · exact ((lowerFaceOrderIso hP).le_iff_le (x := ⟨G C, hG C⟩) (y := ⟨G D, hG D⟩)).1
        (show Prod.fst '' G C ⊆ Prod.fst '' G D by rw [hGC, hGC]; exact h)
  refine ⟨OrderEmbedding.ofMapLEIff (fun C => ⟨H C, hH C⟩) fun C D => ?_, ?_, fun C => ?_⟩
  · rw [← hGle, ← hHG C, ← hHG D]
    exact (φ.le_iff_le (x := cellElement (hH C)) (y := cellElement (hH D))).symm
  · rintro _ D hDC ⟨C, rfl⟩
    have h1 : (φ (cellElement D.2)).1 ⊆ G C := by
      rw [← hHG C]
      exact φ.monotone ((cellElement_le_iff D.2 (hH C)).2 hDC)
    have h2 : IsLowerFace (liftedPile z f) (φ (cellElement D.2)).1 :=
      ⟨(φ (cellElement D.2)).2, cellElement_nonempty φ D.2, fun p hp => (hG C).2.2 p (h1 hp)⟩
    let C' : (pileOfCubes z).cells := ⟨Prod.fst '' (φ (cellElement D.2)).1, by
      rw [← lowerComplex_liftedPile hz hf hP]
      exact ⟨_, h2, rfl⟩⟩
    refine ⟨C', Subtype.ext ?_⟩
    have h3 : G C' = (φ (cellElement D.2)).1 :=
      congrArg Subtype.val ((lowerFaceOrderIso hP).injective (a₁ := ⟨G C', hG C'⟩)
        (a₂ := ⟨_, h2⟩) (Subtype.ext (hGC C')))
    have h4 : φ (cellElement (hH C')) = φ (cellElement D.2) := Subtype.ext ((hHG C').trans h3)
    have h5 := congrArg Subtype.val (DiagramLattice.ofFace.inj (φ.injective h4))
    exact h5
  · change IsLowerFace _ (φ (cellElement (hH C))).1 ∧ Prod.fst '' (φ (cellElement (hH C))).1 = C.1
    rw [hHG]
    exact ⟨hG C, hGC C⟩

end TopComb.Polytopes
