module

public import TopComb.PolytopeSections.SectionDimension
public import TopComb.Polytopes.HalfspaceCuts

/-!
# The numbers of faces of hyperplane sections and halfspace sections

Let `P` be a polytope, `l` a linear functional and `c` a real number. A face `G` of `P` crosses the
hyperplane `H = {x | l x = c}` if it has points strictly on both sides of `H`.

* `TopComb.PolytopeSections.faceCount_section`: the number of `k`-faces of `P ∩ H` is the number of
  the `k`-faces of `P` in `H` and the `(k + 1)`-faces of `P` that cross `H`.
* `TopComb.PolytopeSections.faceCount_halfspace`: the number of `k`-faces of the part of `P` where
  `l ≥ c` is the number of the `k`-faces of `P` that lie in `H` or have a point with `l > c`, and of
  the `(k + 1)`-faces of `P` that cross `H`.

For the convex hull of a finite set `A` these conditions are conditions on the signs of `l - c` at
the points of `A`:

* `TopComb.PolytopeSections.convexHull_inter_eq_of_isFace`: a face is the convex hull of the points
  of `A` in it.
* `TopComb.PolytopeSections.exists_supporting`: every face of the convex hull of `A` is given by a
  supporting hyperplane.
* `TopComb.PolytopeSections.exists_gt_iff`, `exists_lt_iff`, `forall_eq_iff`, `nonempty_inter_iff'`:
  the conditions on `A`.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Section 4.1.
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.HyperplaneSections

namespace TopComb.PolytopeSections

/-! ### Convex hulls -/

section Algebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Set E} {l : E →ₗ[ℝ] ℝ} {c : ℝ}

/-- A linear functional has a value larger than `c` on a convex hull if and only if it has such a
value at one of the points. -/
theorem exists_gt_iff :
    (∃ x ∈ convexHull ℝ A, c < l x) ↔ ∃ a ∈ A, c < l a := by
  refine ⟨fun ⟨x, hx, h⟩ => ?_, fun ⟨a, ha, h⟩ => ⟨a, subset_convexHull ℝ A ha, h⟩⟩
  by_contra! hcon
  have h1 : l x ≤ c :=
    convexHull_min (t := {x | l x ≤ c}) hcon (convex_halfSpace_le l.isLinear c) hx
  exact absurd h1 (not_le.2 h)

theorem exists_lt_iff :
    (∃ x ∈ convexHull ℝ A, l x < c) ↔ ∃ a ∈ A, l a < c := by
  refine ⟨fun ⟨x, hx, h⟩ => ?_, fun ⟨a, ha, h⟩ => ⟨a, subset_convexHull ℝ A ha, h⟩⟩
  by_contra! hcon
  have h1 : c ≤ l x :=
    convexHull_min (t := {x | c ≤ l x}) hcon (convex_halfSpace_ge l.isLinear c) hx
  exact absurd h1 (not_le.2 h)

theorem forall_eq_iff :
    (∀ x ∈ convexHull ℝ A, l x = c) ↔ ∀ a ∈ A, l a = c :=
  ⟨fun h a ha => h a (subset_convexHull ℝ A ha),
    fun h _ hx => convexHull_min (t := {x | l x = c}) h (convex_hyperplane l.isLinear c) hx⟩

end Algebraic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P G : Set E} {l : E →ₗ[ℝ] ℝ} {c : ℝ} {A : Set E} {k : ℕ}

/-- A hyperplane meets a convex hull if and only if it contains one of the points or there are
points strictly on both sides. -/
theorem nonempty_inter_iff' :
    (convexHull ℝ A ∩ {x | l x = c}).Nonempty ↔
      (∃ a ∈ A, l a = c) ∨ (∃ a ∈ A, c < l a) ∧ ∃ a ∈ A, l a < c := by
  constructor
  · rintro ⟨x, hx, hxc : l x = c⟩
    by_contra! hcon
    obtain ⟨h1, h2⟩ := hcon
    by_cases h3 : ∃ a ∈ A, c < l a
    · exact absurd hxc (ne_of_gt (convexHull_min
        (fun a ha => lt_of_le_of_ne (h2 h3 a ha) (Ne.symm (h1 a ha)))
        (convex_halfSpace_gt l.isLinear c) hx))
    · push Not at h3
      exact absurd hxc (ne_of_lt (convexHull_min (fun a ha => lt_of_le_of_ne (h3 a ha) (h1 a ha))
        (convex_halfSpace_lt l.isLinear c) hx))
  · rintro (⟨a, ha, hac⟩ | ⟨⟨a, ha, hac⟩, b, hb, hbc⟩)
    · exact ⟨a, subset_convexHull ℝ A ha, hac⟩
    · refine ⟨crossingPoint l c b a, ?_, apply_crossingPoint (hbc.trans hac).ne⟩
      exact (convex_convexHull ℝ A).segment_subset (subset_convexHull ℝ A hb)
        (subset_convexHull ℝ A ha) (openSegment_subset_segment ℝ _ _
          (crossingPoint_mem_openSegment hbc hac))

/-- A face of the convex hull of `A` is the convex hull of the points of `A` in it. -/
theorem convexHull_inter_eq_of_isFace (hG : IsFace (convexHull ℝ A) G) :
    convexHull ℝ (G ∩ A) = G := by
  refine Subset.antisymm (convexHull_min inter_subset_left (hG.convex (convex_convexHull ℝ A)))
    fun x hx => ?_
  rw [inter_comm]
  exact hG.isExtreme.convexHull_inter_subset Subset.rfl ⟨hG.subset hx, hx⟩

/-- A supporting hyperplane gives a face. -/
theorem isFace_convexHull_of_forall_le [FiniteDimensional ℝ E] (h : ∀ a ∈ A, l a ≤ c) :
    IsFace (convexHull ℝ A) {x ∈ convexHull ℝ A | l x = c} := by
  have h1 : convexHull ℝ A ⊆ {x | l x ≤ c} :=
    convexHull_min h (convex_halfSpace_le l.isLinear c)
  rintro ⟨x, hx, hxc⟩
  refine ⟨l.toContinuousLinearMap, ?_⟩
  ext y
  refine and_congr_right fun hy => ⟨fun hyc z hz => ?_, fun hyx => ?_⟩
  · exact (h1 hz).trans_eq hyc.symm
  · exact le_antisymm (h1 hy) (hxc.symm.trans_le (hyx x hx))

/-- The face of a supporting hyperplane is the convex hull of the points of `A` in the
hyperplane. -/
theorem convexHull_sep_eq [FiniteDimensional ℝ E] (h : ∀ a ∈ A, l a ≤ c) :
    convexHull ℝ {a ∈ A | l a = c} = {x ∈ convexHull ℝ A | l x = c} := by
  rw [← convexHull_inter_eq_of_isFace (isFace_convexHull_of_forall_le h)]
  congr 1
  ext a
  exact ⟨fun ha => ⟨⟨subset_convexHull ℝ A ha.1, ha.2⟩, ha.1⟩, fun ha => ⟨ha.2, ha.1.2⟩⟩

/-- Every nonempty face of the convex hull of `A` is given by a supporting hyperplane. -/
theorem exists_supporting (hG : IsFace (convexHull ℝ A) G) (hne : G.Nonempty) :
    ∃ (l : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ a ∈ A, l a ≤ c) ∧ G = {x ∈ convexHull ℝ A | l x = c} := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨l, hl⟩ := hG ⟨x, hx⟩
  have hx' := hx
  rw [hl] at hx'
  refine ⟨l.toLinearMap, l x, fun a ha => hx'.2 a (subset_convexHull ℝ A ha), ?_⟩
  rw [hl]
  ext y
  exact and_congr_right fun hy => ⟨fun h => le_antisymm (hx'.2 y hy) (h x hx'.1),
    fun h z hz => (hx'.2 z hz).trans_eq (Eq.symm h)⟩

/-! ### Sections by hyperplanes -/

variable [FiniteDimensional ℝ E]

/-- A hyperplane meets the relative interior of a nonempty face `G` of `P` if and only if it
contains `G` or `G` crosses it. -/
theorem nonempty_intrinsicInterior_inter_iff' (hP : IsPolytope P) (hG : IsFace P G)
    (hne : G.Nonempty) : (intrinsicInterior ℝ G ∩ {x | l x = c}).Nonempty ↔
      (∀ x ∈ G, l x = c) ∨ (∃ x ∈ G, c < l x) ∧ ∃ x ∈ G, l x < c := by
  have h1 := (hP.of_isFace hG).convexHull_extremePoints
  rw [nonempty_intrinsicInterior_inter_iff hP hG hne]
  conv_rhs => rw [h1, forall_eq_iff, exists_gt_iff, exists_lt_iff]
  simp only [mem_extremePoints_face hG, vertexSigns_eq_zero_iff, vertexSigns_eq_one_iff,
    vertexSigns_eq_neg_one_iff, Subtype.exists, Subtype.forall, exists_prop, and_imp, and_assoc]

/-- The faces of `P` that are counted by the `k`-faces of the section. -/
private theorem image_section (hP : IsPolytope P) :
    (fun G => G ∩ {x | l x = c}) '' {G | (IsKFace P k G ∧ ∀ x ∈ G, l x = c) ∨
      (IsKFace P (k + 1) G ∧ (∃ x ∈ G, c < l x) ∧ ∃ x ∈ G, l x < c)} =
        {F | IsKFace {x ∈ P | l x = c} k F} := by
  obtain ⟨B, hB⟩ := exists_affineSubspace_coe_eq l c
  have hs : P ∩ B = {x ∈ P | l x = c} := by rw [hB]; rfl
  have hdim {G : Set E} (h1 : ∃ x ∈ G, c < l x)
      (h : (intrinsicInterior ℝ G ∩ {x | l x = c}).Nonempty) :
      affineDim (G ∩ {x | l x = c}) + 1 = affineDim G :=
    affineDim_section_add_one_of_nonempty h (h1.imp fun _ h => ⟨h.1, h.2.ne'⟩)
  ext F
  constructor
  · rintro ⟨G, hG | hG, rfl⟩
    · have h1 : G ∩ {x | l x = c} = G := inter_eq_left.2 hG.2
      refine ⟨?_, ?_, ?_⟩
      · rw [← hs, ← hB]
        exact isFace_inter_affineSubspace hG.1.1 B
      · simpa only [h1] using hG.1.2.1
      · simpa only [h1] using hG.1.2.2
    · have h1 := (nonempty_intrinsicInterior_inter_iff' (c := c) (l := l) hP hG.1.1 hG.1.2.1).2
        (Or.inr hG.2)
      refine ⟨?_, h1.mono (inter_subset_inter_left _ intrinsicInterior_subset), ?_⟩
      · rw [← hs, ← hB]
        exact isFace_inter_affineSubspace hG.1.1 B
      · have h2 := hdim hG.2.1 h1
        have h3 := hG.1.2.2
        simp only
        omega
  · rintro ⟨hF, hne, hk⟩
    rw [← hs] at hF
    obtain ⟨G, hG, hGB, rfl⟩ := exists_isFace_inter_affineSubspace hP hF hne
    rw [hB] at hGB hk hne ⊢
    have hGne := hne.mono inter_subset_left
    refine ⟨G, ?_, rfl⟩
    rcases (nonempty_intrinsicInterior_inter_iff' hP hG hGne).1 hGB with h | h
    · refine Or.inl ⟨⟨hG, hGne, ?_⟩, h⟩
      rwa [inter_eq_left.2 (show G ⊆ {x | l x = c} from h)] at hk
    · exact Or.inr ⟨⟨hG, hGne, by rw [← hdim h.1 hGB, hk]⟩, h⟩

/-- **The number of `k`-faces of a hyperplane section.** The `k`-faces of the section of `P` by the
hyperplane `H = {x | l x = c}` correspond to the `k`-faces of `P` in `H` and the `(k + 1)`-faces of
`P` with points strictly on both sides of `H`. -/
theorem faceCount_section (hP : IsPolytope P) (l : E →ₗ[ℝ] ℝ) (c : ℝ) (k : ℕ) :
    faceCount {x ∈ P | l x = c} k =
      {G | (IsKFace P k G ∧ ∀ x ∈ G, l x = c) ∨
        (IsKFace P (k + 1) G ∧ (∃ x ∈ G, c < l x) ∧ ∃ x ∈ G, l x < c)}.ncard := by
  obtain ⟨B, hB⟩ := exists_affineSubspace_coe_eq l c
  rw [faceCount_def, ← InjOn.ncard_image (f := fun G => G ∩ {x | l x = c}) ?_, image_section hP,
    ← Nat.card_coe_set_eq]
  · rfl
  · have key {G : Set E} (hG : G ∈ {G | (IsKFace P k G ∧ ∀ x ∈ G, l x = c) ∨
        (IsKFace P (k + 1) G ∧ (∃ x ∈ G, c < l x) ∧ ∃ x ∈ G, l x < c)}) :
        IsFace P G ∧ (intrinsicInterior ℝ G ∩ B).Nonempty := by
      rw [hB]
      rcases hG with hG | hG
      · exact ⟨hG.1.1, (nonempty_intrinsicInterior_inter_iff' hP hG.1.1 hG.1.2.1).2 (Or.inl hG.2)⟩
      · exact ⟨hG.1.1, (nonempty_intrinsicInterior_inter_iff' hP hG.1.1 hG.1.2.1).2 (Or.inr hG.2)⟩
    intro G hG G' hG' h
    have h' : G ∩ (B : Set E) = G' ∩ B := by rw [hB]; exact h
    exact Subset.antisymm
      (subset_of_inter_affineSubspace_subset (key hG).1.subset (key hG).2 (key hG').1
        (h'.le.trans inter_subset_left))
      (subset_of_inter_affineSubspace_subset (key hG').1.subset (key hG').2 (key hG).1
        (h'.ge.trans inter_subset_left))

/-! ### Sections by halfspaces -/

omit [FiniteDimensional ℝ E] in
/-- The `k`-faces of the upper part with a point strictly above the hyperplane. -/
private theorem image_upperPart (hP : IsPolytope P) :
    (fun G => G ∩ {x | c ≤ l x}) '' {G | IsKFace P k G ∧ ∃ x ∈ G, c < l x} =
      {F | IsKFace (upperPart P l c) k F ∧ ∃ x ∈ F, c < l x} := by
  ext F
  constructor
  · rintro ⟨G, ⟨hG, x, hx, hxc⟩, rfl⟩
    exact ⟨⟨isFace_inter_upperPart hG.1, ⟨x, hx, hxc.le⟩,
      (affineDim_inter_halfspace (hG.1.convex hP.convex) hx hxc).trans hG.2.2⟩,
      x, ⟨hx, hxc.le⟩, hxc⟩
  · rintro ⟨hF, x, hx, hxc⟩
    obtain ⟨G, hG, rfl⟩ := exists_isFace_of_isFace_upperPart hP.convex hF.1 hx hxc
    exact ⟨G, ⟨⟨hG, ⟨x, hx.1⟩, (affineDim_inter_halfspace (hG.convex hP.convex) hx.1 hxc).symm.trans
      hF.2.2⟩, x, hx.1, hxc⟩, rfl⟩

/-- A face `G` of `P` with a point strictly above the hyperplane is determined by its part above the
hyperplane. -/
private theorem subset_of_inter_halfspace_subset (hP : IsPolytope P) {G' : Set E}
    (hG : IsFace P G) (hG' : IsFace P G') (h : ∃ x ∈ G, c < l x)
    (hsub : G ∩ {x | c ≤ l x} ⊆ G') : G ⊆ G' := by
  obtain ⟨x, hx, hxc⟩ := h
  have hGc := hG.convex hP.convex
  obtain ⟨y, hy⟩ := (nonempty_of_mem hx).intrinsicInterior hGc
  obtain ⟨t, ht0, ht1, ht⟩ := exists_lineMap_mem_halfspace hxc y
  have h1 : AffineMap.lineMap x y t ∈ intrinsicInterior ℝ G := by
    refine mem_intrinsicInterior_of_mem_openSegment hGc hy hx ?_
    rw [openSegment_symm]
    exact lineMap_mem_openSegment ht0 ht1
  exact Polytope.subset_of_isFace_of_mem_intrinsicInterior hG' hG.subset
    (hsub ⟨intrinsicInterior_subset h1, ht.le⟩) h1

/-- The faces of the upper part in the hyperplane are the faces of the section. -/
private theorem isKFace_upperPart_iff (hP : IsPolytope P) {F : Set E} :
    (IsKFace (upperPart P l c) k F ∧ ¬∃ x ∈ F, c < l x) ↔ IsKFace {x ∈ P | l x = c} k F := by
  have h1 : {x ∈ upperPart P l c | l x ≤ c} = {x ∈ P | l x = c} := by
    ext x
    exact ⟨fun h => ⟨h.1.1, le_antisymm h.2 h.1.2⟩, fun h => ⟨⟨h.1, h.2.ge⟩, h.2.le⟩⟩
  have h2 := isFace_level P l c
  rw [h1] at h2
  constructor
  · rintro ⟨hF, h⟩
    push Not at h
    exact ⟨isFace_of_subset hF.1 h2 fun x hx =>
      ⟨(hF.1.subset hx).1, le_antisymm (h x hx) (hF.1.subset hx).2⟩, hF.2⟩
  · exact fun hF => ⟨⟨IsFace.trans (isPolytope_upperPart hP l c) h2 hF.1, hF.2⟩,
      fun ⟨x, hx, hxc⟩ => hxc.ne' (hF.1.subset hx).2⟩

/-- **The number of `k`-faces of a halfspace section.** The `k`-faces of the part of `P` where
`l ≥ c` correspond to the `k`-faces of `P` that have a point with `l > c` or lie in the hyperplane
`H = {x | l x = c}`, and the `(k + 1)`-faces of `P` with points strictly on both sides of `H`. -/
theorem faceCount_halfspace (hP : IsPolytope P) (l : E →ₗ[ℝ] ℝ) (c : ℝ) (k : ℕ) :
    faceCount {x ∈ P | c ≤ l x} k =
      {G | (IsKFace P k G ∧ ((∃ x ∈ G, c < l x) ∨ ∀ x ∈ G, l x = c)) ∨
        (IsKFace P (k + 1) G ∧ (∃ x ∈ G, c < l x) ∧ ∃ x ∈ G, l x < c)}.ncard := by
  have hQ := isPolytope_upperPart hP l c
  have h1 : faceCount {x ∈ P | c ≤ l x} k =
      {F | IsKFace (upperPart P l c) k F ∧ ∃ x ∈ F, c < l x}.ncard +
        {F | IsKFace {x ∈ P | l x = c} k F}.ncard := by
    have h2 : {F | IsKFace (upperPart P l c) k F ∧ ∃ x ∈ F, c < l x}.Finite :=
      hQ.finite_faces.subset fun F hF => hF.1.1
    have h3 : {F | IsKFace {x ∈ P | l x = c} k F}.Finite :=
      (isPolytope_sep_eq hP l c).finite_faces.subset fun F hF => hF.1
    rw [← ncard_union_eq ?_ h2 h3, faceCount_def, ← Nat.card_coe_set_eq]
    · refine Nat.card_congr (Equiv.subtypeEquivRight fun F => ?_)
      change IsKFace (upperPart P l c) k F ↔ (IsKFace (upperPart P l c) k F ∧ ∃ x ∈ F, c < l x) ∨
        IsKFace {x ∈ P | l x = c} k F
      rw [← isKFace_upperPart_iff hP]
      exact ⟨fun h => (em _).imp (And.intro h) (And.intro h), fun h => h.elim And.left And.left⟩
    · refine Set.disjoint_left.2 fun F hF hF' => ?_
      exact ((isKFace_upperPart_iff hP).2 hF').2 hF.2
  have h2 : {F | IsKFace {x ∈ P | l x = c} k F}.ncard = faceCount {x ∈ P | l x = c} k := by
    rw [faceCount_def, ← Nat.card_coe_set_eq]
    rfl
  have h3 : {G | IsKFace P k G ∧ ∃ x ∈ G, c < l x}.Finite :=
    hP.finite_faces.subset fun G hG => hG.1.1
  have h4 : {G | (IsKFace P k G ∧ ∀ x ∈ G, l x = c) ∨
      (IsKFace P (k + 1) G ∧ (∃ x ∈ G, c < l x) ∧ ∃ x ∈ G, l x < c)}.Finite :=
    hP.finite_faces.subset fun G hG => hG.elim (fun h => h.1.1) fun h => h.1.1
  rw [h1, h2, faceCount_section hP, ← image_upperPart hP, InjOn.ncard_image ?_,
    ← ncard_union_eq ?_ h3 h4]
  · congr 1
    ext G
    simp only [mem_union, mem_ofPred_eq]
    rw [and_or_left, or_assoc]
  · refine Set.disjoint_left.2 fun G hG hG' => ?_
    rcases hG' with hG' | hG'
    · obtain ⟨x, hx, hxc⟩ := hG.2
      exact hxc.ne' (hG'.2 x hx)
    · have := hG.1.2.2
      have := hG'.1.2.2
      omega
  · intro G hG G' hG' h
    exact Subset.antisymm
      (subset_of_inter_halfspace_subset hP hG.1.1 hG'.1.1 hG.2 (h.le.trans inter_subset_left))
      (subset_of_inter_halfspace_subset hP hG'.1.1 hG.1.1 hG'.2 (h.ge.trans inter_subset_left))

/-! ### Dimensions from inclusions of faces -/

/-- The nonempty faces of dimension at least `k + 1` are the faces with a proper face of dimension
at least `k`. -/
theorem succ_le_affineDim_iff (hP : IsPolytope P) (hG : IsFace P G) :
    (G.Nonempty ∧ k + 1 ≤ affineDim G) ↔
      ∃ F, IsFace P F ∧ F ⊂ G ∧ F.Nonempty ∧ k ≤ affineDim F := by
  have hGP := hP.of_isFace hG
  constructor
  · rintro ⟨hne, hk⟩
    obtain ⟨x, hx⟩ := hne
    obtain ⟨F, hF, -⟩ := exists_isFacet_notMem_of_affineDim_pos hGP (by omega) x
    exact ⟨F, IsFace.trans hP hG hF.1, hF.1.subset.ssubset_of_ne hF.2.2.1, hF.2.1, by
      have := hF.2.2.2
      omega⟩
  · rintro ⟨F, hF, hFG, hne, hk⟩
    have := affineDim_lt_of_isFace_ne hGP.convex (isFace_of_subset hF hG hFG.subset) hne hFG.ne
    exact ⟨hne.mono hFG.subset, by omega⟩

end TopComb.PolytopeSections
