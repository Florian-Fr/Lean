module

public import TopComb.Polytopes.InteriorPoints
public import TopComb.Polytopes.Joins
public import TopComb.Polytopes.OrderIsoExtension
public import TopComb.Polytopes.ProductFaces
public import TopComb.Polytopes.SimplicialForms

/-!
# Free sums of polytopes

Two polytopes `P` and `Q` in one space form a free sum pair at the point `z` if `z` lies in the
relative interior of both and the affine hulls have no common direction. The convex hull of `P ∪ Q`
is then called the free sum, or direct sum, of `P` and `Q`. The free sum of `P` with a segment is
the bipyramid over `P`; see `TopComb.Polytopes.Bipyramids`.

* `TopComb.Polytopes.IsFreeSumPair P Q z`: the condition.
* `TopComb.Polytopes.freeSumFaceOrderIso`: **the faces of the free sum other than itself are the
  joins of the faces `F ≠ P` and `G ≠ Q`**; the empty set is allowed for `F` and `G`.
* `IsFreeSumPair.affineDim_convexHull`: the dimension is `dim P + dim Q`;
  `IsFreeSumPair.faceRank_convexHull`: the ranks of proper faces add up.
* `IsFreeSumPair.isFacet_iff`, `ncard_facets`: the facets are the joins of facets, so their numbers
  are multiplied; `extremePoints_eq`, `ncard_extremePoints`: the vertices are the vertices of `P`
  and of `Q`, so their numbers add up.
* `IsFreeSumPair.isSimplicial_iff`: **the free sum is simplicial if and only if `P` and `Q` are
  simplicial**.
* `IsFreeSumPair.nonempty_orderIso`: the combinatorial type of the free sum is determined by the
  combinatorial types of `P` and `Q`.
* `IsFreeSumPair.isCombinatoriallyPolar`: **free sums are polar to products**: if `P'` is
  combinatorially polar to `P` and `Q'` to `Q`, then `P' × Q'` is combinatorially polar to the free
  sum of `P` and `Q`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 0.5.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P Q F G K : Set E} {z : E}

/-- `P` and `Q` form a **free sum pair** at `z` if `z` lies in the relative interior of both sets
and their affine hulls have no common direction. -/
structure IsFreeSumPair (P Q : Set E) (z : E) : Prop where
  /-- The common point is in the relative interior of the first set. -/
  left_mem : z ∈ intrinsicInterior ℝ P
  /-- The common point is in the relative interior of the second set. -/
  right_mem : z ∈ intrinsicInterior ℝ Q
  /-- The affine hulls have no common direction. -/
  disjoint : Disjoint (vectorSpan ℝ P) (vectorSpan ℝ Q)

theorem IsFreeSumPair.symm (h : IsFreeSumPair P Q z) : IsFreeSumPair Q P z :=
  ⟨h.right_mem, h.left_mem, h.disjoint.symm⟩

theorem IsFreeSumPair.mem_left (h : IsFreeSumPair P Q z) : z ∈ P :=
  intrinsicInterior_subset h.left_mem

theorem IsFreeSumPair.mem_right (h : IsFreeSumPair P Q z) : z ∈ Q :=
  intrinsicInterior_subset h.right_mem

/-- Affine maps that agree at the common point have a common extension. -/
theorem IsFreeSumPair.exists_affineMap {W : Type*} [AddCommGroup W] [Module ℝ W]
    (h : IsFreeSumPair P Q z) (f g : E →ᵃ[ℝ] W) (hfg : f z = g z) :
    ∃ φ : E →ᵃ[ℝ] W, EqOn φ f P ∧ EqOn φ g Q := by
  obtain ⟨l, h1, h2⟩ := exists_linearMap_eqOn_of_disjoint h.disjoint f.linear g.linear
  refine ⟨l.toAffineMap.comp (AffineMap.id ℝ E - AffineMap.const ℝ E z) +
    AffineMap.const ℝ E (f z), fun x hx => ?_, fun x hx => ?_⟩
  · have h7 : l (x - z) = f x - f z := by
      rw [← vsub_eq_sub, h1 _ (vsub_mem_vectorSpan ℝ hx h.mem_left), f.linear_apply_vsub,
        vsub_eq_sub]
    simp [-map_sub, h7]
  · have h7 : l (x - z) = g x - g z := by
      rw [← vsub_eq_sub, h2 _ (vsub_mem_vectorSpan ℝ hx h.mem_right), g.linear_apply_vsub,
        vsub_eq_sub]
    simp [-map_sub, h7, hfg]

/-- **The affine type of a free sum** is determined by the affine types of the two polytopes with
the common point. -/
theorem IsFreeSumPair.affinelyIsomorphic {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {P' Q' : Set W} {z' : W} (h : IsFreeSumPair P Q z) (h' : IsFreeSumPair P' Q' z')
    {f g : E →ᵃ[ℝ] W} (hP : Convex ℝ P) (hQ : Convex ℝ Q) (hf : BijOn f P P') (hfz : f z = z')
    (hg : BijOn g Q Q') (hgz : g z = z') :
    AffinelyIsomorphic (convexHull ℝ (P ∪ Q)) (convexHull ℝ (P' ∪ Q')) := by
  obtain ⟨f', hf'⟩ := exists_affineMap_leftInvOn (injOn_affineSpan_of_convex hP hf.injOn)
  obtain ⟨g', hg'⟩ := exists_affineMap_leftInvOn (injOn_affineSpan_of_convex hQ hg.injOn)
  have hf1 := hf'.mono (subset_affineSpan ℝ P)
  have hg1 := hg'.mono (subset_affineSpan ℝ Q)
  obtain ⟨φ, h1, h2⟩ := h.exists_affineMap f g (hfz.trans hgz.symm)
  obtain ⟨ψ, h3, h4⟩ := h'.exists_affineMap f' g' (by
    rw [← hfz, hf1 h.mem_left, hfz, ← hgz, hg1 h.mem_right])
  refine affinelyIsomorphic_convexHull_of_invOn (S := P ∪ Q) (T := P' ∪ Q') φ ψ ?_ ?_ ?_ ?_
  · rintro x (hx | hx)
    · exact Or.inl (h1 hx ▸ hf.mapsTo hx)
    · exact Or.inr (h2 hx ▸ hg.mapsTo hx)
  · rintro y (hy | hy)
    · obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
      exact Or.inl (by rwa [h3 hy, hf1 hx])
    · obtain ⟨x, hx, rfl⟩ := hg.surjOn hy
      exact Or.inr (by rwa [h4 hy, hg1 hx])
  · rintro x (hx | hx)
    · rw [h1 hx, h3 (hf.mapsTo hx), hf1 hx]
    · rw [h2 hx, h4 (hg.mapsTo hx), hg1 hx]
  · rintro y (hy | hy)
    · obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
      rw [h3 hy, hf1 hx, h1 hx]
    · obtain ⟨x, hx, rfl⟩ := hg.surjOn hy
      rw [h4 hy, hg1 hx, h2 hx]

/-! ### The faces of the free sum -/

variable [FiniteDimensional ℝ E]

/-- An inequality that is valid on a polytope and tight at a point of the relative interior is tight
everywhere. -/
theorem eq_of_mem_intrinsicInterior (hP : IsPolytope P) (hz : z ∈ intrinsicInterior ℝ P)
    {l : StrongDual ℝ E} {c : ℝ} (hl : ∀ x ∈ P, l x ≤ c) (h : l z = c) : ∀ x ∈ P, l x = c := by
  have h1 := (tfae_mem_intrinsicInterior hP (intrinsicInterior_subset hz) rfl).out 1 3
  exact h1.1 hz l c hl h

/-- A point of the relative interior lies in no face other than the polytope. -/
theorem notMem_face_of_mem_intrinsicInterior (hP : IsPolytope P) (hz : z ∈ intrinsicInterior ℝ P)
    (hF : IsFace P F) (hne : F ≠ P) : z ∉ F := by
  have h1 := (tfae_mem_intrinsicInterior hP (intrinsicInterior_subset hz) rfl).out 1 2
  exact fun h => hne (h1.1 hz F hF h)

/-- A face `F ≠ P` is given by an affine functional with the value `-1` at a point of the relative
interior. -/
theorem exists_affineMap_eq_neg_one_of_isFace (hP : IsPolytope P) (hz : z ∈ intrinsicInterior ℝ P)
    (hF : IsFace P F) (hne : F ≠ P) :
    ∃ f : E →ᵃ[ℝ] ℝ, (∀ x ∈ P, f x ≤ 0) ∧ F = {x ∈ P | f x = 0} ∧ f z = -1 := by
  obtain ⟨a, α, ha, rfl⟩ := isFace_iff_exists_functional.1 hF
  have hlt : a z < α := lt_of_le_of_ne (ha z (intrinsicInterior_subset hz)) fun h => hne (by
    ext x
    exact and_iff_left_of_imp fun hx => eq_of_mem_intrinsicInterior hP hz ha h x hx)
  have hpos := inv_pos.2 (sub_pos.2 hlt)
  have hf : ∀ x, ((α - a z)⁻¹ • (a.toLinearMap.toAffineMap - AffineMap.const ℝ E α)) x =
      (α - a z)⁻¹ * (a x - α) := fun x => by simp
  refine ⟨(α - a z)⁻¹ • (a.toLinearMap.toAffineMap - AffineMap.const ℝ E α), fun x hx => ?_,
    ?_, ?_⟩
  · rw [hf]
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.2 (ha x hx))
  · ext x
    refine and_congr_right fun _ => ?_
    rw [hf, mul_eq_zero, or_iff_right hpos.ne', sub_eq_zero]
  · rw [hf, ← neg_sub α, mul_neg, inv_mul_cancel₀ (sub_pos.2 hlt).ne']

/-- Proper faces of `P` and `Q` are given by one inequality, which is strict at `z`. -/
theorem IsFreeSumPair.exists_functional (h : IsFreeSumPair P Q z) (hP : IsPolytope P)
    (hQ : IsPolytope Q) (hF : IsFace P F) (hFP : F ≠ P) (hG : IsFace Q G) (hGQ : G ≠ Q) :
    ∃ (l : StrongDual ℝ E) (c : ℝ), (∀ x ∈ P ∪ Q, l x ≤ c) ∧ F = {x ∈ P | l x = c} ∧
      G = {x ∈ Q | l x = c} ∧ l z < c := by
  obtain ⟨f, hf, rfl, hfz⟩ := exists_affineMap_eq_neg_one_of_isFace hP h.left_mem hF hFP
  obtain ⟨g, hg, rfl, hgz⟩ := exists_affineMap_eq_neg_one_of_isFace hQ h.right_mem hG hGQ
  obtain ⟨φ, h1, h2⟩ := h.exists_affineMap f g (hfz.trans hgz.symm)
  have h3 : ∀ x, φ x = φ.linear x - -φ 0 := fun x => by
    rw [sub_neg_eq_add, ← vadd_eq_add, ← φ.map_vadd, vadd_eq_add, add_zero]
  refine ⟨φ.linear.toContinuousLinearMap, -φ 0, ?_, ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · exact sub_nonpos.1 ((h3 x).symm.trans_le (h1 hx ▸ hf x hx))
    · exact sub_nonpos.1 ((h3 x).symm.trans_le (h2 hx ▸ hg x hx))
  · ext x
    refine and_congr_right fun hx => ?_
    rw [← h1 hx, h3, sub_eq_zero]
    rfl
  · ext x
    refine and_congr_right fun hx => ?_
    rw [← h2 hx, h3, sub_eq_zero]
    rfl
  · refine sub_neg.1 ((h3 z).symm.trans_lt ?_)
    rw [h1 h.mem_left, hfz]
    norm_num

/-- The join of two proper faces is a proper face of the free sum, and it meets the two polytopes in
these faces. -/
theorem IsFreeSumPair.isFace_convexHull (h : IsFreeSumPair P Q z) (hP : IsPolytope P)
    (hQ : IsPolytope Q) (hF : IsFace P F) (hFP : F ≠ P) (hG : IsFace Q G) (hGQ : G ≠ Q) :
    IsFace (convexHull ℝ (P ∪ Q)) (convexHull ℝ (F ∪ G)) ∧ z ∉ convexHull ℝ (F ∪ G) ∧
      P ∩ convexHull ℝ (F ∪ G) = F ∧ Q ∩ convexHull ℝ (F ∪ G) = G := by
  obtain ⟨l, c, hl, rfl, rfl, hz⟩ := h.exists_functional hP hQ hF hFP hG hGQ
  have h1 : {x ∈ P | l x = c} ∪ {x ∈ Q | l x = c} = {x ∈ P ∪ Q | l x = c} := by
    ext x
    simp only [mem_union, mem_ofPred_eq, or_and_right]
  have hsub := subset_convexHull ℝ (P ∪ Q)
  rw [h1, ← sep_convexHull_eq hl]
  refine ⟨isFace_iff_exists_functional.2 ⟨l, c, convexHull_le_of_forall_le hl, rfl⟩,
    fun h' => hz.ne h'.2, ?_, ?_⟩
  · ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hsub (Or.inl hx.1), hx.2⟩⟩
  · ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hsub (Or.inr hx.1), hx.2⟩⟩

theorem IsFreeSumPair.convexHull_ne (h : IsFreeSumPair P Q z) (hP : IsPolytope P)
    (hQ : IsPolytope Q) (hF : IsFace P F) (hFP : F ≠ P) (hG : IsFace Q G) (hGQ : G ≠ Q) :
    convexHull ℝ (F ∪ G) ≠ convexHull ℝ (P ∪ Q) := fun h' =>
  (h.isFace_convexHull hP hQ hF hFP hG hGQ).2.1
    (h' ▸ subset_convexHull ℝ _ (Or.inl h.mem_left))

/-- A proper face of the free sum does not contain the common point. -/
theorem IsFreeSumPair.notMem_of_ne (h : IsFreeSumPair P Q z) (hP : IsPolytope P) (hQ : IsPolytope Q)
    (hK : IsFace (convexHull ℝ (P ∪ Q)) K) (hne : K ≠ convexHull ℝ (P ∪ Q)) : z ∉ K := by
  intro hz
  obtain ⟨l, c, hl, rfl⟩ := isFace_iff_exists_functional.1 hK
  have hsub := subset_convexHull ℝ (P ∪ Q)
  refine hne (Subset.antisymm (sep_subset _ _) (convexHull_min ?_ (hK.convex
    (convex_convexHull ℝ _))))
  rintro x (hx | hx)
  · exact ⟨hsub (Or.inl hx), eq_of_mem_intrinsicInterior hP h.left_mem
      (fun y hy => hl y (hsub (Or.inl hy))) hz.2 x hx⟩
  · exact ⟨hsub (Or.inr hx), eq_of_mem_intrinsicInterior hQ h.right_mem
      (fun y hy => hl y (hsub (Or.inr hy))) hz.2 x hx⟩

/-- **The faces of a free sum** other than itself correspond to the pairs of faces `F ≠ P` and
`G ≠ Q`, by `(F, G) ↦ conv (F ∪ G)`. Here `F` and `G` may be empty. -/
def freeSumFaceOrderIso (h : IsFreeSumPair P Q z) (hP : IsPolytope P) (hQ : IsPolytope Q) :
    {F : FaceLattice P // F ≠ ⊤} × {G : FaceLattice Q // G ≠ ⊤} ≃o
      {K : FaceLattice (convexHull ℝ (P ∪ Q)) // K ≠ ⊤} where
  toFun X := ⟨⟨convexHull ℝ (X.1.1.1 ∪ X.2.1.1),
    (h.isFace_convexHull hP hQ X.1.1.2 (fun h' => X.1.2 (Subtype.ext h')) X.2.1.2
      fun h' => X.2.2 (Subtype.ext h')).1⟩, fun h' =>
    h.convexHull_ne hP hQ X.1.1.2 (fun h' => X.1.2 (Subtype.ext h')) X.2.1.2
      (fun h' => X.2.2 (Subtype.ext h')) (congrArg Subtype.val h')⟩
  invFun K := (⟨⟨P ∩ K.1.1, (isFace_convexHull_union_inter K.1.2).1⟩, fun h' =>
      h.notMem_of_ne hP hQ K.1.2 (fun h' => K.2 (Subtype.ext h'))
        ((congrArg Subtype.val h' : P ∩ K.1.1 = P).ge h.mem_left).2⟩,
    ⟨⟨Q ∩ K.1.1, (isFace_convexHull_union_inter K.1.2).2.1⟩, fun h' =>
      h.notMem_of_ne hP hQ K.1.2 (fun h' => K.2 (Subtype.ext h'))
        ((congrArg Subtype.val h' : Q ∩ K.1.1 = Q).ge h.mem_right).2⟩)
  left_inv X := by
    have h1 := h.isFace_convexHull hP hQ X.1.1.2 (fun h' => X.1.2 (Subtype.ext h')) X.2.1.2
      fun h' => X.2.2 (Subtype.ext h')
    exact Prod.ext (Subtype.ext (Subtype.ext h1.2.2.1)) (Subtype.ext (Subtype.ext h1.2.2.2))
  right_inv K := Subtype.ext (Subtype.ext (isFace_convexHull_union_inter K.1.2).2.2.symm)
  map_rel_iff' {X Y} := by
    have h1 := h.isFace_convexHull hP hQ X.1.1.2 (fun h' => X.1.2 (Subtype.ext h')) X.2.1.2
      fun h' => X.2.2 (Subtype.ext h')
    have h2 := h.isFace_convexHull hP hQ Y.1.1.2 (fun h' => Y.1.2 (Subtype.ext h')) Y.2.1.2
      fun h' => Y.2.2 (Subtype.ext h')
    refine ⟨fun hXY => ⟨?_, ?_⟩, fun hXY => convexHull_mono (union_subset_union hXY.1 hXY.2)⟩
    · have h3 : P ∩ convexHull ℝ (X.1.1.1 ∪ X.2.1.1) ⊆ P ∩ convexHull ℝ (Y.1.1.1 ∪ Y.2.1.1) :=
        inter_subset_inter_right P hXY
      rwa [h1.2.2.1, h2.2.2.1] at h3
    · have h3 : Q ∩ convexHull ℝ (X.1.1.1 ∪ X.2.1.1) ⊆ Q ∩ convexHull ℝ (Y.1.1.1 ∪ Y.2.1.1) :=
        inter_subset_inter_right Q hXY
      rwa [h1.2.2.2, h2.2.2.2] at h3

@[simp] theorem coe_freeSumFaceOrderIso (h : IsFreeSumPair P Q z) (hP : IsPolytope P)
    (hQ : IsPolytope Q) (X : {F : FaceLattice P // F ≠ ⊤} × {G : FaceLattice Q // G ≠ ⊤}) :
    (freeSumFaceOrderIso h hP hQ X).1.1 = convexHull ℝ (X.1.1.1 ∪ X.2.1.1) := rfl

/-- The proper faces of a free sum are the joins of proper faces. -/
theorem IsFreeSumPair.isFace_and_ne_iff (h : IsFreeSumPair P Q z) (hP : IsPolytope P)
    (hQ : IsPolytope Q) : IsFace (convexHull ℝ (P ∪ Q)) K ∧ K ≠ convexHull ℝ (P ∪ Q) ↔
      ∃ F G, (IsFace P F ∧ F ≠ P) ∧ (IsFace Q G ∧ G ≠ Q) ∧ K = convexHull ℝ (F ∪ G) := by
  constructor
  · rintro ⟨hK, hne⟩
    obtain ⟨h1, h2, h3⟩ := isFace_convexHull_union_inter hK
    have hz := h.notMem_of_ne hP hQ hK hne
    exact ⟨_, _, ⟨h1, fun h' => hz (h'.ge h.mem_left).2⟩,
      ⟨h2, fun h' => hz (h'.ge h.mem_right).2⟩, h3⟩
  · rintro ⟨F, G, hF, hG, rfl⟩
    exact ⟨(h.isFace_convexHull hP hQ hF.1 hF.2 hG.1 hG.2).1,
      h.convexHull_ne hP hQ hF.1 hF.2 hG.1 hG.2⟩

/-- Proper faces of the two polytopes are in skew position. -/
theorem IsFreeSumPair.areSkew (h : IsFreeSumPair P Q z) (hP : IsPolytope P) (hF : IsFace P F)
    (hFP : F ≠ P) (hG : IsFace Q G) : AreSkew F G where
  disjoint := h.disjoint.mono (vectorSpan_mono ℝ hF.subset) (vectorSpan_mono ℝ hG.subset)
  sub_notMem x hx y hy hxy := by
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hxy
    have hu' := vectorSpan_mono ℝ hF.subset hu
    have hv' := vectorSpan_mono ℝ hG.subset hv
    have h1 : x - z - u = y - z + v := by
      rw [sub_eq_iff_eq_add, add_assoc, add_comm v u, huv]
      abel
    have h2 : x - z - u ∈ vectorSpan ℝ P :=
      sub_mem (vsub_mem_vectorSpan ℝ (hF.subset hx) h.mem_left) hu'
    have h3 : x - z - u ∈ vectorSpan ℝ Q := by
      rw [h1]
      exact add_mem (vsub_mem_vectorSpan ℝ (hG.subset hy) h.mem_right) hv'
    have h4 : x - z - u = 0 := by simpa using (h.disjoint.le_bot ⟨h2, h3⟩ : _ ∈ ⊥)
    have h5 : z = -u +ᵥ x := by
      rw [vadd_eq_add, ← sub_eq_zero, ← neg_eq_zero, ← h4]
      abel
    refine notMem_face_of_mem_intrinsicInterior hP h.left_mem hF hFP ?_
    rw [← inter_affineSpan_eq hF]
    refine ⟨h.mem_left, h5 ▸ AffineSubspace.vadd_mem_of_mem_direction ?_ (subset_affineSpan ℝ F hx)⟩
    rw [direction_affineSpan]
    exact neg_mem hu

/-- **The ranks of the proper faces of a free sum**: `dim (conv (F ∪ G)) + 1` is
`(dim F + 1) + (dim G + 1)`. -/
theorem IsFreeSumPair.faceRank_convexHull (h : IsFreeSumPair P Q z) (hP : IsPolytope P)
    (hF : IsFace P F) (hFP : F ≠ P) (hG : IsFace Q G) :
    faceRank (convexHull ℝ (F ∪ G)) = faceRank F + faceRank G :=
  (h.areSkew hP hF hFP hG).faceRank_convexHull

/-- **The dimension of a free sum** is the sum of the dimensions. -/
theorem IsFreeSumPair.affineDim_convexHull (h : IsFreeSumPair P Q z) :
    affineDim (convexHull ℝ (P ∪ Q)) = affineDim P + affineDim Q := by
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ P) (vectorSpan ℝ Q)
  rw [h.disjoint.eq_bot, finrank_bot, add_zero] at h3
  rw [Polytope.affineDim_convexHull, affineDim_eq_finrank_direction_affineSpan,
    AffineSubspace.span_union, AffineSubspace.direction_sup (subset_affineSpan ℝ P h.mem_left)
      (subset_affineSpan ℝ Q h.mem_right), direction_affineSpan, direction_affineSpan, vsub_self,
    Submodule.span_zero_singleton, sup_bot_eq, h3]
  rfl

/-- **The facets of a free sum** of polytopes of positive dimension are the joins of a facet of `P`
and a facet of `Q`. -/
theorem IsFreeSumPair.isFacet_iff (h : IsFreeSumPair P Q z) (hP : IsPolytope P) (hQ : IsPolytope Q)
    (hdP : 1 ≤ affineDim P) (hdQ : 1 ≤ affineDim Q) :
    IsFacet (convexHull ℝ (P ∪ Q)) K ↔
      ∃ F G, IsFacet P F ∧ IsFacet Q G ∧ K = convexHull ℝ (F ∪ G) := by
  have hPne : P.Nonempty := ⟨z, h.mem_left⟩
  have hQne : Q.Nonempty := ⟨z, h.mem_right⟩
  have hrank : ∀ {F : Set E}, faceRank F = if F = ∅ then 0 else affineDim F + 1 := fun {F} => by
    split_ifs with h'
    · rw [h', faceRank_empty]
    · exact faceRank_of_nonempty (nonempty_iff_ne_empty.2 h')
  constructor
  · intro hK
    obtain ⟨F, G, hF, hG, rfl⟩ := (h.isFace_and_ne_iff hP hQ).1 ⟨hK.1, hK.2.2.1⟩
    have h1 := h.faceRank_convexHull hP hF.1 hF.2 hG.1
    have h2 := hK.2.2.2
    rw [faceRank_of_nonempty hK.2.1, h2, h.affineDim_convexHull] at h1
    have h3 : faceRank F ≤ affineDim P := by
      have := faceRank_lt hP (F := ⟨F, hF.1⟩) (G := ⊤) (lt_top_iff_ne_top.2 fun h' =>
        hF.2 (congrArg Subtype.val h'))
      rw [FaceLattice.coe_top, faceRank_of_nonempty hPne] at this
      exact Nat.lt_succ_iff.1 this
    have h4 : faceRank G ≤ affineDim Q := by
      have := faceRank_lt hQ (F := ⟨G, hG.1⟩) (G := ⊤) (lt_top_iff_ne_top.2 fun h' =>
        hG.2 (congrArg Subtype.val h'))
      rw [FaceLattice.coe_top, faceRank_of_nonempty hQne] at this
      exact Nat.lt_succ_iff.1 this
    have h5 : F.Nonempty := nonempty_iff_ne_empty.2 fun h' => by
      rw [h', faceRank_empty] at h1
      omega
    have h6 : G.Nonempty := nonempty_iff_ne_empty.2 fun h' => by
      rw [h', faceRank_empty] at h1
      omega
    rw [faceRank_of_nonempty h5] at h1 h3
    rw [faceRank_of_nonempty h6] at h1 h4
    exact ⟨F, G, ⟨hF.1, h5, hF.2, by omega⟩, ⟨hG.1, h6, hG.2, by omega⟩, rfl⟩
  · rintro ⟨F, G, hF, hG, rfl⟩
    have h1 := (h.isFace_and_ne_iff hP hQ).2 ⟨F, G, ⟨hF.1, hF.2.2.1⟩, ⟨hG.1, hG.2.2.1⟩, rfl⟩
    have h2 : (convexHull ℝ (F ∪ G)).Nonempty := hF.2.1.inl.convexHull
    have h3 := h.faceRank_convexHull hP hF.1 hF.2.2.1 hG.1
    rw [faceRank_of_nonempty h2, faceRank_of_nonempty hF.2.1, faceRank_of_nonempty hG.2.1,
      hF.2.2.2, hG.2.2.2] at h3
    exact ⟨h1.1, h2, h1.2, by rw [h3, h.affineDim_convexHull]⟩

/-- **The number of facets of a free sum** is the product of the numbers of facets. -/
theorem IsFreeSumPair.ncard_facets (h : IsFreeSumPair P Q z) (hP : IsPolytope P)
    (hQ : IsPolytope Q) (hdP : 1 ≤ affineDim P) (hdQ : 1 ≤ affineDim Q) :
    {K | IsFacet (convexHull ℝ (P ∪ Q)) K}.ncard =
      {H | IsFacet P H}.ncard * {H | IsFacet Q H}.ncard := by
  have h1 : {K | IsFacet (convexHull ℝ (P ∪ Q)) K} =
      (fun X : Set E × Set E => convexHull ℝ (X.1 ∪ X.2)) ''
        ({H | IsFacet P H} ×ˢ {H | IsFacet Q H}) := by
    ext K
    rw [mem_ofPred_eq, h.isFacet_iff hP hQ hdP hdQ]
    constructor
    · rintro ⟨F, G, hF, hG, rfl⟩
      exact ⟨(F, G), ⟨hF, hG⟩, rfl⟩
    · rintro ⟨⟨F, G⟩, ⟨hF, hG⟩, rfl⟩
      exact ⟨F, G, hF, hG, rfl⟩
  rw [h1, InjOn.ncard_image, ncard_prod]
  rintro ⟨F, G⟩ ⟨hF, hG⟩ ⟨F', G'⟩ ⟨hF', hG'⟩ h2
  have h2 : convexHull ℝ (F ∪ G) = convexHull ℝ (F' ∪ G') := h2
  have h3 := h.isFace_convexHull hP hQ hF.1 hF.2.2.1 hG.1 hG.2.2.1
  have h4 := h.isFace_convexHull hP hQ hF'.1 hF'.2.2.1 hG'.1 hG'.2.2.1
  exact Prod.ext (by rw [← h3.2.2.1, h2, h4.2.2.1]) (by rw [← h3.2.2.2, h2, h4.2.2.2])

/-- **The vertices of a free sum** of polytopes of positive dimension are the vertices of the two
polytopes. -/
theorem IsFreeSumPair.extremePoints_eq (h : IsFreeSumPair P Q z) (hP : IsPolytope P)
    (hQ : IsPolytope Q) (hdP : 1 ≤ affineDim P) (hdQ : 1 ≤ affineDim Q) :
    (convexHull ℝ (P ∪ Q)).extremePoints ℝ = P.extremePoints ℝ ∪ Q.extremePoints ℝ := by
  have hPQ := isPolytope_convexHull_union hP hQ
  have hPe : ∅ ≠ P := (Set.nonempty_of_mem h.mem_left).ne_empty.symm
  have hQe : ∅ ≠ Q := (Set.nonempty_of_mem h.mem_right).ne_empty.symm
  have key : ∀ {R : Set E}, 1 ≤ affineDim R → ∀ v : E, {v} ≠ R := fun hd v h' => by
    rw [← h', affineDim_singleton] at hd
    omega
  apply Subset.antisymm
  · intro v hv
    have hsub := subset_convexHull ℝ (P ∪ Q)
    rcases extremePoints_convexHull_subset hv with h1 | h1
    · exact Or.inl (inter_extremePoints_subset_extremePoints_of_subset
        (subset_union_left.trans hsub) ⟨h1, hv⟩)
    · exact Or.inr (inter_extremePoints_subset_extremePoints_of_subset
        (subset_union_right.trans hsub) ⟨h1, hv⟩)
  · have h2 : ∀ v : E, IsFace (convexHull ℝ (P ∪ Q)) {v} →
        v ∈ (convexHull ℝ (P ∪ Q)).extremePoints ℝ := fun v hv => by
      obtain ⟨w, hw, hwv⟩ := exists_extremePoint_mem hPQ hv (singleton_nonempty v)
      rwa [mem_singleton_iff.1 hwv] at hw
    rintro v (hv | hv)
    · have h3 := (h.isFace_convexHull hP hQ (isFace_vertex hP ⟨v, hv⟩) (key hdP v)
        (isFace_empty Q) hQe).1
      rw [union_empty, convexHull_singleton] at h3
      exact h2 v h3
    · have h3 := (h.isFace_convexHull hP hQ (isFace_empty P) hPe (isFace_vertex hQ ⟨v, hv⟩)
        (key hdQ v)).1
      rw [empty_union, convexHull_singleton] at h3
      exact h2 v h3

/-- **The number of vertices of a free sum** is the sum of the numbers of vertices. -/
theorem IsFreeSumPair.ncard_extremePoints (h : IsFreeSumPair P Q z) (hP : IsPolytope P)
    (hQ : IsPolytope Q) (hdP : 1 ≤ affineDim P) (hdQ : 1 ≤ affineDim Q) :
    ((convexHull ℝ (P ∪ Q)).extremePoints ℝ).ncard =
      (P.extremePoints ℝ).ncard + (Q.extremePoints ℝ).ncard := by
  rw [h.extremePoints_eq hP hQ hdP hdQ, ncard_union_eq ?_ hP.extremePoints_finite
    hQ.extremePoints_finite]
  rw [disjoint_left]
  intro v hv hv'
  have h1 : v -ᵥ z ∈ (⊥ : Submodule ℝ E) := h.disjoint.le_bot
    ⟨vsub_mem_vectorSpan ℝ hv.1 h.mem_left, vsub_mem_vectorSpan ℝ hv'.1 h.mem_right⟩
  have h2 : v = z := vsub_eq_zero_iff_eq.1 ((Submodule.mem_bot ℝ).1 h1)
  refine notMem_face_of_mem_intrinsicInterior hP h.left_mem (isFace_vertex hP ⟨v, hv⟩) ?_ h2.symm
  intro h3
  have h3 : {v} = P := h3
  rw [← h3, affineDim_singleton] at hdP
  omega

/-- **The free sum of two polytopes is simplicial if and only if both are simplicial.** -/
theorem IsFreeSumPair.isSimplicial_iff (h : IsFreeSumPair P Q z) (hP : IsPolytope P)
    (hQ : IsPolytope Q) :
    IsSimplicial (convexHull ℝ (P ∪ Q)) ↔ IsSimplicial P ∧ IsSimplicial Q := by
  have hPe : ∅ ≠ P := (Set.nonempty_of_mem h.mem_left).ne_empty.symm
  have hQe : ∅ ≠ Q := (Set.nonempty_of_mem h.mem_right).ne_empty.symm
  rw [isSimplicial_iff_isSimplex (isPolytope_convexHull_union hP hQ), isSimplicial_iff_isSimplex hP,
    isSimplicial_iff_isSimplex hQ]
  have key : ∀ F G, IsFace P F → F ≠ P → IsFace Q G → G ≠ Q →
      (IsSimplex (convexHull ℝ (F ∪ G)) ↔ IsSimplex F ∧ IsSimplex G) := fun F G hF hFP hG hGQ =>
    (h.areSkew hP hF hFP hG).isSimplex_iff (hP.of_isFace hF) (hQ.of_isFace hG)
  constructor
  · intro hs
    refine ⟨fun F hF hFP => ?_, fun G hG hGQ => ?_⟩
    · obtain ⟨h1, h2⟩ := (h.isFace_and_ne_iff hP hQ).2 ⟨F, ∅, ⟨hF, hFP⟩, ⟨isFace_empty Q, hQe⟩, rfl⟩
      exact ((key F ∅ hF hFP (isFace_empty Q) hQe).1 (hs _ h1 h2)).1
    · obtain ⟨h1, h2⟩ := (h.isFace_and_ne_iff hP hQ).2 ⟨∅, G, ⟨isFace_empty P, hPe⟩, ⟨hG, hGQ⟩, rfl⟩
      exact ((key ∅ G (isFace_empty P) hPe hG hGQ).1 (hs _ h1 h2)).2
  · rintro ⟨h1, h2⟩ K hK hKne
    obtain ⟨F, G, hF, hG, rfl⟩ := (h.isFace_and_ne_iff hP hQ).1 ⟨hK, hKne⟩
    exact (key F G hF.1 hF.2 hG.1 hG.2).2 ⟨h1 F hF.1 hF.2, h2 G hG.1 hG.2⟩

/-- **The combinatorial type of a free sum** is determined by the combinatorial types of the two
polytopes. -/
theorem IsFreeSumPair.nonempty_orderIso {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {P' Q' : Set W} {z' : W} (h : IsFreeSumPair P Q z)
    (hP : IsPolytope P) (hQ : IsPolytope Q) (h' : IsFreeSumPair P' Q' z') (hP' : IsPolytope P')
    (hQ' : IsPolytope Q') (e : FaceLattice P ≃o FaceLattice P')
    (e' : FaceLattice Q ≃o FaceLattice Q') :
    Nonempty (FaceLattice (convexHull ℝ (P ∪ Q)) ≃o FaceLattice (convexHull ℝ (P' ∪ Q'))) := by
  exact ⟨orderIsoOfNeTop ((freeSumFaceOrderIso h hP hQ).symm.trans
    (((neTopOrderIso e).prodCongr (neTopOrderIso e')).trans (freeSumFaceOrderIso h' hP' hQ')))⟩

/-- **Free sums are polar to products** (G. M. Ziegler, *Lectures on Polytopes*, Example 0.5): the
face lattice of `P' × Q'` is anti-isomorphic to the face lattice of the free sum of `P` and `Q` if
`P'` is combinatorially polar to `P` and `Q'` to `Q`. -/
theorem IsFreeSumPair.isCombinatoriallyPolar {V V' : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {P' : Set V} {Q' : Set V'}
    (h : IsFreeSumPair P Q z) (hP : IsPolytope P) (hQ : IsPolytope Q)
    (h1 : IsCombinatoriallyPolar P P') (h2 : IsCombinatoriallyPolar Q Q') :
    IsCombinatoriallyPolar (convexHull ℝ (P ∪ Q)) (P' ×ˢ Q') := by
  obtain ⟨e⟩ := h1
  obtain ⟨e'⟩ := h2
  exact ⟨orderIsoOfNeTop ((freeSumFaceOrderIso h hP hQ).symm.trans
    ((((neTopOrderIso e).trans neBotDualOrderIso.symm).prodCongr
      ((neTopOrderIso e').trans neBotDualOrderIso.symm)).trans
        ((prodDualOrderIso _ _).symm.trans
          ((prodFaceOrderIso P' Q').dual.trans neBotDualOrderIso))))⟩

end TopComb.Polytopes
