module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Order.Hom.Set
public import PaperLib.Analysis.PolyhedralBanach.FacePoly
public import TopComb.Polytope.Simplex
public import TopComb.Polytopes.AffineIsomorphism
public import TopComb.Polytopes.FacetInequalities

/-!
# Joins and pyramids

Two convex sets `P` and `Q` are in skew position (`AreSkew P Q`) if their affine hulls are disjoint
and have no common direction. The convex hull of `P ∪ Q` is then the join of `P` and `Q`. If `Q` is
a point outside the affine hull of `P`, the join is the pyramid `Convex.pyramid P x₀`.

* `TopComb.Polytopes.isFace_iff_exists_functional`: faces, with the empty face, as sets
  `{x ∈ P | l x = c}` for inequalities `l x ≤ c` that are valid on `P`;
  `sep_convexHull_eq`: the face of a convex hull that belongs to an inequality.
* `TopComb.Polytopes.AreSkew.exists_affineMap`: affine maps on `P` and `Q` have a common extension.
* `TopComb.Polytopes.joinFaceOrderIso`: **the face lattice of the join is the product of the face
  lattices**, by `(F, G) ↦ conv (F ∪ G)`; `AreSkew.faceRank_convexHull`: the ranks add up.
* `TopComb.Polytopes.AreSkew.affinelyIsomorphic`: the affine type of the join depends only on the
  affine types of `P` and `Q`.
* `TopComb.Polytopes.pyramidFaceOrderIso`: the face lattice of a pyramid;
  `affinelyIsomorphic_pyramid` and `nonempty_orderIso_pyramid`: **the affine and the combinatorial
  type of a pyramid do not depend on the apex**.
* `TopComb.Polytopes.AreSkew.isSimplex_iff`, `isSimplex_pyramid_iff`: the join is a simplex if and
  only if `P` and `Q` are simplices; a pyramid is a simplex if and only if its base is one.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 0.5.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

/-! ### Faces and valid inequalities -/

section Inequalities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P F : Set E}

/-- The faces of `P`, with the empty face, are the sets of the points at which an inequality that is
valid on `P` is tight. -/
theorem isFace_iff_exists_functional :
    IsFace P F ↔ ∃ (l : StrongDual ℝ E) (c : ℝ), (∀ x ∈ P, l x ≤ c) ∧ F = {x ∈ P | l x = c} := by
  constructor
  · intro hF
    rcases F.eq_empty_or_nonempty with rfl | hne
    · refine ⟨0, 1, fun x _ => zero_le_one, ?_⟩
      ext x
      simp
    · exact exists_functional_of_isFace hF hne
  · rintro ⟨l, c, h, rfl⟩
    have h1 := isFace_setOf_eq_zero (functionalSub l c) (P := P) fun x hx => by
      simpa using h x hx
    simpa [sub_eq_zero] using h1

/-- The points of a convex hull at which a valid inequality is tight are the convex combinations of
the generators at which it is tight. -/
theorem sep_convexHull_eq {S : Set E} {l : StrongDual ℝ E} {c : ℝ} (h : ∀ x ∈ S, l x ≤ c) :
    {x ∈ convexHull ℝ S | l x = c} = convexHull ℝ {x ∈ S | l x = c} := by
  apply Subset.antisymm
  · have hconv : Convex ℝ {x | l x ≤ c ∧ (l x = c → x ∈ convexHull ℝ {x ∈ S | l x = c})} := by
      rw [convex_iff_forall_pos]
      rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
      have h1 : l (a • x + b • y) = a * l x + b * l y := by simp
      have h3 := mul_le_mul_of_nonneg_left hx ha.le
      have h4 := mul_le_mul_of_nonneg_left hy hb.le
      have h5 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      refine ⟨?_, fun h2 => ?_⟩
      · rw [h1]
        linarith
      · rw [h1] at h2
        have h6 : l x = c := mul_left_cancel₀ ha.ne' (by linarith)
        have h7 : l y = c := mul_left_cancel₀ hb.ne' (by linarith)
        exact convex_convexHull ℝ _ (hx' h6) (hy' h7) ha.le hb.le hab
    rintro x ⟨hx, hxc⟩
    have h1 : S ⊆ {x | l x ≤ c ∧ (l x = c → x ∈ convexHull ℝ {x ∈ S | l x = c})} :=
      fun y hy => ⟨h y hy, fun h' => subset_convexHull ℝ _ ⟨hy, h'⟩⟩
    exact (convexHull_min h1 hconv hx).2 hxc
  · exact fun x hx => ⟨convexHull_mono (sep_subset _ _) hx,
      convexHull_min (s := {x ∈ S | l x = c}) (t := {x | l x = c}) (fun _ hx => hx.2)
        (convex_hyperplane l.toLinearMap.isLinear c) hx⟩

theorem convexHull_le_of_forall_le {S : Set E} {l : StrongDual ℝ E} {c : ℝ} (h : ∀ x ∈ S, l x ≤ c) :
    ∀ x ∈ convexHull ℝ S, l x ≤ c :=
  fun _ hx => convexHull_min (fun x hx => h x hx) (convex_halfSpace_le l.toLinearMap.isLinear c) hx

end Inequalities

/-! ### Linear maps with prescribed restrictions -/

section Extension

variable {E W : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]

/-- Linear maps with prescribed restrictions to two submodules with trivial intersection. -/
theorem exists_linearMap_eqOn_of_disjoint {U V : Submodule ℝ E} (h : Disjoint U V)
    (a b : E →ₗ[ℝ] W) : ∃ l : E →ₗ[ℝ] W, (∀ x ∈ U, l x = a x) ∧ ∀ x ∈ V, l x = b x := by
  obtain ⟨U', hU, hc⟩ := h.exists_isCompl
  refine ⟨LinearMap.ofIsCompl hc (a.domRestrict U') (b.domRestrict V), fun x hx => ?_,
    fun x hx => ?_⟩
  · exact LinearMap.ofIsCompl_apply_left hc ⟨x, hU hx⟩
  · exact LinearMap.ofIsCompl_apply_right hc ⟨x, hx⟩

end Extension

/-! ### Skew position -/

section Skew

variable {E W : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]
  {P Q F G : Set E}

/-- Two sets are in **skew position** if their affine hulls are disjoint and have no common
direction. -/
structure AreSkew (P Q : Set E) : Prop where
  /-- The affine hulls have no common direction. -/
  disjoint : Disjoint (vectorSpan ℝ P) (vectorSpan ℝ Q)
  /-- The affine hulls are disjoint. -/
  sub_notMem : ∀ x ∈ P, ∀ y ∈ Q, x - y ∉ vectorSpan ℝ P ⊔ vectorSpan ℝ Q

theorem AreSkew.symm (h : AreSkew P Q) : AreSkew Q P where
  disjoint := h.disjoint.symm
  sub_notMem x hx y hy hxy := h.sub_notMem y hy x hx (by
    rw [sup_comm, ← neg_sub]
    exact neg_mem hxy)

theorem AreSkew.mono (h : AreSkew P Q) (hF : F ⊆ P) (hG : G ⊆ Q) : AreSkew F G where
  disjoint := h.disjoint.mono (vectorSpan_mono ℝ hF) (vectorSpan_mono ℝ hG)
  sub_notMem x hx y hy hxy := h.sub_notMem x (hF hx) y (hG hy)
    (sup_le_sup (vectorSpan_mono ℝ hF) (vectorSpan_mono ℝ hG) hxy)

theorem areSkew_empty_left (Q : Set E) : AreSkew ∅ Q where
  disjoint := by simp
  sub_notMem _ h := h.elim

/-- A set and a point outside its affine hull are in skew position. -/
theorem areSkew_singleton {x₀ : E} (h : x₀ ∉ affineSpan ℝ P) : AreSkew P {x₀} where
  disjoint := by simp
  sub_notMem x hx y hy hxy := by
    rw [mem_singleton_iff.1 hy, vectorSpan_singleton, sup_bot_eq, ← direction_affineSpan] at hxy
    refine h ?_
    have h1 := AffineSubspace.vadd_mem_of_mem_direction (neg_mem hxy) (subset_affineSpan ℝ P hx)
    simpa using h1

/-- Affine maps on two sets in skew position have a common extension. -/
theorem AreSkew.exists_affineMap (h : AreSkew P Q) (f g : E →ᵃ[ℝ] W) :
    ∃ φ : E →ᵃ[ℝ] W, EqOn φ f P ∧ EqOn φ g Q := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨g, eqOn_empty _ _, eqOn_refl _ _⟩
  rcases Q.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · exact ⟨f, eqOn_refl _ _, eqOn_empty _ _⟩
  have hne : p - q ≠ 0 := fun h0 => h.sub_notMem p hp q hq (h0 ▸ zero_mem _)
  obtain ⟨l₀, h1, h2⟩ := exists_linearMap_eqOn_of_disjoint h.disjoint f.linear g.linear
  have h3 : Disjoint (vectorSpan ℝ P ⊔ vectorSpan ℝ Q) (Submodule.span ℝ {p - q}) :=
    (Submodule.disjoint_span_singleton' hne).2 (h.sub_notMem p hp q hq)
  obtain ⟨m, hm⟩ : ∃ m : E →ₗ[ℝ] W, m (p - q) = f p - g q := by
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℝ hne
    exact ⟨φ.smulRight (f p - g q), by simp [hφ]⟩
  obtain ⟨l, h4, h5⟩ := exists_linearMap_eqOn_of_disjoint h3 l₀ m
  have h6 : l (p - q) = f p - g q := (h5 _ (Submodule.mem_span_singleton_self _)).trans hm
  refine ⟨l.toAffineMap.comp (AffineMap.id ℝ E - AffineMap.const ℝ E p) +
    AffineMap.const ℝ E (f p), fun x hx => ?_, fun y hy => ?_⟩
  · have hv := vsub_mem_vectorSpan ℝ hx hp
    have h7 : l (x - p) = f x - f p := by
      rw [← vsub_eq_sub, h4 _ (Submodule.mem_sup_left hv), h1 _ hv, f.linear_apply_vsub,
        vsub_eq_sub]
    simp [-map_sub, h7]
  · have hv := vsub_mem_vectorSpan ℝ hy hq
    have h7 : l (y - q) = g y - g q := by
      rw [← vsub_eq_sub, h4 _ (Submodule.mem_sup_right hv), h2 _ hv, g.linear_apply_vsub,
        vsub_eq_sub]
    have h8 : l (y - p) = g y - f p := by
      rw [← sub_sub_sub_cancel_right y p q, map_sub, h7, h6, sub_sub_sub_cancel_right]
    simp [-map_sub, h8]

/-- **The affine type of the join** of two convex sets in skew position is determined by the affine
types of the sets. -/
theorem AreSkew.affinelyIsomorphic {P' Q' : Set W} (h : AreSkew P Q) (h' : AreSkew P' Q')
    (hP : Convex ℝ P) (hQ : Convex ℝ Q) (e : AffinelyIsomorphic P P')
    (e' : AffinelyIsomorphic Q Q') :
    AffinelyIsomorphic (convexHull ℝ (P ∪ Q)) (convexHull ℝ (P' ∪ Q')) := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := e.exists_inverse hP
  obtain ⟨f', g', hf', hg', hgf', hfg'⟩ := e'.exists_inverse hQ
  obtain ⟨φ, h1, h2⟩ := h.exists_affineMap f f'
  obtain ⟨ψ, h3, h4⟩ := h'.exists_affineMap g g'
  exact affinelyIsomorphic_convexHull_of_invOn (S := P ∪ Q) (T := P' ∪ Q') φ ψ
    (by
      rintro x (hx | hx)
      · exact Or.inl (h1 hx ▸ hf.mapsTo hx)
      · exact Or.inr (h2 hx ▸ hf'.mapsTo hx))
    (by
      rintro x (hx | hx)
      · exact Or.inl (h3 hx ▸ hg.mapsTo hx)
      · exact Or.inr (h4 hx ▸ hg'.mapsTo hx))
    (by
      rintro x (hx | hx)
      · rw [h1 hx, h3 (hf.mapsTo hx), hgf hx]
      · rw [h2 hx, h4 (hf'.mapsTo hx), hgf' hx])
    (by
      rintro x (hx | hx)
      · rw [h3 hx, h1 (hg.mapsTo hx), hfg hx]
      · rw [h4 hx, h2 (hg'.mapsTo hx), hfg' hx])

end Skew

/-! ### The faces of the join -/

section Faces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P Q F G K : Set E}

/-- A face of the join is the convex hull of its intersections with the two sets, and these are
faces. -/
theorem isFace_convexHull_union_inter (hK : IsFace (convexHull ℝ (P ∪ Q)) K) :
    IsFace P (P ∩ K) ∧ IsFace Q (Q ∩ K) ∧ K = convexHull ℝ ((P ∩ K) ∪ (Q ∩ K)) := by
  obtain ⟨l, c, h, rfl⟩ := isFace_iff_exists_functional.1 hK
  have hsub := subset_convexHull ℝ (P ∪ Q)
  have h1 : ∀ S ⊆ P ∪ Q, S ∩ {x ∈ convexHull ℝ (P ∪ Q) | l x = c} = {x ∈ S | l x = c} := by
    intro S hS
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hsub (hS hx.1), hx.2⟩⟩
  rw [h1 P subset_union_left, h1 Q subset_union_right]
  refine ⟨isFace_iff_exists_functional.2 ⟨l, c, fun x hx => h x (hsub (Or.inl hx)), rfl⟩,
    isFace_iff_exists_functional.2 ⟨l, c, fun x hx => h x (hsub (Or.inr hx)), rfl⟩, ?_⟩
  rw [sep_convexHull_eq fun x hx => h x (hsub hx)]
  congr 1
  ext x
  simp only [mem_union, mem_ofPred_eq, or_and_right]

variable [FiniteDimensional ℝ E]

/-- The join of two faces is given by one inequality. -/
theorem AreSkew.exists_functional (h : AreSkew P Q) (hF : IsFace P F) (hG : IsFace Q G) :
    ∃ (l : StrongDual ℝ E) (c : ℝ), (∀ x ∈ P ∪ Q, l x ≤ c) ∧ F = {x ∈ P | l x = c} ∧
      G = {x ∈ Q | l x = c} := by
  obtain ⟨a, α, ha, rfl⟩ := isFace_iff_exists_functional.1 hF
  obtain ⟨b, β, hb, rfl⟩ := isFace_iff_exists_functional.1 hG
  obtain ⟨φ, h1, h2⟩ := h.exists_affineMap (a.toLinearMap.toAffineMap - AffineMap.const ℝ E α)
    (b.toLinearMap.toAffineMap - AffineMap.const ℝ E β)
  have h3 : ∀ x, φ x = φ.linear x + φ 0 := fun x => by
    rw [← vadd_eq_add, ← φ.map_vadd, vadd_eq_add, add_zero]
  have hP : ∀ x ∈ P, φ.linear x - -φ 0 = a x - α := fun x hx => by
    rw [sub_neg_eq_add, ← h3, h1 hx]
    simp
  have hQ : ∀ x ∈ Q, φ.linear x - -φ 0 = b x - β := fun x hx => by
    rw [sub_neg_eq_add, ← h3, h2 hx]
    simp
  refine ⟨φ.linear.toContinuousLinearMap, -φ 0, ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · exact sub_nonpos.1 ((hP x hx).trans_le (sub_nonpos.2 (ha x hx)))
    · exact sub_nonpos.1 ((hQ x hx).trans_le (sub_nonpos.2 (hb x hx)))
  · ext x
    refine and_congr_right fun hx => ?_
    rw [← sub_eq_zero, ← hP x hx, sub_eq_zero]
    rfl
  · ext x
    refine and_congr_right fun hx => ?_
    rw [← sub_eq_zero, ← hQ x hx, sub_eq_zero]
    rfl

/-- The join of two faces is a face of the join, and it meets the sets in the two faces. -/
theorem AreSkew.isFace_convexHull (h : AreSkew P Q) (hF : IsFace P F) (hG : IsFace Q G) :
    IsFace (convexHull ℝ (P ∪ Q)) (convexHull ℝ (F ∪ G)) ∧ P ∩ convexHull ℝ (F ∪ G) = F ∧
      Q ∩ convexHull ℝ (F ∪ G) = G := by
  obtain ⟨l, c, hl, rfl, rfl⟩ := h.exists_functional hF hG
  have h1 : {x ∈ P | l x = c} ∪ {x ∈ Q | l x = c} = {x ∈ P ∪ Q | l x = c} := by
    ext x
    simp only [mem_union, mem_ofPred_eq, or_and_right]
  have hsub := subset_convexHull ℝ (P ∪ Q)
  rw [h1, ← sep_convexHull_eq hl]
  refine ⟨isFace_iff_exists_functional.2 ⟨l, c, convexHull_le_of_forall_le hl, rfl⟩, ?_, ?_⟩
  · ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hsub (Or.inl hx.1), hx.2⟩⟩
  · ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hsub (Or.inr hx.1), hx.2⟩⟩

/-- **The faces of the join** of two sets in skew position are the joins of their faces: the face
lattice of the join is the product of the face lattices. -/
def joinFaceOrderIso (h : AreSkew P Q) :
    FaceLattice P × FaceLattice Q ≃o FaceLattice (convexHull ℝ (P ∪ Q)) where
  toFun X := ⟨convexHull ℝ (X.1.1 ∪ X.2.1), (h.isFace_convexHull X.1.2 X.2.2).1⟩
  invFun K := (⟨P ∩ K.1, (isFace_convexHull_union_inter K.2).1⟩,
    ⟨Q ∩ K.1, (isFace_convexHull_union_inter K.2).2.1⟩)
  left_inv X := Prod.ext (Subtype.ext (h.isFace_convexHull X.1.2 X.2.2).2.1)
    (Subtype.ext (h.isFace_convexHull X.1.2 X.2.2).2.2)
  right_inv K := Subtype.ext (isFace_convexHull_union_inter K.2).2.2.symm
  map_rel_iff' {X Y} := by
    refine ⟨fun hXY => ⟨?_, ?_⟩, fun hXY => convexHull_mono (union_subset_union hXY.1 hXY.2)⟩
    · have h1 : P ∩ convexHull ℝ (X.1.1 ∪ X.2.1) ⊆ P ∩ convexHull ℝ (Y.1.1 ∪ Y.2.1) :=
        inter_subset_inter_right P hXY
      rwa [(h.isFace_convexHull X.1.2 X.2.2).2.1, (h.isFace_convexHull Y.1.2 Y.2.2).2.1] at h1
    · have h1 : Q ∩ convexHull ℝ (X.1.1 ∪ X.2.1) ⊆ Q ∩ convexHull ℝ (Y.1.1 ∪ Y.2.1) :=
        inter_subset_inter_right Q hXY
      rwa [(h.isFace_convexHull X.1.2 X.2.2).2.2, (h.isFace_convexHull Y.1.2 Y.2.2).2.2] at h1

@[simp] theorem coe_joinFaceOrderIso (h : AreSkew P Q) (X : FaceLattice P × FaceLattice Q) :
    (joinFaceOrderIso h X).1 = convexHull ℝ (X.1.1 ∪ X.2.1) := rfl

/-- The faces of a join are the joins of faces. -/
theorem isFace_convexHull_union_iff (h : AreSkew P Q) :
    IsFace (convexHull ℝ (P ∪ Q)) K ↔
      ∃ F G, IsFace P F ∧ IsFace Q G ∧ K = convexHull ℝ (F ∪ G) :=
  ⟨fun hK => ⟨_, _, (isFace_convexHull_union_inter hK).1, (isFace_convexHull_union_inter hK).2.1,
    (isFace_convexHull_union_inter hK).2.2⟩,
    fun ⟨_, _, hF, hG, hK⟩ => hK ▸ (h.isFace_convexHull hF hG).1⟩

omit [FiniteDimensional ℝ E] in
@[simp] theorem faceRank_convexHull (S : Set E) : faceRank (convexHull ℝ S) = faceRank S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rw [faceRank_of_nonempty hS, faceRank_of_nonempty hS.convexHull,
      Polytope.affineDim_convexHull]

/-- **The ranks of the faces of a join add up**, that is,
`dim (conv (P ∪ Q)) + 1 = (dim P + 1) + (dim Q + 1)`. -/
theorem AreSkew.faceRank_convexHull (h : AreSkew P Q) :
    faceRank (convexHull ℝ (P ∪ Q)) = faceRank P + faceRank Q := by
  rw [TopComb.Polytopes.faceRank_convexHull]
  rcases P.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  rcases Q.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · simp
  rw [faceRank_of_nonempty ⟨p, hp⟩, faceRank_of_nonempty ⟨q, hq⟩, faceRank_of_nonempty
    ⟨p, Or.inl hp⟩, affineDim_eq_finrank_direction_affineSpan, AffineSubspace.span_union,
    AffineSubspace.direction_sup (subset_affineSpan ℝ P hp) (subset_affineSpan ℝ Q hq),
    direction_affineSpan, direction_affineSpan]
  have hqp : q -ᵥ p ∉ vectorSpan ℝ P ⊔ vectorSpan ℝ Q := by
    rw [sup_comm]
    exact h.symm.sub_notMem q hq p hp
  have hne : q -ᵥ p ≠ 0 := fun h0 => hqp (h0 ▸ zero_mem _)
  have h1 := (Submodule.disjoint_span_singleton' hne).2 hqp
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ P ⊔ vectorSpan ℝ Q)
    (Submodule.span ℝ {q -ᵥ p})
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ P) (vectorSpan ℝ Q)
  rw [h1.eq_bot, finrank_bot, finrank_span_singleton hne] at h2
  rw [h.disjoint.eq_bot, finrank_bot] at h3
  rw [affineDim, affineDim]
  omega

end Faces

/-! ### Pyramids -/

section Pyramid

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {P : Set E} {Q : Set E'}
  {x₀ : E} {y₀ : E'}

omit [FiniteDimensional ℝ E] in
theorem pyramid_eq_convexHull_union : pyramid P x₀ = convexHull ℝ (P ∪ {x₀}) := by
  rw [pyramid_def, union_singleton]

omit [FiniteDimensional ℝ E] in
open scoped Classical in
/-- The faces of a point are the empty set and the point. -/
noncomputable def singletonFaceOrderIso (x : E) : Bool ≃o FaceLattice ({x} : Set E) where
  toFun b := if b then ⊤ else ⊥
  invFun F := decide (F.1.Nonempty)
  left_inv b := by cases b <;> simp
  right_inv F := by
    rcases subset_singleton_iff_eq.1 F.2.subset with h | h
    · exact Subtype.ext (by simp [h])
    · exact Subtype.ext (by simp [h])
  map_rel_iff' {a b} := by
    have h : (⊤ : FaceLattice ({x} : Set E)) ≠ ⊥ :=
      FaceLattice.ne_bot_iff.2 (singleton_nonempty x)
    have h' : ¬true ≤ false := by decide
    cases a <;> cases b <;> simp [h, h']

/-- **The face lattice of a pyramid.** The pair `(F, false)` corresponds to the face `F` of the
base, and `(F, true)` to the pyramid over `F`; for `F = ∅` this is the apex. -/
noncomputable def pyramidFaceOrderIso (h : x₀ ∉ affineSpan ℝ P) :
    FaceLattice P × Bool ≃o FaceLattice (pyramid P x₀) :=
  ((OrderIso.refl _).prodCongr (singletonFaceOrderIso x₀)).trans
    ((joinFaceOrderIso (areSkew_singleton h)).trans
      (FaceLattice.congr pyramid_eq_convexHull_union.symm))

theorem coe_pyramidFaceOrderIso_true (h : x₀ ∉ affineSpan ℝ P) (F : FaceLattice P) :
    (pyramidFaceOrderIso h (F, true)).1 = pyramid F.1 x₀ :=
  pyramid_eq_convexHull_union.symm

theorem coe_pyramidFaceOrderIso_false (hP : Convex ℝ P) (h : x₀ ∉ affineSpan ℝ P)
    (F : FaceLattice P) : (pyramidFaceOrderIso h (F, false)).1 = F.1 := by
  change convexHull ℝ (F.1 ∪ ∅) = F.1
  rw [union_empty]
  exact (F.2.convex hP).convexHull_eq

/-- **The combinatorial type of a pyramid** is determined by the combinatorial type of the base; it
does not depend on the apex. -/
theorem nonempty_orderIso_pyramid (h : x₀ ∉ affineSpan ℝ P) (h' : y₀ ∉ affineSpan ℝ Q)
    (e : FaceLattice P ≃o FaceLattice Q) :
    Nonempty (FaceLattice (pyramid P x₀) ≃o FaceLattice (pyramid Q y₀)) :=
  ⟨(pyramidFaceOrderIso h).symm.trans ((e.prodCongr (OrderIso.refl _)).trans
    (pyramidFaceOrderIso h'))⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- **The affine type of a pyramid** is determined by the affine type of the base; it does not
depend on the apex. -/
theorem affinelyIsomorphic_pyramid (hP : Convex ℝ P) (h : x₀ ∉ affineSpan ℝ P)
    (h' : y₀ ∉ affineSpan ℝ Q) (e : AffinelyIsomorphic P Q) :
    AffinelyIsomorphic (pyramid P x₀) (pyramid Q y₀) := by
  rw [pyramid_eq_convexHull_union, pyramid_eq_convexHull_union]
  exact (areSkew_singleton h).affinelyIsomorphic (areSkew_singleton h') hP (convex_singleton x₀) e
    ⟨AffineMap.const ℝ E y₀, by simp [BijOn, MapsTo, SurjOn]⟩

theorem faceRank_pyramid (h : x₀ ∉ affineSpan ℝ P) :
    faceRank (pyramid P x₀) = faceRank P + 1 := by
  rw [pyramid_eq_convexHull_union, (areSkew_singleton h).faceRank_convexHull,
    faceRank_of_nonempty (singleton_nonempty x₀), affineDim_singleton]

end Pyramid

/-! ### Joins of simplices -/

section Simplices

theorem IsBooleanPoset.prod {X Y : Type*} [PartialOrder X] [PartialOrder Y] (h : IsBooleanPoset X)
    (h' : IsBooleanPoset Y) : IsBooleanPoset (X × Y) := by
  obtain ⟨k, ⟨e⟩⟩ := h
  obtain ⟨m, ⟨e'⟩⟩ := h'
  exact (isBooleanPoset_set (Fin k ⊕ Fin m)).congr (Set.sumEquiv.trans (e.prodCongr e').symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P Q : Set E} {x₀ : E}

omit [FiniteDimensional ℝ E] in
/-- The convex hull of the union of two polytopes is a polytope. -/
theorem isPolytope_convexHull_union (hP : IsPolytope P) (hQ : IsPolytope Q) :
    IsPolytope (convexHull ℝ (P ∪ Q)) := by
  classical
  obtain ⟨S, rfl⟩ := hP
  obtain ⟨T, rfl⟩ := hQ
  refine ⟨S ∪ T, Subset.antisymm (convexHull_mono ?_) (convexHull_min ?_ (convex_convexHull ℝ _))⟩
  · rw [Finset.coe_union]
    exact union_subset_union (subset_convexHull ℝ _) (subset_convexHull ℝ _)
  · rw [Finset.coe_union]
    exact union_subset (convexHull_mono subset_union_left) (convexHull_mono subset_union_right)

/-- **The join of two polytopes is a simplex if and only if both are simplices.** -/
theorem AreSkew.isSimplex_iff (h : AreSkew P Q) (hP : IsPolytope P) (hQ : IsPolytope Q) :
    IsSimplex (convexHull ℝ (P ∪ Q)) ↔ IsSimplex P ∧ IsSimplex Q := by
  constructor
  · intro hs
    have h1 := (h.isFace_convexHull (isFace_self P) (isFace_empty Q)).1
    have h2 := (h.isFace_convexHull (isFace_empty P) (isFace_self Q)).1
    rw [union_empty, hP.convex.convexHull_eq] at h1
    rw [empty_union, hQ.convex.convexHull_eq] at h2
    exact ⟨hs.of_isFace h1, hs.of_isFace h2⟩
  · rintro ⟨h1, h2⟩
    exact (isSimplex_iff_isBooleanPoset (isPolytope_convexHull_union hP hQ)).2
      ((h1.isBooleanPoset.prod h2.isBooleanPoset).congr (joinFaceOrderIso h))

/-- **A pyramid is a simplex if and only if its base is a simplex.** -/
theorem isSimplex_pyramid_iff (hP : IsPolytope P) (h : x₀ ∉ affineSpan ℝ P) :
    IsSimplex (pyramid P x₀) ↔ IsSimplex P := by
  rw [pyramid_eq_convexHull_union, (areSkew_singleton h).isSimplex_iff hP (isPolytope_singleton x₀)]
  exact and_iff_left (isSimplex_of_affineDim_le_one (isPolytope_singleton x₀) (by simp))

end Simplices

end TopComb.Polytopes
