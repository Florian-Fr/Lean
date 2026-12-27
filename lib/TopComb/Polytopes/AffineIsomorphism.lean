module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TopComb.Polytopes.SimplexFaces

/-!
# Affinely isomorphic polytopes

Two sets `P` and `Q` are affinely isomorphic if an affine map of the surrounding spaces restricts to
a bijection from `P` to `Q`. The affine map need not be injective or surjective on the surrounding
spaces.

* `TopComb.Polytopes.AffinelyIsomorphic P Q`: the relation, with `refl`, `trans`, and `symm` for
  convex sets.
* `TopComb.Polytopes.injOn_affineSpan_of_convex`: an affine map that is injective on a convex set is
  injective on its affine hull; `exists_affineMap_leftInvOn`: it then has an affine left inverse
  there.
* `TopComb.Polytopes.imageFaceOrderIso`: **such a map induces an isomorphism of the face lattices**
  by `F ↦ f(F)`; hence affinely isomorphic convex sets are combinatorially equivalent and have the
  same dimension.
* `TopComb.Polytopes.exists_affineMap_eq`: an affine map with prescribed values on affinely
  independent points.
* `TopComb.Polytopes.IsSimplex.affinelyIsomorphic`: **two simplices of the same dimension are
  affinely isomorphic**, and `affinelyIsomorphic_of_affineDim_le_one`: the same for two polytopes
  of the same dimension at most one; `exists_eq_segment_of_affineDim_eq_one`: a polytope of
  dimension one is a segment.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Definition 0.1 and Examples 0.2, 0.3.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

/-! ### Affine maps that are injective on a convex set -/

section Maps

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {P : Set E}

/-- The vectors in the span of the differences of a nonempty convex set are nonnegative multiples of
differences. -/
theorem exists_eq_smul_sub_of_mem_vectorSpan (hP : Convex ℝ P) (hne : P.Nonempty) {v : E}
    (hv : v ∈ vectorSpan ℝ P) : ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ P, ∃ y ∈ P, v = t • (x - y) := by
  obtain ⟨p, hp⟩ := hne
  rw [vectorSpan] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hv
    exact ⟨1, zero_le_one, x, hx, y, hy, by simp⟩
  | zero => exact ⟨0, le_rfl, p, hp, p, hp, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨s, hs, x, hx, y, hy, rfl⟩ := hv
    obtain ⟨t, ht, x', hx', y', hy', rfl⟩ := hw
    rcases (add_nonneg hs ht).eq_or_lt with h | h
    · obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg hs ht).1 h.symm
      exact ⟨0, le_rfl, p, hp, p, hp, by simp⟩
    · refine ⟨s + t, h.le, (s / (s + t)) • x + (t / (s + t)) • x',
        hP hx hx' (by positivity) (by positivity) (by field_simp),
        (s / (s + t)) • y + (t / (s + t)) • y',
        hP hy hy' (by positivity) (by positivity) (by field_simp), ?_⟩
      have h1 : (s + t) * (s / (s + t)) = s := by field_simp
      have h2 : (s + t) * (t / (s + t)) = t := by field_simp
      simp only [smul_sub, smul_add, smul_smul, h1, h2]
      abel
  | smul a v _ hv =>
    obtain ⟨t, ht, x, hx, y, hy, rfl⟩ := hv
    rcases le_total 0 a with ha | ha
    · exact ⟨a * t, mul_nonneg ha ht, x, hx, y, hy, by rw [smul_smul]⟩
    · exact ⟨-a * t, mul_nonneg (neg_nonneg.2 ha) ht, y, hy, x, hx, by
        rw [smul_smul, neg_mul, neg_smul, ← smul_neg, neg_sub]⟩

/-- An affine map that is injective on a convex set is injective on its affine hull. -/
theorem injOn_affineSpan_of_convex {f : E →ᵃ[ℝ] F} (hP : Convex ℝ P) (hf : InjOn f P) :
    InjOn f (affineSpan ℝ P) := by
  intro x hx y hy hxy
  have hne : P.Nonempty := (affineSpan_nonempty ℝ).1 ⟨x, hx⟩
  have hv : x - y ∈ vectorSpan ℝ P := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hx hy
  obtain ⟨t, -, a, ha, b, hb, hab⟩ := exists_eq_smul_sub_of_mem_vectorSpan hP hne hv
  have h1 : f.linear (x - y) = 0 := by
    rw [← vsub_eq_sub, f.linear_apply_vsub, hxy, vsub_self]
  rw [hab, map_smul, ← vsub_eq_sub, f.linear_apply_vsub, smul_eq_zero, vsub_eq_zero_iff_eq] at h1
  rw [← sub_eq_zero, hab]
  rcases h1 with h1 | h1
  · rw [h1, zero_smul]
  · rw [hf ha hb h1, sub_self, smul_zero]

theorem injective_domRestrict_vectorSpan {f : E →ᵃ[ℝ] F} (hf : InjOn f (affineSpan ℝ P)) :
    Function.Injective (f.linear.domRestrict (vectorSpan ℝ P)) := by
  refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun v hv => ?_)
  have hv' : f.linear (v : E) = 0 := hv
  rcases P.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact Subtype.ext (by simpa using v.2)
  have hp' := subset_affineSpan ℝ P hp
  have h1 : (v : E) +ᵥ p ∈ affineSpan ℝ P :=
    AffineSubspace.vadd_mem_of_mem_direction (by rw [direction_affineSpan]; exact v.2) hp'
  have h2 := hf h1 hp' (by rw [f.map_vadd, hv', zero_vadd])
  exact Subtype.ext (by simpa using h2)

/-- An affine map that is injective on the affine hull of a set has an affine left inverse there. -/
theorem exists_affineMap_leftInvOn {f : E →ᵃ[ℝ] F} (hf : InjOn f (affineSpan ℝ P)) :
    ∃ g : F →ᵃ[ℝ] E, LeftInvOn g f (affineSpan ℝ P) := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨AffineMap.const ℝ F 0, fun x hx => by simp at hx⟩
  have hp' := subset_affineSpan ℝ P hp
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.2 (injective_domRestrict_vectorSpan hf))
  refine ⟨((vectorSpan ℝ P).subtype ∘ₗ g).toAffineMap.comp
    (AffineMap.id ℝ F - AffineMap.const ℝ F (f p)) + AffineMap.const ℝ F p, fun x hx => ?_⟩
  have hv : x - p ∈ vectorSpan ℝ P := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hx hp'
  have h1 : f x - f p = f.linear.domRestrict (vectorSpan ℝ P) ⟨x - p, hv⟩ := by
    exact (f.linear_apply_vsub x p).symm
  have h2 := LinearMap.congr_fun hg ⟨x - p, hv⟩
  have h3 : (((vectorSpan ℝ P).subtype ∘ₗ g) (f x - f p) : E) + p = x := by
    rw [h1, LinearMap.comp_apply, ← LinearMap.comp_apply g, h2]
    simp
  simpa using h3

/-- **Affine maps with prescribed values** on affinely independent points. -/
theorem exists_affineMap_eq {ι : Type*} {p : ι → E} (hp : AffineIndependent ℝ p) (q : ι → F) :
    ∃ f : E →ᵃ[ℝ] F, ∀ i, f (p i) = q i := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i₀⟩⟩
  · exact ⟨AffineMap.const ℝ E 0, fun i => isEmptyElim i⟩
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ p i₀).1 hp
  obtain ⟨g, hg⟩ := ((Finsupp.linearCombination ℝ fun i : {i // i ≠ i₀} => q i - q i₀) ∘ₗ
    hli.repr).exists_extend
  refine ⟨g.toAffineMap.comp (AffineMap.id ℝ E - AffineMap.const ℝ E (p i₀)) +
    AffineMap.const ℝ E (q i₀), fun i => ?_⟩
  have h1 : g (p i - p i₀) + q i₀ = q i := by
    by_cases hi : i = i₀
    · rw [hi, sub_self, map_zero, zero_add]
    · have h2 := LinearMap.congr_fun hg ⟨p i -ᵥ p i₀, Submodule.subset_span
        (mem_range_self (⟨i, hi⟩ : {i // i ≠ i₀}))⟩
      have h3 : hli.repr ⟨p i -ᵥ p i₀, Submodule.subset_span
          (mem_range_self (⟨i, hi⟩ : {i // i ≠ i₀}))⟩ = Finsupp.single ⟨i, hi⟩ 1 :=
        hli.repr_eq_single ⟨i, hi⟩ _ rfl
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h3] at h2
      simp only [Submodule.subtype_apply, vsub_eq_sub, Finsupp.linearCombination_single,
        one_smul] at h2
      rw [h2, sub_add_cancel]
  simpa using h1

end Maps

/-! ### Affine isomorphism -/

section Relation

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G] {P : Set E} {Q : Set F} {R : Set G}

/-- **Affinely isomorphic sets**: an affine map of the surrounding spaces restricts to a bijection
from `P` to `Q`. It need not be injective or surjective on the surrounding spaces. -/
def AffinelyIsomorphic (P : Set E) (Q : Set F) : Prop := ∃ f : E →ᵃ[ℝ] F, BijOn f P Q

theorem AffinelyIsomorphic.refl (P : Set E) : AffinelyIsomorphic P P :=
  ⟨AffineMap.id ℝ E, bijOn_id P⟩

theorem AffinelyIsomorphic.trans (h : AffinelyIsomorphic P Q) (h' : AffinelyIsomorphic Q R) :
    AffinelyIsomorphic P R := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨g.comp f, hg.comp hf⟩

theorem affinelyIsomorphic_image {f : E →ᵃ[ℝ] F} (hf : InjOn f P) : AffinelyIsomorphic P (f '' P) :=
  ⟨f, hf.bijOn_image⟩

/-- A pair of affine maps that are inverse to each other on two sets gives an affine isomorphism. -/
theorem affinelyIsomorphic_of_invOn (f : E →ᵃ[ℝ] F) (g : F →ᵃ[ℝ] E) (hf : MapsTo f P Q)
    (hg : MapsTo g Q P) (h : ∀ x ∈ P, g (f x) = x) (h' : ∀ y ∈ Q, f (g y) = y) :
    AffinelyIsomorphic P Q :=
  ⟨f, InvOn.bijOn ⟨h, h'⟩ hf hg⟩

/-- A pair of affine maps that are inverse to each other on two sets of generators gives an affine
isomorphism of the convex hulls. -/
theorem affinelyIsomorphic_convexHull_of_invOn {S : Set E} {T : Set F} (f : E →ᵃ[ℝ] F)
    (g : F →ᵃ[ℝ] E) (hf : MapsTo f S T) (hg : MapsTo g T S) (h : ∀ x ∈ S, g (f x) = x)
    (h' : ∀ y ∈ T, f (g y) = y) :
    AffinelyIsomorphic (convexHull ℝ S) (convexHull ℝ T) := by
  refine affinelyIsomorphic_of_invOn f g (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_)
    fun y hy => ?_
  · refine convexHull_mono hf.image_subset ?_
    rw [← AffineMap.image_convexHull]
    exact mem_image_of_mem f hx
  · refine convexHull_mono hg.image_subset ?_
    rw [← AffineMap.image_convexHull]
    exact mem_image_of_mem g hy
  · exact AffineMap.eqOn_affineSpan (f := g.comp f) (g := AffineMap.id ℝ E) h
      (convexHull_subset_affineSpan _ hx)
  · exact AffineMap.eqOn_affineSpan (f := f.comp g) (g := AffineMap.id ℝ F) h'
      (convexHull_subset_affineSpan _ hy)

/-- Affine isomorphisms of convex sets have affine inverses. -/
theorem AffinelyIsomorphic.exists_inverse (hP : Convex ℝ P) (h : AffinelyIsomorphic P Q) :
    ∃ (f : E →ᵃ[ℝ] F) (g : F →ᵃ[ℝ] E), BijOn f P Q ∧ BijOn g Q P ∧ LeftInvOn g f P ∧
      LeftInvOn f g Q := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := exists_affineMap_leftInvOn (injOn_affineSpan_of_convex hP hf.injOn)
  have h1 : LeftInvOn g f P := hg.mono (subset_affineSpan ℝ P)
  have h2 : LeftInvOn f g Q := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
    rw [h1 hx]
  refine ⟨f, g, hf, InvOn.bijOn ⟨h2, h1⟩ ?_ hf.mapsTo, h1, h2⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hf.surjOn hy
  rwa [h1 hx]

theorem AffinelyIsomorphic.symm (hP : Convex ℝ P) (h : AffinelyIsomorphic P Q) :
    AffinelyIsomorphic Q P := by
  obtain ⟨-, g, -, hg, -⟩ := h.exists_inverse hP
  exact ⟨g, hg⟩

theorem AffinelyIsomorphic.isPolytope (hP : IsPolytope P) (h : AffinelyIsomorphic P Q) :
    IsPolytope Q := by
  classical
  obtain ⟨f, hf⟩ := h
  obtain ⟨S, rfl⟩ := hP
  exact ⟨S.image f, by rw [Finset.coe_image, ← AffineMap.image_convexHull, hf.image_eq]⟩

/-- Products of affinely isomorphic sets are affinely isomorphic. -/
theorem AffinelyIsomorphic.prod {E' F' : Type*} [AddCommGroup E'] [Module ℝ E'] [AddCommGroup F']
    [Module ℝ F'] {P' : Set E'} {Q' : Set F'} (h : AffinelyIsomorphic P Q)
    (h' : AffinelyIsomorphic P' Q') : AffinelyIsomorphic (P ×ˢ P') (Q ×ˢ Q') := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨f.prodMap g, hf.prodMap hg⟩

theorem affineDim_image_of_injOn {f : E →ᵃ[ℝ] F} (hf : InjOn f (affineSpan ℝ P)) :
    affineDim (f '' P) = affineDim P := by
  rw [affineDim, affineDim, ← AffineMap.map_vectorSpan, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj (injective_domRestrict_vectorSpan hf)

theorem AffinelyIsomorphic.affineDim_eq (hP : Convex ℝ P) (h : AffinelyIsomorphic P Q) :
    affineDim P = affineDim Q := by
  obtain ⟨f, hf⟩ := h
  rw [← hf.image_eq, affineDim_image_of_injOn (injOn_affineSpan_of_convex hP hf.injOn)]

theorem AffinelyIsomorphic.faceRank_eq (hP : Convex ℝ P) (h : AffinelyIsomorphic P Q) :
    faceRank P = faceRank Q := by
  have h1 := h.affineDim_eq hP
  obtain ⟨f, hf⟩ := h
  rcases P.eq_empty_or_nonempty with rfl | hne
  · rw [← hf.image_eq, image_empty, faceRank_empty, faceRank_empty]
  · have hne' : Q.Nonempty := hf.image_eq ▸ hne.image f
    rw [faceRank_of_nonempty hne, faceRank_of_nonempty hne', h1]

end Relation

/-! ### The isomorphism of the face lattices -/

section Faces

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Set E} {Q : Set F}

omit [FiniteDimensional ℝ F] in
/-- The preimage of a face under an affine map is a face. -/
theorem isFace_preimage_of_image {f : E →ᵃ[ℝ] F} {G : Set F} (hG : IsFace (f '' P) G) :
    IsFace P (P ∩ f ⁻¹' G) := by
  rintro ⟨x, hx, hxG⟩
  obtain ⟨l, rfl⟩ := hG ⟨f x, hxG⟩
  have hl : ∀ y z, l (f y) ≤ l (f z) ↔ l (f.linear y) ≤ l (f.linear z) := by
    intro y z
    have h : ∀ z, l (f z) = l (f.linear z) + l (f 0) := fun z => by
      rw [← map_add, ← vadd_eq_add, ← f.map_vadd, vadd_eq_add, add_zero]
    rw [h y, h z, add_le_add_iff_right]
  refine ⟨(l.toLinearMap ∘ₗ f.linear).toContinuousLinearMap, ?_⟩
  ext z
  refine and_congr_right fun hz => ⟨fun h y hy => (hl y z).1 (h.2 _ (mem_image_of_mem f hy)),
    fun h => ⟨mem_image_of_mem f hz, ?_⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hl y z).2 (h y hy)

/-- An affine map that is injective on the affine hull of `P` maps the faces of `P` to faces. -/
theorem isFace_image_iff_of_injOn {f : E →ᵃ[ℝ] F} (hf : InjOn f (affineSpan ℝ P)) {G : Set E}
    (hG : G ⊆ P) : IsFace (f '' P) (f '' G) ↔ IsFace P G := by
  have hP := subset_affineSpan ℝ P
  constructor
  · intro h
    have h1 := isFace_preimage_of_image h
    have h2 := (hf.mono hP).preimage_image_inter hG
    rw [inter_comm] at h2
    rwa [h2] at h1
  · intro h
    obtain ⟨g, hg⟩ := exists_affineMap_leftInvOn hf
    have hg' : g '' (f '' P) = P := (hg.mono hP).image_image
    have h1 := isFace_preimage_of_image (P := f '' P) (f := g) (by rwa [hg'])
    convert h1 using 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem f (hG hx), by rwa [mem_preimage, hg (hP (hG hx))]⟩
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      rw [mem_preimage, hg (hP hx)] at hy
      exact mem_image_of_mem f hy

/-- **An affine map that is injective on the affine hull of `P` induces an isomorphism of the face
lattices** of `P` and `f(P)`, by `F ↦ f(F)`. -/
noncomputable def imageFaceOrderIso {f : E →ᵃ[ℝ] F} (hf : InjOn f (affineSpan ℝ P)) :
    FaceLattice P ≃o FaceLattice (f '' P) where
  toFun G := ⟨f '' G.1, (isFace_image_iff_of_injOn hf G.2.subset).2 G.2⟩
  invFun G := ⟨P ∩ f ⁻¹' G.1, isFace_preimage_of_image G.2⟩
  left_inv G := Subtype.ext (by
    have h := (hf.mono (subset_affineSpan ℝ P)).preimage_image_inter G.2.subset
    rwa [inter_comm] at h)
  right_inv G := Subtype.ext (by
    change f '' (P ∩ f ⁻¹' G.1) = G.1
    rw [image_inter_preimage, inter_eq_right.2 G.2.subset])
  map_rel_iff' {G H} :=
    (hf.mono (subset_affineSpan ℝ P)).image_subset_image_iff G.2.subset H.2.subset

@[simp] theorem coe_imageFaceOrderIso {f : E →ᵃ[ℝ] F} (hf : InjOn f (affineSpan ℝ P))
    (G : FaceLattice P) : (imageFaceOrderIso hf G).1 = f '' G.1 := rfl

@[simp] theorem coe_imageFaceOrderIso_symm {f : E →ᵃ[ℝ] F} (hf : InjOn f (affineSpan ℝ P))
    (G : FaceLattice (f '' P)) : ((imageFaceOrderIso hf).symm G).1 = P ∩ f ⁻¹' G.1 := rfl

/-- **Affinely isomorphic convex sets have isomorphic face lattices.** -/
theorem AffinelyIsomorphic.nonempty_orderIso (hP : Convex ℝ P) (h : AffinelyIsomorphic P Q) :
    Nonempty (FaceLattice P ≃o FaceLattice Q) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨(imageFaceOrderIso (injOn_affineSpan_of_convex hP hf.injOn)).trans
    (FaceLattice.congr hf.image_eq)⟩

/-! ### Simplices, points and segments -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- An affine map that is a bijection between the vertices of two simplices is a bijection of the
simplices. -/
theorem IsSimplex.bijOn_of_vertices (h : IsSimplex P) (h' : IsSimplex Q) {f : E →ᵃ[ℝ] F}
    (hf : BijOn f (P.extremePoints ℝ) (Q.extremePoints ℝ)) : BijOn f P Q := by
  obtain ⟨g, hg⟩ := exists_affineMap_eq h'.2 fun y : Q.extremePoints ℝ =>
    ((hf.equiv f).symm y : E)
  have h1 : ∀ x ∈ P.extremePoints ℝ, g (f x) = x := fun x hx => by
    have h2 := hg (hf.equiv f ⟨x, hx⟩)
    rwa [Equiv.symm_apply_apply] at h2
  have h2 : EqOn (g.comp f) (AffineMap.id ℝ E) P := by
    intro x hx
    rw [h.isPolytope.convexHull_extremePoints] at hx
    exact AffineMap.eqOn_affineSpan (f := g.comp f) (g := AffineMap.id ℝ E) h1
      (convexHull_subset_affineSpan _ hx)
  have h3 : InjOn f P := fun x hx y hy hxy => by
    have hx' := h2 hx
    have hy' := h2 hy
    simp only [AffineMap.comp_apply, AffineMap.id_apply] at hx' hy'
    rw [← hx', hxy, hy']
  have h4 : f '' P = Q := by
    conv_lhs => rw [h.isPolytope.convexHull_extremePoints]
    rw [AffineMap.image_convexHull, hf.image_eq, ← h'.isPolytope.convexHull_extremePoints]
  exact h4 ▸ h3.bijOn_image

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- **Any two simplices of the same dimension are affinely isomorphic.** The ranks are used so that
the empty simplex is distinguished from a point. -/
theorem IsSimplex.affinelyIsomorphic (h : IsSimplex P) (h' : IsSimplex Q)
    (hr : faceRank P = faceRank Q) : AffinelyIsomorphic P Q := by
  have h1 := (isSimplex_iff_ncard_extremePoints h.isPolytope).1 h
  have h2 := (isSimplex_iff_ncard_extremePoints h'.isPolytope).1 h'
  have : Finite (P.extremePoints ℝ) := h.isPolytope.extremePoints_finite
  have : Finite (Q.extremePoints ℝ) := h'.isPolytope.extremePoints_finite
  obtain ⟨σ⟩ : Nonempty (P.extremePoints ℝ ≃ Q.extremePoints ℝ) :=
    Finite.card_eq.1 (by rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, h1, h2, hr])
  obtain ⟨f, hf⟩ := exists_affineMap_eq h.2 fun x => (σ x : F)
  refine ⟨f, h.bijOn_of_vertices h' ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩⟩
  · rw [hf ⟨x, hx⟩]
    exact (σ _).2
  · rw [hf ⟨x, hx⟩, hf ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val (σ.injective (Subtype.ext hxy))
  · exact ⟨σ.symm ⟨y, hy⟩, (σ.symm _).2, by rw [hf, σ.apply_symm_apply]⟩

/-- **Polytopes of the same dimension at most one are affinely isomorphic.** -/
theorem affinelyIsomorphic_of_affineDim_le_one (hP : IsPolytope P) (hQ : IsPolytope Q)
    (hd : affineDim P ≤ 1) (hr : faceRank P = faceRank Q) : AffinelyIsomorphic P Q := by
  refine (isSimplex_of_affineDim_le_one hP hd).affinelyIsomorphic
    (isSimplex_of_affineDim_le_one hQ ?_) hr
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · simp
  · have h1 : P.Nonempty := by
      rw [nonempty_iff_ne_empty, Ne, ← faceRank_eq_zero_iff, hr, faceRank_eq_zero_iff]
      exact hne.ne_empty
    rw [faceRank_of_nonempty h1, faceRank_of_nonempty hne] at hr
    omega

/-- A nonempty polytope of dimension zero is a point. -/
theorem exists_eq_singleton_of_affineDim_eq_zero (hne : P.Nonempty) (hd : affineDim P = 0) :
    ∃ x, P = {x} := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, (affineDim_eq_zero_iff_subsingleton.1 hd).eq_singleton_of_mem hx⟩

/-- A polytope of dimension one is a segment. -/
theorem exists_eq_segment_of_affineDim_eq_one (hP : IsPolytope P) (hd : affineDim P = 1) :
    ∃ x y, x ≠ y ∧ P = segment ℝ x y := by
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd
  have h1 := (isSimplex_iff_ncard_extremePoints hP).1 (isSimplex_of_affineDim_le_one hP hd.le)
  rw [faceRank_of_nonempty hne, hd] at h1
  obtain ⟨x, y, hxy, h2⟩ := ncard_eq_two.1 h1
  exact ⟨x, y, hxy, by rw [hP.convexHull_extremePoints, h2, convexHull_pair]⟩

omit [FiniteDimensional ℝ E] in
/-- A segment with different end points has dimension one. -/
theorem affineDim_segment {x y : E} (h : x ≠ y) : affineDim (segment ℝ x y) = 1 := by
  rw [← convexHull_pair, affineDim_eq_finrank_direction_affineSpan, affineSpan_convexHull,
    direction_affineSpan, vectorSpan_pair, finrank_span_singleton]
  exact vsub_ne_zero.2 h

end Faces

end TopComb.Polytopes
