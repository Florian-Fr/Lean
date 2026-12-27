module

public import TopComb.OrientedMatroid.FaceSets
public import TopComb.Polytopes.FaceLattice
import TopComb.Polytope.Simplex
import Mathlib.Tactic.Linarith

/-!
# The oriented matroid of a point configuration and the faces of its convex hull

Let `x i`, `i ∈ ι`, be a finite family of points in a real vector space `E`. Its oriented matroid
`pointMatroid x` is that of the vectors `(1, x i)` in `ℝ × E`: the covectors are the signs of the
values of the affine functions at the points, and the vectors are the signs of the affine
dependences. This module describes the faces of the convex hull by the nonnegative covectors.

## Main definitions

* `TopComb.Polytopes.pointMatroid x`: the oriented matroid of a family of points.
* `TopComb.Polytopes.LabelledEquivalent x y`: the convex hulls of two families with the same index
  set have isomorphic face lattices, by an isomorphism that preserves the labels of the points on
  the faces. This is combinatorial equivalence with labelled vertices.

## Main results

* `isFaceSet_pointMatroid_iff`: the zero sets of the nonnegative covectors are the index sets of the
  faces, and `faceSetOrderIso`: **the face lattice of the convex hull is determined by the oriented
  matroid**.
* `labelledEquivalent_iff`, `labelledEquivalent_of_pointMatroid_eq`: configurations with the same
  oriented matroid are combinatorially equivalent.
* `rank_pointMatroid`: the rank is the dimension of the convex hull plus one.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Sections 6.1 and 6.6.
-/

@[expose] public section

noncomputable section

open Set Convex TopComb.SignVector TopComb.VectorConfiguration TopComb.OrientedMatroid Module

namespace TopComb.Polytopes

variable {ι κ : Type*}

/-! ### The oriented matroid of a family of points -/

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {x : ι → E} {X : ι → SignType}

/-- The oriented matroid of a finite family of points `x i`: that of the vectors `(1, x i)` (G. M.
Ziegler, *Lectures on Polytopes*, Definitions 6.1, 6.2 and 6.5). -/
def pointMatroid [Finite ι] (x : ι → E) : OrientedMatroid ι :=
  ofVectors ℝ fun i => ((1 : ℝ), x i)

/-- The values of the linear functionals at the vectors `(1, x i)` are the values of the affine
functions at the points `x i`. -/
theorem mem_values_one_prod {c : ι → ℝ} :
    c ∈ values ℝ (fun i => ((1 : ℝ), x i)) ↔ ∃ f : E →ᵃ[ℝ] ℝ, ∀ i, f (x i) = c i := by
  rw [mem_values]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨(g ∘ₗ LinearMap.inr ℝ ℝ E).toAffineMap + AffineMap.const ℝ E (g (1, 0)), fun i => ?_⟩
    rw [← hg i]
    change g (0, x i) + g (1, 0) = _
    rw [← map_add]
    simp
  · rintro ⟨f, hf⟩
    refine ⟨f.linear ∘ₗ LinearMap.snd ℝ ℝ E + f 0 • LinearMap.fst ℝ ℝ E, fun i => ?_⟩
    rw [← hf i]
    change f.linear (x i) + f 0 * 1 = _
    have := f.map_vadd 0 (x i)
    simp only [vadd_eq_add, add_zero] at this
    rw [this, mul_one]

/-- **The covectors of a point configuration** are the signs of the values of the affine
functions. -/
theorem mem_covectors_pointMatroid [Finite ι] : X ∈ (pointMatroid x).covectors ↔
    ∃ f : E →ᵃ[ℝ] ℝ, ∀ i, SignType.sign (f (x i)) = X i := by
  rw [pointMatroid, covectors_ofVectors, mem_signs]
  constructor
  · rintro ⟨u, hu, h⟩
    obtain ⟨f, hf⟩ := mem_values_one_prod.1 hu
    exact ⟨f, fun i => by rw [hf, h]⟩
  · rintro ⟨f, hf⟩
    exact ⟨_, mem_values_one_prod.2 ⟨f, fun _ => rfl⟩, hf⟩

/-- The linear dependences of the vectors `(1, x i)` are the affine dependences of the points. -/
theorem mem_dependences_one_prod [Fintype ι] {c : ι → ℝ} :
    c ∈ dependences ℝ (fun i => ((1 : ℝ), x i)) ↔ ∑ i, c i = 0 ∧ ∑ i, c i • x i = 0 := by
  rw [mem_dependences, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  simp

/-- **The vectors of a point configuration** are the signs of the affine dependences. -/
theorem mem_vectors_pointMatroid [Fintype ι] : X ∈ (pointMatroid x).vectors ↔
    ∃ c : ι → ℝ, (∑ i, c i = 0 ∧ ∑ i, c i • x i = 0) ∧ ∀ i, SignType.sign (c i) = X i := by
  rw [pointMatroid, vectors_ofVectors, mem_signs]
  simp only [mem_dependences_one_prod]

/-- The oriented matroid of a point configuration is acyclic. -/
theorem isAcyclic_pointMatroid [Finite ι] (x : ι → E) : (pointMatroid x).IsAcyclic :=
  mem_covectors_pointMatroid.2 ⟨AffineMap.const ℝ E 1, fun _ => sign_one⟩

theorem restrict_pointMatroid [Finite ι] [Finite κ] (x : ι → E) (f : κ → ι) :
    (pointMatroid x).restrict f = pointMatroid (x ∘ f) := restrict_ofVectors _ f

/-- The span of the vectors `(1, x i)` has the dimension of the affine hull of the points plus
one. -/
theorem finrank_span_one_prod [Finite ι] [Nonempty ι] (x : ι → E) :
    finrank ℝ (Submodule.span ℝ (range fun i => ((1 : ℝ), x i))) =
      finrank ℝ (vectorSpan ℝ (range x)) + 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hfin : FiniteDimensional ℝ (vectorSpan ℝ (range x)) := finiteDimensional_vectorSpan_range ℝ x
  -- the injective map that carries `(1, 0)` to `(1, x i₀)`
  let T : (ℝ × vectorSpan ℝ (range x)) →ₗ[ℝ] ℝ × E :=
    LinearMap.prod (LinearMap.fst ℝ ℝ _) ((vectorSpan ℝ (range x)).subtype ∘ₗ LinearMap.snd ℝ ℝ _ +
      (LinearMap.toSpanSingleton ℝ E (x i₀)) ∘ₗ LinearMap.fst ℝ ℝ _)
  have hT : ∀ p, T p = (p.1, (p.2 : E) + p.1 • x i₀) := fun p => rfl
  have hinj : Function.Injective T := fun p q h => by
    rw [hT, hT, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1, add_left_inj] at h2
    exact Prod.ext h1 (Subtype.ext h2)
  have hspan : Submodule.span ℝ (range fun i => ((1 : ℝ), x i)) = LinearMap.range T := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      refine ⟨(1, ⟨x i - x i₀, vsub_mem_vectorSpan ℝ ⟨i, rfl⟩ ⟨i₀, rfl⟩⟩), ?_⟩
      rw [hT]
      simp
    · rintro _ ⟨⟨t, y, hy⟩, rfl⟩
      have h0 : ((1 : ℝ), x i₀) ∈ Submodule.span ℝ (range fun i => ((1 : ℝ), x i)) :=
        Submodule.subset_span ⟨i₀, rfl⟩
      have h1 : vectorSpan ℝ (range x) ≤ (Submodule.span ℝ (range fun i => ((1 : ℝ), x i))).comap
          (LinearMap.inr ℝ ℝ E) := by
        rw [vectorSpan_range_eq_span_range_vsub_right ℝ x i₀, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have := sub_mem (Submodule.subset_span ⟨i, rfl⟩ :
          ((1 : ℝ), x i) ∈ Submodule.span ℝ (range fun i => ((1 : ℝ), x i))) h0
        simpa using this
      have h2 := add_mem (Submodule.smul_mem _ t h0) (h1 hy)
      rw [hT]
      simpa [add_comm] using h2
  rw [hspan, LinearMap.finrank_range_of_inj hinj, finrank_prod, finrank_self, add_comm]

/-- **The rank of the oriented matroid of a point configuration** is the dimension of the convex
hull plus one. -/
theorem rank_pointMatroid [Finite ι] [Nonempty ι] (x : ι → E) :
    (pointMatroid x).rank = affineDim (convexHull ℝ (range x)) + 1 := by
  rw [pointMatroid, rank_ofVectors, finrank_span_one_prod, Polytope.affineDim_convexHull]
  rfl

/-- **The affine value vectors** of a point configuration form a space whose dimension is that of
the convex hull plus one (G. M. Ziegler, *Lectures on Polytopes*, p. 153). -/
theorem finrank_values_one_prod [Finite ι] [Nonempty ι] (x : ι → E) :
    finrank ℝ (values ℝ fun i => ((1 : ℝ), x i)) = affineDim (convexHull ℝ (range x)) + 1 := by
  rw [finrank_values, ← rank_ofVectors]
  exact rank_pointMatroid x

/-- The dimension of the space of the affine dependences of a point configuration. -/
theorem finrank_dependences_one_prod_add [Fintype ι] [Nonempty ι] (x : ι → E) :
    finrank ℝ (dependences ℝ fun i => ((1 : ℝ), x i)) + affineDim (convexHull ℝ (range x)) + 1 =
      Fintype.card ι := by
  rw [← finrank_dependences_add (K := ℝ) fun i => ((1 : ℝ), x i), ← finrank_values,
    finrank_values_one_prod, add_assoc]

end Algebra

/-! ### Faces and nonnegative covectors -/

section Faces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : ι → E} {P F : Set E} {J : Set ι}

theorem isPolytope_convexHull_range [Finite ι] (x : ι → E) : IsPolytope (convexHull ℝ (range x)) :=
  ⟨(finite_range x).toFinset, by rw [Finite.coe_toFinset]⟩

instance fact_isPolytope_convexHull_range [Finite ι] (x : ι → E) :
    Fact (IsPolytope (convexHull ℝ (range x))) := ⟨isPolytope_convexHull_range x⟩

/-- A face of the convex hull of a finite family is the convex hull of the points on it. -/
theorem convexHull_image_preimage_of_isFace [Finite ι] (hF : IsFace (convexHull ℝ (range x)) F) :
    convexHull ℝ (x '' (x ⁻¹' F)) = F := by
  have hP := isPolytope_convexHull_range x
  have hFP := hP.of_isFace hF
  refine Subset.antisymm (convexHull_min (image_preimage_subset x F) hFP.convex) ?_
  conv_lhs => rw [hFP.convexHull_extremePoints]
  refine convexHull_mono fun y hy => ?_
  rw [mem_extremePoints_face hF] at hy
  obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset hy.1
  exact ⟨i, hy.2, rfl⟩

private theorem affineMap_nonneg {f : E →ᵃ[ℝ] ℝ} (hf : ∀ i, 0 ≤ f (x i)) :
    ∀ y ∈ convexHull ℝ (range x), 0 ≤ f y := by
  have h : Convex ℝ (f ⁻¹' Ici 0) := (convex_Ici 0).affine_preimage f
  exact fun y hy => convexHull_min (range_subset_iff.2 hf) h hy

variable [FiniteDimensional ℝ E]

/-- **Faces from covectors** (G. M. Ziegler, *Lectures on Polytopes*, p. 154): a set `J` of indices
is the zero set of a nonnegative covector if and only if it consists of the indices of the points on
some face of the convex hull. -/
theorem isFaceSet_pointMatroid_iff [Finite ι] : (pointMatroid x).IsFaceSet J ↔
    ∃ F, IsFace (convexHull ℝ (range x)) F ∧ x ⁻¹' F = J := by
  constructor
  · rintro ⟨X, hX, h0, rfl⟩
    obtain ⟨f, hf⟩ := mem_covectors_pointMatroid.1 hX
    have h1 := affineMap_nonneg (f := f) fun i => sign_nonneg_iff.1 (hf i ▸ h0 i)
    refine ⟨{y ∈ convexHull ℝ (range x) | f y = 0}, ?_, ?_⟩
    · rintro ⟨y₀, hy₀, hf₀⟩
      have hlin : ∀ y, f y = f.linear y + f 0 := fun y => by
        have := f.map_vadd 0 y
        simpa using this
      refine ⟨(-f.linear).toContinuousLinearMap, Set.ext fun y => and_congr_right fun hy => ?_⟩
      have h2 : ∀ y, (-f.linear).toContinuousLinearMap y = f 0 - f y := fun y => by
        rw [hlin y]
        change -f.linear y = _
        ring
      simp only [h2]
      refine ⟨fun h z hz => ?_, fun h => ?_⟩
      · have := h1 z hz
        linarith
      · have := h y₀ hy₀
        have := h1 y hy
        linarith
    · ext i
      rw [mem_zeros, ← hf i, sign_eq_zero_iff]
      exact and_iff_right (subset_convexHull ℝ _ ⟨i, rfl⟩)
  · rintro ⟨F, hF, rfl⟩
    rcases F.eq_empty_or_nonempty with rfl | hne
    · rw [preimage_empty, isFaceSet_empty_iff]
      exact isAcyclic_pointMatroid x
    · obtain ⟨l, rfl⟩ := hF hne
      obtain ⟨y₀, hy₀, hmax⟩ := hne
      let f : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E (l y₀) - l.toLinearMap.toAffineMap
      have hf : ∀ y, f y = l y₀ - l y := fun y => rfl
      refine ⟨_, mem_covectors_pointMatroid.2 ⟨f, fun _ => rfl⟩, fun i => ?_, Set.ext fun i => ?_⟩
      · rw [sign_nonneg_iff, hf, sub_nonneg]
        exact hmax _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
      · have hi : x i ∈ convexHull ℝ (range x) := subset_convexHull ℝ _ ⟨i, rfl⟩
        rw [mem_zeros, sign_eq_zero_iff, hf, sub_eq_zero]
        exact ⟨fun h => ⟨hi, fun z hz => h ▸ hmax z hz⟩,
          fun h => (h.2 y₀ hy₀).antisymm (hmax _ hi)⟩

/-- **The face lattice from the oriented matroid** (G. M. Ziegler, *Lectures on Polytopes*, p. 154):
the face lattice of the convex hull of the points `x i` is isomorphic to the set of the face sets of
the oriented matroid; a face corresponds to the set of the indices of the points on it. -/
def faceSetOrderIso [Finite ι] (x : ι → E) :
    FaceLattice (convexHull ℝ (range x)) ≃o {J : Set ι // (pointMatroid x).IsFaceSet J} :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun F => ⟨x ⁻¹' F.1, isFaceSet_pointMatroid_iff.2 ⟨F.1, F.2, rfl⟩⟩) fun F G => by
      refine ⟨fun h => ?_, fun h => preimage_mono h⟩
      change F.1 ⊆ G.1
      rw [← convexHull_image_preimage_of_isFace F.2, ← convexHull_image_preimage_of_isFace G.2]
      exact convexHull_mono (image_mono h)) fun J => by
    obtain ⟨F, hF, h⟩ := isFaceSet_pointMatroid_iff.1 J.2
    exact ⟨⟨F, hF⟩, Subtype.ext h⟩

@[simp]
theorem coe_faceSetOrderIso [Finite ι] (x : ι → E) (F : FaceLattice (convexHull ℝ (range x))) :
    (faceSetOrderIso x F : Set ι) = x ⁻¹' F.1 := rfl

/-- The face of a face set is the convex hull of its points. -/
theorem coe_faceSetOrderIso_symm [Finite ι] (x : ι → E)
    (J : {J : Set ι // (pointMatroid x).IsFaceSet J}) :
    ((faceSetOrderIso x).symm J : Set E) = convexHull ℝ (x '' J.1) := by
  obtain ⟨F, rfl⟩ := (faceSetOrderIso x).surjective J
  rw [OrderIso.symm_apply_apply, coe_faceSetOrderIso, convexHull_image_preimage_of_isFace F.2]

/-! ### Combinatorial equivalence with labels -/

variable {E' E'' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {y : ι → E'} {z : ι → E''}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- **Combinatorial equivalence of labelled configurations**: there is an isomorphism of the face
lattices of the convex hulls such that corresponding faces contain the points with the same
labels. -/
def LabelledEquivalent (x : ι → E) (y : ι → E') : Prop :=
  ∃ e : FaceLattice (convexHull ℝ (range x)) ≃o FaceLattice (convexHull ℝ (range y)),
    ∀ F, y ⁻¹' (e F).1 = x ⁻¹' F.1

/-- Two labelled configurations are combinatorially equivalent if and only if their oriented
matroids have the same face sets. -/
theorem labelledEquivalent_iff [Finite ι] : LabelledEquivalent x y ↔
    ∀ J, (pointMatroid x).IsFaceSet J ↔ (pointMatroid y).IsFaceSet J := by
  constructor
  · rintro ⟨e, he⟩ J
    rw [isFaceSet_pointMatroid_iff, isFaceSet_pointMatroid_iff]
    constructor
    · rintro ⟨F, hF, rfl⟩
      exact ⟨_, (e ⟨F, hF⟩).2, he ⟨F, hF⟩⟩
    · rintro ⟨F, hF, rfl⟩
      exact ⟨_, (e.symm ⟨F, hF⟩).2, by rw [← he, e.apply_symm_apply]⟩
  · intro h
    refine ⟨(faceSetOrderIso x).trans ((Set.orderIsoOfEq {J | (pointMatroid x).IsFaceSet J}
      {J | (pointMatroid y).IsFaceSet J} (Set.ext h)).trans (faceSetOrderIso y).symm), fun F => ?_⟩
    rw [← coe_faceSetOrderIso, OrderIso.trans_apply, OrderIso.trans_apply,
      OrderIso.apply_symm_apply]
    rfl

/-- **Configurations with the same oriented matroid are combinatorially equivalent** (G. M. Ziegler,
*Lectures on Polytopes*, p. 179). -/
theorem labelledEquivalent_of_pointMatroid_eq [Finite ι] (h : pointMatroid x = pointMatroid y) :
    LabelledEquivalent x y := labelledEquivalent_iff.2 fun J => by rw [h]

theorem LabelledEquivalent.refl [Finite ι] (x : ι → E) : LabelledEquivalent x x :=
  labelledEquivalent_of_pointMatroid_eq rfl

theorem LabelledEquivalent.symm [Finite ι] (h : LabelledEquivalent x y) : LabelledEquivalent y x :=
  labelledEquivalent_iff.2 fun J => (labelledEquivalent_iff.1 h J).symm

theorem LabelledEquivalent.trans [Finite ι] (h : LabelledEquivalent x y)
    (h' : LabelledEquivalent y z) : LabelledEquivalent x z :=
  labelledEquivalent_iff.2 fun J =>
    (labelledEquivalent_iff.1 h J).trans (labelledEquivalent_iff.1 h' J)

end Faces

end TopComb.Polytopes
