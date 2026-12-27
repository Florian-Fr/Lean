module

public import TopComb.Polytopes.GalePointConfigurations
public import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Points in convex position and combinatorial equivalence

A family `x i` of points is *convexly independent* (`ConvexIndependent ℝ x`) if the points are
pairwise different and are the vertices of their convex hull. This is a property of the oriented
matroid `pointMatroid x`: all circuits have at least two positive elements. The families of this
kind are the polytopes with labelled vertices.

## Main results

* `convexIndependent_iff_extremePoints`: convexly independent families are the injective families
  whose points are the vertices of the convex hull.
* `convexIndependent_iff_isFaceSet_singleton`, `convexIndependent_iff_circuits`: the description by
  the oriented matroid.
* `nonempty_orderIso_iff_exists_labelledEquivalent`: two polytopes have isomorphic face lattices if
  and only if their vertices can be labelled such that the labelled polytopes are combinatorially
  equivalent.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Sections 2.2, 6.4 and 6.6.
-/

@[expose] public section

open Set Convex TopComb.SignVector TopComb.OrientedMatroid

namespace TopComb.Polytopes

variable {ι κ : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {x : ι → E}

omit [FiniteDimensional ℝ E] in
/-- A family is convexly independent if and only if every set with one index is a face set of the
oriented matroid. -/
theorem convexIndependent_iff_isFaceSet_singleton [Finite ι] :
    ConvexIndependent ℝ x ↔ ∀ i, (pointMatroid x).IsFaceSet {i} := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  constructor
  · intro h i
    have h1 := h i univ
    have hc : IsClosed (convexHull ℝ (x '' (univ \ {i}))) :=
      ((toFinite _).image x).isClosed_convexHull ℝ
    obtain ⟨f, u, hfu, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hc h1
    let g : E →ᵃ[ℝ] ℝ := f.toLinearMap.toAffineMap - AffineMap.const ℝ E (f (x i))
    have hg : ∀ y, g y = f y - f (x i) := fun y => rfl
    have hj : ∀ j, j ≠ i → 0 < g (x j) := fun j hj => by
      rw [hg, sub_pos]
      exact hfu.trans (hf _ (subset_convexHull ℝ _ ⟨j, ⟨trivial, hj⟩, rfl⟩))
    refine ⟨_, mem_covectors_pointMatroid.2 ⟨g, fun _ => rfl⟩, fun j => ?_, Set.ext fun j => ?_⟩
    · rw [sign_nonneg_iff]
      by_cases hji : j = i
      · rw [hji, hg, sub_self]
      · exact (hj j hji).le
    · rw [mem_zeros, sign_eq_zero_iff, mem_singleton_iff]
      refine ⟨fun h => ?_, fun h => by rw [h, hg, sub_self]⟩
      by_contra hji
      exact (hj j hji).ne' h
  · intro h i s hi
    obtain ⟨X, hX, h0, h1⟩ := h i
    obtain ⟨f, hf⟩ := mem_covectors_pointMatroid.1 hX
    have h2 : Convex ℝ (f ⁻¹' Ioi 0) := (convex_Ioi 0).affine_preimage f
    have h3 : convexHull ℝ (x '' (s \ {i})) ⊆ f ⁻¹' Ioi 0 := by
      refine convexHull_min ?_ h2
      rintro _ ⟨j, hj, rfl⟩
      have h4 : f (x j) ≠ 0 := fun h => hj.2 (h1.le (show X j = 0 by rw [← hf, h, sign_zero]))
      exact lt_of_le_of_ne (sign_nonneg_iff.1 (hf j ▸ h0 j)) h4.symm
    have h4 : X i = 0 := h1.ge rfl
    rw [← hf, sign_eq_zero_iff] at h4
    exact (h3 hi).ne' h4

/-- **Convexly independent families** are the injective families whose points are the vertices of
their convex hull. -/
theorem convexIndependent_iff_extremePoints [Finite ι] : ConvexIndependent ℝ x ↔
    Function.Injective x ∧ (convexHull ℝ (range x)).extremePoints ℝ = range x := by
  have hP := isPolytope_convexHull_range x
  constructor
  · intro h
    refine ⟨h.injective, extremePoints_convexHull_subset.antisymm ?_⟩
    rintro _ ⟨i, rfl⟩
    obtain ⟨F, hF, hFi⟩ := isFaceSet_pointMatroid_iff.1
      (convexIndependent_iff_isFaceSet_singleton.1 h i)
    have h1 := convexHull_image_preimage_of_isFace hF
    rw [hFi, image_singleton, convexHull_singleton] at h1
    exact (isFace_singleton_iff hP).1 (h1 ▸ hF)
  · rintro ⟨hinj, h⟩
    refine convexIndependent_iff_isFaceSet_singleton.2 fun i => isFaceSet_pointMatroid_iff.2
      ⟨{x i}, (isFace_singleton_iff hP).2 (h.ge ⟨i, rfl⟩), Set.ext fun j => hinj.eq_iff⟩

omit [FiniteDimensional ℝ E] in
/-- **Convex position in terms of circuits**: the points `x i` are the pairwise different vertices
of a polytope if and only if every circuit of their oriented matroid has at least two positive
elements. -/
theorem convexIndependent_iff_circuits [Finite ι] : ConvexIndependent ℝ x ↔
    ∀ C ∈ (pointMatroid x).circuits, 2 ≤ {i | C i = 1}.ncard := by
  rw [convexIndependent_iff_isFaceSet_singleton, ← isAcyclic_and_isFaceSet_singleton_iff,
    and_iff_right (isAcyclic_pointMatroid x)]

/-- Convex independence is a property of the oriented matroid. -/
theorem convexIndependent_congr [Finite ι] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {y : ι → E'} (h : LabelledEquivalent x y) :
    ConvexIndependent ℝ x ↔ ConvexIndependent ℝ y := by
  simp only [convexIndependent_iff_isFaceSet_singleton, labelledEquivalent_iff.1 h]

omit [FiniteDimensional ℝ E] in
/-- The vertices of a polytope form a convexly independent family, and the polytope is their convex
hull. -/
theorem _root_.Convex.IsPolytope.vertices {P : Set E} (hP : IsPolytope P) :
    ConvexIndependent ℝ ((↑) : P.extremePoints ℝ → E) ∧
      convexHull ℝ (range ((↑) : P.extremePoints ℝ → E)) = P := by
  rw [Subtype.range_coe]
  exact ⟨hP.convex.convexIndependent_extremePoints, hP.convexHull_extremePoints.symm⟩

private theorem exists_eq_singleton {𝒜 : Set (Set ι)} {ℬ : Set (Set κ)} (h0 : ∅ ∈ 𝒜) (h0' : ∅ ∈ ℬ)
    (h1 : ∀ i, {i} ∈ 𝒜) (h1' : ∀ j, {j} ∈ ℬ) (e : 𝒜 ≃o ℬ) (i : ι) :
    ∃ j, ((e ⟨{i}, h1 i⟩ : ℬ) : Set κ) = {j} := by
  have hne : ((e ⟨{i}, h1 i⟩ : ℬ) : Set κ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h2 : e ⟨{i}, h1 i⟩ ≤ e ⟨∅, h0⟩ := by
      rw [← Subtype.coe_le_coe, h]
      exact empty_subset _
    exact absurd (e.le_iff_le.1 h2 (mem_singleton i)) (notMem_empty i)
  obtain ⟨j, hj⟩ := hne
  refine ⟨j, Subset.antisymm ?_ (singleton_subset_iff.2 hj)⟩
  have h2 : e.symm ⟨{j}, h1' j⟩ ≤ ⟨{i}, h1 i⟩ := by
    rw [e.symm_apply_le]
    exact singleton_subset_iff.2 hj
  have h3 : (e.symm ⟨{j}, h1' j⟩ : Set ι) = {i} := by
    refine (subset_singleton_iff_eq.1 h2).resolve_left fun h => ?_
    have h4 : e.symm ⟨{j}, h1' j⟩ ≤ e.symm ⟨∅, h0'⟩ := by
      rw [← Subtype.coe_le_coe, h]
      exact empty_subset _
    exact absurd (e.symm.le_iff_le.1 h4 (mem_singleton j)) (notMem_empty j)
  have h4 : e.symm ⟨{j}, h1' j⟩ = ⟨{i}, h1 i⟩ := Subtype.ext h3
  rw [← h4, e.apply_symm_apply]

/-- An isomorphism of two families of sets that contain the empty set and the sets with one element
comes from a bijection of the elements. -/
theorem exists_equiv_of_orderIso {𝒜 : Set (Set ι)} {ℬ : Set (Set κ)} (h0 : ∅ ∈ 𝒜) (h0' : ∅ ∈ ℬ)
    (h1 : ∀ i, {i} ∈ 𝒜) (h1' : ∀ j, {j} ∈ ℬ) (e : 𝒜 ≃o ℬ) :
    ∃ π : ι ≃ κ, ∀ J : 𝒜, ((e J : ℬ) : Set κ) = π '' J := by
  choose π hπ using exists_eq_singleton h0 h0' h1 h1' e
  choose ρ hρ using exists_eq_singleton h0' h0 h1' h1 e.symm
  have hπ' : ∀ i, e ⟨{i}, h1 i⟩ = ⟨{π i}, h1' _⟩ := fun i => Subtype.ext (hπ i)
  have hρ' : ∀ j, e.symm ⟨{j}, h1' j⟩ = ⟨{ρ j}, h1 _⟩ := fun j => Subtype.ext (hρ j)
  let π' : ι ≃ κ := ⟨π, ρ, fun i => ?_, fun j => ?_⟩
  · refine ⟨π', fun J => Set.ext fun j => ?_⟩
    obtain ⟨i, rfl⟩ := π'.surjective j
    rw [π'.injective.mem_set_image, ← singleton_subset_iff, ← singleton_subset_iff]
    change (⟨{π i}, h1' _⟩ : ℬ) ≤ e J ↔ (⟨{i}, h1 i⟩ : 𝒜) ≤ J
    rw [← hπ', e.le_iff_le]
  · have h := hρ' (π i)
    rw [← hπ', e.symm_apply_apply, Subtype.mk.injEq, singleton_eq_singleton_iff] at h
    exact h.symm
  · have h := hπ' (ρ j)
    rw [← hρ', e.apply_symm_apply, Subtype.mk.injEq, singleton_eq_singleton_iff] at h
    exact h.symm

/-- **Combinatorial equivalence and labels**: the convex hulls of two convexly independent families
have isomorphic face lattices if and only if there is a bijection of the index sets for which the
families are combinatorially equivalent as labelled families. -/
theorem nonempty_orderIso_iff_exists_labelledEquivalent [Finite ι] [Finite κ] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {y : κ → E'}
    (hx : ConvexIndependent ℝ x) (hy : ConvexIndependent ℝ y) :
    Nonempty (FaceLattice (convexHull ℝ (range x)) ≃o FaceLattice (convexHull ℝ (range y))) ↔
      ∃ π : ι ≃ κ, LabelledEquivalent x (y ∘ π) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨π, hπ⟩ := exists_equiv_of_orderIso
      (𝒜 := {J | (pointMatroid x).IsFaceSet J}) (ℬ := {J | (pointMatroid y).IsFaceSet J})
      (isFaceSet_empty_iff.2 (isAcyclic_pointMatroid x))
      (isFaceSet_empty_iff.2 (isAcyclic_pointMatroid y))
      (convexIndependent_iff_isFaceSet_singleton.1 hx)
      (convexIndependent_iff_isFaceSet_singleton.1 hy)
      ((faceSetOrderIso x).symm.trans (e.trans (faceSetOrderIso y)))
    have hr : range (y ∘ π) = range y := π.surjective.range_comp y
    have hE : ∀ {P Q : Set E'}, P = Q → ∀ e : FaceLattice (convexHull ℝ (range x)) ≃o FaceLattice P,
        ∃ e' : FaceLattice (convexHull ℝ (range x)) ≃o FaceLattice Q, ∀ F, (e' F).1 = (e F).1 := by
      rintro P _ rfl e
      exact ⟨e, fun _ => rfl⟩
    obtain ⟨e', he'⟩ := hE (congrArg (convexHull ℝ) hr.symm) e
    refine ⟨π, e', fun F => ?_⟩
    have h := hπ (faceSetOrderIso x F)
    simp only [OrderIso.trans_apply, OrderIso.symm_apply_apply, coe_faceSetOrderIso] at h
    change y ⁻¹' (e F).1 = π '' (x ⁻¹' F.1) at h
    rw [he', preimage_comp, h, preimage_image_eq _ π.injective]
  · rintro ⟨π, h⟩
    have hr : range (y ∘ π) = range y := π.surjective.range_comp y
    obtain ⟨e, -⟩ := h
    rw [hr] at e
    exact ⟨e⟩

end TopComb.Polytopes
