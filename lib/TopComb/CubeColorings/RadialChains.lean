module

public import TopComb.CubeColorings.BasisArrangements
public import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TopComb.CubeColorings.ConeSections

/-!
# Radial chains

Let `R` be a finite set of vectors that spans a real vector space `V` of finite dimension, and take
the chains of the fan of the hyperplanes that are spanned by elements of `R`. The *radial chain* of
vectors `v_0, …, v_j` is the sum of the cones of dimension `j + 1` of the fan that are contained in
the positive cone of the vectors, if they are linearly independent, and zero otherwise. This is the
radial chain of H. Wu and N. Yang, arXiv:2607.19276, Section 5.3, in the chains of the fan.

## Main definitions

* `TopComb.CubeColorings.radialChain`: the radial chain.

## Main results

* `TopComb.CubeColorings.radialChain_comp_perm`: a radial chain does not depend on the order of the
  vectors.
* `TopComb.CubeColorings.radialChain_neg`: equation (7) of arXiv:2607.19276.
* `TopComb.CubeColorings.eq_of_sum_smul_eq`: every point of a cell is generic for the families of
  elements of `R`.
* `TopComb.CubeColorings.sum_radialChain_succAbove_eq_zero`: Lemma 5.4 of arXiv:2607.19276, the
  cancellation for linearly dependent vectors.
-/

@[expose] public section

open Module Set Filter
open scoped TopComb.SignVector Topology

namespace TopComb.CubeColorings

open AffineArrangement SignVector

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] {l : ι → Dual ℝ V} {j : ℕ}

open Classical in
/-- **The radial chain** `R[v_0, …, v_j]` of arXiv:2607.19276, Section 5.3, for the chains of the
fan of an arrangement: if the vectors are linearly independent, then it is the sum of the cones of
dimension `j + 1` of the fan that are contained in the positive cone of the vectors. Otherwise it is
zero. -/
noncomputable def radialChain (l : ι → Dual ℝ V) (v : Fin (j + 1) → V) :
    ArrangementCell l j → ZMod 2 := fun σ =>
  if LinearIndependent ℝ v ∧ signCone l σ.1.signs ≤ PointedCone.hull ℝ (range v) then 1 else 0

theorem radialChain_of_not_linearIndependent {v : Fin (j + 1) → V}
    (hv : ¬ LinearIndependent ℝ v) : radialChain l v = 0 :=
  funext fun _ => ite_eq_right fun h => hv h.1

/-- Radial chains do not depend on the order of the vectors. -/
theorem radialChain_comp_perm (v : Fin (j + 1) → V) (e : Equiv.Perm (Fin (j + 1))) :
    radialChain l (v ∘ e) = radialChain l v := by
  classical
  funext σ
  exact if_congr (by rw [EquivLike.range_comp, linearIndependent_equiv]) rfl rfl

theorem neg_mem_hull_range {κ : Type*} [Finite κ] {v : κ → V} {x : V} :
    -x ∈ PointedCone.hull ℝ (range v) ↔ x ∈ PointedCone.hull ℝ (range (-v)) := by
  have := Fintype.ofFinite κ
  simp only [mem_hull_range_iff, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, neg_eq_iff_eq_neg]

/-- **Equation (7) of arXiv:2607.19276**: the antipodal involution maps the radial chain of the
vectors `v i` to the radial chain of the vectors `-v i`. -/
theorem radialChain_neg (v : Fin (j + 1) → V) (σ : ArrangementCell l j) :
    radialChain l v σ.neg = radialChain l (-v) σ := by
  have h1 : LinearIndependent ℝ (-v) ↔ LinearIndependent ℝ v := by
    have := LinearIndependent.units_smul_iff v fun _ => (-1 : ℝˣ)
    rwa [show (fun _ => (-1 : ℝˣ)) • v = -v from funext fun i => by simp] at this
  have h2 : signCone l (-σ.1.signs) ≤ PointedCone.hull ℝ (range v) ↔
      signCone l σ.1.signs ≤ PointedCone.hull ℝ (range (-v)) := by
    have h3 : ∀ x, x ∈ signCone l (-σ.1.signs) ↔ -x ∈ signCone l σ.1.signs := fun x => by
      rw [mem_signCone, mem_signCone, signVector_neg, ← neg_conforms_neg, neg_neg]
    constructor
    · intro h x hx
      exact neg_mem_hull_range.1 (h ((h3 _).2 (by rwa [neg_neg])))
    · intro h x hx
      have := h ((h3 x).1 hx)
      rwa [← neg_mem_hull_range, neg_neg] at this
  classical
  exact if_congr (and_congr h1.symm h2) rfl rfl

variable [FiniteDimensional ℝ V] {R : Set V} [Finite R]

section Generic

variable (hR : Submodule.span ℝ R = ⊤)
include hR

/-- A subspace that is spanned by elements of `R` contains the span of the face of each of its
points. -/
theorem faceSubspace_le_span {T : Set V} (hT : T ⊆ R) {x : V} (hx : x ∈ Submodule.span ℝ T) :
    faceSubspace (coordForms R) (signVector (centralForms (coordForms R)) x) ≤
      Submodule.span ℝ T :=
  faceSubspace_le fun _ hy => mem_span_of_conforms hR hT hx (hy ▸ Conforms.refl _)

/-- The value of a radial chain at the cell of a point `x` is `1` if and only if `x` is in the
positive cone of the vectors. If `x` is in this cone, then the vectors are linearly independent. -/
theorem radialChain_apply_faceOf {v : Fin (j + 1) → V} (hv : ∀ i, v i ∈ R) {x : V}
    (hx : finrank ℝ (faceSubspace (coordForms R)
      (faceOf (centralForms (coordForms R)) x).signs) = j + 1)
    [Decidable (x ∈ PointedCone.hull ℝ (range v))] :
    radialChain (coordForms R) v ⟨faceOf _ x, hx⟩ =
      if x ∈ PointedCone.hull ℝ (range v) then 1 else 0 := by
  classical
  refine if_congr ⟨fun h => h.2 (mem_signCone_self x), fun h => ?_⟩ rfl rfl
  have hli : LinearIndependent ℝ v := by
    rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_fin]
    refine hx.symm.trans_le ?_
    exact Submodule.finrank_mono (faceSubspace_le_span hR (range_subset_iff.2 hv)
      (PointedCone.hull_le_span ℝ _ h))
  exact ⟨hli, fun y hy => mem_hull_of_conforms hR hv hli h hy⟩

/-- **Points of cells are generic**: a point of a cell of dimension `j` is not a combination of
`j + 2` elements of `R` with two coefficients zero. -/
theorem eq_of_sum_smul_eq {v : Fin (j + 2) → V} (hv : ∀ i, v i ∈ R) {x : V}
    (hx : finrank ℝ (faceSubspace (coordForms R)
      (signVector (centralForms (coordForms R)) x)) = j + 1)
    {c : Fin (j + 2) → ℝ} (hc : ∑ i, c i • v i = x) {i k : Fin (j + 2)} (hi : c i = 0)
    (hk : c k = 0) : i = k := by
  classical
  by_contra hik
  let T := (Finset.univ \ {i, k} : Finset (Fin (j + 2))).image v
  have hT : (T : Set V) ⊆ R := by
    intro y hy
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hy
    exact hv m
  have hxT : x ∈ Submodule.span ℝ (T : Set V) := by
    rw [← hc]
    refine Submodule.sum_mem _ fun m _ => ?_
    by_cases hm : m = i ∨ m = k
    · have : c m = 0 := by rcases hm with rfl | rfl <;> assumption
      rw [this, zero_smul]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_image_of_mem v (by simpa using hm)))
  have h1 := Submodule.finrank_mono (faceSubspace_le_span hR hT hxT)
  have h2 := finrank_span_finset_le_card (R := ℝ) T
  have h3 : T.card ≤ _ := Finset.card_image_le
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hik, Finset.card_univ,
    Fintype.card_fin] at h3
  rw [hx] at h1
  have h4 := h1.trans (h2.trans h3)
  omega

end Generic

omit [FiniteDimensional ℝ V] in
/-- The positive cone of a family without the vector `v i`. -/
theorem mem_hull_succAbove_iff {n : ℕ} {v : Fin (n + 1) → V} {i : Fin (n + 1)} {x : V} :
    x ∈ PointedCone.hull ℝ (range (v ∘ i.succAbove)) ↔
      ∃ c : Fin (n + 1) → ℝ, (∀ k, 0 ≤ c k) ∧ ∑ k, c k • v k = x ∧ c i = 0 := by
  rw [mem_hull_range_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨i.insertNth 0 c, fun k => ?_, ?_, by simp⟩
    · cases k using Fin.succAboveCases i with
      | x => simp
      | p k => simpa using hc k
    · simp [Fin.sum_univ_succAbove _ i]
  · rintro ⟨c, hc, rfl, hi⟩
    refine ⟨c ∘ i.succAbove, fun k => hc _, ?_⟩
    rw [Fin.sum_univ_succAbove _ i, hi, zero_smul, zero_add]
    rfl

/-- **Cancellation of the radial chains of a dependent family** (Lemma 5.4 of arXiv:2607.19276, with
`j + 1` in place of `j`, for the chains of the fan). Let `v_0, …, v_{j+1}` be linearly dependent
elements of the finite set `R` such that `0` is not in their convex hull. Then the sum of the radial
chains of the families that are obtained by leaving out one vector is zero. -/
theorem sum_radialChain_succAbove_eq_zero (hR : Submodule.span ℝ R = ⊤) {v : Fin (j + 2) → V}
    (hv : ∀ i, v i ∈ R) (hd : ¬ LinearIndependent ℝ v) (h0 : 0 ∉ convexHull ℝ (range v)) :
    ∑ i : Fin (j + 2), radialChain (coordForms R) (v ∘ i.succAbove) = 0 := by
  classical
  funext ⟨τ, hτ⟩
  obtain ⟨t, rfl⟩ := exists_faceOf_eq τ
  rw [Finset.sum_apply, Finset.sum_congr rfl fun i _ =>
    radialChain_apply_faceOf hR (v := v ∘ i.succAbove) (fun k => hv _) hτ]
  by_cases ht : t ∈ PointedCone.hull ℝ (range v)
  · have h1 := Submodule.finrank_mono (faceSubspace_le_span hR (range_subset_iff.2 hv)
      (PointedCone.hull_le_span ℝ _ ht))
    rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_fin] at hd
    replace hd : ¬ j + 2 ≤ finrank ℝ (Submodule.span ℝ (range v)) := hd
    have hrank : finrank ℝ (Submodule.span ℝ (range v)) + 1 = Fintype.card (Fin (j + 2)) := by
      have h2 : j + 1 ≤ finrank ℝ (Submodule.span ℝ (range v)) := hτ.symm.trans_le h1
      rw [Fintype.card_fin]
      omega
    obtain ⟨i, k, hik, h⟩ := exists_two_facets_of_mem_cone hrank h0 ht
      fun c _ hc _ _ hi hk => eq_of_sum_smul_eq hR hv hτ hc hi hk
    have h2 : ∀ m : Fin (j + 2), t ∈ PointedCone.hull ℝ (range (v ∘ m.succAbove)) ↔
        m ∈ ({i, k} : Finset (Fin (j + 2))) := fun m => by
      rw [mem_hull_succAbove_iff, h, Finset.mem_insert, Finset.mem_singleton]
    simp only [h2, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_pair hik]
    rfl
  · refine Finset.sum_eq_zero fun i _ => ite_eq_right fun h => ht ?_
    exact Submodule.span_mono (range_comp_subset_range _ _) h

end TopComb.CubeColorings
