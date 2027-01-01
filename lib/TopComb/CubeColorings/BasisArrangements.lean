module

public import TopComb.CubeColorings.ArrangementChains
public import Mathlib.LinearAlgebra.Dual.Basis
import TopComb.CubeColorings.ConeSections

/-!
# The arrangement of the hyperplanes that are spanned by a finite set of vectors

Let `R` be a finite set of vectors that spans a real vector space `V` of dimension `n`. The
hyperplanes that are spanned by `n - 1` linearly independent elements of `R` form a central
arrangement. The positive cone of linearly independent elements of `R` and the span of a subset of
`R` are unions of cones of the fan of this arrangement. For the vectors `e_a - e_b` in the space of
the vectors with coordinate sum zero this is a common refinement of all the cones that are used by
H. Wu and N. Yang, arXiv:2607.19276, Section 5.

## Main definitions

* `TopComb.CubeColorings.coordForms R`: the forms that define the arrangement, the coordinate forms
  of all the bases with elements in `R`.

## Main results

* `TopComb.CubeColorings.hasTrivialKernel_coordForms`: the forms have only the zero vector as a
  common zero.
* `TopComb.CubeColorings.mem_hull_of_conforms`, `TopComb.CubeColorings.mem_span_of_conforms`: the
  positive cones and the subspaces that are unions of cones of the fan.
-/

@[expose] public section

open Module Set
open scoped TopComb.SignVector

namespace TopComb.CubeColorings

open AffineArrangement SignVector

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The bases of `V` with elements in the set `R`, as families indexed by `Fin n`. -/
abbrev BasisIn (R : Set V) : Type _ :=
  {b : Fin (finrank ℝ V) → R // LinearIndependent ℝ fun i => (b i : V)}

variable {R : Set V}

/-- The coordinate forms of the bases of `V` with elements in the set `R`. Their kernels are the
hyperplanes that are spanned by `n - 1` linearly independent elements of `R`, if `n` is the
dimension of `V` and `R` spans `V`. -/
noncomputable def coordForms (R : Set V) : BasisIn R × Fin (finrank ℝ V) → Dual ℝ V := fun p =>
  haveI : Nonempty (Fin (finrank ℝ V)) := ⟨p.2⟩
  (basisOfLinearIndependentOfCardEqFinrank p.1.2 (Fintype.card_fin _)).coord p.2

theorem coordForms_apply_self (b : BasisIn R) (k m : Fin (finrank ℝ V)) :
    coordForms R (b, k) (b.1 m) = if m = k then 1 else 0 := by
  have : Nonempty (Fin (finrank ℝ V)) := ⟨k⟩
  have h := (basisOfLinearIndependentOfCardEqFinrank b.2 (Fintype.card_fin _)).repr_self m
  rw [coe_basisOfLinearIndependentOfCardEqFinrank] at h
  rw [coordForms, Basis.coord_apply, h, Finsupp.single_apply]

variable [FiniteDimensional ℝ V]

theorem sum_coordForms_smul (b : BasisIn R) (x : V) :
    ∑ k, coordForms R (b, k) x • (b.1 k : V) = x := by
  rcases Nat.eq_zero_or_pos (finrank ℝ V) with h | h
  · have := finrank_zero_iff.1 h
    exact Subsingleton.elim _ _
  · have : Nonempty (Fin (finrank ℝ V)) := ⟨⟨0, h⟩⟩
    have h := (basisOfLinearIndependentOfCardEqFinrank b.2 (Fintype.card_fin _)).sum_repr x
    rw [coe_basisOfLinearIndependentOfCardEqFinrank] at h
    exact h

variable {κ : Type*} {v : κ → V}

/-- Linearly independent elements of a spanning set `R` belong to a basis with elements in `R`. -/
theorem exists_basisIn_extension (hR : Submodule.span ℝ R = ⊤) (hv : ∀ i, v i ∈ R)
    (hli : LinearIndependent ℝ v) :
    ∃ (b : BasisIn R) (e : κ → Fin (finrank ℝ V)), Function.Injective e ∧ ∀ i, b.1 (e i) = v i := by
  have hs : range v ⊆ R := range_subset_iff.2 hv
  have h1 : LinearIndepOn ℝ id (range v) := hli.linearIndepOn_id
  let B := Basis.extendLe h1 hs hR.ge
  have h2 : (h1.extend hs) ⊆ R := h1.extend_subset hs
  have h3 : range v ⊆ h1.extend hs := h1.subset_extend hs
  have := B.linearIndependent.finite
  have := Fintype.ofFinite (h1.extend hs)
  let c := Fintype.equivFinOfCardEq (finrank_eq_card_basis B).symm
  have hB : ∀ k, B k = k := fun k => Basis.extendLe_apply_self h1 hs hR.ge k
  refine ⟨⟨fun k => ⟨c.symm k, h2 (c.symm k).2⟩, ?_⟩, fun i => c ⟨v i, h3 ⟨i, rfl⟩⟩, ?_, ?_⟩
  · have := B.linearIndependent.comp c.symm c.symm.injective
    convert this using 1
    funext k
    exact (hB _).symm
  · intro i k h
    exact hli.injective (congrArg Subtype.val (c.injective h))
  · intro i
    simp

/-- The forms have only the zero vector as a common zero. -/
theorem hasTrivialKernel_coordForms (hR : Submodule.span ℝ R = ⊤) :
    HasTrivialKernel (coordForms R) := by
  intro x hx
  obtain ⟨b, -⟩ := exists_basisIn_extension (κ := Empty) (v := Empty.elim) hR (fun i => i.elim)
    linearIndependent_empty_type
  rw [← sum_coordForms_smul b x]
  exact Finset.sum_eq_zero fun k _ => by rw [hx, zero_smul]

section Coordinates

variable [Fintype κ] {b : BasisIn R} {e : κ → Fin (finrank ℝ V)} (he : Function.Injective e)
  (hb : ∀ i, b.1 (e i) = v i)
include he hb

omit [FiniteDimensional ℝ V] in
private theorem coordForms_sum (c : κ → ℝ) (i : κ) :
    coordForms R (b, e i) (∑ i, c i • v i) = c i := by
  classical
  simp only [map_sum, map_smul, ← hb, coordForms_apply_self, he.eq_iff, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [FiniteDimensional ℝ V] he in
private theorem coordForms_sum_of_notMem (c : κ → ℝ) {k : Fin (finrank ℝ V)} (hk : k ∉ range e) :
    coordForms R (b, k) (∑ i, c i • v i) = 0 := by
  simp only [map_sum, map_smul, ← hb, coordForms_apply_self]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [ite_eq_right fun h => hk ⟨i, h⟩, smul_zero]

private theorem sum_coordForms_eq {y : V}
    (hy : ∀ k ∉ range e, coordForms R (b, k) y = 0) :
    ∑ i, coordForms R (b, e i) y • v i = y := by
  conv_rhs => rw [← sum_coordForms_smul b y]
  exact Fintype.sum_of_injective e he _ _ (fun k hk => by rw [hy k hk, zero_smul])
    fun i => by rw [hb]

end Coordinates

variable {x y : V}

/-- **The positive cone of linearly independent elements of `R` is a union of cones of the fan**: if
it contains `x`, then it contains all points whose signs conform to those of `x`. -/
theorem mem_hull_of_conforms [Finite κ] (hR : Submodule.span ℝ R = ⊤) (hv : ∀ i, v i ∈ R)
    (hli : LinearIndependent ℝ v) (hx : x ∈ PointedCone.hull ℝ (range v))
    (h : signVector (centralForms (coordForms R)) y ≤ₛ signVector (centralForms (coordForms R)) x) :
    y ∈ PointedCone.hull ℝ (range v) := by
  have := Fintype.ofFinite κ
  obtain ⟨b, e, he, hb⟩ := exists_basisIn_extension hR hv hli
  obtain ⟨c, hc, rfl⟩ := mem_hull_range_iff.1 hx
  refine mem_hull_range_iff.2 ⟨fun i => coordForms R (b, e i) y, fun i => ?_,
    sum_coordForms_eq he hb fun k hk => ?_⟩
  · by_contra! hneg
    have h1 := h (b, e i) fun h0 => hneg.ne (signVector_eq_zero_iff.1 h0)
    change SignType.sign (coordForms R (b, e i) y) = SignType.sign (coordForms R (b, e i) _) at h1
    rw [coordForms_sum he hb, sign_neg hneg, eq_comm, sign_eq_neg_one_iff] at h1
    exact (hc i).not_gt h1
  · exact signVector_eq_zero_iff.1 (h.zeros_subset
      (signVector_eq_zero_iff.2 (coordForms_sum_of_notMem hb c hk)))

/-- The span of a set of elements of `R` is a union of cones of the fan. -/
theorem mem_span_of_conforms (hR : Submodule.span ℝ R = ⊤) {T : Set V} (hT : T ⊆ R)
    (hx : x ∈ Submodule.span ℝ T)
    (h : signVector (centralForms (coordForms R)) y ≤ₛ signVector (centralForms (coordForms R)) x) :
    y ∈ Submodule.span ℝ T := by
  obtain ⟨T', hT', hs, hli⟩ := exists_linearIndependent ℝ T
  have := hli.finite
  have := Fintype.ofFinite T'
  obtain ⟨b, e, he, hb⟩ := exists_basisIn_extension (v := fun i : T' => (i : V)) hR
    (fun i => hT (hT' i.2)) hli
  rw [← hs, ← Subtype.range_coe (s := T')] at hx ⊢
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun i => coordForms R (b, e i) y,
    sum_coordForms_eq he hb fun k hk => ?_⟩
  exact signVector_eq_zero_iff.1 (h.zeros_subset
    (signVector_eq_zero_iff.2 (coordForms_sum_of_notMem hb c hk)))

end TopComb.CubeColorings
