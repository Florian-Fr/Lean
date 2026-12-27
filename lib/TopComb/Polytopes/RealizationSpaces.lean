module

public import TopComb.Polytopes.GaleDiagrams
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# Realization spaces of labelled point configurations

The *realization space* of a configuration `x` with respect to a set `A` of labels consists of the
configurations `y` in the same space that are combinatorially equivalent to `x`, with the same
labels, and for which `y a = x a` for `a ∈ A`. If the points `x a`, `a ∈ A`, are an affine basis,
this fixes the affine map. For the vertices `x` of a polytope the elements are the vertices of the
combinatorially equivalent polytopes in the same space.

A configuration in which an affine basis is fixed is determined by its affine dependences, that is,
by a Gale diagram with the right factors, and it depends continuously on them.

## Main definitions

* `realizationSpace x A`: the realization space with the points `x a`, `a ∈ A`, fixed.

## Main results

* `IsGaleDiagram.linearIndependent_compl`: the Gale vectors of the points outside an affine basis
  are linearly independent.
* `eq_of_dependences_eq`: a configuration is determined by an affine basis and the dependences.
* `exists_continuous_values_eq`: **continuous families of Gale vectors give continuous families of
  points** with a fixed affine basis.
* `card_zerothHomotopy_eq_two`, `card_connectedComponents_eq_two`: a criterion for spaces with two
  components.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Definition 4.10 and Section 6.5 (d).
-/

@[expose] public section

open Set Module Matrix Convex TopComb.VectorConfiguration TopComb.OrientedMatroid

namespace TopComb.Polytopes

variable {ι E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The realization space** of a labelled configuration `x` with the points `x a`, `a ∈ A`, fixed
(G. M. Ziegler, *Lectures on Polytopes*, Definition 4.10, where `x` are the vertices of a polytope
of full dimension and the fixed vertices are an affine basis): all configurations `y` that are
combinatorially equivalent to `x` with the same labels and agree with `x` on `A`. -/
def realizationSpace (x : ι → E) (A : Set ι) : Set (ι → E) :=
  {y | (∀ a ∈ A, y a = x a) ∧ LabelledEquivalent x y}

theorem mem_realizationSpace {x y : ι → E} {A : Set ι} :
    y ∈ realizationSpace x A ↔ (∀ a ∈ A, y a = x a) ∧ LabelledEquivalent x y := Iff.rfl

theorem self_mem_realizationSpace [Finite ι] [FiniteDimensional ℝ E] (x : ι → E) (A : Set ι) :
    x ∈ realizationSpace x A := ⟨fun _ _ => rfl, LabelledEquivalent.refl x⟩

variable [Fintype ι] {x y : ι → E} {A : Set ι}

/-- **A configuration is determined by its affine dependences and the points of a spanning set.** -/
theorem eq_of_dependences_eq (hA : affineSpan ℝ (x '' A) = ⊤) (hxy : ∀ a ∈ A, y a = x a)
    {z : ι → E} (hxz : ∀ a ∈ A, z a = x a)
    (h : dependences ℝ (fun i => ((1 : ℝ), y i)) = dependences ℝ fun i => ((1 : ℝ), z i)) :
    y = z := by
  classical
  funext i
  obtain ⟨s, w, hs, hw, hi⟩ := eq_affineCombination_of_mem_affineSpan_image
    (k := ℝ) (hA.symm ▸ AffineSubspace.mem_top ℝ E (y i) : y i ∈ affineSpan ℝ (x '' A))
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hi
  let c : ι → ℝ := fun j => (if j = i then 1 else 0) - if j ∈ s then w j else 0
  have hc : ∀ u : ι → E, ∑ j, c j • u j = u i - ∑ j ∈ s, w j • u j := by
    intro u
    simp only [c, sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_mem, Finset.univ_inter, Finset.mem_univ, ite_true]
  have hsum : ∀ u : ι → E, (∀ a ∈ A, u a = x a) →
      ∑ j ∈ s, w j • u j = ∑ j ∈ s, w j • x j := fun u hu =>
    Finset.sum_congr rfl fun j hj => by rw [hu j (hs hj)]
  have h1 : c ∈ dependences ℝ (fun i => ((1 : ℝ), y i)) := by
    rw [mem_dependences_one_prod, hc, hsum y hxy, ← hi, sub_self]
    refine ⟨?_, rfl⟩
    simp only [c, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_mem,
      Finset.univ_inter, Finset.mem_univ, ite_true, hw, sub_self]
  rw [h, mem_dependences_one_prod, hc, hsum z hxz, ← hi] at h1
  exact (sub_eq_zero.1 h1.2).symm

/-- A sum over a set of labels outside of which the function is zero. -/
private theorem sum_subtype_eq {M : Type*} [AddCommMonoid M] [Fintype A] (f : ι → M)
    (hf : ∀ i, i ∉ A → f i = 0) : ∑ a : A, f a = ∑ i, f i := by
  classical
  rw [Finset.sum_set_coe A]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hf i fun h' =>
    hi (mem_toFinset.2 h')

private theorem sum_eq_add_compl {M : Type*} [AddCommMonoid M] [Fintype A] [Fintype ↥Aᶜ]
    (f : ι → M) : ∑ i, f i = ∑ a : A, f a + ∑ j : ↥Aᶜ, f j := by
  classical
  rw [Finset.sum_set_coe, Finset.sum_set_coe, toFinset_compl, Finset.sum_add_sum_compl]

variable [AddCommGroup W] [Module ℝ W]

/-- **The Gale vectors outside an affine basis** are linearly independent, if the Gale diagram spans
a space of the right dimension. -/
theorem IsGaleDiagram.linearIndependent_compl {g : ι → W} (hg : IsGaleDiagram x g)
    (hs : Submodule.span ℝ (range g) = ⊤) (hA : AffineIndependent ℝ fun a : A => x a)
    (hW : finrank ℝ W = Nat.card ↥Aᶜ) : LinearIndependent ℝ fun b : ↥Aᶜ => g b := by
  classical
  have := Fintype.ofFinite ↥Aᶜ
  have : FiniteDimensional ℝ W := ⟨hs ▸ Submodule.fg_span (finite_range g)⟩
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_
    (by rw [hW, Nat.card_eq_fintype_card])
  by_contra h
  obtain ⟨φ, hφ, hφ'⟩ := Submodule.exists_le_ker_of_lt_top _
    (lt_top_iff_ne_top.2 fun h' => h h'.ge)
  obtain ⟨c, hc, hv⟩ := hg
  have h1 : ∀ b, b ∉ A → φ (g b) = 0 := fun b hb => hφ' (Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩)
  -- the values are an affine dependence of the points of the basis
  have h2 : (fun i => φ (c i • g i)) ∈ dependences ℝ fun i => ((1 : ℝ), x i) :=
    hv ▸ apply_mem_values _ φ
  rw [mem_dependences_one_prod] at h2
  have h3 : ∀ i, i ∉ A → φ (c i • g i) = 0 := fun i hi => by rw [map_smul, h1 i hi, smul_zero]
  have := Fintype.ofFinite A
  have h4 := affineIndependent_iff.1 hA Finset.univ (fun a => φ (c a • g a))
    ((sum_subtype_eq (fun i => φ (c i • g i)) h3).trans h2.1)
    ((sum_subtype_eq (fun i => φ (c i • g i) • x i) fun i hi => by
      rw [h3 i hi, zero_smul]).trans h2.2)
  apply hφ
  rw [← LinearMap.ker_eq_top, eq_top_iff, ← hs, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  by_cases hi : i ∈ A
  · have h5 := h4 ⟨i, hi⟩ (Finset.mem_univ _)
    rw [map_smul, smul_eq_mul] at h5
    exact (mul_eq_zero.1 h5).resolve_left (hc i).ne'
  · exact h1 i hi

/-- **Continuous families of Gale vectors give continuous families of points.** Let the points
`x a`, `a ∈ A`, be an affine basis of `E`, and let `G t` be a family of vectors with sum zero that
depends continuously on `t` and in which the vectors outside `A` are a basis of `W`. Then there is
a family of configurations `y t` that agree with `x` on `A` and whose affine dependences are the
values of `G t`, and it depends continuously on `t`. By `eq_of_dependences_eq` the configurations
are determined by these conditions. -/
theorem exists_continuous_values_eq [FiniteDimensional ℝ E] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
    {T : Type*} [TopologicalSpace T]
    (hA : AffineIndependent ℝ fun a : A => x a) (hA' : affineSpan ℝ (x '' A) = ⊤)
    (hW : finrank ℝ W = Nat.card ↥Aᶜ) {G : T → ι → W} (hG : ∀ i, Continuous fun t => G t i)
    (hsum : ∀ t, ∑ i, G t i = 0) (hind : ∀ t, LinearIndependent ℝ fun b : ↥Aᶜ => G t b) :
    ∃ y : T → ι → E, (∀ i, Continuous fun t => y t i) ∧ (∀ t, ∀ a ∈ A, y t a = x a) ∧
      ∀ t, values ℝ (G t) = dependences ℝ fun i => ((1 : ℝ), y t i) := by
  classical
  have := Fintype.ofFinite ↥Aᶜ
  have := Fintype.ofFinite A
  have hcard : Fintype.card ↥Aᶜ = finrank ℝ W := by rw [hW, Nat.card_eq_fintype_card]
  let e : Basis ↥Aᶜ ℝ W := (finBasis ℝ W).reindex
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard]))
  let b : T → Basis ↥Aᶜ ℝ W := fun t => Basis.mk (hind t)
    ((hind t).span_eq_top_of_card_eq_finrank' hcard).ge
  have hb : ∀ t j, b t j = G t j := fun t j => Basis.mk_apply _ _ _
  -- the coordinates depend continuously on the parameter
  have hrepr : ∀ i j, Continuous fun t => (b t).repr (G t i) j := by
    intro i j
    have h1 : ∀ t, ⇑((b t).repr (G t i)) = (e.toMatrix (b t))⁻¹ *ᵥ e.repr (G t i) := by
      intro t
      have := e.invertibleToMatrix (b t)
      rw [← Module.Basis.toMatrix_mulVec_repr (b t) e, Matrix.mulVec_mulVec,
        Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
    have h2 : ∀ k, Continuous fun w : W => e.repr w k := fun k =>
      LinearMap.continuous_of_finiteDimensional ((Finsupp.lapply k) ∘ₗ e.repr.toLinearMap)
    have h3 : Continuous fun t => e.toMatrix (b t) := by
      refine continuous_pi fun k => continuous_pi fun l => ?_
      simp only [Module.Basis.toMatrix_apply, hb]
      exact (h2 k).comp (hG l)
    have h4 : Continuous fun t => (e.toMatrix (b t))⁻¹ := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      refine (h3.matrix_det.inv₀ fun t => ?_).smul h3.matrix_adjugate
      have := e.invertibleToMatrix (b t)
      exact (Matrix.isUnit_det_of_invertible _).ne_zero
    simp only [h1]
    exact (continuous_apply j).comp (h4.matrix_mulVec (continuous_pi fun k => (h2 k).comp (hG i)))
  let y : T → ι → E := fun t i =>
    if h : i ∈ A then x i else -∑ a : A, (b t).repr (G t a) ⟨i, h⟩ • x a
  have hyA : ∀ t, ∀ a ∈ A, y t a = x a := fun t a ha => dite_eq_left ha
  have hyB : ∀ t (j : ↥Aᶜ), y t j = -∑ a : A, (b t).repr (G t a) j • x a := fun t j =>
    dite_eq_right j.2
  refine ⟨y, fun i => ?_, hyA, fun t => ?_⟩
  · by_cases h : i ∈ A
    · simp only [hyA _ i h]
      exact continuous_const
    · have h1 : (fun t => y t i) = fun t => -∑ a : A, (b t).repr (G t a) ⟨i, h⟩ • x a :=
        funext fun t => hyB t ⟨i, h⟩
      rw [h1]
      refine Continuous.neg (continuous_finsetSum _ fun a _ => ?_)
      exact (hrepr a ⟨i, h⟩).smul continuous_const
  have hle : values ℝ (G t) ≤ dependences ℝ fun i => ((1 : ℝ), y t i) := by
    rintro c hc
    obtain ⟨φ, hφ⟩ := mem_values.1 hc
    rw [mem_dependences_one_prod]
    refine ⟨?_, ?_⟩
    · rw [← Finset.sum_congr rfl fun i _ => hφ i, ← map_sum, hsum, map_zero]
    · have h1 : ∀ a : A, c a = ∑ j : ↥Aᶜ, (b t).repr (G t a) j * c j := by
        intro a
        rw [← hφ, ← (b t).sum_repr (G t a), map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul, hb, hφ, (b t).sum_repr]
      rw [sum_eq_add_compl (A := A) fun i => c i • y t i]
      simp only [hyB, smul_neg, Finset.sum_neg_distrib, Finset.smul_sum]
      rw [Finset.sum_comm, ← sub_eq_add_neg, sub_eq_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hyA t a a.2, h1, Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
  -- the dimensions
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hA0 : (x '' A).Nonempty := by
    rw [← affineSpan_nonempty ℝ, hA']
    exact ⟨0, trivial⟩
  have hne : Nonempty ι := ⟨hA0.of_image.some⟩
  have h1 : Submodule.span ℝ (range (G t)) = ⊤ := by
    rw [eq_top_iff, ← (b t).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨j, (hb t j).symm⟩
  have h2 := finrank_dependences_one_prod_add (y t)
  have h3 : affineDim (convexHull ℝ (range (y t))) = finrank ℝ E := by
    rw [affineDim_eq_finrank_direction_affineSpan, affineSpan_convexHull]
    have h4 : affineSpan ℝ (range (y t)) = ⊤ := by
      rw [eq_top_iff, ← hA']
      refine affineSpan_mono ℝ ?_
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, hyA t a ha⟩
    rw [h4, AffineSubspace.direction_top, finrank_top]
  have h4 : Fintype.card A = finrank ℝ E + 1 := by
    rw [← hA.affineSpan_eq_top_iff_card_eq_finrank_add_one, ← image_eq_range]
    exact hA'
  have h5 : Fintype.card A + Fintype.card ↥Aᶜ = Fintype.card ι := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.Set.sumCompl A)
  rw [finrank_values, h1, finrank_top]
  omega

/-! ### Spaces with two components -/

/-- **A criterion for two path components**: a space with a continuous function without zeros such
that the sets where it is positive and where it is negative are path connected has two path
components. -/
theorem card_zerothHomotopy_eq_two {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    (h0 : ∀ x, f x ≠ 0) (hpos : IsPathConnected {x | 0 < f x})
    (hneg : IsPathConnected {x | f x < 0}) : Nat.card (ZerothHomotopy X) = 2 := by
  obtain ⟨p, hp, hp'⟩ := hpos
  obtain ⟨q, hq, hq'⟩ := hneg
  rw [Nat.card_eq_two_iff]
  refine ⟨ZerothHomotopy.mk p, ZerothHomotopy.mk q, fun h => ?_, ?_⟩
  · obtain ⟨γ⟩ : Joined p q := Quotient.exact h
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (hf.comp γ.continuous)
      (c := (0 : ℝ)) ⟨1, by rw [Function.comp_apply, γ.target]; exact le_of_lt hq⟩
      ⟨0, by rw [Function.comp_apply, γ.source]; exact le_of_lt hp⟩
    exact h0 _ ht
  · rw [eq_univ_iff_forall]
    rintro ⟨x⟩
    rcases (h0 x).lt_or_gt with h | h
    · exact Or.inr (Quotient.sound (hq' h).joined.symm)
    · exact Or.inl (Quotient.sound (hp' h).joined.symm)

/-- **A criterion for two connected components**, under the same conditions. -/
theorem card_connectedComponents_eq_two {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) (hpos : IsConnected {x | 0 < f x})
    (hneg : IsConnected {x | f x < 0}) : Nat.card (ConnectedComponents X) = 2 := by
  obtain ⟨⟨p, hp⟩, hp'⟩ := hpos
  obtain ⟨⟨q, hq⟩, hq'⟩ := hneg
  rw [Nat.card_eq_two_iff]
  refine ⟨ConnectedComponents.mk p, ConnectedComponents.mk q, fun h => ?_, ?_⟩
  · have h1 : q ∈ connectedComponent p := by
      rw [ConnectedComponents.coe_eq_coe.1 h]
      exact mem_connectedComponent
    have h2 := (isPreconnected_connectedComponent (x := p)).image f hf.continuousOn
    obtain ⟨x, -, hx⟩ := h2.ordConnected.out ⟨q, h1, rfl⟩ ⟨p, mem_connectedComponent, rfl⟩
      ⟨le_of_lt hq, le_of_lt hp⟩
    exact h0 x hx
  · rw [eq_univ_iff_forall]
    rintro ⟨x⟩
    rcases (h0 x).lt_or_gt with h | h
    · exact Or.inr (ConnectedComponents.coe_eq_coe'.2 (hq'.subset_connectedComponent hq h))
    · exact Or.inl (ConnectedComponents.coe_eq_coe'.2 (hp'.subset_connectedComponent hp h))

end TopComb.Polytopes
