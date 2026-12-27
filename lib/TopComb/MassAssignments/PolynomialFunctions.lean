module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.MvPolynomial
public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Homogeneous polynomial functions on a real vector space

A homogeneous polynomial function of degree `d` on a real vector space `V` is a function of the form
`x ↦ T (x, …, x)` for a multilinear form `T` on `V ^ d`.

* `TopComb.MassAssignments.homPoly V d`: the space of these functions;
* `TopComb.MassAssignments.homPolyEquiv`: with respect to a finite basis of `V` they are the
  functions given by the homogeneous polynomials of degree `d` in the coordinates;
* `TopComb.MassAssignments.finrank_homPoly`: the dimension `(n + d - 1).choose d`, for `n = dim V`;
* `TopComb.MassAssignments.volume_homPoly_eq_zero`,
  `TopComb.MassAssignments.toSphere_homPoly_eq_zero`: the zero set of a homogeneous polynomial
  function that is not zero is a null set, in `V` and in the unit sphere of `V`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module
open scoped Pointwise

namespace TopComb.MassAssignments

section Algebra

variable {V U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U] {d : ℕ}

variable (V d) in
/-- **The homogeneous polynomial functions** of degree `d` on `V`: the functions `x ↦ T (x, …, x)`
for the multilinear forms `T` on `V ^ d`. -/
def homPoly : Submodule ℝ (V → ℝ) where
  carrier := {f | ∃ T : (Fin d → V) →ₘₗ[ℝ] ℝ, ∀ x, f x = T fun _ => x}
  add_mem' := fun ⟨S, hS⟩ ⟨T, hT⟩ => ⟨S + T, fun x => by simp [hS, hT]⟩
  zero_mem' := ⟨0, fun x => by simp⟩
  smul_mem' := fun c _ ⟨T, hT⟩ => ⟨c • T, fun x => by simp [hT]⟩

theorem mem_homPoly {f : V → ℝ} :
    f ∈ homPoly V d ↔ ∃ T : (Fin d → V) →ₘₗ[ℝ] ℝ, ∀ x, f x = T fun _ => x :=
  Iff.rfl

theorem homPoly_smul {f : V → ℝ} (hf : f ∈ homPoly V d) (c : ℝ) (x : V) :
    f (c • x) = c ^ d * f x := by
  obtain ⟨T, hT⟩ := hf
  rw [hT, hT, T.map_smul_univ (fun _ => c) fun _ => x]
  simp

/-- The composition with a linear map. -/
theorem homPoly_comp {f : V → ℝ} (hf : f ∈ homPoly V d) (L : U →ₗ[ℝ] V) :
    (fun x => f (L x)) ∈ homPoly U d := by
  obtain ⟨T, hT⟩ := hf
  exact ⟨T.compLinearMap fun _ => L, fun x => hT _⟩

variable {ι : Type*} [Fintype ι]

/-- The functions given by homogeneous polynomials in the coordinates for a basis. -/
theorem eval_repr_mem_homPoly (b : Basis ι ℝ V) {p : MvPolynomial ι ℝ} (hp : p.IsHomogeneous d) :
    (fun x => MvPolynomial.eval (b.repr x) p) ∈ homPoly V d := by
  classical
  have h1 : (fun x => MvPolynomial.eval (b.repr x) p) =
      ∑ α ∈ p.support, fun x => p.coeff α * ∏ i, b.repr x i ^ α i := by
    funext x
    rw [MvPolynomial.eval_eq', Finset.sum_apply]
  rw [h1]
  refine Submodule.sum_mem _ fun α hα => ?_
  have h2 : (fun x => p.coeff α * ∏ i, b.repr x i ^ α i) =
      p.coeff α • fun x => ∏ i, b.repr x i ^ α i := rfl
  rw [h2]
  refine Submodule.smul_mem _ _ ?_
  have hcard : (Finsupp.toMultiset α).toList.length = d := by
    have h3 := hp.degree_eq_sum_deg_support hα
    rw [Multiset.length_toList, Finsupp.card_toMultiset, h3]
    rfl
  subst hcard
  let e (a : Fin (Finsupp.toMultiset α).toList.length) : ι := (Finsupp.toMultiset α).toList.get a
  refine ⟨(MultilinearMap.mkPiAlgebra ℝ _ ℝ).compLinearMap fun a => b.coord (e a), fun x => ?_⟩
  have h4 : ∏ a, b.repr x (e a) = ((Finsupp.toMultiset α).toList.map (b.repr x)).prod := by
    rw [← List.prod_ofFn]
    exact congrArg List.prod (List.map_ofFn.symm.trans
      (congrArg (List.map (b.repr x)) (List.ofFn_get _)))
  change _ = ∏ a, b.repr x (e a)
  rw [h4, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList, Finsupp.toMultiset_map,
    Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index (by simp) fun _ _ _ => pow_add _ _ _,
    Finsupp.prod_fintype _ _ (by simp)]

/-- **Homogeneous polynomials and homogeneous polynomial functions.** With respect to a finite basis
of `V`, the homogeneous polynomial functions of degree `d` are the functions given by the
homogeneous polynomials of degree `d` in the coordinates, and the polynomial is unique. -/
def homPolyEquiv (b : Basis ι ℝ V) (d : ℕ) :
    MvPolynomial.homogeneousSubmodule ι ℝ d ≃ₗ[ℝ] homPoly V d := by
  classical
  refine LinearEquiv.ofBijective
    { toFun p := ⟨fun x => MvPolynomial.eval (b.repr x) p.1, eval_repr_mem_homPoly b p.2⟩
      map_add' p q := Subtype.ext (funext fun x => by simp)
      map_smul' c p := Subtype.ext (funext fun x => by simp) } ⟨fun p q h => ?_, fun f => ?_⟩
  · refine Subtype.ext (MvPolynomial.funext fun x => ?_)
    have h1 := congrFun (congrArg Subtype.val h) (b.equivFun.symm x)
    have h2 : ⇑(b.repr (b.equivFun.symm x)) = x := b.equivFun.apply_symm_apply x
    change MvPolynomial.eval _ p.1 = MvPolynomial.eval _ q.1 at h1
    rwa [h2] at h1
  · obtain ⟨f, T, hT⟩ := f
    refine ⟨⟨∑ I : Fin d → ι, MvPolynomial.C (T fun a => b (I a)) *
      ∏ a, MvPolynomial.X (I a), ?_⟩, Subtype.ext (funext fun x => ?_)⟩
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun I _ => ?_
      have h1 := MvPolynomial.IsHomogeneous.prod Finset.univ
        (fun a => (MvPolynomial.X (I a) : MvPolynomial ι ℝ)) (fun _ => 1)
        fun a _ => MvPolynomial.isHomogeneous_X ℝ (I a)
      simpa using h1.C_mul (T fun a => b (I a))
    · change MvPolynomial.eval (b.repr x) _ = f x
      have h1 : (fun _ : Fin d => x) = fun _ => ∑ i, b.repr x i • b i := by rw [b.sum_repr]
      rw [hT, h1, T.map_sum]
      simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X,
        T.map_smul_univ (fun a => b.repr x _), smul_eq_mul]
      exact Finset.sum_congr rfl fun I _ => mul_comm _ _

@[simp] theorem homPolyEquiv_apply (b : Basis ι ℝ V) (p : MvPolynomial.homogeneousSubmodule ι ℝ d)
    (x : V) : (homPolyEquiv b d p : V → ℝ) x = MvPolynomial.eval (b.repr x) p.1 := rfl

instance [FiniteDimensional ℝ V] : FiniteDimensional ℝ (homPoly V d) :=
  have : FiniteDimensional ℝ (MvPolynomial.homogeneousSubmodule (Fin (finrank ℝ V)) ℝ d) :=
    Module.Finite.iff_fg.2 (MvPolynomial.homogeneousSubmodule_fg _ _ _)
  (homPolyEquiv (finBasis ℝ V) d).finiteDimensional

/-- The dimension of the space of homogeneous polynomials. -/
theorem finrank_homogeneousSubmodule (n d : ℕ) :
    finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin n) ℝ d) = (n + d - 1).choose d := by
  classical
  let v (α : Finset.finsuppAntidiag (Finset.univ : Finset (Fin n)) d) : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.monomial α.1 1
  have hv : LinearIndependent ℝ v :=
    (MvPolynomial.basisMonomials (Fin n) ℝ).linearIndependent.comp _ Subtype.val_injective
  have hdeg (α : Fin n →₀ ℕ) :
      α ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin n)) d ↔ α.degree = d := by
    rw [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
    simp
  have hs : MvPolynomial.homogeneousSubmodule (Fin n) ℝ d = Submodule.span ℝ (range v) := by
    refine le_antisymm (fun p hp => ?_) (Submodule.span_le.2 ?_)
    · rw [p.as_sum]
      refine Submodule.sum_mem _ fun α hα => ?_
      rw [← mul_one (p.coeff α), ← smul_eq_mul, ← MvPolynomial.smul_monomial]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨⟨α, (hdeg α).2 (hp.degree_eq_sum_deg_support hα).symm⟩, rfl⟩)
    · rintro _ ⟨α, rfl⟩
      exact MvPolynomial.isHomogeneous_monomial _ ((hdeg _).1 α.2)
  rw [hs, finrank_span_eq_card hv, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ, Fintype.card_fin]

/-- The dimension of the space of the homogeneous polynomial functions of degree `d`. -/
theorem finrank_homPoly [FiniteDimensional ℝ V] :
    finrank ℝ (homPoly V d) = (finrank ℝ V + d - 1).choose d := by
  rw [← (homPolyEquiv (finBasis ℝ V) d).finrank_eq, finrank_homogeneousSubmodule]

end Algebra

section Measure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ}

theorem continuous_homPoly {f : V → ℝ} (hf : f ∈ homPoly V d) : Continuous f := by
  obtain ⟨p, hp⟩ := (homPolyEquiv (finBasis ℝ V) d).surjective ⟨f, hf⟩
  obtain rfl : (fun x => MvPolynomial.eval ((finBasis ℝ V).repr x) p.1) = f :=
    congrArg Subtype.val hp
  exact (MvPolynomial.continuous_eval p.1).comp
    (LinearMap.continuous_of_finiteDimensional (finBasis ℝ V).equivFun.toLinearMap)

variable [MeasurableSpace V] [BorelSpace V]

/-- **Zero sets of homogeneous polynomials.** The zero set of a homogeneous polynomial function that
is not zero is a null set. -/
theorem volume_homPoly_eq_zero {f : V → ℝ} (hf : f ∈ homPoly V d) (h0 : f ≠ 0) :
    volume {x | f x = 0} = 0 := by
  let b := stdOrthonormalBasis ℝ V
  obtain ⟨p, hp⟩ := (homPolyEquiv b.toBasis d).surjective ⟨f, hf⟩
  obtain rfl : (fun x => MvPolynomial.eval (b.toBasis.repr x) p.1) = f := congrArg Subtype.val hp
  have hp0 : p.1 ≠ 0 := fun h => h0 (funext fun x => by simp [h])
  have h1 := MvPolynomial.volume_setOfPred_eval_eq_zero p.1 hp0
  have h2 := (PiLp.volume_preserving_ofLp (Fin (finrank ℝ V))).comp b.measurePreserving_repr
  rw [← h2.measure_preimage
    (MvPolynomial.measurableSet_setOfPred_eval_eq_zero p.1).nullMeasurableSet] at h1
  exact h1

/-- The zero set of a homogeneous polynomial function that is not zero is a null set for the surface
measure of the unit sphere. -/
theorem toSphere_homPoly_eq_zero {f : V → ℝ} (hf : f ∈ homPoly V d) (h0 : f ≠ 0) :
    (volume : Measure V).toSphere {z | f z = 0} = 0 := by
  have hm : MeasurableSet {z : Metric.sphere (0 : V) 1 | f z = 0} :=
    (isClosed_eq ((continuous_homPoly hf).comp continuous_subtype_val)
      continuous_const).measurableSet
  rw [Measure.toSphere_apply' _ hm]
  refine mul_eq_zero_of_right _ (measure_mono_null ?_ (volume_homPoly_eq_zero hf h0))
  rintro _ ⟨c, -, _, ⟨z, hz, rfl⟩, rfl⟩
  change f (c • (z : V)) = 0
  rw [homPoly_smul hf, show f z = 0 from hz, mul_zero]

end Measure

end TopComb.MassAssignments
