module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
public import TopComb.RipsOperations.MetricWedge
public import TauCeti.Topology.Homotopy.HomotopyGroup.GeneratedBy
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Multiplying barycentric coordinates on a product of complexes

In the sup metric, the vertices in a Cartesian product of two Rips simplices
span a simplex. The product of two barycentric weight distributions gives a
section of the two projections. This is the geometric step of §3.5.4 of
arXiv:2503.17130.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex CategoryTheory Topology
open scoped Classical

universe u

namespace TopComb.RipsOperations

variable {α β γ : Type u} [DecidableEq α] [DecidableEq β]

/-- Two simplicial projections with a product on vertices taking boxes to faces. -/
structure Box (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    (M : AbstractSimplicialComplex γ) where
  /-- Product coordinates on vertices. -/
  pair : α × β ≃ γ
  /-- Simplicial projection to the first factor. -/
  left : M.SimplicialMap K.toPreAbstractSimplicialComplex
  /-- Simplicial projection to the second factor. -/
  right : M.SimplicialMap L.toPreAbstractSimplicialComplex
  fst : ∀ z, left (pair z) = z.1
  snd : ∀ z, right (pair z) = z.2
  face : ∀ s ∈ K, ∀ t ∈ L, (s ×ˢ t).image pair ∈ M

namespace Box

variable {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
  {M : AbstractSimplicialComplex γ} (B : Box K L M)

/-- Project a distribution to its two marginals. -/
def marginal : C(M.Realization, K.Realization × L.Realization) :=
  B.left.realizationMap.prodMk B.right.realizationMap

theorem left_val (z : M.Realization) :
    (B.marginal z).1.val = z.val.mapDomain B.left :=
  B.left.realizationMap_val _

theorem right_val (z : M.Realization) :
    (B.marginal z).2.val = z.val.mapDomain B.right :=
  B.right.realizationMap_val _

/-- The distribution assigning weight `x a * y b` to `(a,b)`. -/
def weights (x : K.Realization) (y : L.Realization) : γ →₀ ℝ :=
  Finsupp.onFinset ((x.val.support ×ˢ y.val.support).image B.pair)
    (fun z => x.val (B.pair.symm z).1 * y.val (B.pair.symm z).2) <| by
      intro z hz
      refine Finset.mem_image.mpr ⟨B.pair.symm z, Finset.mem_product.mpr ?_, by simp⟩
      exact ⟨Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hz),
        Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hz)⟩

theorem support_weights (x : K.Realization) (y : L.Realization) :
    (B.weights x y).support ⊆ (x.val.support ×ˢ y.val.support).image B.pair :=
  Finsupp.support_onFinset_subset

theorem sum_weights (x : K.Realization) (y : L.Realization) (f : γ → ℝ → ℝ)
    (hf : ∀ i, f i 0 = 0) :
    (B.weights x y).sum f =
      ∑ a ∈ x.val.support, ∑ b ∈ y.val.support, f (B.pair (a,b)) (x.val a * y.val b) := by
  rw [Finsupp.sum_of_support_subset _ (B.support_weights x y) _ (fun i _ => hf i),
    Finset.sum_image B.pair.injective.injOn, Finset.sum_product]
  simp only [weights, Finsupp.onFinset_apply, Equiv.symm_apply_apply]

theorem sum_one {α : Type u} {K : AbstractSimplicialComplex α} (x : K.Realization) :
    ∑ a ∈ x.val.support, x.val a = 1 := Realization.sum_eq_one K x

/-- The independent coupling. Its support lies in the product face. -/
def couple (x : K.Realization) (y : L.Realization) : M.Realization := by
  refine ⟨B.weights x y, mem_realization_iff.mpr ⟨_, B.face _ (support_mem K x)
    _ (support_mem L y), ?_⟩⟩
  rw [Finset.coe_image, mem_standardSimplex_iff]
  refine ⟨fun i => mul_nonneg (Realization.nonneg K x _) (Realization.nonneg L y _),
    ?_, B.support_weights x y⟩
  rw [B.sum_weights x y _ (fun _ => rfl)]
  simp only [← Finset.mul_sum, sum_one, mul_one]

theorem marginal_couple (x : K.Realization) (y : L.Realization) :
    B.marginal (B.couple x y) = (x, y) := by
  apply Prod.ext <;> apply Subtype.ext
  · rw [B.left_val]
    ext a
    rw [Finsupp.mapDomain_apply, show (B.couple x y).val = B.weights x y from rfl,
      B.sum_weights x y _ (by simp)]
    simp only [Finsupp.single_apply, B.fst]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finsupp.mem_support_iff]
    by_cases h : x.val a = 0 <;> simp [h, ← Finset.mul_sum, sum_one]
  · rw [B.right_val]
    ext b
    rw [Finsupp.mapDomain_apply, show (B.couple x y).val = B.weights x y from rfl,
      B.sum_weights x y _ (by simp)]
    simp only [Finsupp.single_apply, B.snd, Finset.sum_ite_eq', Finsupp.mem_support_iff]
    by_cases h : y.val b = 0 <;> simp [h, ← Finset.sum_mul, sum_one]

end Box

end TopComb.RipsOperations
