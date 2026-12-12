module

public import TopComb.Rips.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Topology.ContinuousMap.Algebra

@[expose] public section

/-!
# Odd maps from Vietoris–Rips realizations

An arbitrary vertex map extends continuously and affinely over a weak simplicial
realization. If its convex hull on each face misses the origin, its extension can
be normalized to a sphere. This is the simplicial counterpart of Theorem 4 of
arXiv:2106.14677; it does not concern the Wasserstein metric thickening.

From the formalization of arXiv:2106.14677 (`papers/2106.14677`).
-/

noncomputable section
open Set Topology
open scoped BigOperators
open AbstractSimplicialComplex

namespace TopComb.OddMaps

/-- Affine extension of a vertex function over the weak realization. No topology
on the vertex type, nor continuity of the vertex function, is required. -/
def affineExtension {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : AbstractSimplicialComplex ι) (F : ι → E) : C(Realization K, E) where
  toFun x := x.1.sum fun v t => t • F v
  continuous_toFun := by
    classical
    apply continuous_iff_faceInclusion.mpr
    intro σ
    have hform :
        (fun x : Realization K => x.1.sum fun v t => t • F v) ∘ faceInclusion K σ =
        fun x : StandardSimplex σ.1 => ∑ v ∈ σ.1, x.1 v • F v := by
      funext x
      simp only [Function.comp_apply, faceInclusion_val]
      exact Finsupp.sum_of_support_subset x.1 (StandardSimplex.support_subset x)
        _ (fun _ _ => zero_smul ℝ _)
    rw [hform]
    apply continuous_finsetSum
    intro v _
    have hc : Continuous (fun x : StandardSimplex σ.1 => (x.1 : ι → ℝ)) :=
      continuous_induced_dom
    exact ((continuous_apply v).comp hc).smul continuous_const

@[simp] theorem affineExtension_apply {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : AbstractSimplicialComplex ι) (F : ι → E) (x : Realization K) :
    affineExtension K F x = x.1.sum (fun v t => t • F v) := rfl

/-- Affine extension commutes with the involution on a flag complex. -/
theorem affineExtension_odd {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : FlagComplex.Data ι} (hG : FlagComplex.Refl G) (F : ι → E)
    (hF : ∀ v, F (G.s v) = -F v)
    (x : Realization (FlagComplex.complex G hG)) :
    affineExtension (FlagComplex.complex G hG) F (FlagComplex.action hG x) =
      -affineExtension (FlagComplex.complex G hG) F x := by
  simp only [affineExtension_apply, FlagComplex.action,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  change (Finsupp.mapDomain G.s x.1).sum (fun v t => t • F v) =
    -(x.1.sum fun v t => t • F v)
  rw [Finsupp.sum_mapDomain_index]
  · simp only [hF, smul_neg, Finsupp.sum, Finset.sum_neg_distrib]
  · exact fun _ => zero_smul ℝ _
  · exact fun _ _ _ => add_smul _ _ _

/-- The sphere Vietoris–Rips version of Theorem 4 of arXiv:2106.14677: positive tests on every
small set give an odd map from the weak realization to the sphere of one lower dimension. -/
theorem rips_indexLE_of_positive {d n : ℕ} {r : ℝ} (h₀ : 0 ≤ r) (hr : r < Real.pi)
    (W : Submodule ℝ C(Rips.S d, ℝ)) [Module.Finite ℝ W]
    (hdim : Module.finrank ℝ W = n + 1)
    (hodd : ∀ f ∈ W, ∀ y, f (-y) = -f y)
    (hpos : ∀ A : Set (Rips.S d),
      (∀ a ∈ A, ∀ b ∈ A, Rips.θ a b ≤ r) → ∃ f ∈ W, ∀ a ∈ A, 0 < f a) :
    IndexLE (Rips.action (Rips.whole d) hr h₀) n := by
  classical
  let K := Rips.vr (Rips.whole d) hr h₀
  let b := Module.finBasisOfFinrankEq ℝ W hdim
  let u (i : Fin (n+1)) := affineExtension K (fun y => (b i).val y)
  apply indexLE_of_coordinates (fun i x => u i x)
  · exact fun i => (u i).continuous
  · intro i x
    exact affineExtension_odd (Rips.refl (Rips.whole d) hr h₀)
      (fun y => (b i).val y) (fun y => hodd _ (b i).property y) x
  · intro x
    by_contra h
    have hi : ∀ i, u i x = 0 := by simpa using h
    have hs := support_mem K x
    obtain ⟨f, hf, hfp⟩ := hpos (x.1.support : Set (Rips.S d)) hs.2
    let L : W →ₗ[ℝ] ℝ :=
      { toFun := fun g => ∑ v ∈ x.1.support, x.1 v * g.val v
        map_add' := by
          intro g k
          simp [mul_add, Finset.sum_add_distrib]
        map_smul' := by
          intro c g
          simp [Finset.mul_sum, mul_left_comm] }
    have hL : L = 0 := b.ext fun i => by
      change (∑ v ∈ x.1.support, x.1 v * (b i).val v) = 0
      simpa only [u, affineExtension_apply, Finsupp.sum, smul_eq_mul] using hi i
    have hpositive : 0 < L ⟨f, hf⟩ := by
      exact Finset.sum_pos
        (fun v hv => mul_pos (Realization.pos_of_mem_support K x hv) (hfp v hv)) hs.1
    simp only [hL, LinearMap.zero_apply, lt_self_iff_false] at hpositive

end TopComb.OddMaps
