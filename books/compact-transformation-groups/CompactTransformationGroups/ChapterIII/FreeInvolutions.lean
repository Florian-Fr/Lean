module

public import TopComb.Cech.FreeInvolutionSpheres
public import TopComb.Cech.InfiniteSphere

/-!
# Chapter III, Sections 7 and 8: free involutions on spheres

Bredon, *Introduction to Compact Transformation Groups*, Theorems III.8.3 and III.8.4 (p. 150)
and the remark after Corollary III.7.15 on the infinite sphere (p. 148), in Čech cohomology.

The sphere `Sⁿ` is the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` of
`ℝⁿ⁺¹`. A group acts on it by homeomorphisms (`ContinuousConstSMul`), and "`G` acts freely" means
that `g • x = x` only if `g = 1`. "`f` has even degree" in III.8.4 is read as `f^* = 0` on
`Ȟⁿ(Sⁿ; ℤ₂)` (coefficients `Smith.fieldCoeff (ZMod 2)`), for `n ≥ 1`.

The infinite sphere `S^∞` is `TopComb.Cech.infiniteSphere`: the unit vectors of `ℓ²(ℕ)` with
finitely many nonzero coordinates, with the topology of `ℓ²(ℕ)` (the book takes the union of the
spheres `Sⁿ` as a CW-complex). It is contractible, so Čech acyclic, and its antipodal map has no
fixed points; by Theorem III.7.11 it is not finitistic.

* Theorem III.8.3: `theorem_III_8_3`.
* Theorem III.8.4: `theorem_III_8_4`.
* The remark after III.7.15 on `S^∞` (p. 148): `remark_III_7_15_contractible`,
  `remark_III_7_15_acyclic`, `remark_III_7_15_finitistic`.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Cech

namespace CompactTransformationGroups

/-- **Theorem III.8.3** (p. 150). Let `G` be a group acting freely on `Sⁿ`. Then each element of
order two in `G` is in the center of `G`. -/
theorem theorem_III_8_3 {n : ℕ} (G : Type*) [Group G]
    [MulAction G (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
    [ContinuousConstSMul G (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
    (hfree : ∀ (g : G) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      g • x = x → g = 1)
    {g : G} (hg : orderOf g = 2) : g ∈ Subgroup.center G :=
  Subgroup.mem_center_iff.2 fun h =>
    (mul_comm_of_free_sphere (finrank_euclideanSpace_fin) hfree hg h).symm

/-- **Theorem III.8.4** (p. 150, with "`f` has even degree" read as `f^* = 0` on `Ȟⁿ(Sⁿ; ℤ₂)`).
Let `g` be a homeomorphism of period `2` on `Sⁿ`, `n ≥ 1`, without fixed points and let `f` be
any map from `Sⁿ` to itself. If `g f(x) ≠ f g(x)` for all `x`, then `f^* = 0` on
`Ȟⁿ(Sⁿ; ℤ₂)`. -/
theorem theorem_III_8_4 {n : ℕ} (hn : n ≠ 0)
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hg : ∀ x, g (g x) = x) (hfix : ∀ x, g x ≠ x)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (hf : ∀ x, g (f x) ≠ f (g x)) :
    cohomologyMap (G := PUnit.{1}) (B := ∅) .rel (Smith.fieldCoeff.{0, 0} (ZMod 2)) n f.continuous
      (fun _ _ => rfl) (Set.empty_subset _) = 0 :=
  cohomologyMap_eq_zero_of_free_involution finrank_euclideanSpace_fin hn g.continuous hg hfix
    f.continuous hf

/-- **The remark after Corollary III.7.15** (p. 148): the infinite sphere `S^∞` is
contractible. -/
theorem remark_III_7_15_contractible : ContractibleSpace infiniteSphere :=
  contractibleSpace_infiniteSphere

/-- **The remark after Corollary III.7.15** (p. 148): the infinite sphere `S^∞` is Čech
acyclic, `Ȟ*(S^∞; ℤ) ≅ Ȟ*(pt; ℤ)`. -/
theorem remark_III_7_15_acyclic : IsAcyclic infiniteSphere :=
  isAcyclic_infiniteSphere

/-- **The remark after Corollary III.7.15** (p. 148): the assumption that the spaces are
finitistic is essential in Theorem III.7.11. The antipodal map of `S^∞` is a free involution,
`S^∞` is paracompact and Čech acyclic, and its fixed set is empty; so `S^∞` is not finitistic. -/
theorem remark_III_7_15_finitistic :
    (∀ x : infiniteSphere, infiniteSphereNeg x ≠ x) ∧ ¬ Finitistic infiniteSphere :=
  ⟨infiniteSphereNeg_ne, not_finitistic_infiniteSphere⟩

end CompactTransformationGroups
