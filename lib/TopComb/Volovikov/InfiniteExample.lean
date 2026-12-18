module

public import TopComb.Volovikov.CohomologySphere
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Contractible
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.Topology.Homotopy.HomotopyEquiv

/-!
# A free action on a space with spherical cohomology

The contractible free `G`-space `EG` admits an equivariant map to `EG × Sⁿ`, where `G` acts
on the first factor. The target has no global fixed point for nontrivial `G` and has the
ordinary singular cohomology of `Sⁿ`. A Volovikov obstruction for arbitrary spaces therefore
requires an additional hypothesis beyond acyclicity, the cohomology of the target, and the action.
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module TauCeti

namespace TopComb.Volovikov

/-- The product of Milnor's universal space and a sphere, with the action on the first factor. -/
def UniversalSphereTarget (G : Type) (n : ℕ) : Type :=
  universalGSpace G × TopCat.sphere.{0} n

instance (G : Type) (n : ℕ) : TopologicalSpace (UniversalSphereTarget G n) :=
  inferInstanceAs (TopologicalSpace (universalGSpace G × TopCat.sphere.{0} n))

instance (G : Type) [Group G] (n : ℕ) : MulAction G (UniversalSphereTarget G n) where
  smul g x := (g • x.1, x.2)
  one_smul x := Prod.ext (one_smul G x.1) rfl
  mul_smul g h x := Prod.ext (mul_smul g h x.1) rfl

instance (G : Type) [Group G] (n : ℕ) : ContinuousConstSMul G (UniversalSphereTarget G n) where
  continuous_const_smul g := (continuous_fst.const_smul g).prodMk continuous_snd

instance (G : Type) [Group G] (n : ℕ) : IsCancelSMul G (UniversalSphereTarget G n) :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun _ x h ↦
    IsCancelSMul.eq_one_of_smul (x := x.1) (congrArg Prod.fst h)

/-- For a nontrivial group, every point of `EG × Sⁿ` is moved by the action. -/
theorem universalSphereTarget_has_no_fixed_point (G : Type) [Group G] [Nontrivial G] (n : ℕ)
    (x : UniversalSphereTarget G n) : ∃ g : G, g • x ≠ x := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact ⟨g, fun h ↦ hg (IsCancelSMul.eq_one_of_smul h)⟩

/-- This target is noncompact because it projects onto the realization of the countable join,
which has infinitely many vertices. -/
theorem not_compactSpace_universalSphereTarget (G : Type) [Group G] (n : ℕ) :
    ¬ CompactSpace (UniversalSphereTarget G n) := by
  classical
  intro h
  let : CompactSpace (universalGSpace G × TopCat.sphere.{0} n) := h
  have hc : CompactSpace (universalGSpace G) :=
    Function.Surjective.compactSpace continuous_fst
      (Prod.fst_surjective : Function.Surjective (Prod.fst :
        universalGSpace G × TopCat.sphere.{0} n → universalGSpace G))
  have hv := (indexedJoin fun _ : ℕ ↦ G).compactSpace_realization_iff_finite.mp hc
  exact hv.false

/-- The section of the first projection at any chosen point of the sphere is equivariant. -/
theorem exists_equivariant_map_to_universalSphereTarget (G : Type) [Group G] (n : ℕ) :
    ∃ f : C(universalGSpace G, UniversalSphereTarget G n), ∀ (g : G) (x : universalGSpace G),
      f (g • x) = g • f x := by
  obtain ⟨s⟩ := (inferInstance : Nonempty (TopCat.sphere.{0} n))
  exact ⟨⟨fun x ↦ (x, s), continuous_id.prodMk continuous_const⟩, fun _ _ ↦ rfl⟩

/-- The source of the equivariant section has vanishing reduced singular homology in every
degree. -/
theorem isZero_reducedSingularHomology_universalGSpace (k : Type) [Field k]
    (G : Type) [Group G] (j : ℕ) :
    IsZero ((reducedSingularHomologyFunctor (ModuleCat.of k k) j).obj
      (TopCat.of (universalGSpace G))) :=
  isZero_reducedSingularHomologyFunctor_of_contractibleSpace (ModuleCat.of k k) _ j

private def universalSphereTargetHomotopyEquiv (G : Type) [Group G] (n : ℕ) :
    ContinuousMap.HomotopyEquiv (UniversalSphereTarget G n) (TopCat.sphere.{0} n) :=
  (Homeomorph.prodComm (universalGSpace G) (TopCat.sphere.{0} n)).toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodContractible (TopCat.sphere.{0} n) (universalGSpace G))

/-- The target has one-dimensional cohomology in degrees zero and `n` and vanishing cohomology
in every other degree. -/
theorem universalSphereTarget_singularCohomology (k : Type) [Field k]
    (G : Type) [Group G] (n : ℕ) (hn : 0 < n) :
    let Y := TopCat.of (UniversalSphereTarget G n)
    finrank k (Y.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 0) = 1 ∧
      finrank k (Y.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) = 1 ∧
      ∀ j, 0 < j → j ≠ n →
        Subsingleton (Y.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) j) := by
  let e (j : ℕ) := ((universalSphereTargetHomotopyEquiv G n).singularCohomologyIso
    (ModuleCat.of k k) k (ModuleCat.of k k) j).toLinearEquiv
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  refine ⟨(e 0).finrank_eq.symm.trans ?_, (e (m + 1)).finrank_eq.symm.trans ?_, ?_⟩
  · simpa only [TopCat.of_carrier] using
      (pathConnectedSpace_iff_finrank_singularCohomology_zero_eq_one k (TopCat.sphere.{0} (m + 1))).mp
        (inferInstance : PathConnectedSpace (TopCat.sphere.{0} (m + 1)))
  · simpa only [TopCat.of_carrier, Module.finrank_self] using
      (singularCohomologyTopCatSphereEquiv k (ModuleCat.of k k) m).finrank_eq
  · intro j hj hne
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    exact (e (q + 1)).toEquiv.subsingleton_congr.mp
      (ModuleCat.subsingleton_of_isZero
        (isZero_singularCohomology_topCatSphere_of_ne k (ModuleCat.of k k) (m + 1) q hne))

/-- Without a condition on the target space the cohomological no-map assertion
fails even for free actions and a contractible source. -/
theorem cohomologySphere_counterexample (k : Type) [Field k]
    (G : Type) [Group G] [Nontrivial G] (n : ℕ) (hn : 0 < n) :
    AcyclicThrough k (universalGSpace G) n ∧
    IsCohomologySphere k (UniversalSphereTarget G n) n ∧
    (∀ y : UniversalSphereTarget G n, ∃ g : G, g • y ≠ y) ∧
    Nonempty (EquivariantMap G (universalGSpace G) (UniversalSphereTarget G n)) := by
  obtain ⟨h₀, htop, ho⟩ := universalSphereTarget_singularCohomology k G n hn
  obtain ⟨f, hf⟩ := exists_equivariant_map_to_universalSphereTarget G n
  refine ⟨?_, ⟨?_, fun _ => htop, ho⟩, universalSphereTarget_has_no_fixed_point G n,
    ⟨⟨f, hf⟩⟩⟩
  · exact (isZero_reducedSingularHomology_through_iff k (TopCat.of (universalGSpace G)) n).mp
      ⟨inferInstance, fun j _ => isZero_reducedSingularHomology_universalGSpace k G j⟩
  · simp only [hn.ne', ↓reduceIte]
    exact h₀

end TopComb.Volovikov
