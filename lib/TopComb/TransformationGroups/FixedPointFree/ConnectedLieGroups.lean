module

public import TopComb.EuclideanTelescopes.OpenModel
public import TopComb.TransformationGroups.FixedPointFree.DegreeZeroMaps
public import TopComb.TransformationGroups.FixedPointFree.EquivariantTelescope

/-!
# Theorem I.8.4: actions of connected Lie groups on euclidean spaces with given fixed point set

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Theorem I.8.4
(p. 61): let `G` be a compact connected Lie group which is not abelian and let `L` be a finite
complex. For all sufficiently large `n` there is an action of `G` on `ℝⁿ` whose fixed point set has
the homotopy type of `L` (`TopComb.exists_mulAction_euclideanSpace_of_connected`). In particular
there are actions without fixed points
(`TopComb.exists_mulAction_euclideanSpace_fixedPointFree_of_connected`).

The group `G` has a unitary representation `V` with `V^G = 0` and an equivariant map `S(V) → S(V)`
which is homotopic to a constant map (`TopComb.UnitaryRep.exists_equivariantMap_nullhomotopic`), and
the action on `ℝⁿ` is that on the telescope of this map
(`TopComb.exists_mulAction_euclideanSpace`).
-/

@[expose] public section

noncomputable section

open Set Metric Module
open scoped ContinuousMap

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [ConnectedSpace G]

/-- **Theorem I.8.4** (Bredon, *Introduction to Compact Transformation Groups*, p. 61): let `G` be a
compact connected Lie group which is not abelian and let `L` be a finite simplicial complex. For all
sufficiently large `n` there is a continuous action of `G` on `ℝⁿ` whose fixed point set is homotopy
equivalent to `L`. -/
theorem exists_mulAction_euclideanSpace_of_connected
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hc : ¬ ∀ a b : G, a * b = b * a)
    {ι : Type*} [Fintype ι] (L : AbstractSimplicialComplex ι) :
    ∃ m : ℕ, ∀ n ≥ m, ∃ _ : MulAction G (EuclideanSpace ℝ (Fin n)),
      ContinuousSMul G (EuclideanSpace ℝ (Fin n)) ∧
        Nonempty (MulAction.fixedPoints G (EuclideanSpace ℝ (Fin n)) ≃ₕ L.Realization) := by
  obtain ⟨V, _, _, _, ρ, h, hρ, hV, hh, heq⟩ :=
    UnitaryRep.exists_equivariantMap_nullhomotopic hG hc
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  refine ⟨2 * (finrank ℝ V + finrank ℝ (ι → ℝ)), fun n hn => ?_⟩
  obtain ⟨a, ha, ⟨e⟩, -⟩ := exists_mulAction_euclideanSpace (ρ := UnitaryRep.realRep ρ)
    (F := ι → ℝ) hρ hV hh heq (isOpen_openModel L.toPreAbstractSimplicialComplex) hn
  obtain ⟨e'⟩ := nonempty_homotopyEquiv_openModel L
  exact ⟨a, ha, ⟨e.trans e'⟩⟩

/-- **Theorem I.8.4 for `L = ∅`** (Bredon, *Introduction to Compact Transformation Groups*, p. 61):
a compact connected Lie group which is not abelian acts without fixed points on `ℝⁿ` for all
sufficiently large `n`. -/
theorem exists_mulAction_euclideanSpace_fixedPointFree_of_connected
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hc : ¬ ∀ a b : G, a * b = b * a) :
    ∃ m : ℕ, ∀ n ≥ m, ∃ _ : MulAction G (EuclideanSpace ℝ (Fin n)),
      ContinuousSMul G (EuclideanSpace ℝ (Fin n)) ∧
        MulAction.fixedPoints G (EuclideanSpace ℝ (Fin n)) = ∅ := by
  obtain ⟨m, hm⟩ := exists_mulAction_euclideanSpace_of_connected hG hc
    (⊤ : AbstractSimplicialComplex Empty)
  refine ⟨m, fun n hn => ?_⟩
  obtain ⟨a, ha, ⟨e⟩⟩ := hm n hn
  refine ⟨a, ha, eq_empty_iff_forall_notMem.2 fun x hx => ?_⟩
  have h := (TauCeti.mem_standardGeometricComplex_space_iff.1 (e ⟨x, hx⟩).2).2.2
  exact ((⊤ : AbstractSimplicialComplex Empty).isRelLowerSet_faces h).1.choose.elim

end TopComb
