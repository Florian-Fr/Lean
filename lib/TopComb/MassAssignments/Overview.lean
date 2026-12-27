module

public import TopComb.MassAssignments.Hyperplanes
public import TopComb.MassAssignments.IotaNumbers
public import TopComb.MassAssignments.TautologicalNumbers

/-!
# Partitions of mass assignments: overview

A mass assignment on a vector bundle `F` over `X` assigns to each fibre `F_b` a mass, continuously
in `b`; here it is given by a continuous function on the unit sphere bundle of `F`. How many mass
assignments can be equiparted at the same time by `k` hyperplanes in one fibre? This area contains
results of P. V. M. Blagojević and M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30
(2025), no. 1, 41–104. Vector bundles are families of projections (`ProjectionBundle`) over an
arbitrary topological space.

* `Scheme`, `SphereScheme`: equal integrals over the `2^k` orthants from a class in cohomology that
  is not zero;
* `Tower`: the fibre product of the projective bundles of `E(1), …, E(k)` and its cohomology;
* `Hyperplanes`: the theorems on `k` hyperplanes with normals in prescribed subbundles, and the case
  of one hyperplane with the theorem of Axelrod-Freed and Soberón in its spherical form;
* `Iota`, `IotaRelations`, `IotaNumbers`, `BundleIota`: the numbers `ι_k(m₁, …, m_k)` and
  `ι_k(E(1), …, E(k))`;
* `OneHyperplane`, `TautologicalNumbers`: these numbers from the dual Stiefel–Whitney classes, and
  for the tautological bundles over Grassmannians.

As an example, `exists_hyperplanes_two_pow_add` gives equipartitions of `2^t + r` mass assignments
by `k` hyperplanes in a fibre of every bundle of rank at least `2^{t+k-1} + r + 1`.
-/

@[expose] public section

noncomputable section

open Module MeasureTheory
open TopComb.Height TopComb.ProjectionBundle

namespace TopComb.MassAssignments

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {F : ProjectionBundle X V}

/-- **Equipartitions of `2^t + r` mass assignments.** Let `F` be a bundle over a nonempty space, of
rank `m ≥ 2^{t+k-1} + r + 1` with `0 ≤ r < 2^t`. For `2^t + r` continuous functions on the sphere
bundle of `F` there are a point `b` and `k` hyperplanes in the fibre `F_b` such that for each
function the integrals over the `2^k` orthants of `S(F_b)` are equal. -/
theorem exists_hyperplanes_two_pow_add [Nonempty X] {m k t r : ℕ} (hF : F.HasRank m)
    (hr : r < 2 ^ t) (hm : 2 ^ (t + k - 1) + r + 1 ≤ m) (φ : Fin (2 ^ t + r) → C(F.Sph, ℝ)) :
    ∃ b, ∃ u : Fin k → V, (∀ r, u r ∈ F.fiber b ∧ ‖u r‖ = 1) ∧
      ∀ i ε ε', orthantIntegral (φ i) b u ε = orthantIntegral (φ i) b u ε' :=
  exists_hyperplanes_self hF (eulerForm_pow_notMem_of_eulerPowNotMem _
    (eulerPowNotMem_two_pow_add hr fun _ => hm)) φ

end TopComb.MassAssignments
