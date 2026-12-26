module

public import TopComb.GraphBraid.Aspherical
public import TopComb.GraphBraid.Subdivision
public import TopComb.GraphConfiguration.EulerCharacteristic
public import TopComb.Homotopy.HomotopyGroupVanishing

/-!
# Configuration spaces of graphs are aspherical

Let `Γ` be a finite graph; loops and multiple edges are allowed. The space `F(Γ, n)` of `n` ordered
points on `Γ` is homotopy equivalent to the cube complex of the patterns of the graph with all
edges divided. This complex has flag links, so `F(Γ, n)` is aspherical, by the theorem for cubical
complexes. The space `B(Γ, n)` of `n` unordered points is covered by `F(Γ, n)`, so it is
aspherical too.

## Main results

* `TopComb.Multigraph.exists_cubicalComplex_configuration`: `F(Γ, n)` is homotopy equivalent to a
  cubical complex with flag links.
* `TopComb.Multigraph.subsingleton_homotopyGroup_configuration`,
  `TopComb.Multigraph.subsingleton_homotopyGroup_unordered`: **the higher homotopy groups of the
  spaces of ordered and of unordered points on a finite graph are trivial**, at every point.
* `TopComb.Multigraph.isAspherical_configuration`, `TopComb.Multigraph.isAspherical_unordered`: the
  spaces are aspherical if they are path-connected.
* `TopComb.Multigraph.pureBraid_eq_one_of_isOfFinOrder`: the fundamental group of `F(Γ, n)` is
  torsion-free.

## References

* A. Abrams, *Configuration spaces and braid groups of graphs*, thesis, University of California,
  Berkeley, 2000.
* R. Ghrist, *Configuration spaces and braid groups on graphs in robotics*, arXiv:math/9905023:
  Theorem 3.1.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti TopComb.CubeComplexes TopComb.InverseBundle
open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open scoped Topology.Homotopy ContinuousMap

namespace TopComb

universe u v

/-- Spaces with torsion-free fundamental groups are invariant under homotopy equivalence. -/
theorem eq_one_of_isOfFinOrder_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₕ Y)
    (h : ∀ (y : Y) (g : FundamentalGroup Y y), IsOfFinOrder g → g = 1) {x : X}
    {g : FundamentalGroup X x} (hg : IsOfFinOrder g) : g = 1 := by
  let φ := e.fundamentalGroupMulEquiv x
  exact (map_eq_one_iff φ φ.injective).1 (h _ _ (φ.toMonoidHom.isOfFinOrder hg))

namespace Multigraph

variable {V : Type u} {E : Type v} [Finite V] [Finite E]

/-- The order complex of the poset of patterns on a graph without loops is the realization of a
cubical complex with flag links. -/
def patternComplexHomeomorph {V : Type u} {E : Type v} {Γ : Multigraph V E} (hΓ : Γ.HasNoLoops)
    (n : ℕ) : (orderComplex (Γ.Pattern n)).Realization ≃ₜ (patternComplex hΓ n).Realization := by
  classical
  exact Nerve.orderComplexHomeomorphOfOrderIso (patternCellEquiv hΓ n)

/-- The space of `n` ordered points on a finite graph without loops is homotopy equivalent to the
cube complex of the patterns. -/
theorem nonempty_homotopyEquiv_patternComplex {Γ : Multigraph V E} (hΓ : Γ.HasNoLoops) (n : ℕ) :
    Nonempty (OrderedConfiguration Γ.Realization n ≃ₕ (patternComplex hΓ n).Realization) :=
  (nonempty_homotopyEquiv_orderComplex_pattern Γ n).map fun e =>
    e.trans (patternComplexHomeomorph hΓ n).toHomotopyEquiv

/-- **A cubical model of the configuration space.** The space of `n` ordered points on a finite
graph is homotopy equivalent to a cubical complex with flag links. -/
theorem exists_cubicalComplex_configuration (Γ : Multigraph V E) (n : ℕ) :
    ∃ (W : Type (max u v)) (K : CubicalComplex W), K.HasFlagLinks ∧
      Nonempty (OrderedConfiguration Γ.Realization n ≃ₕ K.Realization) := by
  have hΓ := hasNoLoops_subdivide_univ Γ
  obtain ⟨e⟩ := nonempty_homotopyEquiv_patternComplex hΓ n
  exact ⟨_, _, hasFlagLinks_patternComplex hΓ n,
    ⟨(configurationCongr (Γ.subdivideHomeomorph univ) n).symm.toHomotopyEquiv.trans e⟩⟩

/-- **The configuration spaces of finite graphs are aspherical**: the higher homotopy groups of the
space of `n` ordered points on a finite graph are trivial, at every point. -/
theorem subsingleton_homotopyGroup_configuration (Γ : Multigraph V E) (n : ℕ)
    (x : OrderedConfiguration Γ.Realization n) (k : ℕ) :
    Subsingleton (π_ (k + 2) (OrderedConfiguration Γ.Realization n) x) := by
  obtain ⟨W, K, hK, ⟨e⟩⟩ := exists_cubicalComplex_configuration Γ n
  exact subsingleton_homotopyGroup_of_homotopyEquiv e
    (fun y => hK.subsingleton_homotopyGroup y k) x

/-- **The spaces of unordered points on finite graphs are aspherical**: the higher homotopy groups
of the space of `n` unordered points on a finite graph are trivial, at every point. -/
theorem subsingleton_homotopyGroup_unordered (Γ : Multigraph V E) (n : ℕ)
    (x : orbitRel.Quotient (Equiv.Perm (Fin n)) (OrderedConfiguration Γ.Realization n)) (k : ℕ) :
    Subsingleton (π_ (k + 2)
      (orbitRel.Quotient (Equiv.Perm (Fin n)) (OrderedConfiguration Γ.Realization n)) x) := by
  induction x using Quotient.inductionOn with
  | h x =>
    exact ((isQuotientCoveringMap_configuration Γ n).isCoveringMap.subsingleton_homotopyGroup_iff
      rfl k).1 (subsingleton_homotopyGroup_configuration Γ n x k)

/-- A path-connected space of ordered points on a finite graph is aspherical. -/
theorem isAspherical_configuration (Γ : Multigraph V E) (n : ℕ)
    [h : PathConnectedSpace (OrderedConfiguration Γ.Realization n)]
    (x : OrderedConfiguration Γ.Realization n) :
    IsAspherical (OrderedConfiguration Γ.Realization n) x :=
  .mk h (subsingleton_homotopyGroup_configuration Γ n x)

/-- A path-connected space of unordered points on a finite graph is aspherical. -/
theorem isAspherical_unordered (Γ : Multigraph V E) (n : ℕ)
    [h : PathConnectedSpace
      (orbitRel.Quotient (Equiv.Perm (Fin n)) (OrderedConfiguration Γ.Realization n))]
    (x : orbitRel.Quotient (Equiv.Perm (Fin n)) (OrderedConfiguration Γ.Realization n)) :
    IsAspherical
      (orbitRel.Quotient (Equiv.Perm (Fin n)) (OrderedConfiguration Γ.Realization n)) x :=
  .mk h (subsingleton_homotopyGroup_unordered Γ n x)

/-- **The pure braid groups of finite graphs are torsion-free.** -/
theorem pureBraid_eq_one_of_isOfFinOrder (Γ : Multigraph V E) (n : ℕ)
    {x : OrderedConfiguration Γ.Realization n}
    {g : FundamentalGroup (OrderedConfiguration Γ.Realization n) x} (hg : IsOfFinOrder g) :
    g = 1 := by
  obtain ⟨W, K, hK, ⟨e⟩⟩ := exists_cubicalComplex_configuration Γ n
  exact eq_one_of_isOfFinOrder_of_homotopyEquiv e (fun _ _ h => hK.eq_one_of_isOfFinOrder h) hg

end Multigraph

end TopComb
