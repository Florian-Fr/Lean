module

public import TopComb.GromovHyperbolic.Overview

/-!
# Chapter 8, Section 4: hyperbolic groups

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 8.4.3, pp. 293–298.

The space `Group.WithWordDist S` is the group `G` with the word metric of the generating set `S`,
that is, the set of vertices of the Cayley graph with the distance of the graph. The Cayley graph
has finite Gromov–Hausdorff distance from it. A group is hyperbolic if `IsHyperbolicGroup G`.
-/

@[expose] public section

open Group Metric Set TopComb.GromovHyperbolic

namespace MetricGeometry

variable {G : Type*} [Group G]

/-- **Definition 8.4.25** (p. 294): a group is hyperbolic if it is a Gromov hyperbolic metric space
with respect to the word metric of some finite generating set. -/
theorem definition_8_4_25 : IsHyperbolicGroup G ↔ ∃ (S : Set G) (_ : Fact (Subgroup.closure S = ⊤)),
    S.Finite ∧ IsGromovHyperbolic (WithWordDist S) :=
  Iff.rfl

/-- **After Definition 8.4.25** (p. 294): a hyperbolic group is hyperbolic with respect to every
word metric. -/
theorem definition_8_4_25_independent {S : Set G} (hS : S.Finite)
    [Fact (Subgroup.closure S = ⊤)] : IsHyperbolicGroup G ↔ IsGromovHyperbolic (WithWordDist S) :=
  isHyperbolicGroup_iff_isGromovHyperbolic hS

/-- **After Definition 8.4.25** (p. 294): the group `ℤ` is hyperbolic. -/
theorem section_8_4_3_int : IsHyperbolicGroup (Multiplicative ℤ) :=
  isHyperbolicGroup_int

/-- **After Definition 8.4.25** (p. 294): if `Γ` is hyperbolic and `F` is a finite group, then
`Γ × F` is hyperbolic, and conversely. -/
theorem section_8_4_3_prod {F : Type*} [Group F] [Finite F] :
    IsHyperbolicGroup (G × F) ↔ IsHyperbolicGroup G :=
  isHyperbolicGroup_prod_iff

/-- **Exercise 8.4.26, first part** (p. 294): a tree is a `0`-hyperbolic space. This is stated for
topological trees with a strictly intrinsic metric, for the vertices of a graph-theoretic tree with
the path distance, and for the vertices of a tree with edge lengths. -/
theorem exercise_8_4_26_tree :
    (∀ (T : Type*) [MetricSpace T] [TauCeti.IsGeodesicSpace T], IsTopologicalTree T →
      IsGromovHyperbolicWith 0 T) ∧
    (∀ (V : Type*) (Γ : SimpleGraph V) [Fact Γ.Connected], Γ.IsTree →
      IsGromovHyperbolicWith 0 Γ.WithGraphDist) ∧
    ∀ (V : Type*) [MetricSpace V] (Γ : SimpleGraph V) (w : Sym2 V → ℝ), IsTreeDist Γ w dist →
      IsGromovHyperbolicWith 0 V :=
  ⟨fun _ _ _ h ↦ ((isRealTree_iff_isTopologicalTree _).2 h).isGromovHyperbolicWith,
    fun _ _ _ h ↦ isGromovHyperbolicWith_zero_withGraphDist h,
    fun _ _ _ _ h ↦ h.isGromovHyperbolicWith_zero (f := id) fun _ _ ↦ rfl⟩

/-- **Exercise 8.4.26, second part** (p. 294): the free group with `k` generators is hyperbolic. -/
theorem exercise_8_4_26_freeGroup (k : ℕ) : IsHyperbolicGroup (FreeGroup (Fin k)) :=
  isHyperbolicGroup_freeGroup (Fin k)

/-- **Definition 8.4.27** (p. 294): the connected subcones at infinity of a hyperbolic group are
topological trees. This is the implication from Definition 8.4.25. -/
theorem definition_8_4_27 (h : IsHyperbolicGroup G) {S : Set G} (hS : S.Finite)
    [Fact (Subgroup.closure S = ⊤)] {Y : Type*} [MetricSpace Y] [ConnectedSpace Y]
    (hY : IsSubconeAtInfinity Y (WithWordDist S)) : IsTopologicalTree Y :=
  have := (isHyperbolicGroup_iff_isGromovHyperbolic hS).1 h
  hY.isRealTree.isTopologicalTree

/-- **Exercise 8.4.32** (p. 298): the group with six generators and the relation
`a₁ a₂ a₃ a₄ a₅ a₆ = e` is hyperbolic. -/
theorem exercise_8_4_32 : IsHyperbolicGroup (PresentedGroup
    {FreeGroup.of (0 : Fin 6) * .of 1 * .of 2 * .of 3 * .of 4 * .of 5}) := by
  have h : FreeGroup.of (0 : Fin 6) * .of 1 * .of 2 * .of 3 * .of 4 * .of 5 =
      prodOfGenerators 6 := by
    simp [prodOfGenerators, List.ofFn_succ, mul_assoc]
  rw [h]
  exact isHyperbolicGroup_presentedGroup_prod 5

end MetricGeometry
