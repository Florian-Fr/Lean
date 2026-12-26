module

public import TopComb.GraphBraid.ConfigurationAspherical
public import TopComb.GraphBraid.DegreeTwo
public import TopComb.GraphBraid.OneVertex
public import TopComb.GraphBraid.TreeHomology
public import TopComb.GraphBraid.TwoPointSurfaces

/-!
# Braid groups of graphs: overview

This folder treats the spaces `F(Γ, n)` of `n` ordered points and `B(Γ, n)` of `n` unordered points
on a finite graph `Γ` and their fundamental groups, the braid groups of `Γ`.

## Asphericity

The general theorem is in `TopComb.GraphBraid.Aspherical`: a connected cube complex all of whose
links are flag complexes is aspherical, and its fundamental group is torsion-free
(`TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.isAspherical`). The universal cover of the
complex is again a cube complex with flag links, and so it is contractible. For every finite graph,
`F(Γ, n)` is homotopy equivalent to such a complex. In this way `F(Γ, n)` and `B(Γ, n)` are
aspherical (`TopComb.GraphBraid.ConfigurationAspherical`), the braid groups are torsion-free, the
pure braid group is the kernel of the map from the braid group to the symmetric group, and the
homology of the groups is the one of the spaces (`TopComb.GraphBraid.BraidGroup`).

## Connectedness and the vertices of degree two

Let `Γ` be a connected graph.

* `TopComb.Multigraph.pathConnectedSpace_unorderedPoints`: if `Γ` has an edge, `B(Γ, n)` is
  path-connected. `TopComb.Multigraph.pathConnectedSpace_orderedPoints`: if `Γ` has a vertex of
  degree at least three, `F(Γ, n)` is path-connected.
* `TopComb.Multigraph.isZero_singularHomology_unordered_of_degree`,
  `TopComb.Multigraph.isZero_singularHomology_configuration_of_degree`: if `Γ` has a vertex of
  degree at least three, the homology of `B(Γ, n)` and of `F(Γ, n)` vanishes above the number of
  these vertices.

## Computations

* `TopComb.Multigraph.exists_braidGroup_mulEquiv_freeGroup`: connected graphs with exactly one
  vertex of degree at least three have free braid groups, and
  `TopComb.Multigraph.nonempty_braidGroup_star_mulEquiv` gives the rank for stars.
* `TopComb.Multigraph.braidPoincareSeries_of_tree`: the ranks of the homology for all trees with
  at least one edge.
* `TopComb.Multigraph.discreteComplex_completeFive`,
  `TopComb.Multigraph.discreteComplex_completeBipartiteThree`: two points on the two minimal
  nonplanar graphs.

## Main results

This module contains two applications of the theorem on trees.

* `TopComb.Multigraph.finrank_homology_two_points_of_tree`: for a tree, the first homology of
  `B(Γ, 2)` has rank `∑ v, (d(v) - 1).choose 2`, where `d(v)` is the degree of `v`.
* `TopComb.Multigraph.finrank_homology_four_points_treeH`: for the tree with six vertices and two
  vertices of degree three, the second homology of `B(Γ, 4)` has rank one.

## References

* A. Abrams, *Configuration spaces and braid groups of graphs*, thesis, University of California,
  Berkeley, 2000.
* R. Ghrist, *Configuration spaces and braid groups on graphs in robotics*, arXiv:math/9905023.
* D. Farley, *Homology of tree braid groups*, in: Topological and Asymptotic Aspects of Group
  Theory, Contemp. Math. 394 (2006), 101–112.
-/

@[expose] public section

noncomputable section

open Module PowerSeries AlgebraicTopology TopComb.InverseBundle

universe u

namespace TopComb.Multigraph

/-- The first coefficients of the power series of a vertex. -/
theorem coeff_two_starSeries {d : ℕ} (hd : 0 < d) :
    coeff 1 (starSeries d) = 0 ∧ coeff 2 (starSeries d) = ((d - 1).choose 2 : ℤ) := by
  obtain _ | _ | d := d
  · exact absurd hd (lt_irrefl 0)
  · simp
  · refine ⟨by rw [coeff_starSeries d 0]; simp, ?_⟩
    have h1 := Nat.add_one_mul_choose_eq d 1
    have h2 : (d + 1 + 1).choose d = (d + 1).choose 1 + (d + 1).choose 2 :=
      Nat.choose_symm_add (a := d) (b := 2)
    rw [Nat.choose_one_right] at h1 h2
    rw [coeff_starSeries d 1, h2, Nat.choose_succ_self_right, show d + 2 - 1 = d + 1 from rfl]
    zify at h1
    push_cast
    linarith

/-- The coefficients of the inverse of `1 - X`. -/
theorem coeff_invOneSubPow_one (k : ℕ) : coeff k (invOneSubPow ℤ 1).val = 1 := by
  rw [invOneSubPow_val_one_eq_invUnitSub_one, coeff_invUnitsSub]
  simp

/-- **Two points on a tree.** The first homology of the space of two unordered points on a tree has
rank `∑ v, (d(v) - 1).choose 2`, where `d(v)` is the degree of the vertex `v`. -/
theorem finrank_homology_two_points_of_tree {V E : Type u} [Fintype V] [Fintype E]
    {Γ : Multigraph V E} (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [ConnectedSpace Γ.Realization] [Nonempty E] (hT : Fintype.card V = Fintype.card E + 1) :
    finrank R (((singularHomologyFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R)).obj
      (TopCat.of (Γ.UnorderedPoints 2))) = ∑ v, (Γ.degree v - 1).choose 2 := by
  have h1 := congrArg (coeff 2) (Γ.mk_finrank_homology_unordered_of_tree R hT 1)
  have hd : ∀ v, 0 < Γ.degree v := fun v => by
    obtain ⟨e, b, h⟩ := (Γ.exists_reachable_edgeGraph (Classical.arbitrary E)).1 v
    have : Nonempty (Γ.HalfEdge v) := ⟨⟨(e, b), h⟩⟩
    exact Nat.card_pos (α := Γ.HalfEdge v)
  rw [coeff_mk, Finset.powersetCard_one, Finset.sum_map, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
  simp only [coeff_invOneSubPow_one, one_mul, map_sum, Function.Embedding.coeFn_mk,
    Finset.prod_singleton, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self,
    Nat.reduceSub, coeff_zero_starSeries, (coeff_two_starSeries (hd _)).1,
    (coeff_two_starSeries (hd _)).2, Finset.sum_const_zero, add_zero] at h1
  exact_mod_cast h1

/-- The tree with the vertices `0` and `1` of degree three and four leaves. -/
def treeH : Multigraph (Fin 6) (Fin 5) :=
  ⟨fun e b => bif b then e.succ else ![0, 0, 0, 1, 1] e⟩

instance connectedSpace_treeH : ConnectedSpace treeH.Realization :=
  connectedSpace_of_reflTransGen 0 fun w => by
    have h1 : Relation.ReflTransGen
        (fun a b => ∃ e c, treeH.ends e c = a ∧ treeH.ends e (!c) = b) 0 1 :=
      .single ⟨0, false, rfl, rfl⟩
    fin_cases w
    · exact .refl
    · exact h1
    · exact .single ⟨1, false, rfl, rfl⟩
    · exact .single ⟨2, false, rfl, rfl⟩
    · exact h1.tail ⟨3, false, rfl, rfl⟩
    · exact h1.tail ⟨4, false, rfl, rfl⟩

theorem degree_treeH (v : Fin 6) : treeH.degree v = if v = 0 ∨ v = 1 then 3 else 1 := by
  rw [degree, Nat.card_eq_fintype_card]
  revert v
  decide

/-- **Four points on the tree with two vertices of degree three.** The second homology of the space
of four unordered points has rank one. -/
theorem finrank_homology_four_points_treeH :
    finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (treeH.UnorderedPoints 4))) = 1 := by
  have h1 := congrArg (coeff 4) (treeH.mk_finrank_homology_unordered_of_tree ℤ (by simp) 2)
  rw [Finset.sum_eq_single {0, 1}] at h1
  · have h2 : ∀ k, coeff (k + 1) (starSeries 3) = (k : ℤ) := fun k => by
      rw [coeff_starSeries 1 k, Nat.choose_one_right, Nat.choose_one_right]
      push_cast
      ring
    have h3 : coeff 4 (starSeries 3 * starSeries 3) = 1 ∧ ∀ k < 4,
        coeff k (starSeries 3 * starSeries 3) = 0 := by
      constructor
      · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simp [Finset.sum_range_succ, h2, coeff_zero_starSeries, -coeff_zero_eq_constantCoeff]
      · intro k hk
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        interval_cases k <;>
        simp [Finset.sum_range_succ, h2, coeff_zero_starSeries, -coeff_zero_eq_constantCoeff]
    rw [Finset.prod_pair (by decide), degree_treeH, degree_treeH, coeff_mk, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single 0] at h1
    · simp only [coeff_invOneSubPow_one, one_mul, true_or, or_true, ite_true, Nat.sub_zero,
        h3.1] at h1
      exact_mod_cast h1
    · intro k hk hk'
      simp only [true_or, or_true, ite_true]
      rw [h3.2 _ (by have := Finset.mem_range.1 hk; omega), mul_zero]
    · simp
  · intro A hA hA'
    obtain ⟨v, hv, hv'⟩ : ∃ v ∈ A, v ∉ ({0, 1} : Finset (Fin 6)) := by
      by_contra! h
      exact hA' (Finset.eq_of_subset_of_card_le h (by rw [(Finset.mem_powersetCard.1 hA).2]; rfl))
    refine Finset.prod_eq_zero hv ?_
    rw [degree_treeH, ite_eq_right (by simpa using hv'), starSeries_one]
  · exact fun h => (h (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩)).elim

/-- The homology of the braid groups of a tree with integral coefficients is free. -/
example (n i : ℕ) (x : OrderedConfiguration treeH.Realization n) :
    Module.Free ℤ (groupHomology (Rep.trivial ℤ (treeH.BraidGroup n x) ℤ) i) :=
  (treeH.free_groupHomology_braidGroup_of_tree ℤ (by simp) n i x).1

/-- The braid groups of a tree are torsion-free. -/
example (n : ℕ) (x : OrderedConfiguration treeH.Realization n) (g : treeH.BraidGroup n x)
    (hg : IsOfFinOrder g) : g = 1 :=
  BraidGroup.eq_one_of_isOfFinOrder hg

end TopComb.Multigraph
