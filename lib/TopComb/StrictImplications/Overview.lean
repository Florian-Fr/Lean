module

public import TopComb.StrictImplications.AcyclicFundamentalGroup
public import TopComb.StrictImplications.CollapsibleEvasive
public import TopComb.StrictImplications.DunceHat
public import TopComb.StrictImplications.RudinBall

/-!
# Strict implications between classes of simplicial complexes: overview

The examples of this folder show that the following implications between classes of finite
simplicial complexes cannot be reversed.

* nonevasive ⇒ collapsible: `TopComb.tenTriangles`, with 6 vertices and 10 triangles;
* contractible ⇒ acyclic over `ℤ`: `TopComb.StrictImplications.acyclicComplex`, with 10 vertices
  and 30 triangles;
* constructible ⇒ homotopy Cohen–Macaulay: the dunce hat `TauCeti.dunceHat`, with 8 vertices and 17
  triangles;
* homotopy Cohen–Macaulay ⇒ Cohen–Macaulay over `ℤ`: `TopComb.StrictImplications.acyclicComplex`.

A triangulated ball need not be shellable: `TopComb.StrictImplications.rudinBall`, with 14 vertices
and 41 tetrahedra. The implications themselves, and the examples for cones, contractible complexes
that are not collapsible, and Cohen–Macaulay complexes over fields are in
`TopComb.ComplexClasses.Strictness` and in the files on the single classes.

## References

* A. Björner, *Topological methods*, Handbook of combinatorics, Vol. 2, Elsevier, 1995,
  1819–1872, Section 11.
* M. E. Rudin, *An unshellable triangulation of a tetrahedron*, Bull. Amer. Math. Soc. 64 (1958),
  90–91.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex

namespace TopComb.StrictImplications

/-- There is a collapsible complex with six vertices that is not nonevasive. -/
theorem exists_collapsible_not_isNonevasive :
    ∃ K : PreAbstractSimplicialComplex (Fin 6), Collapsible K ∧ ¬ IsNonevasive K :=
  ⟨_, collapsible_tenTriangles, not_isNonevasive_tenTriangles⟩

/-- There is a complex with ten vertices that is acyclic over the integers, but not contractible. -/
theorem exists_acyclic_not_contractible : ∃ K : PreAbstractSimplicialComplex (Fin 10),
    (∀ m, IsAcyclicBelow ℤ K m) ∧ ¬ ContractibleSpace (Nerve.Poly K) :=
  ⟨_, isAcyclicBelow_acyclicComplex, not_contractibleSpace_acyclicComplex⟩

/-- There is a homotopy Cohen–Macaulay complex with eight vertices that is not constructible. -/
theorem exists_isHomotopyCohenMacaulay_not_isConstructible :
    ∃ K : PreAbstractSimplicialComplex (Fin 8),
      IsHomotopyCohenMacaulay K ∧ ∀ n, ¬ IsConstructible K n :=
  ⟨_, isHomotopyCohenMacaulay_dunceHat, not_isConstructible_dunceHat⟩

/-- There is a complex with ten vertices that is Cohen–Macaulay over the integers, but not homotopy
Cohen–Macaulay. -/
theorem exists_isCohenMacaulay_not_isHomotopyCohenMacaulay :
    ∃ K : PreAbstractSimplicialComplex (Fin 10),
      IsCohenMacaulay ℤ K ∧ ¬ IsHomotopyCohenMacaulay K :=
  ⟨_, isCohenMacaulay_acyclicComplex, not_isHomotopyCohenMacaulay_acyclicComplex⟩

/-- There is a triangulation of the 3-ball that is not shellable. -/
theorem exists_ball_not_isShellable : ∃ K : PreAbstractSimplicialComplex (Fin 15),
    Nonempty (Nerve.Poly K ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ∀ d, ¬ K.IsShellable d := by
  refine ⟨rudinBall, nonempty_homeomorph_rudinBall, fun d h => ?_⟩
  have h₀ : rudinTetrahedra 0 ∈ rudinBall := mem_rudinBall.2 ⟨by decide, 0, Finset.Subset.rfl⟩
  have hc : (rudinTetrahedra 0).card = 4 := by decide
  obtain ⟨t, ht, hsub, htc⟩ := h.isPure.exists_coface h₀
  obtain ⟨u, hu, hsub', huc⟩ := isCombinatorialBall_rudinBall.isPure.exists_coface ht
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.card_le_card hsub'
  obtain rfl : d = 3 := by omega
  exact not_isShellable_rudinBall h

end TopComb.StrictImplications
