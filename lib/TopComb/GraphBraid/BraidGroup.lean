module

public import TauCeti.AlgebraicTopology.EilenbergMacLane.Homology
public import TopComb.GraphBraid.ConfigurationAspherical
public import TopComb.GraphBraid.PosetLift

/-!
# Graph braid groups

The braid group of a graph `Γ` on `n` strands is the fundamental group of the space of `n`
unordered points on `Γ`, and the pure braid group is the fundamental group of the space of `n`
ordered points. For a finite graph both groups are torsion-free. The pure braid group is the kernel
of the homomorphism from the braid group to the symmetric group, and this homomorphism is surjective
if the space of ordered points is path-connected. As the configuration spaces are aspherical, the
homology of the groups is the homology of the spaces.

## Main definitions

* `TopComb.Multigraph.BraidGroup`, `TopComb.Multigraph.PureBraidGroup`: the braid groups of a graph
  at a configuration.
* `TopComb.Multigraph.pureToBraid`: the homomorphism from the pure braid group to the braid group.
* `TopComb.Multigraph.braidPerm`: the permutation of the points given by a braid.

## Main results

* `TopComb.Multigraph.BraidGroup.eq_one_of_isOfFinOrder`: **the braid groups of finite graphs are
  torsion-free.**
* `TopComb.Multigraph.pureToBraid_injective`, `TopComb.Multigraph.range_pureToBraid`,
  `TopComb.Multigraph.braidPerm_surjective`: **the exact sequence** of the pure braid group, the
  braid group and the symmetric group.
* `TopComb.Multigraph.nonempty_homology_iso_pureBraidGroup`,
  `TopComb.Multigraph.nonempty_homology_iso_braidGroup`: the homology of the braid groups is the
  homology of the configuration spaces.

## References

* A. Abrams, *Configuration spaces and braid groups of graphs*, thesis, University of California,
  Berkeley, 2000.
* R. Ghrist, *Configuration spaces and braid groups on graphs in robotics*, arXiv:math/9905023.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti TopComb.CubeComplexes TopComb.InverseBundle
open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex CategoryTheory
open scoped Topology.Homotopy ContinuousMap

namespace TopComb.Multigraph

universe u v

variable {V : Type u} {E : Type v}

/-! ### The patterns and their orbits -/

section Orbit

variable (Γ : Multigraph V E) (n : ℕ)

instance covariantClass_pattern :
    CovariantClass (Equiv.Perm (Fin n)) (Γ.Pattern n) (· • ·) (· ≤ ·) where
  elim σ _ _ h := Pattern.smul_le_smul σ _ _ h

/-- The projection of the patterns to their orbits. -/
def patternOrbit : Γ.Pattern n →o orbitRel.Quotient (Equiv.Perm (Fin n)) (Γ.Pattern n) :=
  ⟨Quotient.mk _, fun _ q h =>
    (StratifyingPoset.mk_le_mk_iff Pattern.smul_le_smul).2 ⟨1, by rwa [one_smul]⟩⟩

variable {Γ n}

theorem patternOrbit_eq_iff {p q : Γ.Pattern n} :
    Γ.patternOrbit n p = Γ.patternOrbit n q ↔ p ∈ orbit (Equiv.Perm (Fin n)) q :=
  Quotient.eq_iff_equiv

theorem patternOrbit_le_iff {p q : Γ.Pattern n} :
    Γ.patternOrbit n p ≤ Γ.patternOrbit n q ↔ ∃ σ : Equiv.Perm (Fin n), p ≤ σ • q :=
  StratifyingPoset.mk_le_mk_iff Pattern.smul_le_smul

/-- A pattern is below at most one of the translates of a pattern. -/
theorem Pattern.eq_one_of_le_smul {σ : Equiv.Perm (Fin n)} {p q : Γ.Pattern n} (h : p ≤ q)
    (h' : p ≤ σ • q) : σ = 1 := by
  have hx := (Pattern.centre_mem (l := fun _ => n + 2) (fun _ => Nat.le_add_left _ _)
    (q.edgeCount_lt_of_lt fun _ => Nat.lt_add_of_pos_right zero_lt_two)).2
  exact Pattern.eq_one_of_mem_star (Pattern.star_anti _ h hx)
    (Pattern.star_anti _ h' (Pattern.comp_mem_star σ hx))

/-- **The projection of the patterns to their orbits is a covering of posets.** -/
theorem isPosetCovering_patternOrbit : IsPosetCovering (Γ.patternOrbit n) where
  monotone := (Γ.patternOrbit n).monotone
  exists_le p b h := by
    induction b using Quotient.inductionOn with
    | h q =>
      obtain ⟨σ, hσ⟩ := patternOrbit_le_iff.1 h
      refine ⟨σ⁻¹ • q, ?_, patternOrbit_eq_iff.2 ⟨σ⁻¹, rfl⟩⟩
      have := Pattern.smul_le_smul σ⁻¹ _ _ hσ
      rwa [inv_smul_smul] at this
  exists_ge p b h := by
    induction b using Quotient.inductionOn with
    | h q =>
      obtain ⟨σ, hσ⟩ := patternOrbit_le_iff.1 h
      exact ⟨σ • q, hσ, patternOrbit_eq_iff.2 ⟨σ, rfl⟩⟩
  eq_of_le {p p₁ p₂} h₁ h₂ h := by
    obtain ⟨σ, rfl⟩ := patternOrbit_eq_iff.1 h
    have h₃ := Pattern.smul_le_smul σ⁻¹ _ _ h₁
    change σ⁻¹ • σ • p₂ ≤ _ at h₃
    rw [inv_smul_smul] at h₃
    rw [inv_eq_one.1 (Pattern.eq_one_of_le_smul h₂ h₃)]
    exact one_smul _ p₂
  eq_of_ge {p p₁ p₂} h₁ h₂ h := by
    obtain ⟨σ, rfl⟩ := patternOrbit_eq_iff.1 h
    rw [Pattern.eq_one_of_le_smul h₂ h₁]
    exact one_smul _ p₂

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant

open scoped Classical in
theorem isCoveringMap_patternOrbit :
    IsCoveringMap (orderComplexMap (Γ.patternOrbit n)).realizationMap :=
  (isQuotientCoveringMap_realizationMap_orderComplexMap (G := Equiv.Perm (Fin n))
    (Γ.patternOrbit n) Quotient.mk_surjective
    (fun p q h => isPosetCovering_patternOrbit.exists_ge p q h)
    (fun _ _ _ h h' h'' => isPosetCovering_patternOrbit.eq_of_ge h h' h'')
    (fun _ _ => patternOrbit_eq_iff) fun _ _ h => Pattern.eq_one_of_smul_eq h).isCoveringMap

end Orbit

/-! ### Braid groups -/

/-- **The pure braid group** of the graph `Γ` on `n` strands: the fundamental group of the space of
`n` ordered points, at the configuration `x`. -/
abbrev PureBraidGroup (Γ : Multigraph V E) (n : ℕ) (x : OrderedConfiguration Γ.Realization n) :
    Type _ := FundamentalGroup (OrderedConfiguration Γ.Realization n) x

/-- The space of `n` unordered points on a graph. -/
abbrev UnorderedPoints (Γ : Multigraph V E) (n : ℕ) : Type _ :=
  orbitRel.Quotient (Equiv.Perm (Fin n)) (OrderedConfiguration Γ.Realization n)

/-- The unordered configuration of an ordered configuration. -/
abbrev unorder {Γ : Multigraph V E} {n : ℕ} (x : OrderedConfiguration Γ.Realization n) :
    Γ.UnorderedPoints n := Quotient.mk _ x

/-- **The braid group** of the graph `Γ` on `n` strands: the fundamental group of the space of `n`
unordered points, at the configuration given by `x`. The braid groups of the plane, with Artin's
presentation, are `TauCeti.BraidGroup`. -/
abbrev BraidGroup (Γ : Multigraph V E) (n : ℕ) (x : OrderedConfiguration Γ.Realization n) :
    Type _ := FundamentalGroup (Γ.UnorderedPoints n) (unorder x)

variable [Finite V] [Finite E] {Γ : Multigraph V E} {n : ℕ}

/-- The fundamental groups of the space of unordered points on a finite graph are torsion-free. -/
theorem unorderedPoints_eq_one_of_isOfFinOrder {y : Γ.UnorderedPoints n}
    {g : FundamentalGroup (Γ.UnorderedPoints n) y} (hg : IsOfFinOrder g) : g = 1 := by
  classical
  have hΓ := hasNoLoops_subdivide_univ Γ
  let Δ := Γ.subdivide univ
  obtain ⟨e⟩ := nonempty_homotopyEquiv_unordered_orderComplex Δ n
  exact eq_one_of_isOfFinOrder_of_homotopyEquiv
    ((unorderedConfigurationCongr (Γ.subdivideHomeomorph univ) n).symm.toHomotopyEquiv.trans e)
    (fun _ _ h => (hasFlagLinks_patternComplex hΓ n).eq_one_of_isOfFinOrder_quotient
      (isPosetCovering_orderIso (patternCellEquiv hΓ n)) isPosetCovering_patternOrbit
      Quotient.mk_surjective isCoveringMap_patternOrbit h) hg

/-- **The braid groups of finite graphs are torsion-free.** -/
theorem BraidGroup.eq_one_of_isOfFinOrder {x : OrderedConfiguration Γ.Realization n}
    {g : Γ.BraidGroup n x} (hg : IsOfFinOrder g) : g = 1 :=
  unorderedPoints_eq_one_of_isOfFinOrder hg

/-! ### The exact sequence -/

section Sequence

variable (x : OrderedConfiguration Γ.Realization n)

omit [Finite V] [Finite E] in
theorem continuous_unorder :
    Continuous (unorder : OrderedConfiguration Γ.Realization n → Γ.UnorderedPoints n) :=
  continuous_quotient_mk'

/-- The homomorphism from the pure braid group to the braid group. -/
def pureToBraid : Γ.PureBraidGroup n x →* Γ.BraidGroup n x :=
  FundamentalGroup.mapOfEq ⟨unorder, continuous_unorder⟩ rfl

/-- **The permutation of a braid.** A braid lifts to a path of ordered points that starts at `x`;
the path of the point `i` ends at the starting point of the point `braidPerm x g i`, see
`monodromy_point_eq`. -/
def braidPerm : Γ.BraidGroup n x →* Equiv.Perm (Fin n) :=
  (MulEquiv.inv' (Equiv.Perm (Fin n))).symm.toMonoidHom.comp
    ((isQuotientCoveringMap_configuration Γ n).fundamentalGroupToMulOpposite ⟨x, rfl⟩)

/-- The end of the lift of a braid to a path of ordered points. -/
theorem monodromy_point_eq (g : Γ.BraidGroup n x) (i : Fin n) :
    ((isQuotientCoveringMap_configuration Γ n).isCoveringMap.monodromy g.asHom ⟨x, rfl⟩).1.point i =
      x.point (braidPerm x g i) := by
  have h := (isQuotientCoveringMap_configuration Γ n).unop_fundamentalGroupToMulOpposite_smul
    (e := ⟨x, rfl⟩) (γ := g)
  exact (congrArg (fun y : OrderedConfiguration Γ.Realization n => y.point i) h).symm

/-- The pure braid group is a subgroup of the braid group. -/
theorem pureToBraid_injective : Function.Injective (pureToBraid x) :=
  IsCoveringMap.mapOfEq_injective (isQuotientCoveringMap_configuration Γ n).isCoveringMap rfl

/-- **The exact sequence of the braid groups.** The pure braid group is the kernel of the
homomorphism from the braid group to the symmetric group. -/
theorem range_pureToBraid : (pureToBraid x).range = (braidPerm x).ker := by
  have h := isQuotientCoveringMap_configuration Γ n
  exact ((MonoidHom.ker_mulEquiv_comp (h.fundamentalGroupToMulOpposite ⟨x, rfl⟩)
    (MulEquiv.inv' (Equiv.Perm (Fin n))).symm).trans
      ((h.ker_fundamentalGroupToMulOpposite _).trans (h.ker_monodromyPerm ⟨x, rfl⟩))).symm

/-- If the space of ordered points is path-connected, every permutation is the permutation of a
braid. -/
theorem braidPerm_surjective [PathConnectedSpace (OrderedConfiguration Γ.Realization n)] :
    Function.Surjective (braidPerm x) :=
  (MulEquiv.inv' (Equiv.Perm (Fin n))).symm.surjective.comp
    ((isQuotientCoveringMap_configuration Γ n).fundamentalGroupToMulOpposite_surjective ⟨x, rfl⟩)

/-- The pure braid group is a normal subgroup of the braid group, and its index is `n!` if the space
of ordered points is path-connected. -/
theorem index_range_pureToBraid [PathConnectedSpace (OrderedConfiguration Γ.Realization n)] :
    (pureToBraid x).range.index = n.factorial := by
  rw [range_pureToBraid, Subgroup.index_ker, MonoidHom.range_eq_top.2 (braidPerm_surjective x),
    Subgroup.card_top, Nat.card_perm, Nat.card_fin]

end Sequence

/-! ### Homology -/

section Homology

variable {V : Type u} {E : Type v} [Finite V] [Finite E]

/-- **The homology of the pure braid group** of a graph is the homology of the space of ordered
points, if this space is path-connected. -/
theorem nonempty_homology_iso_pureBraidGroup (Γ : Multigraph V E) (n : ℕ)
    [PathConnectedSpace (OrderedConfiguration Γ.Realization n)]
    (x : OrderedConfiguration Γ.Realization n) (k : Type (max u v)) [CommRing k] (i : ℕ) :
    Nonempty (((singularChains k).obj
      (TopCat.of (OrderedConfiguration Γ.Realization n))).homology i ≅
        groupHomology (Rep.trivial k (Γ.PureBraidGroup n x) k) i) :=
  (isEilenbergMacLaneSpaceOne_fundamentalGroup_iff.2
    (isAspherical_configuration Γ n x)).nonempty_singularHomologyIsoGroupHomology k i

/-- **The homology of the braid group** of a graph is the homology of the space of unordered points,
if this space is path-connected. -/
theorem nonempty_homology_iso_braidGroup (Γ : Multigraph V E) (n : ℕ)
    [PathConnectedSpace (Γ.UnorderedPoints n)]
    (x : OrderedConfiguration Γ.Realization n) (k : Type (max u v)) [CommRing k] (i : ℕ) :
    Nonempty (((singularChains k).obj (TopCat.of (Γ.UnorderedPoints n))).homology i ≅
        groupHomology (Rep.trivial k (Γ.BraidGroup n x) k) i) :=
  (isEilenbergMacLaneSpaceOne_fundamentalGroup_iff.2
    (isAspherical_unordered Γ n (unorder x))).nonempty_singularHomologyIsoGroupHomology k i

end Homology

end TopComb.Multigraph
