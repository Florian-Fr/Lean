module

public import TopComb.ConfigurationCohomology.InducedCohomology
public import TopComb.Connectivity.Configuration
public import TopComb.ElementaryAbelianIndex.Differentials

/-!
# The action of a group on the space of injective families

Let a group `G` act on a set `ι` and let `V` be a space. Then `G` acts on the configuration space
`F(V, ι)` of the injective families `x : ι → V` by `(g x)(i) = x(g⁻¹ i)`. For `ι = G` with the
action by translations this is the action `(g x)(h) = x(g⁻¹ h)` on the families of points that are
indexed by the elements of the group. The action is a scoped instance.

The representation of `G` on the cohomology of the `G`-space `F(V, ι)` is the restriction of the
representation of the permutations of `ι`. If `G` is a `p`-group that acts transitively on
`ι`, `|ι| = p ^ k`, and `V` is a real vector space of dimension `d ≥ 2`, it is therefore a sum of
representations induced from proper subgroups in the degrees between `0` and
`(d - 1) (p ^ k - p ^ (k - 1))`.

## Main definitions and results

* `tupleAction`: the action of `G` on `F(V, ι)`.
* `cohomologyRepresentation_injTuple`: the comparison of the representations.
* `isProperlyInduced_cohomologyRepresentation`, `isFilteredInduced_cohomologyRepresentation`.
* `pathConnectedSpace_injTuple`: `F(V, ι)` is path connected for `d ≥ 2`.
* `smul_injTuple_eq_iff`, `eq_one_of_smul_injTuple`: the action is free if `G` acts faithfully.

## References

* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456, arXiv:1207.2852, Sections 3 and 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb.ConfigurationCohomology TopComb.JoinBorel

namespace TopComb.ConfigurationIndex

variable {V W ι κ G : Type}

/-! ### The action -/

section Action

variable [Group G] [MulAction G ι]

/-- **The action of `G` on the injective families** `ι → V` for a `G`-set `ι`:
`(g x)(i) = x(g⁻¹ i)`. -/
scoped instance tupleAction : MulAction G (InjTuple V ι) where
  smul g x := ⟨fun i => x.1 (g⁻¹ • i), x.2.comp (MulAction.injective g⁻¹)⟩
  one_smul x := Subtype.ext (funext fun i => congrArg x.1 (by rw [inv_one, one_smul]))
  mul_smul g h x := Subtype.ext (funext fun i => congrArg x.1 (by rw [mul_inv_rev, mul_smul]))

theorem coe_smul_apply (g : G) (x : InjTuple V ι) (i : ι) : (g • x).1 i = x.1 (g⁻¹ • i) := rfl

/-- The action is the composition with a permutation. -/
theorem smul_eq_permuteMap [TopologicalSpace V] (g : G) (x : InjTuple V ι) :
    g • x = permuteMap (MulAction.toPermHom G ι g⁻¹) x := rfl

scoped instance continuousConstSMul_injTuple [TopologicalSpace V] :
    ContinuousConstSMul G (InjTuple V ι) :=
  ⟨fun g => (permuteMap (MulAction.toPermHom G ι g⁻¹)).continuous⟩

scoped instance continuousSMul_injTuple [TopologicalSpace V] [TopologicalSpace G]
    [DiscreteTopology G] : ContinuousSMul G (InjTuple V ι) :=
  ⟨continuous_prod_of_discrete_left.2 fun g => continuous_const_smul g⟩

/-- An element of `G` fixes a family of different points if and only if it operates trivially on
the index set. -/
theorem smul_injTuple_eq_iff {g : G} {x : InjTuple V ι} : g • x = x ↔ ∀ i : ι, g • i = i := by
  refine ⟨fun h i => ?_, fun h => Subtype.ext (funext fun i => ?_)⟩
  · have h₁ := x.2 (congrFun (congrArg Subtype.val h) (g • i))
    rw [inv_smul_smul] at h₁
    exact h₁.symm
  · rw [coe_smul_apply]
    exact congrArg x.1 (inv_smul_eq_iff.2 (h i).symm)

/-- **The action on the configuration space is free** if `G` acts faithfully on the index set. -/
theorem eq_one_of_smul_injTuple [FaithfulSMul G ι] (g : G) (x : InjTuple V ι) (h : g • x = x) :
    g = 1 :=
  eq_of_smul_eq_smul fun i : ι => (smul_injTuple_eq_iff.1 h i).trans (one_smul G i).symm

end Action

/-! ### Change of the vector space and of the index set -/

/-- A homeomorphism `V ≃ₜ W` gives a homeomorphism of the configuration spaces. -/
def injTupleCongr [TopologicalSpace V] [TopologicalSpace W] (e : V ≃ₜ W) :
    InjTuple V ι ≃ₜ InjTuple W ι :=
  (Homeomorph.piCongrRight fun _ : ι => e).subtype fun x => (e.injective.of_comp_iff x).symm

@[simp] theorem injTupleCongr_apply [TopologicalSpace V] [TopologicalSpace W] (e : V ≃ₜ W)
    (x : InjTuple V ι) (i : ι) : (injTupleCongr e x).1 i = e (x.1 i) := rfl

theorem injTupleCongr_smul [Group G] [MulAction G ι] [TopologicalSpace V] [TopologicalSpace W]
    (e : V ≃ₜ W) (g : G) (x : InjTuple V ι) : injTupleCongr e (g • x) = g • injTupleCongr e x :=
  rfl

/-- A `G`-equivariant bijection `f : κ ≃ ι` gives an equivariant homeomorphism `x ↦ x ∘ f`. -/
theorem injTupleReindex_smul [Group G] [MulAction G ι] [MulAction G κ] [TopologicalSpace V]
    (f : κ ≃ ι) (hf : ∀ (g : G) i, f (g • i) = g • f i) (g : G) (x : InjTuple V ι) :
    injTupleReindex f (g • x) = g • injTupleReindex f x :=
  Subtype.ext (funext fun i => congrArg x.1 (hf g⁻¹ i).symm)

/-! ### Real vector spaces -/

section Vector

variable [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}

/-- A real normed space of dimension `d ≥ 1` is homeomorphic to `ℝᵈ` by a linear map. -/
def euclideanCoordinates (hd : 1 ≤ d) (hV : Module.finrank ℝ V = d) :
    V ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  ContinuousLinearEquiv.ofFinrankEq (by rw [hV, finrank_euclideanSpace_fin])

/-- **The configuration space `F(V, ι)` is path connected** for a finite set `ι` and a real vector
space `V` of dimension `d ≥ 2`. -/
theorem pathConnectedSpace_injTuple (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d) (ι : Type)
    [Finite ι] : PathConnectedSpace (InjTuple V ι) := by
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin ι
  have := Arrangement.pathConnectedSpace_compl_arr (fun _ => 0) (Configuration.diag n d) fun p => by
    have := Configuration.finrank_diag_add (d := d) p
    rw [Configuration.finrank_tuple]
    omega
  let e : ↥(Arrangement.arr (fun _ => 0) (Configuration.diag n d))ᶜ ≃ₜ InjTuple V ι :=
    (Configuration.homeomorphCompl n d).symm.trans
      ((injTupleCongr (euclideanCoordinates (by omega) hV).toHomeomorph).symm.trans
        (injTupleReindex f))
  exact e.surjective.pathConnectedSpace e.continuous

end Vector

/-! ### The representation on the cohomology -/

section Representation

variable (R : Type) [CommRing R] [Group G] [MulAction G ι]

/-- **Comparison of the representations**: the representation of `G` on the cohomology of the
`G`-space `F(V, ι)` is the restriction of the representation of the permutations of `ι`. -/
theorem cohomologyRepresentation_injTuple [TopologicalSpace V] (i : ℕ) :
    cohomologyRepresentation G R (InjTuple V ι) i =
      (permuteRep R V ι i).comp (MulAction.toPermHom G ι) := by
  refine MonoidHom.ext fun g => LinearMap.ext fun u => ?_
  have h : TopCat.ofHom (⟨fun x : InjTuple V ι => g⁻¹ • x, continuous_const_smul g⁻¹⟩ :
      C(InjTuple V ι, InjTuple V ι)) = TopCat.ofHom (permuteMap (MulAction.toPermHom G ι g)) :=
    TopCat.ext fun x => Subtype.ext (funext fun j => congrArg x.1 (by rw [inv_inv]; rfl))
  rw [cohomologyRepresentation_apply, h]
  rfl

variable [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}

/-- **The cohomology of the `G`-space `F(V, ι)` is induced from proper subgroups in low degrees.**
Let a finite `p`-group `G` act transitively on a set `ι` with `p ^ k` elements, for instance
`G = (ℤ/p)^k` by translations on itself, and let `V` be a real vector space of dimension `d ≥ 2`.
For `0 < i < (d - 1) (p ^ k - p ^ (k - 1))` the representation of `G` on `Hⁱ(F(V, ι); R)` is a
direct sum of representations induced from proper subgroups. -/
theorem isProperlyInduced_cohomologyRepresentation [Finite ι] [Finite G] {p k : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) [MulAction.IsPretransitive G ι] (hι : Nat.card ι = p ^ k) (hd : 2 ≤ d)
    (hV : Module.finrank ℝ V = d) {i : ℕ} (hi : 0 < i)
    (hi' : i < (d - 1) * (p ^ k - p ^ (k - 1))) :
    IsProperlyInduced (cohomologyRepresentation G R (InjTuple V ι) i) := by
  rw [cohomologyRepresentation_injTuple]
  exact isProperlyInduced_permuteRep R hG hι hd hV hi hi'

/-- The representation of `G` on `Hⁱ(F(V, ι); R)` is filtered induced for
`0 < i < (d - 1) (p ^ k - p ^ (k - 1))`. This is the hypothesis of the results on the Leray–Serre
spectral sequence in `TopComb.ElementaryAbelianIndex.Dold`. -/
theorem isFilteredInduced_cohomologyRepresentation [Finite ι] [Finite G] {p k : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) [MulAction.IsPretransitive G ι] (hι : Nat.card ι = p ^ k) (hd : 2 ≤ d)
    (hV : Module.finrank ℝ V = d) {i : ℕ} (hi : 0 < i)
    (hi' : i < (d - 1) * (p ^ k - p ^ (k - 1))) :
    IsFilteredInduced (cohomologyRepresentation G R (InjTuple V ι) i) :=
  (isProperlyInduced_cohomologyRepresentation R hG hι hd hV hi hi').isFilteredInduced

end Representation

end TopComb.ConfigurationIndex
