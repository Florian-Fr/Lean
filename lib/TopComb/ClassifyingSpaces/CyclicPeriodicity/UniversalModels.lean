module

public import TopComb.ClassifyingSpaces.CyclicPeriodicity.ScalarSpheres
public import TopComb.ClassifyingSpaces.Circle.RootsModel

/-!
# Contractible numerable principal spaces are models of the universal space

Milnor's join `EG` is a contractible numerable principal `G`-space. Every other contractible
numerable principal `G`-space `X` is `G`-homotopy equivalent to `EG`: both are `G`-homotopy
equivalent to `EG × X`. In particular the infinite sphere `S^∞`, the direct limit of the spheres
`S(ℂⁿ)`, is a model of `EG` for `G = S¹` and for the groups `G = μ_m` of roots of unity.

## References

* T. tom Dieck, *Transformation Groups*, I.8 and III.(2.7), Exercise 2.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti

namespace TopComb

namespace MilnorJoin

section Compose

variable {G X Y Z : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction G Y] [MulAction G Z]

/-- An equivariant homotopy stays equivariant after composition with an equivariant map. -/
theorem homotopicWith_postcomp {a b : C(X, Y)}
    (h : a.HomotopicWith b fun p ↦ ∀ (g : G) x, p (g • x) = g • p x) {u : C(Y, Z)}
    (hu : ∀ (g : G) y, u (g • y) = g • u y) :
    (u.comp a).HomotopicWith (u.comp b) fun p ↦ ∀ (g : G) x, p (g • x) = g • p x := by
  obtain ⟨H⟩ := h
  exact ⟨⟨(ContinuousMap.Homotopy.refl u).comp H.toHomotopy, fun t g x ↦
    (congrArg u (H.prop' t g x)).trans (hu g _)⟩⟩

/-- An equivariant homotopy stays equivariant after precomposition with an equivariant map. -/
theorem homotopicWith_precomp {a b : C(Y, Z)}
    (h : a.HomotopicWith b fun p ↦ ∀ (g : G) x, p (g • x) = g • p x) {u : C(X, Y)}
    (hu : ∀ (g : G) y, u (g • y) = g • u y) :
    (a.comp u).HomotopicWith (b.comp u) fun p ↦ ∀ (g : G) x, p (g • x) = g • p x := by
  obtain ⟨H⟩ := h
  refine ⟨⟨H.toHomotopy.comp (ContinuousMap.Homotopy.refl u), fun t g x ↦ ?_⟩⟩
  change H (t, u (g • x)) = g • H (t, u x)
  rw [hu]
  exact H.prop' t g _

/-- The composite of two equivariant homotopy equivalences is one. -/
theorem IsEquivariantHomotopyEquiv.trans {f : C(X, Y)} {f' : C(Y, Z)}
    (h : IsEquivariantHomotopyEquiv G f) (h' : IsEquivariantHomotopyEquiv G f') :
    IsEquivariantHomotopyEquiv G (f'.comp f) := by
  obtain ⟨hf, u, hu, h₁, h₂⟩ := h
  obtain ⟨hf', u', hu', h₁', h₂'⟩ := h'
  have hg : ∀ (g : G) x, (f'.comp f) (g • x) = g • (f'.comp f) x := fun g x ↦ by
    simp only [ContinuousMap.comp_apply, hf, hf']
  have hv : ∀ (g : G) x, (u.comp u') (g • x) = g • (u.comp u') x := fun g x ↦ by
    simp only [ContinuousMap.comp_apply, hu, hu']
  exact ⟨hg, u.comp u', hv,
    (homotopicWith_postcomp (homotopicWith_precomp h₁' hf) hu).trans h₁,
    (homotopicWith_postcomp (homotopicWith_precomp h₂ hu') hf').trans h₂'⟩

/-- An equivariant homotopy equivalence has an inverse that is one as well. -/
theorem IsEquivariantHomotopyEquiv.exists_symm {f : C(X, Y)} (h : IsEquivariantHomotopyEquiv G f) :
    ∃ u : C(Y, X), IsEquivariantHomotopyEquiv G u := by
  obtain ⟨hf, u, hu, h₁, h₂⟩ := h
  exact ⟨u, hu, f, hf, h₂, h₁⟩

end Compose

section Contractible

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- **Uniqueness of the universal space**: a contractible numerable principal `G`-space is
`G`-homotopy equivalent to Milnor's join `EG`. -/
theorem exists_isEquivariantHomotopyEquiv_of_contractible [ContractibleSpace X]
    (hX : IsNumerablePrincipal G X) :
    ∃ f : C(X, MilnorJoin G), IsEquivariantHomotopyEquiv G f := by
  obtain ⟨s, hs⟩ := (snd_equiv hX).exists_symm
  let _ : MulAction G PUnit.{1} :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  have : ContinuousSMul G PUnit.{1} := ⟨continuous_const⟩
  obtain ⟨e⟩ := ContractibleSpace.hequiv X PUnit.{1}
  have h₁ := prod_equiv (G := G) e fun _ _ ↦ rfl
  have h₂ : IsEquivariantHomotopyEquiv G (ContinuousMap.fst : C(MilnorJoin G × PUnit.{1}, _)) :=
    ⟨fun _ _ ↦ rfl, (ContinuousMap.id _).prodMk (ContinuousMap.const _ PUnit.unit),
      fun _ _ ↦ rfl, .refl _ fun _ _ ↦ rfl, .refl _ fun _ _ ↦ rfl⟩
  exact ⟨_, hs.trans (h₁.trans h₂)⟩

end Contractible

end MilnorJoin

namespace InfiniteScalarSphere

/-- `S^∞` is a numerable principal circle space. -/
theorem isNumerablePrincipal : MilnorJoin.IsNumerablePrincipal Circle InfiniteScalarSphere :=
  ⟨toJoin, toJoin_smul⟩

/-- `S^∞` is a numerable principal `μ_m`-space for the group `μ_m` of the `m`-th roots of unity,
`m ≥ 1`. -/
theorem isNumerablePrincipal_circleRoots {m : ℕ} (hm : m ≠ 0) :
    MilnorJoin.IsNumerablePrincipal (circleRoots m) InfiniteScalarSphere :=
  (CircleNumeration.nonempty isNumerablePrincipal).some.isNumerablePrincipal_roots hm

/-- **`S^∞` is a model of `Eμ_m`**: the direct limit of the spheres `S(ℂⁿ)` is `μ_m`-homotopy
equivalent to Milnor's join `Eμ_m`. -/
theorem exists_equiv_join {m : ℕ} (hm : m ≠ 0) :
    ∃ f : C(InfiniteScalarSphere, MilnorJoin (circleRoots m)),
      MilnorJoin.IsEquivariantHomotopyEquiv (circleRoots m) f :=
  MilnorJoin.exists_isEquivariantHomotopyEquiv_of_contractible
    (isNumerablePrincipal_circleRoots hm)

end InfiniteScalarSphere

end TopComb
