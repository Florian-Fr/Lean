module

public import TopComb.GCW.CellularComparison.Cohomology

/-!
# Equivariant cellular cohomology with coefficients in permutation modules and trivial modules

Let `(X, A)` be a relative `G`-complex of a discrete group, and let `𝔥ⁿ(X, A; M)` be the cohomology
of the equivariant cellular cochains `Hom_G(C_*(X, A), M)`.

* `RelGCWComplex.cellularCohomologyPermutationIso`: for a finite group `G` and a module `N` over a
  commutative ring `R`, `𝔥ⁿ(X, A; N[G]) ≅ Hⁿ(X, A; N)`, where `N[G] = G →₀ N` is the permutation
  module (`permutationRep`).
* `RelGCWComplex.cellularCohomologyTrivialIso`: for a module `N` with trivial action,
  `𝔥ⁿ(X, A; N) ≅ Hⁿ(X/G, A/G; N)`.

The groups on the right are relative singular cohomology groups. This is II (9.7) of T. tom Dieck,
*Transformation Groups*, p. 164. The action need not be free.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology MulAction

universe u

namespace TopComb

section Algebra

variable (R G : Type u) [CommRing R] [Group G] (N : Type u) [AddCommGroup N] [Module R N]

/-- The permutation module `N[G] = G →₀ N`, with `(g a)(h) = a(g⁻¹ h)`. -/
def permutationRep : Rep R G :=
  Rep.of (X := G →₀ N)
    { toFun := fun g => Finsupp.lmapDomain N R (g * ·)
      map_one' := LinearMap.ext fun a => by
        change Finsupp.mapDomain (1 * ·) a = a
        simp only [one_mul]
        exact Finsupp.mapDomain_id
      map_mul' := fun g h => LinearMap.ext fun a => by
        change Finsupp.mapDomain (g * h * ·) a =
          Finsupp.mapDomain (g * ·) (Finsupp.mapDomain (h * ·) a)
        rw [← Finsupp.mapDomain_comp]
        exact congrArg (Finsupp.mapDomain · a) (funext fun x => mul_assoc g h x) }

theorem permutationRep_ρ (g : G) :
    (permutationRep R G N).ρ g = Finsupp.lmapDomain N R (g * ·) :=
  rfl

variable {G N} in
omit [Module R N] in
theorem mapDomain_mul_left_apply (g h : G) (a : G →₀ N) :
    Finsupp.mapDomain (g * ·) a h = a (g⁻¹ * h) := by
  have hh : h = g * (g⁻¹ * h) := by rw [mul_inv_cancel_left]
  conv_lhs => rw [hh]
  exact Finsupp.mapDomain_apply_of_injective (mul_right_injective g) a _

variable {R G} [Finite G]

/-- The equivariant map `v ↦ Σ_h ψ(h⁻¹ v) h`. -/
def permutationRepLift (V : Rep R G) (ψ : V →ₗ[R] N) : V ⟶ permutationRep R G N :=
  Rep.ofHom
    { toLinearMap := (Finsupp.linearEquivFunOnFinite R N G).symm.toLinearMap ∘ₗ
        LinearMap.pi fun h => ψ ∘ₗ V.ρ h⁻¹
      isIntertwining' := fun g => LinearMap.ext fun v => Finsupp.ext fun h => by
        refine Eq.trans ?_ (mapDomain_mul_left_apply g h _).symm
        change ψ (V.ρ h⁻¹ (V.ρ g v)) = ψ (V.ρ (g⁻¹ * h)⁻¹ v)
        rw [mul_inv_rev, inv_inv, map_mul]
        rfl }

/-- **`Hom_G(V, N[G]) ≅ Hom(V, N)`** for a finite group `G`: an equivariant map corresponds to its
coefficient at `1`. -/
def permutationRepHomEquiv (V : Rep R G) :
    (V ⟶ permutationRep R G N) ≃ₗ[R] (ModuleCat.of R V ⟶ ModuleCat.of R N) where
  toFun φ := ModuleCat.ofHom ((Finsupp.lapply (1 : G) : (G →₀ N) →ₗ[R] N) ∘ₗ φ.hom.toLinearMap)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := permutationRepLift N V ψ.hom
  left_inv φ := by
    refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
      (LinearMap.ext fun v => Finsupp.ext fun h => ?_))
    have h1 := LinearMap.congr_fun (φ.hom.isIntertwining' h⁻¹) v
    refine (congrArg (fun a : G →₀ N => a 1) h1).trans ?_
    refine (mapDomain_mul_left_apply h⁻¹ 1 _).trans ?_
    rw [inv_inv, mul_one]
  right_inv ψ := ModuleCat.hom_ext (LinearMap.ext fun v => by
    change ψ.hom (V.ρ (1 : G)⁻¹ v) = ψ.hom v
    rw [inv_one, map_one]
    rfl)

/-- `Hom_G(L, N[G]) ≅ Hom(L, N)` for a chain complex `L` of representations. -/
def linearYonedaPermutationIso (L : ChainComplex (Rep R G) ℕ) :
    L.linearYonedaObj R (permutationRep R G N) ≅
      ChainComplex.linearYonedaObj
        (((forget₂ (Rep R G) (ModuleCat R)).mapHomologicalComplex _).obj L) R (ModuleCat.of R N) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (permutationRepHomEquiv N (L.X n)).toModuleIso) fun _ _ _ => rfl

end Algebra

namespace RelGCWComplex

section Permutation

variable {G X : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{u, u} G C D) (R : Type u) [CommRing R]
  (N : Type u) [AddCommGroup N] [Module R N]

/-- Equivariant cochains with values in `N[G]` are the cellular cochains with values in `N` of the
underlying relative CW complex. -/
def cellularCochainsPermutationIso [Finite G] :
    letI := K.toRelCWComplex
    K.cellularCochains R (permutationRep R G N) ≅
      (TauCeti.cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R (ModuleCat.of R N) :=
  letI := K.toRelCWComplex
  linearYonedaPermutationIso N (K.cellularChains R) ≪≫
    (TauCeti.ChainComplex.linearYonedaFunctor R (ModuleCat.of R N)).mapIso
      (K.cellularChainsForgetIso R).symm.op

/-- **`𝔥ⁿ(X, A; N[G]) ≅ Hⁿ(X, A; N)`** for a finite group `G`, a relative `G`-complex `(X, A)` and a
module `N` over a commutative ring. -/
def cellularCohomologyPermutationIso [Finite G] (n : ℕ) :
    K.cellularCohomology R (permutationRep R G N) n ≅
      (TopPair.ofInclusion (X := TopCat.of X) K.base_subset).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R N) n :=
  letI := K.toRelCWComplex
  HomologicalComplex.homologyMapIso (K.cellularCochainsPermutationIso R N) n ≪≫
    cellularSingularCohomologyIso C R (ModuleCat.of R N) n

end Permutation

section Trivial

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{0, 0} G C D) [T2Space (orbitRel.Quotient G X)]
  (R : Type) [CommRing R] (N : Type) [AddCommGroup N] [Module R N]

/-- **`𝔥ⁿ(X, A; N) ≅ Hⁿ(X/G, A/G; N)`** for a relative `G`-complex `(X, A)` of a discrete group with
Hausdorff orbit space and a module `N` with trivial action. -/
def cellularCohomologyTrivialIso (n : ℕ) :
    K.cellularCohomology R (Rep.trivial R G N) n ≅
      (TopPair.ofInclusion (X := TopCat.of (orbitRel.Quotient G X))
        (Set.image_mono (f := OrbitProjection.full G) K.base_subset)).singularCohomology
          (ModuleCat.of R R) R (ModuleCat.of R N) n :=
  letI := K.orbitRelCWComplex rfl rfl
  (HomologicalComplex.homologyMapIso (K.cellularCochainsTrivialIso rfl rfl R N) n).symm ≪≫
    cellularSingularCohomologyIso (OrbitProjection.full G '' C) R (ModuleCat.of R N) n

end Trivial

end RelGCWComplex

end TopComb
