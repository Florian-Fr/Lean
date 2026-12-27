module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import TopComb.ConfigurationIndex.ChangeOfGroup
public import TopComb.ConfigurationIndex.TupleAction

/-!
# Automorphisms of the group and the index of the regular configuration space

Let `G` be a group that acts on the configuration space `F(V, G)` of the injective families
`x : G → V` by `(g x)(h) = x(g⁻¹ h)`. For an automorphism `φ` of `G` the map `x ↦ x ∘ φ⁻¹` is a
homeomorphism of `F(V, G)` with `f(g x) = φ(g) f(x)`. Hence the Fadell–Husseini index and all partial
indices of `F(V, G)` are invariant under the action of the automorphisms of `G` on the cohomology
ring `H^*(BG; k)`.

For `G = (ℤ/p)^k` the automorphisms are the invertible matrices over `ℤ/p`, and the index of
`F(ℝᵈ, p ^ k)` is invariant under `GL_k(ℤ/p)`.

* `injTupleAut_smul`: the homeomorphism `x ↦ x ∘ φ⁻¹` is `φ`-equivariant;
* `indexIdeal_injTuple_comap_aut`, `partialIndexIdeal_injTuple_comap_aut`: the invariance under the
  automorphisms;
* `matrixAut`, `bijective_matrixAut`: the automorphisms of `(ℤ/p)^k`;
* `indexIdeal_injTuple_comap_matrixAut`, `partialIndexIdeal_injTuple_comap_matrixAut`: the
  invariance under `GL_k(ℤ/p)`.

References: P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration
spaces*, J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 7.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology TopComb.ConfigurationCohomology

namespace TopComb.ConfigurationIndex

section Aut

variable {G V : Type} [Group G] [TopologicalSpace V]

/-- **The operation of the automorphisms of `G` on `F(V, G)`**: for `φ ∈ Aut(G)` the homeomorphism
`f(x) = x ∘ φ⁻¹` satisfies `f(g x) = φ(g) f(x)`. -/
theorem injTupleAut_smul (φ : MulAut G) (g : G) (x : InjTuple V G) :
    injTupleReindex (φ.symm : G ≃ G) (g • x) = φ g • injTupleReindex (φ.symm : G ≃ G) x :=
  Subtype.ext (funext fun h => congrArg x.1 (by
    change g⁻¹ * φ.symm h = φ.symm ((φ g)⁻¹ * h)
    rw [map_mul, map_inv, φ.symm_apply_apply]))

variable (V) in
/-- **The index of `F(V, G)` is invariant under the automorphisms of `G`** (P. V. M. Blagojević,
W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*, J. Topology 8 (2015),
Section 7.1): for every group `G`, every space `V`, every commutative ring `k` and every
automorphism `φ` of `G` the preimage of the index under `(Bφ)^*` is the index. -/
theorem indexIdeal_injTuple_comap_aut (k : Type) [CommRing k] (φ : MulAut G) :
    (indexIdeal k G (InjTuple V G)).comap (cohomologyRingMap (K := k)
      (TopCat.ofHom (MulEquiv.toMonoidHom φ).classifyingSpaceMap)) =
        indexIdeal k G (InjTuple V G) :=
  indexIdeal_comap_eq φ
    ⟨injTupleReindex (φ.symm : G ≃ G), (injTupleReindex _).continuous⟩ (injTupleAut_smul φ)
    ⟨injTupleReindex (φ : G ≃ G), (injTupleReindex _).continuous⟩ (injTupleAut_smul φ.symm)

/-- An automorphism of a discrete group as an isomorphism of topological groups. -/
def discreteAut [TopologicalSpace G] [DiscreteTopology G] (φ : MulAut G) : G ≃ₜ* G :=
  { φ with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

variable (V) in
/-- **The partial indices of `F(V, G)` are invariant under the automorphisms of `G`** (P. V. M.
Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*, J. Topology 8
(2015), Section 7.1): for every discrete group `G`, every space `V`, every commutative ring `k`,
every automorphism `φ` of `G` and every `r` the preimage of `Index^r(F(V, G))` under `(Bφ)^*` is
`Index^r(F(V, G))`. -/
theorem partialIndexIdeal_injTuple_comap_aut [TopologicalSpace G] [DiscreteTopology G] (k : Type)
    [CommRing k] (φ : MulAut G) (r : ℕ) :
    (partialIndexIdeal k G (InjTuple V G) r).comap (cohomologyRingMap (K := k)
      (TopCat.ofHom (classifyingMap (discreteAut φ : G →ₜ* G)))) =
        partialIndexIdeal k G (InjTuple V G) r :=
  partialIndexIdeal_comap_eq (discreteAut φ)
    ⟨injTupleReindex (φ.symm : G ≃ G), (injTupleReindex _).continuous⟩ (injTupleAut_smul φ)
    ⟨injTupleReindex (φ : G ≃ G), (injTupleReindex _).continuous⟩ (injTupleAut_smul φ.symm) r

end Aut

/-! ### The group `(ℤ/p)^k` -/

section Matrix

variable {p k : ℕ}

/-- The automorphism of `(ℤ/p)^k` given by an invertible matrix over `ℤ/p`. -/
def matrixAut (A : GL (Fin k) (ZMod p)) : MulAut (Multiplicative (Fin k → ZMod p)) :=
  AddEquiv.toMultiplicative (LinearMap.GeneralLinearGroup.toLinearEquiv
    (Matrix.GeneralLinearGroup.toLin A)).toAddEquiv

/-- The automorphism of `(ℤ/p)^k` given by a matrix `A` is `v ↦ A v`. -/
theorem matrixAut_apply (A : GL (Fin k) (ZMod p)) (v : Fin k → ZMod p) :
    matrixAut A (Multiplicative.ofAdd v) = Multiplicative.ofAdd (A.1.mulVec v) := rfl

/-- The product of matrices corresponds to the composition of automorphisms. -/
theorem matrixAut_mul (A B : GL (Fin k) (ZMod p)) :
    matrixAut (A * B) = matrixAut A * matrixAut B :=
  MulEquiv.ext fun v => congrArg Multiplicative.ofAdd
    (Matrix.mulVec_mulVec v.toAdd A.1 B.1).symm

/-- **The automorphisms of `(ℤ/p)^k` are the invertible matrices over `ℤ/p`.** -/
theorem bijective_matrixAut : Function.Bijective (matrixAut (p := p) (k := k)) := by
  refine ⟨fun A B h => ?_, fun φ => ?_⟩
  · refine Units.ext (Matrix.mulVec_injective (funext fun v => ?_))
    exact Multiplicative.ofAdd.injective (DFunLike.congr_fun h (Multiplicative.ofAdd v))
  · let e : (Fin k → ZMod p) ≃+ (Fin k → ZMod p) := AddEquiv.toMultiplicative.symm φ
    let l : (Fin k → ZMod p) ≃ₗ[ZMod p] (Fin k → ZMod p) :=
      { e with map_smul' := fun c v => ZMod.map_smul e.toAddMonoidHom c v }
    refine ⟨Matrix.GeneralLinearGroup.toLin.symm
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv _ _).symm l), MulEquiv.ext fun v => ?_⟩
    have h : LinearMap.GeneralLinearGroup.toLinearEquiv (Matrix.GeneralLinearGroup.toLin
        (Matrix.GeneralLinearGroup.toLin.symm
          ((LinearMap.GeneralLinearGroup.generalLinearEquiv _ _).symm l))) = l := by
      rw [MulEquiv.apply_symm_apply]
      exact (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _).apply_symm_apply l
    exact congrArg Multiplicative.ofAdd (LinearEquiv.congr_fun h v.toAdd)

variable (V : Type) [TopologicalSpace V]

/-- **The index of `F(V, (ℤ/p)^k)` is invariant under `GL_k(ℤ/p)`**; for `V = ℝᵈ` this is the
configuration space `F(ℝᵈ, p ^ k)`. -/
theorem indexIdeal_injTuple_comap_matrixAut (R : Type) [CommRing R] (A : GL (Fin k) (ZMod p)) :
    (indexIdeal R (Multiplicative (Fin k → ZMod p))
        (InjTuple V (Multiplicative (Fin k → ZMod p)))).comap (cohomologyRingMap (K := R)
      (TopCat.ofHom (MulEquiv.toMonoidHom (matrixAut A)).classifyingSpaceMap)) =
        indexIdeal R (Multiplicative (Fin k → ZMod p))
          (InjTuple V (Multiplicative (Fin k → ZMod p))) :=
  indexIdeal_injTuple_comap_aut V R (matrixAut A)

/-- **The partial indices of `F(V, (ℤ/p)^k)` are invariant under `GL_k(ℤ/p)`.** -/
theorem partialIndexIdeal_injTuple_comap_matrixAut
    [TopologicalSpace (Multiplicative (Fin k → ZMod p))]
    [DiscreteTopology (Multiplicative (Fin k → ZMod p))] (R : Type) [CommRing R]
    (A : GL (Fin k) (ZMod p)) (r : ℕ) :
    (partialIndexIdeal R (Multiplicative (Fin k → ZMod p))
        (InjTuple V (Multiplicative (Fin k → ZMod p))) r).comap (cohomologyRingMap (K := R)
      (TopCat.ofHom (classifyingMap (discreteAut (matrixAut A) :
        Multiplicative (Fin k → ZMod p) →ₜ* Multiplicative (Fin k → ZMod p))))) =
        partialIndexIdeal R (Multiplicative (Fin k → ZMod p))
          (InjTuple V (Multiplicative (Fin k → ZMod p))) r :=
  partialIndexIdeal_injTuple_comap_aut V R (matrixAut A) r

end Matrix

end TopComb.ConfigurationIndex
