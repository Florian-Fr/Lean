module

public import TauCeti.Algebra.Homology.LinearYoneda
public import TauCeti.AlgebraicTopology.Cellular.Comparison
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TopComb.GCW.CellularChains
public import TopComb.Smith.CohomologyRank

/-!
# Equivariant cellular cohomology with coefficients in the group ring

Let `G` be a finite group and let `(X, A)` be a relative `G`-complex with equivariant cellular
cochains `C^n_G(X, A; M) = Hom_G(Cₙ(X, A), M)`. For the group ring `M = R[G]` the equivariant
cochains are the cochains of the underlying relative CW complex: a homomorphism `Cₙ → R[G]` of
representations is determined by its coefficient at `1`, an arbitrary linear form on `Cₙ`. For a
field `K` it follows that

`𝔥ⁿ_G(X, A; K[G]) ≅ Hⁿ(X, A; K)`

(T. tom Dieck, *Transformation Groups*, III (6.8)).

* `homLeftRegularEquiv`: `Hom_G(V, R[G]) ≅ Hom_R(V, R)` for a representation `V` of `G`;
* `linearYonedaLeftRegularIso`: the same for complexes of representations;
* `RelGCWComplex.cellularChainsForgetIso`: the complex of `R`-modules underlying the equivariant
  cellular chains is the cellular chain complex;
* `RelGCWComplex.cellularCohomologyLeftRegularEquiv`: the isomorphism with singular cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology

universe u

namespace TopComb

section Algebra

variable {R G : Type u} [CommRing R] [Group G] [Finite G]

/-- The coefficient at `1` of the elements of `R[G]`. -/
def coeffOne (R G : Type u) [CommRing R] [Group G] : MonoidAlgebra R G →ₗ[R] R :=
  Finsupp.lapply 1 ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

omit [Finite G] in
theorem coeffOne_apply (x : MonoidAlgebra R G) : coeffOne R G x = x.coeff 1 := rfl

/-- The homomorphism `V → R[G]`, `v ↦ ∑_g ψ(g⁻¹ v) g`, of representations of a finite group `G`
given by a linear form `ψ` on `V`. -/
def ofLinearForm (V : Rep R G) (ψ : V →ₗ[R] R) : V ⟶ Rep.leftRegular R G :=
  letI := Fintype.ofFinite G
  Rep.ofHom ⟨∑ g : G, MonoidAlgebra.lsingle g ∘ₗ ψ ∘ₗ V.ρ g⁻¹, fun h => by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
    rw [Equiv.coe_mulLeft, MonoidAlgebra.lsingle_apply, MonoidAlgebra.lsingle_apply,
      Representation.ofMulAction_single, smul_eq_mul, mul_inv_cancel_left, mul_inv_rev, inv_inv,
      map_mul, mul_apply_eq_comp]⟩

theorem coeff_ofLinearForm (V : Rep R G) (ψ : V →ₗ[R] R) (v : V) (g : G) :
    ((ofLinearForm V ψ).hom v).coeff g = ψ (V.ρ g⁻¹ v) := by
  let := Fintype.ofFinite G
  change ((∑ g : G, MonoidAlgebra.lsingle g ∘ₗ ψ ∘ₗ V.ρ g⁻¹ : V →ₗ[R] MonoidAlgebra R G) v).coeff g
    = _
  classical
  simp [LinearMap.sum_apply, Finsupp.single_apply]

/-- **`Hom_G(V, R[G]) ≅ Hom_R(V, R)`** for a representation `V` of a finite group `G`: a
homomorphism of representations corresponds to its coefficient at `1`. -/
def homLeftRegularEquiv (V : Rep R G) :
    (V ⟶ Rep.leftRegular R G) ≃ₗ[R] (ModuleCat.of R V ⟶ ModuleCat.of R R) where
  toFun φ := ModuleCat.ofHom (coeffOne R G ∘ₗ φ.hom.toLinearMap)
  map_add' _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => map_add (coeffOne R G) _ _)
  map_smul' r _ := ModuleCat.hom_ext (LinearMap.ext fun _ => map_smul (coeffOne R G) r _)
  invFun ψ := ofLinearForm V ψ.hom
  left_inv φ := by
    refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
      (LinearMap.ext fun v => MonoidAlgebra.ext (Finsupp.ext fun g => ?_)))
    refine (coeff_ofLinearForm V _ v g).trans ?_
    have h := LinearMap.congr_fun (φ.hom.isIntertwining' g⁻¹) v
    refine (congrArg (coeffOne R G) h).trans ?_
    refine (Representation.coeff_ofMulAction g⁻¹ _ 1).trans ?_
    rw [inv_inv, smul_eq_mul, mul_one]
  right_inv ψ := ModuleCat.hom_ext (LinearMap.ext fun v => by
    refine (coeff_ofLinearForm V ψ.hom v 1).trans ?_
    rw [inv_one, map_one]
    rfl)

/-- **`Hom_G(L, R[G]) ≅ Hom_R(L, R)`** for a chain complex `L` of representations of a finite
group `G`. -/
def linearYonedaLeftRegularIso (L : ChainComplex (Rep R G) ℕ) :
    L.linearYonedaObj R (Rep.leftRegular R G) ≅
      ChainComplex.linearYonedaObj
        (((forget₂ (Rep R G) (ModuleCat R)).mapHomologicalComplex _).obj L) R (ModuleCat.of R R) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (homLeftRegularEquiv (L.X n)).toModuleIso)
    fun _ _ _ => rfl

end Algebra

/-- **Cellular and singular cohomology**: for a relative CW complex `(C, D)` and a field
`k`, the cohomology of the cochain complex `Hom_k(Cₙ(C, D), k)` is the relative singular cohomology
`Hⁿ(C, D; k)`. -/
def cellularSingularCohomologyEquiv {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X}
    (C : Set X) [RelCWComplex C D] (k : Type u) [Field k] (n : ℕ) :
    ((TauCeti.cellularChainComplex C (ModuleCat.of k k)).linearYonedaObj k
      (ModuleCat.of k k)).homology n ≃ₗ[k]
        (TopPair.ofInclusion (X := TopCat.of X)
          (RelCWComplex.base_subset_complex (C := C) (D := D))).singularCohomology
            (ModuleCat.of k k) k (ModuleCat.of k k) n :=
  have : Injective (ModuleCat.of k k) :=
    have := Smith.module_injective_of_field k k
    Module.injective_object_of_injective_module k k
  ((TauCeti.ChainComplex.kroneckerEquiv k _ (ModuleCat.of k k) n).trans
    ((Linear.homCongr k (TauCeti.cellularSingularHomologyIso C (ModuleCat.of k k) n)
      (Iso.refl _)).trans
        (TauCeti.ChainComplex.kroneckerEquiv k _ (ModuleCat.of k k) n).symm)).trans
  (eqToIso (congrArg (fun P : TopPair => P.singularCohomology (ModuleCat.of k k) k
    (ModuleCat.of k k) n) (TauCeti.complexBasePair_eq_ofInclusion C))).toLinearEquiv

namespace RelGCWComplex

variable {G X : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{u, u} G C D)

/-- The complex of `R`-modules underlying the equivariant cellular chains of a relative
`G`-complex is the cellular chain complex of the underlying relative CW complex. -/
def cellularChainsForgetIso (R : Type u) [CommRing R] :
    letI := K.toRelCWComplex
    ((forget₂ (Rep R G) (ModuleCat R)).mapHomologicalComplex _).obj (K.cellularChains R) ≅
      TauCeti.cellularChainComplex C (ModuleCat.of R R) :=
  letI := K.toRelCWComplex
  HomologicalComplex.Hom.isoOfComponents
    (fun n => eqToIso (TauCeti.cellularChainComplex_X C (ModuleCat.of R R) n).symm) fun i j h => by
      obtain rfl : j + 1 = i := h
      have hd : (forget₂ (Rep R G) (ModuleCat R)).map ((K.cellularChains R).d (j + 1) j) =
          TauCeti.cellularDifferential C (ModuleCat.of R R) j :=
        ModuleCat.hom_ext (K.cellularChains_d_hom R j)
      change eqToHom (TauCeti.cellularChainComplex_X C (ModuleCat.of R R) (j + 1)).symm ≫ _ =
        (forget₂ (Rep R G) (ModuleCat R)).map ((K.cellularChains R).d (j + 1) j) ≫
          eqToHom (TauCeti.cellularChainComplex_X C (ModuleCat.of R R) j).symm
      rw [hd, TauCeti.cellularChainComplex_d, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rfl

/-- **Equivariant cochains with coefficients in the group ring**: for a finite group `G`,
`Hom_G(Cₙ(X, A), R[G])` is the complex of the cellular cochains `Hom_R(Cₙ(X, A), R)` of the
underlying relative CW complex. -/
def cellularCochainsLeftRegularIso [Finite G] (R : Type u) [CommRing R] :
    letI := K.toRelCWComplex
    K.cellularCochains R (Rep.leftRegular R G) ≅
      (TauCeti.cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R (ModuleCat.of R R) :=
  letI := K.toRelCWComplex
  linearYonedaLeftRegularIso (K.cellularChains R) ≪≫
    (TauCeti.ChainComplex.linearYonedaFunctor R (ModuleCat.of R R)).mapIso
      (K.cellularChainsForgetIso R).symm.op

/-- **`𝔥ⁿ_G(X, A; K[G]) ≅ Hⁿ(X, A; K)`** (T. tom Dieck, *Transformation Groups*, III (6.8)) for a
finite group `G`, a relative `G`-complex `(X, A)` and a field `K`. The right-hand side is the
relative singular cohomology of the pair of the complex and its base. -/
def cellularCohomologyLeftRegularEquiv [Finite G] (k : Type u) [Field k] (n : ℕ) :
    K.cellularCohomology k (Rep.leftRegular k G) n ≃ₗ[k]
      (TopPair.ofInclusion (X := TopCat.of X) K.base_subset).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k k) n :=
  letI := K.toRelCWComplex
  (HomologicalComplex.homologyMapIso (K.cellularCochainsLeftRegularIso k) n).toLinearEquiv.trans
    (cellularSingularCohomologyEquiv C k n)

end RelGCWComplex

end TopComb
