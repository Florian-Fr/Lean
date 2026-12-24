module

public import TopComb.TransformationGroups.OrbitSpaceContractible.OrbitCells
public import TopComb.TransformationGroups.OrbitSpaceContractible.RegularCoefficients

/-!
# Equivariant cellular cohomology with trivial coefficients

Let `(X, A)` be a relative `G`-complex of a discrete group `G` with Hausdorff orbit space, and let
`M` be a module with trivial action. The orbit pair `(X/G, A/G)` is a relative CW complex with one
cell for each equivariant cell (`RelGCWComplex.orbitRelCWComplex`), and the projection maps the
basis of the cellular chains given by the ordinary cells onto the basis given by the equivariant
cells. Hence an equivariant cochain with values in `M` is a cochain of `(X/G, A/G)`, and for a
field `K`

`𝔥ⁿ_G(X, A; K) ≅ Hⁿ(X/G, A/G; K)`

(T. tom Dieck, *Transformation Groups*, III (6.9), where the action on `X ∖ A` is free; freeness is
not used).

* `precompTrivial_bijective`: for a representation `V` with a basis permuted by `G`, the maps
  `V → M` of representations are the linear maps `W → M`, where `W` is free on the orbits;
* `RelGCWComplex.cellularCochainsTrivialIso`: the isomorphism of cochain complexes;
* `RelGCWComplex.cellularCohomologyTrivialEquiv`: the isomorphism with singular cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology MulAction

namespace TopComb

section Algebra

universe u

variable {R G : Type u} [CommRing R] [Group G]

/-- Composition with a linear map `p : V → W` that is constant on the orbits of `G`, from the linear
maps `W → M` to the homomorphisms of representations `V → M`, for a module `M` with trivial
action. -/
def precompTrivial (V : Rep R G) {W : ModuleCat.{u} R} (p : V →ₗ[R] W)
    (hp : ∀ g v, p (V.ρ g v) = p v) (M : Type u) [AddCommGroup M] [Module R M] :
    (W ⟶ ModuleCat.of R M) →ₗ[R] (V ⟶ Rep.trivial R G M) where
  toFun ψ := Rep.ofHom ⟨ψ.hom ∘ₗ p, fun g => LinearMap.ext fun v => congrArg ψ.hom (hp g v)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Homomorphisms into a trivial module.** Let `B` be a basis of the representation `V` which is
mapped by `p : V → W` onto a basis `B'` of `W`, such that two vectors of `B` with the same image are
translates of each other. Then every homomorphism of representations `V → M` into a module with
trivial action factors uniquely through `p`. -/
theorem precompTrivial_bijective (V : Rep R G) {W : ModuleCat.{u} R} (p : V →ₗ[R] W)
    (hp : ∀ g v, p (V.ρ g v) = p v) (M : Type u) [AddCommGroup M] [Module R M] {ι J : Type*}
    (B : Module.Basis ι R V) (B' : Module.Basis J R W) (π : ι → J) (s : J → ι)
    (hB : ∀ i, p (B i) = B' (π i)) (hπ : ∀ j, π (s j) = j)
    (hs : ∀ i, ∃ g, V.ρ g (B (s (π i))) = B i) :
    Function.Bijective (precompTrivial V p hp M) := by
  constructor
  · intro ψ ψ' h
    refine ModuleCat.hom_ext (B'.ext fun j => ?_)
    have h' := congrArg (fun φ : V ⟶ Rep.trivial R G M => φ.hom (B (s j))) h
    change ψ.hom (p (B (s j))) = ψ'.hom (p (B (s j))) at h'
    rwa [hB, hπ] at h'
  · intro φ
    refine ⟨ModuleCat.ofHom (B'.constr R fun j => φ.hom (B (s j))), ?_⟩
    refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
      (B.ext fun i => ?_))
    change B'.constr R (fun j => φ.hom (B (s j))) (p (B i)) = φ.hom (B i)
    rw [hB, Module.Basis.constr_basis]
    obtain ⟨g, hg⟩ := hs i
    rw [← hg]
    exact (LinearMap.congr_fun (φ.hom.isIntertwining' g) (B (s (π i)))).symm

/-- **Cochains with trivial coefficients**: a map `q` from a chain complex `L` of representations to
a chain complex `N` of modules, which in each degree induces a bijection from the linear maps
`Nₙ → M` to the homomorphisms of representations `Lₙ → M`, gives an isomorphism of cochain
complexes. -/
def linearYonedaTrivialIso (L : ChainComplex (Rep R G) ℕ) (N : ChainComplex (ModuleCat.{u} R) ℕ)
    (q : ((forget₂ (Rep R G) (ModuleCat R)).mapHomologicalComplex _).obj L ⟶ N)
    (hq : ∀ n g v, (q.f n).hom ((L.X n).ρ g v) = (q.f n).hom v) (M : Type u) [AddCommGroup M]
    [Module R M] (hbij : ∀ n, Function.Bijective (precompTrivial (L.X n) (q.f n).hom (hq n) M)) :
    N.linearYonedaObj R (ModuleCat.of R M) ≅ L.linearYonedaObj R (Rep.trivial R G M) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (LinearEquiv.ofBijective _ (hbij n)).toModuleIso) fun i j _ => by
      refine ModuleCat.hom_ext (LinearMap.ext fun ψ => ?_)
      refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
        (LinearMap.ext fun v => ?_))
      have h := ConcreteCategory.congr_hom (q.comm j i) v
      exact congrArg ψ.hom h.symm

end Algebra

namespace RelGCWComplex

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{0, 0} G C D) {C' D' : Set (orbitRel.Quotient G X)}
  (hC : OrbitProjection.full G '' C = C') (hD : OrbitProjection.full G '' D = D')
  [T2Space (orbitRel.Quotient G X)]

/-- The projection `C → C/G` is cellular. -/
theorem isCellular_orbitHom_relative :
    letI := K.toRelCWComplex
    letI := K.orbitRelCWComplex hC hD
    TauCeti.IsCellular C C' (orbitHom hC) := by
  let := K.toRelCWComplex
  let := K.orbitRelCWComplex hC hD
  exact TauCeti.isCellular_of_map_eq _ _
    (fun x hx => hD ▸ Set.mem_image_of_mem (OrbitProjection.full G) hx) fun n i =>
      ⟨i.1, fun x _ _ => K.full_ordMap n i x⟩

/-- The projection of the equivariant cellular chains onto the cellular chains of the orbit
pair. -/
def orbitChainsHom (R : Type) [CommRing R] :
    letI := K.orbitRelCWComplex hC hD
    ((forget₂ (Rep R G) (ModuleCat R)).mapHomologicalComplex _).obj (K.cellularChains R) ⟶
      TauCeti.cellularChainComplex C' (ModuleCat.of R R) :=
  letI := K.toRelCWComplex
  letI := K.orbitRelCWComplex hC hD
  (K.cellularChainsForgetIso R).hom ≫
    TauCeti.cellularChainComplexMap C C' (K.isCellular_orbitHom_relative hC hD) (ModuleCat.of R R)

/-- The cellular basis of the chains of the orbit pair, with one vector for each equivariant
cell. -/
def orbitCellBasis (R : Type) [CommRing R] (n : ℕ) :
    letI := K.orbitRelCWComplex hC hD
    Module.Basis (K.cell n) R ((TauCeti.cellularChainComplex C' (ModuleCat.of R R)).X n) :=
  letI := K.orbitRelCWComplex hC hD
  (TauCeti.cellularChainBasis C' R n).map
    (eqToIso (TauCeti.cellularChainComplex_X C' (ModuleCat.of R R) n).symm).toLinearEquiv

/-- The projection carries the basis vector of the ordinary cell `(j, gH_j)` to that of the cell
`j`. -/
theorem orbitChainsHom_basis (R : Type) [CommRing R] (n : ℕ) (i : K.OrdCell n) :
    letI := K.orbitRelCWComplex hC hD
    ((K.orbitChainsHom hC hD R).f n).hom (K.cellularBasis R n i) =
      K.orbitCellBasis hC hD R n i.1 := by
  let := K.toRelCWComplex
  let := K.orbitRelCWComplex hC hD
  have h : (K.orbitChainsHom hC hD R).f n =
      TauCeti.cellularChainGroupMap C C' (K.isCellular_orbitHom_relative hC hD)
        (ModuleCat.of R R) n ≫
          eqToHom (TauCeti.cellularChainComplex_X C' (ModuleCat.of R R) n).symm := by
    change eqToHom (TauCeti.cellularChainComplex_X C (ModuleCat.of R R) n).symm ≫
      (TauCeti.cellularChainComplexMap C C' (K.isCellular_orbitHom_relative hC hD)
        (ModuleCat.of R R)).f n = _
    rw [TauCeti.cellularChainComplexMap_f, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [h]
  exact congrArg (eqToHom (TauCeti.cellularChainComplex_X C' (ModuleCat.of R R) n).symm).hom
    (TauCeti.cellularChainGroupMap_cellularChainBasis C C' (K.isCellular_orbitHom_relative hC hD) R
      fun x _ _ => K.full_ordMap n i x)

/-- The projection of the chains is constant on the orbits of `G`. -/
theorem orbitChainsHom_smul (R : Type) [CommRing R] (n : ℕ) (g : G)
    (v : (K.cellularChains R).X n) :
    ((K.orbitChainsHom hC hD R).f n).hom (((K.cellularChains R).X n).ρ g v) =
      ((K.orbitChainsHom hC hD R).f n).hom v := by
  have h : ((K.orbitChainsHom hC hD R).f n).hom ∘ₗ ((K.cellularChains R).X n).ρ g =
      ((K.orbitChainsHom hC hD R).f n).hom := by
    refine (K.cellularBasis R n).ext fun i => ?_
    refine (congrArg ((K.orbitChainsHom hC hD R).f n).hom (K.cellularChains_basis R n g i)).trans ?_
    exact (K.orbitChainsHom_basis hC hD R n _).trans (K.orbitChainsHom_basis hC hD R n i).symm
  exact LinearMap.congr_fun h v

/-- **Equivariant cochains with trivial coefficients** are the cellular cochains of the orbit
pair. -/
def cellularCochainsTrivialIso (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] :
    letI := K.orbitRelCWComplex hC hD
    (TauCeti.cellularChainComplex C' (ModuleCat.of R R)).linearYonedaObj R (ModuleCat.of R M) ≅
      K.cellularCochains R (Rep.trivial R G M) :=
  letI := K.orbitRelCWComplex hC hD
  linearYonedaTrivialIso (K.cellularChains R) _ (K.orbitChainsHom hC hD R)
    (K.orbitChainsHom_smul hC hD R) M fun n =>
      precompTrivial_bijective _ _ _ M (K.cellularBasis R n) (K.orbitCellBasis hC hD R n)
        (fun i => i.1) (K.baseCell n) (K.orbitChainsHom_basis hC hD R n) (fun _ => rfl) fun i => by
          obtain ⟨j, q⟩ := i
          obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (K.baseCell n j).2 q
          exact ⟨g, (K.cellularChains_basis R n g (K.baseCell n j)).trans (by rw [hg]; rfl)⟩

/-- **`𝔥ⁿ_G(X, A; K) ≅ Hⁿ(X/G, A/G; K)`** (T. tom Dieck, *Transformation Groups*, III (6.9)) for a
relative `G`-complex `(X, A)` of a discrete group with Hausdorff orbit space and a field `K` with
trivial action. The right-hand side is the relative singular cohomology of the orbit pair. -/
def cellularCohomologyTrivialEquiv (k : Type) [Field k] (n : ℕ) :
    K.cellularCohomology k (Rep.trivial k G k) n ≃ₗ[k]
      (TopPair.ofInclusion (X := TopCat.of (orbitRel.Quotient G X))
        (Set.image_mono (f := OrbitProjection.full G) K.base_subset)).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) n :=
  letI := K.orbitRelCWComplex rfl rfl
  (HomologicalComplex.homologyMapIso
    (K.cellularCochainsTrivialIso rfl rfl k k) n).toLinearEquiv.symm.trans
      (cellularSingularCohomologyEquiv (OrbitProjection.full G '' C) k n)

end RelGCWComplex

end TopComb
