module

public import TopComb.BorelGeneralGroups.Maps
public import TopComb.SerreSecondPageNatural.FiberMaps
public import TopComb.SerreSecondPageNatural.FilteredMaps

/-!
# Naturality of the Leray–Serre spectral sequence of the Borel construction, trivial action

Let `G` be a topological group. A `G`-map of pairs `f : (X, A) → (Y, B)` induces a map
`(X_G, A_G) → (Y_G, B_G)` over `BG` and so a morphism `E_r(Y, B) → E_r(X, A)` of the Leray–Serre
spectral sequences (`TopComb.JoinBorel.serreSequenceMap`). If `G` acts trivially on the cohomology
groups `H^q(X, A; k)` and `H^q(Y, B; k)`, for example if `G` is path connected, the second pages are
`Hᵖ(BG; H^q(X, A; k))` and `Hᵖ(BG; H^q(Y, B; k))`, and the morphism corresponds to the homomorphism
induced by `f^* : H^q(Y, B; k) → H^q(X, A; k)`
(`TopComb.JoinBorel.trivialPageEquiv_naturality`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  Convexity

namespace TopComb.JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X Y : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] {A : SubMulAction G X} {B : SubMulAction G Y} (f : EquivariantMap G X Y)
  (hf : ∀ x ∈ A, f x ∈ B) {k : Type} [CommRing k]

/-- The map of the pairs of singular simplicial sets `(X_G, A_G) → (Y_G, B_G)`. -/
abbrev singularInduced : singularPair A ⟶ singularPair B :=
  TopPair.toSSetPair.map (inducedPair A B f hf)

/-- The map of the pairs of singular simplicial sets `(X, A) → (Y, B)`. -/
abbrev singularFibreMap : singularFibre A ⟶ singularFibre B :=
  TopPair.toSSetPair.map (fiberInducedMap A B f hf)

theorem singularInduced_proj :
    (singularInduced f hf).right ≫ singularProj B = singularProj A :=
  (TopCat.toSSet.map_comp _ _).symm.trans
    (congrArg TopCat.toSSet.map (inducedPair_projHom A B f hf))

/-- The map `(X_G, A_G) → (Y_G, B_G)` in the charts: `[e(t), x] ↦ [e(t), f x]`. -/
theorem borelChart_singularInduced {p : ℕ}
    (e : (TopCat.toSSet.obj (TopCat.of (MilnorJoin G))) _⦋p⦌) :
    (borelChart A e).toHom ≫ (singularInduced f hf).right =
      Δ[p] ◁ (singularFibreMap f hf).right ≫ (borelChart B e).toHom := by
  ext n z
  refine (TopCat.toSSetObjEquiv _ n).injective (ContinuousMap.ext fun t ↦ ?_)
  exact congrArg (fun y ↦ (Quotient.mk _ (singularSimplex e (StdSimplex.map
    (show n.unop ⟶ ⦋p⦌ from stdSimplex.objEquiv z.1) t), y) : Space G Y))
    (TopPair.ofSubsetMap_fst_apply (TopCat.ofHom f.toContinuousMap) hf
      (TopCat.toSSetObjEquiv (TopCat.of X) n z.2 t)).symm

variable (k) in
/-- **The morphism of the Leray–Serre spectral sequences** `E_r(Y, B) → E_r(X, A)` of a `G`-map of
pairs `(X, A) → (Y, B)`. -/
def serreSequenceMap : (serreTower B k).spectralSequence ⟶ (serreTower A k).spectralSequence :=
  skeletalSequenceMap k (singularInduced f hf) (singularInduced_proj f hf)

/-- The element represented by a cochain `x` is mapped to the element represented by the composition
of `x` with the map `X_G → Y_G`. -/
theorem serreSequenceMap_filteredPageClass (r : ℕ) (hr : 1 ≤ r) (p q n : ℕ) (h : p + q = n)
    (x : filteredCochains k (singularProj B) r p n) :
    ((serreSequenceMap f hf k).hom r (by exact_mod_cast hr)).f ((p : ℤ), (q : ℤ))
        (filteredPageClass k (singularProj B) r hr p q n h x) =
      filteredPageClass k (singularProj A) r hr p q n h
        (filteredPull (singularInduced f hf) (singularInduced_proj f hf) r p n x) :=
  skeletalSequenceMap_filteredPageClass _ _ r hr p q n h x

/-- **The second page of the Leray–Serre spectral sequence for trivial action**: the isomorphism
`E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))` that maps the element represented by a cochain to the class of the
cocycle of its classes over the singular simplices of `BG`, if `G` acts trivially on
`H^q(X, A; k)`. -/
def trivialPageEquiv (p : ℕ) {q : ℕ} (h : ∀ (u : pairCohomology A k q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A g) q u = u) :
    ((serreTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      (TopCat.of (MilnorJoin.Base G)).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k (pairCohomology A k q)) p :=
  (chartSystem A k).moduleSecondPageEquiv p q (eq_top_iff.2 fun u _ g ↦ h u g)

/-- **Naturality of the second page for trivial action.** Let `G` act trivially on `H^q(X, A; k)`
and `H^q(Y, B; k)`. For a `G`-map of pairs `f : (X, A) → (Y, B)` the map
`E₂^{p,q}(Y, B) → E₂^{p,q}(X, A)` corresponds to the homomorphism
`Hᵖ(BG; H^q(Y, B; k)) → Hᵖ(BG; H^q(X, A; k))` induced by the homomorphism `f^*` of the
coefficients. -/
theorem trivialPageEquiv_naturality (p : ℕ) {q : ℕ}
    (hA : ∀ (u : pairCohomology A k q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A g) q u = u)
    (hB : ∀ (u : pairCohomology B k q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap B g) q u = u)
    (u : ((serreTower B k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    trivialPageEquiv p hA (((serreSequenceMap f hf k).hom 2 one_le_two).f ((p : ℤ), (q : ℤ)) u) =
      homologyMap (((singularChains k).obj
        (TopCat.of (MilnorJoin.Base G))).linearYonedaObjMap k
          (ModuleCat.ofHom (pairCohomologyMap f hf q).hom)) p (trivialPageEquiv p hB u) :=
  (chartSystem A k).moduleSecondPageEquiv_naturality (chartSystem B k) (singularInduced f hf)
    (singularInduced_proj f hf) (singularFibreMap f hf)
    (fun e ↦ ⟨e, rfl, borelChart_singularInduced f hf e⟩) p q
    (eq_top_iff.2 fun u _ g ↦ hA u g) (eq_top_iff.2 fun u _ g ↦ hB u g) u

/-- **The second page for a path connected group**: `E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))`. -/
def connectedPageEquiv [PathConnectedSpace G] (A : SubMulAction G X) (k : Type) [CommRing k]
    (p q : ℕ) : ((serreTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      (TopCat.of (MilnorJoin.Base G)).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k (pairCohomology A k q)) p :=
  trivialPageEquiv p fun u g ↦ singularCohomologyMap_smulPairMap_of_pathConnected A g q u

/-- **Naturality of the second page for a path connected group.** -/
theorem connectedPageEquiv_naturality [PathConnectedSpace G] (p q : ℕ)
    (u : ((serreTower B k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    connectedPageEquiv A k p q
        (((serreSequenceMap f hf k).hom 2 one_le_two).f ((p : ℤ), (q : ℤ)) u) =
      homologyMap (((singularChains k).obj
        (TopCat.of (MilnorJoin.Base G))).linearYonedaObjMap k
          (ModuleCat.ofHom (pairCohomologyMap f hf q).hom)) p (connectedPageEquiv B k p q u) :=
  trivialPageEquiv_naturality f hf p _ _ u

end TopComb.JoinBorel
