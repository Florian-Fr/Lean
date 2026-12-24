module

public import TopComb.SerreGeneralGroups.SecondPage
public import TopComb.SerreSecondPage.Coefficients

/-!
# The tensor product form of the second page

Singular cohomology is an additive functor of the module of coefficients
(`TopComb.coefficientFunctor`). If a topological group `G` acts trivially on `H^q(F, A; k)` and this
module is finitely generated and free, the Leray–Serre spectral sequence of `(F_G, A_G) → BG` has
`E₂^{p,q} ≅ Hᵖ(BG; k) ⊗ E₂^{0,q}` (`TopComb.JoinBorel.nonempty_secondPageEquiv_tensor`).

References: T. tom Dieck, *Transformation Groups*, III.1, p. 182.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  TensorProduct

namespace TopComb

variable {k : Type} [CommRing k]

variable (k) in
/-- The complex of cochains of a simplicial set as a functor of the module of values. -/
def moduleCochainsFunctor (B : SSet.{0}) :
    ModuleCat.{0} k ⥤ CochainComplex (ModuleCat.{0} k) ℕ where
  obj M := moduleCochains B M
  map {M N} f :=
    { f := fun p ↦ ModuleCat.ofHom
        (Linear.rightComp k ((B.chainComplex (ModuleCat.of k k)).X p) f)
      comm' := fun i j _ ↦ by
        refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
        exact (Category.assoc ((B.chainComplex (ModuleCat.of k k)).d j i) x f).symm }
  map_id M := by
    refine HomologicalComplex.hom_ext _ _ fun p ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    exact Category.comp_id (show (B.chainComplex (ModuleCat.of k k)).X p ⟶ M from x)
  map_comp {M _ _} f g := by
    refine HomologicalComplex.hom_ext _ _ fun p ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    exact (Category.assoc (show (B.chainComplex (ModuleCat.of k k)).X p ⟶ M from x) f g).symm

instance (B : SSet.{0}) : (moduleCochainsFunctor k B).Additive where
  map_add {M N f g} := by
    refine HomologicalComplex.hom_ext _ _ fun p ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    exact Preadditive.comp_add _ _ _
      (show (B.chainComplex (ModuleCat.of k k)).X p ⟶ M from x) f g

variable (k) in
/-- The functor `M ↦ Hᵖ(B; M)`. -/
abbrev coefficientFunctor (B : SSet.{0}) (p : ℕ) : ModuleCat.{0} k ⥤ ModuleCat.{0} k :=
  moduleCochainsFunctor k B ⋙ HomologicalComplex.homologyFunctor (ModuleCat k) _ p

namespace JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {F : Type}
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] (A : SubMulAction G F)

/-- For trivial action `E₂^{0,q} ≅ H^q(F, A; k)`. -/
theorem nonempty_secondPageEquiv_zero {q : ℕ}
    (h : ∀ (u : pairCohomology A k q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A g) q u = u) :
    Nonempty (((serreTower A k).spectralSequence.page 2).X (0, (q : ℤ)) ≃ₗ[k]
      pairCohomology A k q) := by
  obtain ⟨-, ε, -⟩ := exists_secondPageEquiv_serreTower (k := k) A q
  have ht : (componentRepresentation A k q).invariants = ⊤ :=
    eq_top_iff.2 fun u _ ↦ (mem_invariants_componentRepresentation A).2 (h u)
  exact ⟨ε ≪≫ₗ LinearEquiv.ofTop _ ht⟩

/-- **The tensor product form of the second page.** If `G` acts trivially on `H^q(F, A; k)` and
`H^q(F, A; k)` is finitely generated and free, then `E₂^{p,q} ≅ Hᵖ(BG; k) ⊗ E₂^{0,q}`. -/
theorem nonempty_secondPageEquiv_tensor (p : ℕ) {q : ℕ}
    (h : ∀ (u : pairCohomology A k q) (g : G),
      TopPair.singularCohomologyMap (smulPairMap A g) q u = u)
    [Module.Free k (pairCohomology A k q)] [Module.Finite k (pairCohomology A k q)] :
    Nonempty (((serreTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      (TopCat.of (MilnorJoin.Base G)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p
        ⊗[k] ((serreTower A k).spectralSequence.page 2).X (0, (q : ℤ))) := by
  obtain ⟨ε⟩ := nonempty_secondPageEquiv_serreTower A p h
  obtain ⟨ε₀⟩ := nonempty_secondPageEquiv_zero A h
  obtain ⟨t⟩ := exists_linearEquiv_tensor_of_additive
    (coefficientFunctor k (TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))) p)
    (pairCohomology A k q)
  exact ⟨ε ≪≫ₗ t ≪≫ₗ TensorProduct.congr (LinearEquiv.refl k _) ε₀.symm⟩

end JoinBorel

end TopComb
