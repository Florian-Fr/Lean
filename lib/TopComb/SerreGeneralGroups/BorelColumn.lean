module

public import TopComb.SerreGeneralGroups.BorelCharts
public import TopComb.SerreSecondPage.FiberRestriction
public import Mathlib.RepresentationTheory.Invariants

/-!
# The Leray–Serre spectral sequence of a Borel pair for a topological group

Let `G` be a topological group, `F` a `G`-space, `A ⊆ F` an invariant subset and `k` a commutative
ring. `(F_G, A_G)` is the pair of Borel constructions, formed with Milnor's countable join `EG`. The
spectral sequence of `(F_G, A_G) → BG` is the one of the filtration of the relative singular
cochains of `(F_G, A_G)` by the skeleta of the singular complex of `BG`
(`TopComb.JoinBorel.serreTower`): `F^p` consists of the cochains that vanish on the singular
simplices whose projection to `BG` is a degeneration of a simplex of dimension less than `p`.

* `TopComb.JoinBorel.componentRepresentation`: the operation of `π₀(G)`, the quotient of `G` by the
  path component of the identity, on `Hⁿ(F, A; k)`;
* `TopComb.JoinBorel.exists_secondPageEquiv_serreTower`: `E₂^{0,n} ≅ Hⁿ(F, A; k)^{π₀(G)}`, and the
  edge homomorphism is the restriction to the fibre;
* `TopComb.JoinBorel.surjective_fiberAt_iff_columnDegenerates`: `(F, A)` is totally non-homologous
  to zero in `(F_G, A_G)` if and only if `G` acts trivially on `H*(F, A; k)` and `E₂^{0,*}` consists
  of permanent cocycles.

References: T. tom Dieck, *Transformation Groups*, III.(1.16), (1.17), p. 182.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  Topology MulAction

namespace TopComb.JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] {F : Type}
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] (A : SubMulAction G F)
  {k : Type} [CommRing k]

/-! ### The operation of the group of components -/

/-- Group elements in the same path component induce the same map in cohomology. -/
theorem singularCohomologyMap_smulPairMap_eq_of_joined {g g' : G} (h : Joined g g') (n : ℕ) :
    TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
      (smulPairMap A g) n = TopPair.singularCohomologyMap (smulPairMap A g') n := by
  let δ : Path g g' := h.somePath
  let τ (g : G) : TopPair.ofSubset (X := TopCat.of F) (A : Set F) ⟶
      TopPair.ofSubset (X := TopCat.of F) A :=
    TopPair.ofHom (TopCat.ofHom (⟨fun y : F ↦ g • y, continuous_const_smul g⟩ : C(F, F)))
      (TopCat.ofHom (⟨fun y : A ↦ g • y, continuous_const_smul g⟩ : C(A, A))) rfl
  have hτ (g : G) : τ g = smulPairMap A g :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun f : F ↦ (smulPairMap_fst_apply A g f).symm)
  have hc (Y : Type) [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] :
      Continuous fun z : unitInterval × Y ↦ δ z.1 • z.2 :=
    (δ.continuous.comp continuous_fst).smul continuous_snd
  let H₁ : TopCat.Homotopy (TopPair.Hom.fst (τ g)) (TopPair.Hom.fst (τ g')) :=
    { toFun := fun z : unitInterval × F ↦ δ z.1 • z.2
      continuous_toFun := hc F
      map_zero_left := fun f ↦ congrArg (fun a : G ↦ a • (show F from f)) δ.source
      map_one_left := fun f ↦ congrArg (fun a : G ↦ a • (show F from f)) δ.target }
  let H₂ : TopCat.Homotopy (TopPair.Hom.snd (τ g)) (TopPair.Hom.snd (τ g')) :=
    { toFun := fun z : unitInterval × A ↦ δ z.1 • z.2
      continuous_toFun := hc A
      map_zero_left := fun f ↦ congrArg (fun a : G ↦ a • (show A from f)) δ.source
      map_one_left := fun f ↦ congrArg (fun a : G ↦ a • (show A from f)) δ.target }
  rw [← hτ, ← hτ]
  exact TopPair.Homotopy.congr_singularCohomologyMap ⟨H₁, H₂, TopCat.ext fun _ ↦ rfl⟩ _ _ _ n

variable [IsTopologicalGroup G]

/-- The path component of the identity acts trivially on the cohomology. -/
instance isTrivial_pairRepresentation (n : ℕ) : Representation.IsTrivial
    ((pairRepresentation A k n).comp (Subgroup.pathComponentOne G).subtype) where
  out g := by
    have h : Joined (g.1⁻¹)⁻¹ 1 := by
      rw [inv_inv]
      exact g.2.symm
    have h₁ : Joined g.1⁻¹ 1 := (Subgroup.pathComponentOne G).inv_mem g.2 |>.symm
    have h₂ := singularCohomologyMap_smulPairMap_eq_of_joined (k := k) A h₁ n
    have h₃ := map_one (pairRepresentation A k n)
    have h₄ : pairRepresentation A k n g.1 = pairRepresentation A k n 1 := by
      refine (congrArg ModuleCat.Hom.hom h₂).trans ?_
      refine congrArg (fun g ↦ (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) (smulPairMap A g) n).hom) inv_one.symm
    exact h₄.trans h₃

variable (k) in
/-- **The operation of `π₀(G)` on `Hⁿ(F, A; k)`**, where `π₀(G)` is the quotient of `G` by the path
component of the identity: the class of `g` acts as `(l_g⁻¹)^*`, `l_g y = g y`. -/
def componentRepresentation (n : ℕ) :
    Representation k (G ⧸ Subgroup.pathComponentOne G) (pairCohomology A k n) :=
  Representation.ofQuotient (pairRepresentation A k n) (Subgroup.pathComponentOne G)

theorem componentRepresentation_mk (n : ℕ) (g : G) (u : pairCohomology A k n) :
    componentRepresentation A k n (QuotientGroup.mk g) u =
      TopPair.singularCohomologyMap (smulPairMap A g⁻¹) n u := rfl

/-- The invariant classes for `π₀(G)` are the classes that are fixed by all translations. -/
theorem mem_invariants_componentRepresentation {n : ℕ} {u : pairCohomology A k n} :
    u ∈ (componentRepresentation A k n).invariants ↔
      ∀ g : G, TopPair.singularCohomologyMap (smulPairMap A g) n u = u := by
  rw [Representation.mem_invariants]
  constructor
  · intro h g
    have h' := h (QuotientGroup.mk g⁻¹)
    rwa [componentRepresentation_mk, inv_inv] at h'
  · intro h g
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    exact h g⁻¹

theorem invariants_singularSmul (n : ℕ) :
    ChartSystem.invariants (singularSmul A) k n = (componentRepresentation A k n).invariants :=
  Submodule.ext fun _ ↦ (mem_invariants_componentRepresentation A).symm

/-! ### The spectral sequence -/

variable (k) in
/-- **The tower of the Borel pair** `(F_G, A_G)` over the skeleta of the singular complex of `BG`.
Its spectral sequence is the Leray–Serre spectral sequence of `(F_G, A_G) → BG` for cohomology with
coefficients in `k`. -/
abbrev serreTower : RestrictionTower
    ((pair A).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)) :=
  skeletalTower k (singularProj A)

/-- Every cochain with coboundary in `F²` restricts to a cocycle of the fibre. -/
theorem d_fiberAt_eq_zero {n : ℕ}
    {x : ((pair A).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).X n}
    (hx : x ∈ (serreTower A k).pageCochains 2 0 n) (e : MilnorJoin G) :
    ((TopPair.ofSubset (X := TopCat.of F) (A : Set F)).singularCochainComplex (ModuleCat.of k k) k
      (ModuleCat.of k k)).d n (n + 1)
        ((TopPair.singularCochainComplexMap (fiberAt A e)).f n x) = 0 := by
  have h := (relValues_mem_filteredCochains_iff (r := 2) (p := 0) x).2 hx
  refine (relValues_mem_relCocycles_iff (P := singularFibre A) _).1 ?_
  have h₁ := (borelChart A (pointSimplex e)).shuffleValue_pull_mem (zero_add n) (toOne one_le_two
    ⟨_, h⟩).2
  have h₂ : shuffleValue 0 n n (zero_add n) ((borelChart A (pointSimplex e)).pull
      (relValues (singularPair A) n x)) = relValues (singularFibre A) n
        ((TopPair.singularCochainComplexMap (fiberAt A e)).f n x) := by
    refine Eq.trans ?_ (relValues_map (TopPair.toSSetPair.map (fiberAt A e)) x).symm
    exact funext fun f ↦ (shuffleValue_zero_left n _ _ f).trans
      (congrArg (relValues (singularPair A) n x) (isFibre_fiberAt (k := k) A e n f).symm)
  exact h₂ ▸ h₁

/-- **The column `E₂^{0,*}`.** `E₂^{0,n}` is isomorphic to `Hⁿ(F, A; k)^{π₀(G)}`. A relative cochain
`x` of `(F_G, A_G)` of degree `n` with coboundary in `F²` represents an element `φ x` of `E₂^{0,n}`,
every element is of this form, and the isomorphism maps `φ x` to the class of the restriction of `x`
to the fibre, for every point `e` of `EG`. -/
theorem exists_secondPageEquiv_serreTower (n : ℕ) :
    ∃ (φ : (serreTower A k).pageCochains 2 0 n →ₗ[k]
        ((serreTower A k).spectralSequence.page 2).X (0, (n : ℤ)))
      (ε : ((serreTower A k).spectralSequence.page 2).X (0, (n : ℤ)) ≃ₗ[k]
        (componentRepresentation A k n).invariants), Function.Surjective φ ∧
      ∀ x (e : MilnorJoin G), (ε (φ x) : pairCohomology A k n) =
        kerClass ((TopPair.singularCochainComplexMap (fiberAt A e)).f n x.1)
          (d_fiberAt_eq_zero A x.2 e) := by
  have := Lashof.contractible G
  let e₀ : MilnorJoin G := Classical.arbitrary _
  obtain ⟨φ, ε, hφ, hε⟩ := (chartSystem A k).exists_secondPageEquiv (pointSimplex e₀) n
  refine ⟨φ ∘ₗ (pageCochainsEquiv k (singularProj A) 2 0 n).toLinearMap,
    ε ≪≫ₗ LinearEquiv.ofEq _ _ (invariants_singularSmul A n),
    hφ.comp (pageCochainsEquiv k (singularProj A) 2 0 n).surjective, fun x e ↦ ?_⟩
  refine (hε _).trans (((chartSystem A k).valueClass_eq_of_mem_two (pointSimplex e₀)
    (pointSimplex e) _).trans ?_)
  have h₁ := (relValues_mem_relCocycles_iff (P := singularFibre A) _).2 (d_fiberAt_eq_zero A x.2 e)
  refine (SimplexChart.valueClass_zero _ _ (ψ := ⟨_, h₁⟩) fun f ↦ ?_).trans
    (relClass_relValues (P := singularFibre A) _ _)
  refine (congrFun (relValues_map (TopPair.toSSetPair.map (fiberAt A e)) x.1) f).trans ?_
  exact congrArg (relValues (singularPair A) n x.1) (isFibre_fiberAt (k := k) A e n f)

/-- The restriction to the fibre does not depend on the point of `EG`. -/
theorem singularCohomologyMap_fiberAt_eq' (e e' : MilnorJoin G) (n : ℕ) :
    TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
      (fiberAt A e) n = TopPair.singularCohomologyMap (fiberAt A e') n := by
  refine ModuleCat.hom_ext (LinearMap.ext fun w ↦ ?_)
  obtain ⟨z, rfl⟩ := surjective_relClass (P := singularPair A) w
  refine ((chartSystem A k).valueClass_cocycle (isFibre_fiberAt (k := k) A e) z).symm.trans
    (Eq.trans ?_ ((chartSystem A k).valueClass_cocycle (isFibre_fiberAt (k := k) A e') z))
  exact (chartSystem A k).valueClass_eq_of_mem_two (pointSimplex e) (pointSimplex e')
    ⟨z.1, relCocycles_le_filteredCochains 2 n z.2⟩

/-- **Restrictions to the fibre are invariant** under `G`. -/
theorem singularCohomologyMap_smulPairMap_fiberAt (e : MilnorJoin G) {n : ℕ}
    (w : (pair A).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) (g : G) :
    TopPair.singularCohomologyMap (smulPairMap A g) n
      (TopPair.singularCohomologyMap (fiberAt A e) n w) =
        TopPair.singularCohomologyMap (fiberAt A e) n w :=
  (chartSystem A k).relPullback_mem_invariants (e := pointSimplex e)
    (j := TopPair.toSSetPair.map (fiberAt A e)) (isFibre_fiberAt (k := k) A e) w g

/-- **Extension of invariant classes.** If the differentials `d_r`, `r ≥ 2`, vanish on the column
`0`, every invariant class of `(F, A)` is the restriction of a class of `(F_G, A_G)`. -/
theorem exists_extension_of_columnDegenerates (hT : (serreTower A k).ColumnDegenerates 0)
    (e : MilnorJoin G) {n : ℕ} {u : pairCohomology A k n}
    (hu : ∀ g : G, TopPair.singularCohomologyMap (smulPairMap A g) n u = u) :
    ∃ w : (pair A).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n,
      TopPair.singularCohomologyMap (fiberAt A e) n w = u := by
  have h := (chartSystem A k).exists_of_columnDegenerates hT (n := n) (e := pointSimplex e)
    (j := TopPair.toSSetPair.map (fiberAt A e)) (isFibre_fiberAt (k := k) A e) (u := u) hu
  exact h

/-- **Totally non-homologous to zero and the column `E₂^{0,*}`**, for a topological group `G` and a
commutative ring of coefficients: the restriction `H*(F_G, A_G; k) → H*(F, A; k)` to the fibre is
surjective if and only if `G` acts trivially on `H*(F, A; k)` and `E₂^{0,*}` consists of permanent
cocycles. -/
theorem surjective_fiberAt_iff_columnDegenerates (e : MilnorJoin G) :
    (∀ n, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (fiberAt A e) n)) ↔
    (∀ n (u : pairCohomology A k n) (g : G),
        TopPair.singularCohomologyMap (smulPairMap A g) n u = u) ∧
      (serreTower A k).ColumnDegenerates 0 := by
  have h := (chartSystem A k).surjective_iff (e := pointSimplex e)
    (j := TopPair.toSSetPair.map (fiberAt A e)) (isFibre_fiberAt (k := k) A e)
  exact h.trans (and_congr_left' (forall_congr' fun n ↦ forall_comm))

end TopComb.JoinBorel
