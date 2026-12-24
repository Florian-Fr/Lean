module

public import TauCeti.AlgebraicTopology.Cellular.Comparison
public import TauCeti.AlgebraicTopology.Cellular.EdgeIncidence
public import TauCeti.AlgebraicTopology.Cellular.Naturality
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TopComb.CW.IncidenceDegree

/-!
# Chapter 3, Section 6: Cellular homology

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 3.6, pp. 56–58: Definitions 3.37, 3.38
and 3.40, Proposition 3.39, Theorem 3.41 and Remark 3.42.

A CW complex is a Hausdorff space `X` with a structure `CWComplex C` on a closed subset `C`, for
example on `C = Set.univ`. The characteristic maps are defined on the unit balls of the maximum
norm. The cellular chain group in degree `n` is the relative homology group `Hₙ(Xⁿ, Xⁿ⁻¹)`; it is
the free module on the `n`-cells. In Mathlib `skeletonLT C (n + 1)` is the `n`-skeleton.
-/

@[expose] public section

open AlgebraicTopology CategoryTheory Limits Metric TauCeti TopComb Topology Topology.RelCWComplex

universe w

namespace CombinatorialAlgebraicTopology

/-! ### The winding number and the degree -/

section Degree

/-- The unit sphere of dimension `n` in the space `ℝⁿ⁺¹`. -/
private abbrev sph (n : ℕ) : TopCat.{0} := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

private noncomputable abbrev HZ (n : ℕ) (X : TopCat.{0}) : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X

private noncomputable def sphEquiv (n : ℕ) : HZ (n + 1) (sph (n + 1)) ≃ₗ[ℤ] ℤ :=
  (((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) n).app (sph (n + 1))).symm ≪≫
    reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ)
      (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ)).toLinearEquiv

private theorem existsUnique_degree {M : Type} [AddCommGroup M] (e : M ≃+ ℤ) (φ : M →+ M) :
    ∃! d : ℤ, ∀ x, φ x = d • x := by
  refine ⟨e (φ (e.symm 1)), fun x => e.injective ?_, fun d hd => ?_⟩
  · obtain ⟨m, rfl⟩ := e.symm.surjective x
    have hm : e.symm m = m • e.symm 1 := by rw [← map_zsmul, smul_eq_mul, mul_one]
    rw [hm, map_zsmul, map_zsmul, map_zsmul, map_zsmul, AddEquiv.apply_symm_apply]
    simp [mul_comm]
  · rw [hd, map_zsmul, AddEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- **Definition 3.37 (2)** (p. 56), for `n ≥ 1`: the homology group `Hₙ(𝕊ⁿ; ℤ)` is isomorphic to
`ℤ`, and for every continuous map `f` of the sphere to itself there is a unique integer, the degree
of `f`, such that the induced map of this group is the multiplication by this integer. The degree is
the value `f_*(1)` for each of the two identifications of the group with `ℤ`. -/
theorem definition_3_37 (n : ℕ) (hn : 1 ≤ n) (f : TopCat.of (sphere (0 : EuclideanSpace ℝ
    (Fin (n + 1))) 1) ⟶ TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ≃+ ℤ) ∧
    ∃! d : ℤ, (∀ x, ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map f x =
        d • x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨⟨(sphEquiv m).toAddEquiv⟩, existsUnique_degree (sphEquiv m).toAddEquiv
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
      (ModuleCat.of ℤ ℤ)).map f).hom.toAddMonoidHom⟩

/-- The map `t ↦ γ t / ‖γ t‖` of the unit circle to itself that belongs to a closed curve `γ` in the
plane whose image does not contain the origin. -/
noncomputable def normalizedCurve (γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    EuclideanSpace ℝ (Fin 2))) (hγ : ∀ t, γ t ≠ 0) :
    TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ⟶
      TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  TopCat.ofHom ⟨fun t => ⟨‖γ t‖⁻¹ • γ t, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hγ t))]⟩,
    ((γ.continuous.norm.inv₀ fun t => norm_ne_zero_iff.2 (hγ t)).smul γ.continuous).subtype_mk _⟩

/-- **Definition 3.37 (1)** (p. 56): the winding number of a closed curve `γ` in the plane whose
image does not contain the origin is the unique integer such that the map `t ↦ γ t / ‖γ t‖` induces
the multiplication by this integer on `H₁(𝕊¹; ℤ)`. -/
theorem definition_3_37_winding (γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    EuclideanSpace ℝ (Fin 2))) (hγ : ∀ t, γ t ≠ 0) :
    (∀ t, ((normalizedCurve γ hγ t : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      EuclideanSpace ℝ (Fin 2)) = ‖γ t‖⁻¹ • γ t) ∧
    ∃! d : ℤ, (∀ x, ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (normalizedCurve γ hγ) x = d • x) :=
  ⟨fun _ => rfl, (definition_3_37 1 le_rfl _).2⟩

end Degree

/-! ### Cellular homology -/

section Cellular

variable {X Y : Type w} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  (C : Set X) [CWComplex C] (C' : Set Y) [CWComplex C'] (R : Type w) [CommRing R]

/-- **The cellular chain complex** (p. 57), (3.18), (3.19) and (3.20): the cellular chain group in
degree `n` is the free module on the `n`-cells; the coefficient of the `n`-cell `τ` in the boundary
of the `(n + 1)`-cell `σ` is the incidence number `[τ : σ]`, only finitely many of these numbers are
different from zero for a given `σ`, and the composite of two boundary maps is zero. -/
theorem display_3_19 (n : ℕ) :
    (∀ σ : cell C (n + 1), cellularDifferential C (ModuleCat.of R R) n
      (cellularChainBasis C R (n + 1) σ) = (cellularBoundaryColumn C R n σ).sum
        fun τ a => a • cellularChainBasis C R n τ) ∧
    (∀ (σ : cell C (n + 1)) (τ : cell C n),
      cellularBoundaryColumn C R n σ τ = cellularIncidence C R n τ σ) ∧
    cellularDifferential C (ModuleCat.of R R) (n + 1) ≫
      cellularDifferential C (ModuleCat.of R R) n = 0 :=
  ⟨cellularDifferential_basis C R n, fun σ τ => cellularBoundaryColumn_apply C R n τ σ,
    cellularDifferential_comp_cellularDifferential C _ n⟩

/-- **The incidence numbers** (p. 57). Let `σ` be an `(n + 1)`-cell and `τ` an `n`-cell, and let
`p` be a map from the `n`-skeleton to a space `S`, for example to the sphere that belongs to `τ`,
such that `p` sends the complement of the open cell `τ` to a point `y`. Then `p` composed with the
attaching map of `σ` sends the fundamental class of the boundary sphere of `σ`, in `Hₙ(S, y)`, to
the multiple by `[τ : σ]` of the image of the fundamental class of the ball under `p` composed with
the characteristic map of `τ`. This is the formula `[τ : σ] = deg(p_τ ∘ f_∂σ)`. -/
theorem section_3_6_incidence {n : ℕ} (σ : cell C (n + 1)) (τ : cell C n) {S : TopCat.{w}}
    (p : skeletonObj C (n + 1) ⟶ S) (y : S)
    (hp : ∀ x : skeletonObj C (n + 1), (x : X) ∉ openCell n τ → p x = y) :
    (TopPair.ofSubset ({y} : Set S)).singularHomologyπ (ModuleCat.of R R) n
      (SSet.homologyMap (TopCat.toSSet.map (cellAttachingMap σ ≫ p)) (ModuleCat.of R R) n
        ((reducedSingularHomologyι (ModuleCat.of R R) n).app (TopCat.diskBoundary.{w} (n + 1))
          ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) n).inv 1))) =
      cellularIncidence C R n τ σ • collapsedCellClass C p y R hp :=
  singularHomologyπ_collapse_cellAttachingMap C p y R hp σ

/-- **The incidence numbers as local degrees** (p. 57): for a point `x` of the open `n`-cell `τ`,
the attaching map of an `(n + 1)`-cell `σ` sends the fundamental class of the boundary sphere, in
the homology of the `n`-skeleton relative to the complement of `x`, to the multiple by `[τ : σ]` of
the class of the characteristic map of `τ`, and this class generates a free module of rank one. -/
theorem section_3_6_incidence_local {n : ℕ} (σ : cell C (n + 1)) (τ : cell C n)
    (x : skeletonObj C (n + 1)) (hx : (x : X) ∈ openCell n τ) :
    (TopPair.ofSubset ({x}ᶜ : Set (skeletonObj C (n + 1)))).singularHomologyπ (ModuleCat.of R R) n
        (SSet.homologyMap (TopCat.toSSet.map (cellAttachingMap σ)) (ModuleCat.of R R) n
          ((reducedSingularHomologyι (ModuleCat.of R R) n).app (TopCat.diskBoundary.{w} (n + 1))
            ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) n).inv 1))) =
      cellularIncidence C R n τ σ • cellLocalClass C (ModuleCat.of R R) x hx 1 ∧
    IsIso (cellLocalClass C (ModuleCat.of R R) x hx) :=
  ⟨singularHomologyπ_cellAttachingMap_eq_cellularIncidence_smul C R x hx σ, inferInstance⟩

open scoped Classical in
/-- **The incidence numbers of `1`-cells**: for a vertex `τ` and a `1`-cell `σ` the incidence number
is the number of the end points `-1` of `σ` at `τ` minus the number of the end points `1` of `σ` at
`τ`; each of these numbers is `0` or `1`. -/
theorem section_3_6_incidence_edge (τ : cell C 0) (σ : cell C 1) :
    cellularIncidence C R 0 τ σ =
      (if ((cellAttachingMap σ sphereMinus : skeletonObj C 1) : X) ∈ openCell 0 τ then 1 else 0) -
        if ((cellAttachingMap σ spherePlus : skeletonObj C 1) : X) ∈ openCell 0 τ then 1 else 0 :=
  cellularIncidence_zero C R τ σ

/-- **Definition 3.38** (p. 57): the cellular chain complex consists of the cellular chain groups
and the boundary maps of `display_3_19`, and the cellular homology is the homology of this complex:
the quotient of the cycles by the boundaries. -/
theorem definition_3_38 (n : ℕ) :
    (cellularChainComplex C (ModuleCat.of R R)).X n = cellularChainGroup C (ModuleCat.of R R) n ∧
    (cellularChainComplex C (ModuleCat.of R R)).d (n + 1) n =
      eqToHom (cellularChainComplex_X C (ModuleCat.of R R) (n + 1)) ≫
        cellularDifferential C (ModuleCat.of R R) n ≫
          eqToHom (cellularChainComplex_X C (ModuleCat.of R R) n).symm ∧
    ∀ (m : ℕ) (hm : (ComplexShape.down ℕ).next n = m),
      Function.Surjective
        ((cellularChainComplex C (ModuleCat.of R R)).moduleCatKerHomologyClass hm) ∧
      ∀ z, (cellularChainComplex C (ModuleCat.of R R)).moduleCatKerHomologyClass hm z = 0 ↔
        z.1 ∈ LinearMap.range ((cellularChainComplex C (ModuleCat.of R R)).d (n + 1) n).hom := by
  refine ⟨cellularChainComplex_X C _ n, cellularChainComplex_d C _ n, fun m hm =>
    ⟨HomologicalComplex.moduleCatKerHomologyClass_surjective _ hm, fun z => ?_⟩⟩
  rw [HomologicalComplex.moduleCatKerHomologyClass_eq_moduleCatHomologyClass]
  exact HomologicalComplex.moduleCatHomologyClass_eq_zero_iff _ hm
    (LinearMap.ker ((cellularChainComplex C (ModuleCat.of R R)).d n m).hom).subtype _
      (ChainComplex.prev ℕ n) z

/-- **Definition 3.40** (p. 58): a continuous map between CW complexes is cellular if and only if it
sends the `n`-skeleton to the `n`-skeleton for all `n ≥ 0`. The identity is cellular, and the
composite of two cellular maps is cellular. -/
theorem definition_3_40 (f : TopCat.of C ⟶ TopCat.of C') :
    (IsCellular C C' f ↔ ∀ n : ℕ, ∀ x : C, x.1 ∈ skeleton C (n : ℕ∞) →
      ((f x : C') : Y) ∈ skeleton C' (n : ℕ∞)) ∧
    IsCellular C C (𝟙 _) ∧
    ∀ {Z : Type w} [TopologicalSpace Z] [T2Space Z] (C'' : Set Z) [CWComplex C'']
      (g : TopCat.of C' ⟶ TopCat.of C''), IsCellular C C' f → IsCellular C' C'' g →
        IsCellular C C'' (f ≫ g) := by
  refine ⟨⟨fun h n x hx => ?_, fun h n x hx => ?_⟩, isCellular_id C,
    fun C'' _ g hf hg => IsCellular.comp C C' hf hg⟩
  · exact h (n + 1) hx
  · cases n with
    | zero =>
      have h0 : (skeletonLT C ((0 : ℕ) : ℕ∞) : Set X) = ∅ := skeletonLT_zero_eq_base
      exact absurd (show x.1 ∈ (skeletonLT C ((0 : ℕ) : ℕ∞) : Set X) from hx) (by rw [h0]; exact id)
    | succ n => exact h n x hx

/-- **Proposition 3.39** (p. 58): for every CW complex the cellular homology is isomorphic to the
singular homology. The isomorphisms are compatible with the maps induced by cellular maps. -/
theorem proposition_3_39 (n : ℕ) :
    ∃ e : ∀ {X : Type w} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
      (cellularChainComplex C (ModuleCat.of R R)).homology n ≅
        ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj (TopCat.of C),
      ∀ {X Y : Type w} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
        (C : Set X) [CWComplex C] (C' : Set Y) [CWComplex C'] {f : TopCat.of C ⟶ TopCat.of C'}
        (hf : IsCellular C C' f),
        HomologicalComplex.homologyMap (cellularChainComplexMap C C' hf (ModuleCat.of R R)) n ≫
            (e C').hom =
          (e C).hom ≫
            ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).map f :=
  ⟨fun C => cellularSingularHomologyIsoOfCWComplex C _ n, fun C _ C' _ _ hf =>
    cellularSingularHomologyIsoOfCWComplex_hom_naturality C C' hf _ n⟩

/-- **Theorem 3.41** (p. 58): a cellular map induces a chain map of the cellular chain complexes,
and hence homomorphisms of the cellular homology groups: the class of a cycle is sent to the class
of its image. The identity induces the identity, and a
composite of cellular maps induces the composite of the induced maps. -/
theorem theorem_3_41 {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f) (n : ℕ) :
    cellularChainGroupMap C C' hf (ModuleCat.of R R) (n + 1) ≫
        cellularDifferential C' (ModuleCat.of R R) n =
      cellularDifferential C (ModuleCat.of R R) n ≫
        cellularChainGroupMap C C' hf (ModuleCat.of R R) n ∧
    (∀ (m : ℕ) (hm : (ComplexShape.down ℕ).next n = m)
      (z : LinearMap.ker ((cellularChainComplex C (ModuleCat.of R R)).d n m).hom), ∃ hz,
        HomologicalComplex.homologyMap (cellularChainComplexMap C C' hf (ModuleCat.of R R)) n
          ((cellularChainComplex C (ModuleCat.of R R)).moduleCatKerHomologyClass hm z) =
            (cellularChainComplex C' (ModuleCat.of R R)).moduleCatKerHomologyClass hm
              ⟨(cellularChainComplexMap C C' hf (ModuleCat.of R R)).f n z, hz⟩) ∧
    HomologicalComplex.homologyMap (cellularChainComplexMap C C (isCellular_id C)
      (ModuleCat.of R R)) n = 𝟙 _ ∧
    ∀ {Z : Type w} [TopologicalSpace Z] [T2Space Z] (C'' : Set Z) [CWComplex C'']
      {g : TopCat.of C' ⟶ TopCat.of C''} (hg : IsCellular C' C'' g),
      HomologicalComplex.homologyMap (cellularChainComplexMap C C'' (IsCellular.comp C C' hf hg)
          (ModuleCat.of R R)) n =
        HomologicalComplex.homologyMap (cellularChainComplexMap C C' hf (ModuleCat.of R R)) n ≫
          HomologicalComplex.homologyMap
            (cellularChainComplexMap C' C'' hg (ModuleCat.of R R)) n := by
  refine ⟨cellularChainGroupMap_comp_cellularDifferential C C' hf _ n,
    fun _ hm z => ⟨_, HomologicalComplex.homologyMap_moduleCatKerHomologyClass hm _ z⟩, ?_,
    fun C'' _ g hg => ?_⟩
  · rw [cellularChainComplexMap_id, HomologicalComplex.homologyMap_id]
  · rw [cellularChainComplexMap_comp, HomologicalComplex.homologyMap_comp]

/-- **Remark 3.42** (p. 58): every continuous map `f` between CW complexes induces homomorphisms of
the homology groups, functorially. They are defined with singular homology; for the cellular
homology they are transported along isomorphisms with the singular homology, and for a cellular map
they are the homomorphisms of `theorem_3_41`. -/
theorem remark_3_42 (n : ℕ) :
    ∃ F : ∀ {X Y : Type w} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
      (C : Set X) [CWComplex C] (C' : Set Y) [CWComplex C'], (TopCat.of C ⟶ TopCat.of C') →
        ((cellularChainComplex C (ModuleCat.of R R)).homology n ⟶
          (cellularChainComplex C' (ModuleCat.of R R)).homology n),
      (∀ {X Y : Type w} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
        (C : Set X) [CWComplex C] (C' : Set Y) [CWComplex C'] {f : TopCat.of C ⟶ TopCat.of C'}
        (hf : IsCellular C C' f), F C C' f =
          HomologicalComplex.homologyMap (cellularChainComplexMap C C' hf (ModuleCat.of R R)) n) ∧
      (∀ {X : Type w} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
        F C C (𝟙 _) = 𝟙 _) ∧
      ∀ {X Y Z : Type w} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
        [TopologicalSpace Z] [T2Space Z] (C : Set X) [CWComplex C] (C' : Set Y) [CWComplex C']
        (C'' : Set Z) [CWComplex C''] (f : TopCat.of C ⟶ TopCat.of C')
        (g : TopCat.of C' ⟶ TopCat.of C''), F C C'' (f ≫ g) = F C C' f ≫ F C' C'' g := by
  obtain ⟨e, he⟩ := proposition_3_39 R n
  refine ⟨fun C _ C' _ f => (e C).hom ≫
    ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).map f ≫ (e C').inv,
    fun C _ C' _ _ hf => ?_, fun C _ => ?_, fun C _ C' _ C'' _ f g => ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 ?_)
    exact (he C C' hf).symm
  · beta_reduce
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]
  · simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- **Cells in one of three consecutive dimensions** (p. 58): if a CW complex has no cells of the
dimensions `q - 1` and `q + 1`, then its homology in degree `q` is isomorphic to the cellular chain
group, which is the free module on the `q`-cells. For `q = 0` the condition concerns only the
dimension `1`. -/
theorem section_3_6_free (q : ℕ) (h1 : IsEmpty (cell C (q + 1)))
    (h0 : ∀ m, m + 1 = q → IsEmpty (cell C m)) :
    Nonempty ((((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).obj
      (TopCat.of C) : ModuleCat.{w} R) ≃ₗ[R] (cell C q →₀ R)) := by
  have hsub : ∀ m, IsEmpty (cell C m) →
      Subsingleton ((cellularChainComplex C (ModuleCat.of R R)).X m) := fun m hm => by
    rw [cellularChainComplex_X]
    exact (cellularChainBasis C R m).repr.toEquiv.subsingleton
  let K := cellularChainComplex C (ModuleCat.of R R)
  let π := K.moduleCatKerHomologyClass (rfl : (ComplexShape.down ℕ).next q = _)
  have hker : LinearMap.ker (K.d q ((ComplexShape.down ℕ).next q)).hom = ⊤ := by
    rw [LinearMap.ker_eq_top]
    cases q with
    | zero => rw [K.shape 0 _ (by simp)]; rfl
    | succ m =>
      rw [ChainComplex.next_nat_succ]
      have := hsub m (h0 m rfl)
      exact LinearMap.ext fun _ => Subsingleton.elim _ _
  have hπ : Function.Bijective π := by
    refine ⟨(injective_iff_map_eq_zero π).2 fun z hz => ?_,
      K.moduleCatKerHomologyClass_surjective _⟩
    obtain ⟨y, hy⟩ := (((definition_3_38 C R q).2.2 _ rfl).2 z).1 hz
    have := hsub (q + 1) h1
    rw [Subsingleton.elim y 0, map_zero] at hy
    exact Subtype.ext hy.symm
  exact ⟨((cellularSingularHomologyIsoOfCWComplex C (ModuleCat.of R R) q).symm.toLinearEquiv.trans
    (LinearEquiv.ofBijective π hπ).symm).trans (((LinearEquiv.ofEq _ _ hker).trans
      Submodule.topEquiv).trans ((eqToIso (cellularChainComplex_X C _ q)).toLinearEquiv.trans
        (cellularChainBasis C R q).repr))⟩

end Cellular

end CombinatorialAlgebraicTopology
