module

public import TopComb.EquivariantHomotopy.LefschetzIndex.PairHomology
public import TopComb.EquivariantHomotopy.StableStem.SelfDegree
public import TopComb.LensSpace.MapDegree
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coefficients
public import TauCeti.AlgebraicTopology.Sphere.Puncture

/-!
# The rational homology of the one-point compactification of a vector space

Let `E` be a real vector space of dimension `n` and `S^E` its one-point compactification.

* `TopComb.PairHomology.exists_generator`: `Hₙ(E, E ∖ 0; k)` is one-dimensional;
  `TopComb.PairHomology.subsingleton_rel_compl_zero`: the other groups vanish;
* `TopComb.PairHomology.bijective_map_coe`: `(E, E ∖ K) → (S^E, S^E ∖ K)` induces isomorphisms, for
  compact `K`;
* `TopComb.PairHomology.bijective_ofAbs_onePoint`: `Hₙ(S^E; k) → Hₙ(S^E, S^E ∖ 0; k)` is bijective;
* `TopComb.PairHomology.singularHomologyMap_onePoint`: a self-map of `S^E` acts on `Hₙ(S^E; ℚ)` as
  multiplication by its degree `TopComb.selfMapDegree`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti Set Metric Module OnePoint

namespace TopComb.PairHomology

section Local

variable (k : Type) [Field k] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

theorem subsingleton_rel_compl_zero (h : finrank ℝ E = n) (m : ℕ) (hm : m ≠ n) :
    Subsingleton (Rel k E ({0}ᶜ : Set E) m) :=
  ModuleCat.subsingleton_of_isZero (isZero_singularHomology_complSingleton_of_ne
    (𝟙_ (ModuleCat.{0} k)) (OpenPartialHomeomorph.refl E) (x := (0 : E)) (mem_univ _) h hm)

omit [FiniteDimensional ℝ E] in
/-- The group `Hₙ(E, E ∖ 0; k)` is one-dimensional. -/
theorem exists_generator (h : finrank ℝ E = n + 1) :
    ∃ o : Rel k E ({0}ᶜ : Set E) (n + 1), o ≠ 0 ∧ ∀ z, ∃ t : k, z = t • o := by
  let e : Rel k E ({0}ᶜ : Set E) (n + 1) ≃ₗ[k] k :=
    (singularHomologyComplSingletonIsoOfFinrankEq (𝟙_ (ModuleCat.{0} k))
      (OpenPartialHomeomorph.refl E) (x := (0 : E)) (mem_univ _) h).toLinearEquiv
  refine ⟨e.symm 1, fun h ↦ one_ne_zero ((LinearEquiv.map_eq_zero_iff _).1 h), fun z ↦ ⟨e z, ?_⟩⟩
  rw [← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]

omit [FiniteDimensional ℝ E] in
/-- The inclusion of `(E, E ∖ B)` into `(E, E ∖ 0)` induces isomorphisms, for a closed ball `B`. -/
theorem bijective_map_id_closedBall {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ x ∈ (closedBall (0 : E) R)ᶜ, ContinuousMap.id E x ∈ ({0}ᶜ : Set E)) (m : ℕ) :
    Function.Bijective (map k (ContinuousMap.id E) h m) := by
  have h1 := isIso_singularHomologyMap_compl_of_starConvex (𝟙_ (ModuleCat.{0} k))
    ((convex_closedBall (0 : E) R).starConvex (mem_closedBall_self hR)) (mem_closedBall_self hR)
    isBounded_closedBall m
  exact ConcreteCategory.bijective_of_isIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap
    (𝟙 (TopCat.of E)) _) _ m)

/-- The inclusion of `E` into its one-point compactification. -/
def coeMap (E : Type) [TopologicalSpace E] : C(E, OnePoint E) := ⟨(↑), continuous_coe⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem coeMap_mem (K : Set E) :
    ∀ x ∈ Kᶜ, coeMap E x ∈ (((↑) : E → OnePoint E) '' K)ᶜ :=
  fun _ hx h ↦ hx ((OnePoint.coe_injective.mem_set_image).1 h)

omit [NormedSpace ℝ E] in
/-- The inclusion of `(E, E ∖ K)` into `(S^E, S^E ∖ K)` induces isomorphisms, for compact `K`. -/
theorem bijective_map_coe [ProperSpace E] {K : Set E} (hK : IsCompact K) (m : ℕ) :
    Function.Bijective (map k (coeMap E) (coeMap_mem K) m) := by
  let U : Set (OnePoint E) := range ((↑) : E → OnePoint E)
  have hU : IsOpen U := isOpen_range_coe
  have hK' : IsClosed (((↑) : E → OnePoint E) '' K) := (hK.image continuous_coe).isClosed
  have h1 := bijective_map_of_excision k hU hK' (image_subset_range _ _) m
  let e : E ≃ₜ U := isOpenEmbedding_coe.isEmbedding.toHomeomorph
  have he : ∀ x, x ∈ Kᶜ ↔ e x ∈ (Subtype.val ⁻¹' (((↑) : E → OnePoint E) '' K)ᶜ : Set U) :=
    fun x ↦ not_congr (OnePoint.coe_injective.mem_set_image).symm
  have h2 := bijective_map_homeomorph k e he m
  have h3 (x) := map_map k (f := (e : C(E, U))) (g := ContinuousMap.subtypeVal U)
    (fun x hx ↦ (he x).1 hx) (D := (((↑) : E → OnePoint E) '' K)ᶜ) (fun _ h ↦ h) (n := m) x
  exact (funext h3 : _ ∘ _ = _) ▸ h1.comp h2

/-- The complement of `0` in `S^E` is contractible. -/
theorem contractibleSpace_onePoint_compl (h : 2 ≤ finrank ℝ E) (z : OnePoint E) :
    ContractibleSpace ({z}ᶜ : Set (OnePoint E)) := by
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ E = m + 2 := ⟨finrank ℝ E - 2, by omega⟩
  let e := onePointSphereHomeomorph hm
  exact (e.subtype (q := (· ∈ ({e z}ᶜ : Set _))) fun v ↦
    not_congr e.injective.eq_iff.symm).contractibleSpace_iff.2
      (contractibleSpace_sphere_compl_singleton _)

theorem bijective_ofAbs_onePoint (h : 2 ≤ finrank ℝ E) (z : OnePoint E) (m : ℕ) :
    Function.Bijective (ofAbs k ({z}ᶜ : Set (OnePoint E)) (m + 1)) := by
  have : ContractibleSpace (TopPair.ofSubset (X := TopCat.of (OnePoint E)) ({z}ᶜ)).snd :=
    contractibleSpace_onePoint_compl h z
  exact ConcreteCategory.bijective_of_isIso
    ((TopPair.ofSubset (X := TopCat.of (OnePoint E)) ({z}ᶜ)).singularHomologyπ
      (𝟙_ (ModuleCat.{0} k)) (m + 1))

end Local

section Degree

/-- **Naturality of the extension of scalars** from integral to rational homology. -/
theorem exists_extendScalars_int (n : ℕ) :
    ∃ E : ∀ X : TopCat.{0}, (ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℚ)).obj
        (((singularChains ℤ).obj X).homology n) ≅ ((singularChains ℚ).obj X).homology n,
      ∀ (X Y : TopCat.{0}) (φ : X ⟶ Y), (ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℚ)).map
          (HomologicalComplex.homologyMap ((singularChains ℤ).map φ) n) ≫ (E Y).hom =
        (E X).hom ≫ HomologicalComplex.homologyMap ((singularChains ℚ).map φ) n := by
  let f := Int.castRingHom ℚ
  let _ := f.toAlgebra
  let F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℚ := ModuleCat.extendScalars.{0, 0, 0} f
  have : Limits.PreservesFiniteLimits F := ModuleCat.preservesFiniteLimits_extendScalars_intCastRat
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  let e₀ : F.obj (ModuleCat.of ℤ ℤ) ≅ ModuleCat.of ℚ ℚ :=
    (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).toModuleIso
  let T : (singularChains ℤ) ⋙ F.mapHomologicalComplex (.down ℕ) ≅ singularChains ℚ :=
    Functor.isoWhiskerLeft TopCat.toSSet
      (SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of ℤ ℤ) ≪≫
        (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).mapIso e₀)
  refine ⟨fun X ↦ ((((singularChains ℤ).obj X).sc n).mapHomologyIso F).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (T.app X), fun X Y φ ↦ ?_⟩
  have h1 := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (.down ℕ) n).map
      ((singularChains ℤ).map φ)) F
  have h2 := congrArg (fun ψ ↦ HomologicalComplex.homologyMap ψ n) (T.hom.naturality φ)
  simp only [HomologicalComplex.homologyMap_comp] at h2
  have h1' : F.map (HomologicalComplex.homologyMap ((singularChains ℤ).map φ) n) ≫
      (((singularChains ℤ).obj Y).sc n |>.mapHomologyIso F).inv =
      (((singularChains ℤ).obj X).sc n |>.mapHomologyIso F).inv ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.down ℕ)).map
          ((singularChains ℤ).map φ)) n := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact h1.symm
  change F.map _ ≫ _ ≫ HomologicalComplex.homologyMap (T.hom.app Y) n =
    (_ ≫ HomologicalComplex.homologyMap (T.hom.app X) n) ≫ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1').trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm)

/-- If a self-map acts on integral homology as an integer, it acts on rational homology as the same
integer. -/
theorem singularHomologyMap_rat_of_int {X : Type} [TopologicalSpace X] (f : C(X, X)) (n : ℕ) (d : ℤ)
    (h : f.singularHomologyMap ℤ n = d • LinearMap.id) (x : Abs ℚ X n) :
    f.singularHomologyMap ℚ n x = (d : ℚ) • x := by
  obtain ⟨E, hE⟩ := exists_extendScalars_int n
  let F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℚ :=
    ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℚ)
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  have h1 := hE (TopCat.of X) (TopCat.of X) (TopCat.ofHom f)
  have h2 : HomologicalComplex.homologyMap ((singularChains ℤ).map (TopCat.ofHom f)) n =
      d • 𝟙 _ := ModuleCat.hom_ext h
  have h3 : F.map (HomologicalComplex.homologyMap ((singularChains ℤ).map (TopCat.ofHom f)) n) =
      d • 𝟙 _ := by
    rw [h2, F.map_zsmul, F.map_id]
  have h4 : HomologicalComplex.homologyMap ((singularChains ℚ).map (TopCat.ofHom f)) n =
      d • 𝟙 _ := by
    rw [← cancel_epi (E (TopCat.of X)).hom, ← h1]
    refine (congrArg (· ≫ (E (TopCat.of X)).hom) h3).trans ?_
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Category.comp_id]
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h4) x).trans ?_
  rw [Int.cast_smul_eq_zsmul]
  rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The degree and rational homology**: a self-map of `S^E`, for `dim E ≥ 2`, acts on `Hₙ(S^E; ℚ)`
as multiplication by its degree. -/
theorem singularHomologyMap_onePoint {n : ℕ} (h : finrank ℝ E = n) (hn : 2 ≤ n)
    (f : C(OnePoint E, OnePoint E)) (x : Abs ℚ (OnePoint E) n) :
    f.singularHomologyMap ℚ n x = (selfMapDegree n f : ℚ) • x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let S := sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1
  let e : OnePoint E ≃ₜ S := onePointSphereHomeomorph h
  let a : C(OnePoint E, S) := e
  let b : C(S, OnePoint E) := e.symm
  let g : C(S, S) := (a.comp f).comp b
  have hg (z) : e (f z) = g (e z) := by simp [g, a, b]
  have hd : selfMapDegree (m + 2) f = g.sphereDegree := by
    obtain ⟨o⟩ := nonempty_sphere_cohomologyOrientation
      (V := EuclideanSpace ℝ (Fin (m + 3))) (n := m) finrank_euclideanSpace_fin
    rw [selfMapDegree_eq_of_semiconj e hg, selfMapDegree_eq o,
      mapDegree_eq_sphereDegree finrank_euclideanSpace_fin]
  rw [hd]
  have h1 := singularHomologyMap_rat_of_int g (m + 2) g.sphereDegree
    (g.singularHomologyMap_eq_sphereDegree_smul (m := m + 1) finrank_euclideanSpace_fin)
    (a.singularHomologyMap ℚ (m + 2) x)
  have h2 : g.comp a = a.comp f := ContinuousMap.ext fun z ↦ (hg z).symm
  rw [← ContinuousMap.singularHomologyMap_comp, h2, ContinuousMap.singularHomologyMap_comp] at h1
  have h3 := congrArg (b.singularHomologyMap ℚ (m + 2)) h1
  have h4 : b.comp a = ContinuousMap.id _ := ContinuousMap.ext e.symm_apply_apply
  have h5 (y) : b.singularHomologyMap ℚ (m + 2) (a.singularHomologyMap ℚ (m + 2) y) = y := by
    rw [← ContinuousMap.singularHomologyMap_comp, h4, ContinuousMap.singularHomologyMap_id]
  rwa [map_smul, h5, h5] at h3

end Degree

end TopComb.PairHomology
