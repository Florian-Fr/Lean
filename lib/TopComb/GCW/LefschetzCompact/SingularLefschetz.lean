module

public import TopComb.GCW.LefschetzCompact.CechLefschetz
public import TopComb.GCW.LefschetzCompact.DualTrace
public import TopComb.EulerCharacteristic.SingularComparison
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coefficients
public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber

@[expose] public section

/-!
# Lefschetz numbers in singular homology and in Čech cohomology

* `trace_singularHomologyMap_map`: for an extension of fields `K → L`, the trace of `φ_*` on
  `Hₙ(X; L)` is the image of the trace on `Hₙ(X; K)`;
* `IsENR.lefschetzNumber_eq_cech`: for a self-map `f` of a compact Euclidean neighbourhood retract
  and a field `k` of characteristic zero, the Lefschetz number of `f` in singular homology with
  coefficients in `k` is the one in rational Čech cohomology;
* `IsGENR.lefschetzNumber_smul_singular`: for a finite group acting on a compact `G`-ENR, the
  Lefschetz number of the translation by `g` in singular homology is `χ(X^g)`.

The spaces lie in the lowest universe, in which the comparison of Čech and singular cohomology is
available.
-/

noncomputable section

open Set CategoryTheory MulAction Module TauCeti

universe u

namespace TopComb

section BaseChange

variable {K L : Type u} [Field K] [Field L] (f : K →+* L)

/-- **Naturality of the change of coefficients**: extension of scalars along a homomorphism of
fields `K → L` takes the map `φ_*` on `Hₙ(X; K)` to the map `φ_*` on `Hₙ(X; L)`, up to isomorphisms
that depend only on the spaces. -/
theorem exists_extendScalars_singularHomology (n : ℕ) :
    ∃ E : ∀ X : TopCat.{u}, (ModuleCat.extendScalars.{u, u, u} f).obj
        (((singularChains K).obj X).homology n) ≅ ((singularChains L).obj X).homology n,
      ∀ (X Y : TopCat.{u}) (φ : X ⟶ Y), (ModuleCat.extendScalars.{u, u, u} f).map
          (HomologicalComplex.homologyMap ((singularChains K).map φ) n) ≫ (E Y).hom =
        (E X).hom ≫ HomologicalComplex.homologyMap ((singularChains L).map φ) n := by
  let _ := f.toAlgebra
  have hflat : f.Flat := (inferInstance : Module.Flat K L)
  have : Limits.PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} f) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
  let F : ModuleCat.{u} K ⥤ ModuleCat.{u} L := ModuleCat.extendScalars.{u, u, u} f
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  let e₀ : F.obj (ModuleCat.of K K) ≅ ModuleCat.of L L :=
    (TensorProduct.AlgebraTensorModule.rid K L L).toModuleIso
  let T : (singularChains K) ⋙ F.mapHomologicalComplex (.down ℕ) ≅ singularChains L :=
    Functor.isoWhiskerLeft TopCat.toSSet
      (SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of K K) ≪≫
        (SSet.chainComplexFunctor (ModuleCat.{u} L)).mapIso e₀)
  refine ⟨fun X => ((((singularChains K).obj X).sc n).mapHomologyIso F).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (T.app X), fun X Y φ => ?_⟩
  have h1 := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} K) (.down ℕ) n).map
      ((singularChains K).map φ)) F
  have h2 := congrArg (fun ψ => HomologicalComplex.homologyMap ψ n) (T.hom.naturality φ)
  simp only [HomologicalComplex.homologyMap_comp] at h2
  have h1' : F.map (HomologicalComplex.homologyMap ((singularChains K).map φ) n) ≫
      (((singularChains K).obj Y).sc n |>.mapHomologyIso F).inv =
      (((singularChains K).obj X).sc n |>.mapHomologyIso F).inv ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.down ℕ)).map
          ((singularChains K).map φ)) n := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact h1.symm
  change F.map _ ≫ _ ≫ HomologicalComplex.homologyMap (T.hom.app Y) n =
    (_ ≫ HomologicalComplex.homologyMap (T.hom.app X) n) ≫ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1').trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm)

variable {X : Type u} [TopologicalSpace X]

/-- The homology `Hₙ(X; L)` is `L ⊗_K Hₙ(X; K)`. -/
theorem nonempty_singularHomology_linearEquiv (n : ℕ) :
    let _ := f.toAlgebra
    Nonempty (TensorProduct K L (((singularChains K).obj (TopCat.of X)).homology n) ≃ₗ[L]
      ((singularChains L).obj (TopCat.of X)).homology n) :=
  let _ := f.toAlgebra
  ⟨((exists_extendScalars_singularHomology f n).choose (TopCat.of X)).toLinearEquiv⟩

/-- **Traces under an extension of fields**: `Tr(φ_*; Hₙ(X; L)) = Tr(φ_*; Hₙ(X; K))`. -/
theorem trace_singularHomologyMap_map (n : ℕ) (φ : C(X, X))
    [Module.Finite K (((singularChains K).obj (TopCat.of X)).homology n)] :
    LinearMap.trace L _ (φ.singularHomologyMap L n) =
      f (LinearMap.trace K _ (φ.singularHomologyMap K n)) := by
  let _ := f.toAlgebra
  obtain ⟨E, hE⟩ := exists_extendScalars_singularHomology f n
  have h := hE (TopCat.of X) (TopCat.of X) (TopCat.ofHom φ)
  refine Eq.trans ?_ (LinearMap.trace_baseChange (φ.singularHomologyMap K n) L)
  let e : TensorProduct K L (((singularChains K).obj (TopCat.of X)).homology n) ≃ₗ[L]
      ((singularChains L).obj (TopCat.of X)).homology n := (E (TopCat.of X)).toLinearEquiv
  rw [← LinearMap.trace_conj' _ e]
  congr 1
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) y).symm

/-- **Lefschetz numbers under an extension of fields**. -/
theorem lefschetzNumber_map (φ : C(X, X))
    [∀ n, Module.Finite K (((singularChains K).obj (TopCat.of X)).homology n)]
    (hN : ∃ N, ∀ n, N ≤ n → Subsingleton (((singularChains K).obj (TopCat.of X)).homology n)) :
    φ.lefschetzNumber L = f (φ.lefschetzNumber K) := by
  obtain ⟨N, hN⟩ := hN
  have hK : ∀ n ∉ Finset.range N,
      Subsingleton (((singularChains K).obj (TopCat.of X)).homology n) :=
    fun n hn => hN n (by simpa using hn)
  have hL : ∀ n ∉ Finset.range N,
      Subsingleton (((singularChains L).obj (TopCat.of X)).homology n) := fun n hn => by
    have := hK n hn
    let _ := f.toAlgebra
    obtain ⟨e⟩ := nonempty_singularHomology_linearEquiv (X := X) f n
    exact e.symm.toEquiv.subsingleton
  rw [ContinuousMap.lefschetzNumber_eq_sum hL, ContinuousMap.lefschetzNumber_eq_sum hK, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [trace_singularHomologyMap_map f, map_mul, map_pow, map_neg, map_one]

end BaseChange

section Comparison

open Cech

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- The rational singular homology of a compact Euclidean neighbourhood retract is
finite-dimensional. -/
theorem IsENR.finite_singularHomology_rat (h : IsENR X) (n : ℕ) :
    Module.Finite ℚ (((singularChains ℚ).obj (TopCat.of X)).homology n) := by
  have := h.metrizableSpace
  have h₁ := (gradedFG_cohomology_rat h.cohomologyFG).1 n
  have := h.isIso_cechToSingular ℚ ratCoeff.{0} n
  have h₂ := Module.Finite.equiv ((asIso (cechToSingular (TopCat.of X) ℚ ratCoeff.{0}
    n)).toLinearEquiv.trans (Smith.cohomologyDualEquiv.{0, 0} _ n))
  exact Module.finite_dual_iff ℚ |>.1 h₂

/-- The rational singular homology of a compact Euclidean neighbourhood retract vanishes in large
degrees. -/
theorem IsENR.exists_subsingleton_singularHomology_rat (h : IsENR X) :
    ∃ N, ∀ n, N ≤ n →
      Subsingleton (((singularChains ℚ).obj (TopCat.of X)).homology n) := by
  have := h.metrizableSpace
  obtain ⟨N, hN⟩ := (gradedFG_cohomology_rat h.cohomologyFG).2
  refine ⟨N + 1, fun n hn => ?_⟩
  have h₁ := hN n hn
  have := h.isIso_cechToSingular ℚ ratCoeff.{0} n
  have := h.finite_singularHomology_rat n
  have h₂ := ((asIso (cechToSingular (TopCat.of X) ℚ ratCoeff.{0}
    n)).toLinearEquiv.trans (Smith.cohomologyDualEquiv.{0, 0} _ n)).finrank_eq
  rw [finrank_zero_of_subsingleton] at h₂
  exact finrank_zero_iff.1 (Subspace.dual_finrank_eq.symm.trans h₂.symm)

/-- **Čech and singular Lefschetz numbers agree**: for a self-map `φ` of a compact Euclidean
neighbourhood retract `X`, `∑ (-1)ⁱ Tr(φ^*; Ȟⁱ(X; ℚ)) = ∑ (-1)ⁱ Tr(φ_*; Hᵢ(X; ℚ))`. -/
theorem IsENR.lefschetzNumber_rat_eq_cech (h : IsENR X) (φ : C(X, X)) :
    φ.lefschetzNumber ℚ = Cech.lefschetzNumber ∅ φ (empty_subset _) := by
  rw [ContinuousMap.lefschetzNumber_def, Cech.lefschetzNumber]
  refine finsum_congr fun n => congrArg ((-1) ^ n * ·) ?_
  have := h.finite_singularHomology_rat n
  have := h.isIso_cechToSingular ℚ ratCoeff.{0} n
  let e := (asIso (cechToSingular (TopCat.of X) ℚ ratCoeff.{0} n)).toLinearEquiv
  have hn := cohomologyMap_comp_cechToSingular (TopCat.ofHom φ) ℚ ratCoeff.{0} n
  refine (trace_cohomologyMap_eq ratCoeff.{0} n ((singularChains ℚ).map (TopCat.ofHom φ))
    ULift.moduleEquiv).symm.trans ?_
  rw [← LinearMap.trace_conj' _ e]
  congr 1
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hn) y).symm

variable (k : Type) [Field k] [CharZero k]

/-- **Lefschetz numbers over fields of characteristic zero**: for a self-map `φ` of a compact
Euclidean neighbourhood retract, the Lefschetz number in singular homology with coefficients in `k`
is the rational number `∑ (-1)ⁱ Tr(φ^*; Ȟⁱ(X; ℚ))`. -/
theorem IsENR.lefschetzNumber_eq_cech (h : IsENR X) (φ : C(X, X)) :
    φ.lefschetzNumber k = ((Cech.lefschetzNumber ∅ φ (empty_subset _) : ℚ) : k) := by
  have := h.finite_singularHomology_rat
  rw [lefschetzNumber_map (algebraMap ℚ k) φ h.exists_subsingleton_singularHomology_rat,
    h.lefschetzNumber_rat_eq_cech, eq_ratCast]

/-- The singular homology of a compact Euclidean neighbourhood retract with coefficients in a field
of characteristic zero is finite-dimensional in every degree and zero in large degrees. -/
theorem IsENR.gradedFG_singularHomology (h : IsENR X) :
    GradedFG k fun n => (((singularChains k).obj (TopCat.of X)).homology n : Type) := by
  have := h.finite_singularHomology_rat
  obtain ⟨N, hN⟩ := h.exists_subsingleton_singularHomology_rat
  let _ := (algebraMap ℚ k).toAlgebra
  refine ⟨fun n => ?_, N, fun n hn => ?_⟩
  · obtain ⟨e⟩ := nonempty_singularHomology_linearEquiv (X := X) (algebraMap ℚ k) n
    exact Module.Finite.equiv e
  · have := hN n hn.le
    obtain ⟨e⟩ := nonempty_singularHomology_linearEquiv (X := X) (algebraMap ℚ k) n
    exact e.symm.toEquiv.subsingleton

/-- **The Lefschetz number of a translation in singular homology**: for a finite group `G` acting
on a compact `G`-ENR `X` and `g ∈ G`, `∑ (-1)ⁱ Tr(g; Hᵢ(X; k)) = χ(X^g)`. -/
theorem IsGENR.lefschetzNumber_smul_singular {G : Type} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Finite G] [MulAction G X] [ContinuousConstSMul G X] (h : IsGENR G X)
    (g : G) : (smulMap g : C(X, X)).lefschetzNumber k = (eulerChar (fixedBy X g) ∅ : k) := by
  rw [h.isENR.lefschetzNumber_eq_cech k, h.lefschetzNumber_smul g, Rat.cast_intCast]

end Comparison

end TopComb
