module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TopComb.Trisp.Homology

/-!
# Singular chains as free modules on continuous maps

The singular chain complex of a space `X` with coefficients in a ring `k` is, in Mathlib, a complex
of coproducts indexed by the simplices of the singular set. This file identifies it with the complex
of the free modules on the continuous maps from the standard simplices to `X`, with the alternating
sums of the restrictions to the faces as boundary maps, and describes the singular homology as the
quotient of the cycles by the boundaries.

## Main definitions and results

* `TopComb.simplexFaceMap`: the inclusion of a face of the standard simplex;
* `TopComb.singularBoundary`: the boundary map on the free modules;
* `TopComb.singularFreeChains` and `TopComb.singularFreeChainsIso`: the complex of the free modules,
  and its isomorphism with the singular chain complex;
* `TopComb.singularCycles`, `TopComb.singularCycleClass`: the cycles and the homology class of a
  cycle, with `TopComb.singularCycleClass_surjective` and `TopComb.singularCycleClass_eq_zero_iff`;
* `TopComb.singularHomologyMap_singularCycleClass`: the map induced by a continuous map sends the
  class of a cycle to the class of the image of the cycle under the composition with the map.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicTopology Convexity

open scoped Simplicial

noncomputable section

universe u

namespace TopComb

/-- The inclusion of the face opposite to the vertex `i` into the standard simplex. -/
def simplexFaceMap {n : ℕ} (i : Fin (n + 2)) :
    C(StdSimplex ℝ (Fin (n + 1)), StdSimplex ℝ (Fin (n + 2))) :=
  ⟨StdSimplex.map i.succAbove, by fun_prop⟩

variable (X : TopCat.{u}) (k : Type u) [Ring k]

/-- The complex of the singular chains with coefficients in a ring. -/
abbrev singularChains : ChainComplex (ModuleCat.{u} k) ℕ :=
  (TopCat.toSSet.obj X).chainComplex (ModuleCat.of k k)

/-- The boundary map on the free modules on the continuous maps from the standard simplices to a
space: the alternating sum of the restrictions to the faces. -/
def singularBoundary (n : ℕ) : (C(StdSimplex ℝ (Fin (n + 2)), X) →₀ k) →ₗ[k]
    (C(StdSimplex ℝ (Fin (n + 1)), X) →₀ k) :=
  Finsupp.lsum ℕ fun σ => (LinearMap.toSpanSingleton k _
    (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single (σ.comp (simplexFaceMap i)) (1 : k)))

/-- The boundary of a singular simplex is the alternating sum of its restrictions to the faces. -/
@[simp]
theorem singularBoundary_single {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n + 2)), X)) :
    singularBoundary X k n (Finsupp.single σ 1) = ∑ i : Fin (n + 2),
      (-1 : ℤ) ^ i.val • Finsupp.single (σ.comp (simplexFaceMap i)) 1 := by
  simp [singularBoundary]

/-- A continuous map from the standard simplex as a simplex of the singular set. -/
def singularSimplexEquiv (n : ℕ) :
    C(StdSimplex ℝ (Fin (n + 1)), X) ≃ (TopCat.toSSet.obj X) _⦋n⦌ :=
  (X.toSSetObjEquiv (op ⦋n⦌)).symm

/-- The faces of a simplex of the singular set are the restrictions to the faces. -/
theorem singularSimplexEquiv_δ {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n + 2)), X)) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj X).δ i (singularSimplexEquiv X (n + 1) σ) =
      singularSimplexEquiv X n (σ.comp (simplexFaceMap i)) :=
  TopCat.toSSetObjEquiv_symm_naturality (SimplexCategory.δ i) σ

/-- The singular chains with coefficients in a ring as the free module on the continuous maps from
the standard simplex. -/
def singularChainXIso (n : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k k)).X n ≅
      ModuleCat.of k (C(StdSimplex ℝ (Fin (n + 1)), X) →₀ k) :=
  ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of k k) n).coconePointUniqueUpToIso
    (GluingData.isColimitFinsuppCofan k ((TopCat.toSSet.obj X) _⦋n⦌)) ≪≫
      (Finsupp.domLCongr (singularSimplexEquiv X n).symm).toModuleIso

/-- The isomorphism of the singular chains with the free module sends a simplex to its basis
vector. -/
@[reassoc]
theorem ιChainComplex_singularChainXIso_hom {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    (TopCat.toSSet.obj X).ιChainComplex (singularSimplexEquiv X n σ) ≫
      (singularChainXIso X k n).hom = ModuleCat.ofHom (Finsupp.lsingle (R := k) σ) := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of k k) n)
    (GluingData.isColimitFinsuppCofan k ((TopCat.toSSet.obj X) _⦋n⦌)) ⟨singularSimplexEquiv X n σ⟩
  let D : ((TopCat.toSSet.obj X) _⦋n⦌ →₀ k) ≃ₗ[k] (C(StdSimplex ℝ (Fin (n + 1)), X) →₀ k) :=
    Finsupp.domLCongr (M := k) (R := k) (singularSimplexEquiv X n).symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (fun g => g ≫ D.toModuleIso.hom) h).trans
    (ModuleCat.hom_ext (LinearMap.ext_ring ?_)))
  change D (Finsupp.single (singularSimplexEquiv X n σ) (1 : k)) = Finsupp.single σ 1
  simp [D]

/-- The isomorphisms of the singular chains with free modules are compatible with the boundary
maps. -/
theorem singularChainXIso_hom_boundary (n : ℕ) :
    (singularChainXIso X k (n + 1)).hom ≫ ModuleCat.ofHom (singularBoundary X k n) =
      ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k k)).d (n + 1) n ≫
        (singularChainXIso X k n).hom := by
  refine SSet.chainComplex_hom_ext fun s => ?_
  obtain ⟨σ, rfl⟩ := (singularSimplexEquiv X (n + 1)).surjective s
  rw [← Category.assoc, ιChainComplex_singularChainXIso_hom, ← Category.assoc,
    SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, singularSimplexEquiv_δ, ιChainComplex_singularChainXIso_hom]
  ext
  simp

/-- The composite of two boundary maps vanishes. -/
theorem singularBoundary_comp (n : ℕ) :
    singularBoundary X k n ∘ₗ singularBoundary X k (n + 1) = 0 := by
  have h : ModuleCat.ofHom (singularBoundary X k (n + 1)) ≫
      ModuleCat.ofHom (singularBoundary X k n) = 0 := by
    rw [← cancel_epi (singularChainXIso X k (n + 1 + 1)).hom, ← Category.assoc,
      singularChainXIso_hom_boundary, Category.assoc, singularChainXIso_hom_boundary,
      HomologicalComplex.d_comp_d_assoc, zero_comp, comp_zero]
  exact congrArg ModuleCat.Hom.hom h

/-- The complex of the free modules on the continuous maps from the standard simplices. -/
def singularFreeChains : ChainComplex (ModuleCat.{u} k) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of k (C(StdSimplex ℝ (Fin (n + 1)), X) →₀ k))
    (fun n => ModuleCat.ofHom (singularBoundary X k n))
    fun n => ModuleCat.hom_ext (singularBoundary_comp X k n)

/-- The differential of the complex of free modules. -/
theorem singularFreeChains_d (n : ℕ) :
    (singularFreeChains X k).d (n + 1) n = ModuleCat.ofHom (singularBoundary X k n) :=
  ChainComplex.of_d (fun n => ModuleCat.of k (C(StdSimplex ℝ (Fin (n + 1)), X) →₀ k))
    (fun n => ModuleCat.ofHom (singularBoundary X k n)) n

/-- The singular chain complex with coefficients in a ring is the complex of the free modules on
the continuous maps from the standard simplices. -/
def singularFreeChainsIso :
    ((singularChainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k k)).obj X ≅
      singularFreeChains X k :=
  HomologicalComplex.Hom.isoOfComponents (singularChainXIso X k) (by
    rintro i j (rfl : j + 1 = i)
    rw [singularFreeChains_d]
    exact singularChainXIso_hom_boundary X k j)

/-- The chain map of a continuous map on the free modules: it sends a singular simplex `σ` to the
composite of `σ` with the map. -/
def singularPushforward {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    (C(StdSimplex ℝ (Fin (n + 1)), X) →₀ k) →ₗ[k] (C(StdSimplex ℝ (Fin (n + 1)), Y) →₀ k) :=
  Finsupp.lmapDomain k k fun σ => f.hom.comp σ

/-- The image of a singular simplex under a continuous map is the composite. -/
theorem singularPushforward_single {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ}
    (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    singularPushforward k f n (Finsupp.single σ 1) = Finsupp.single (f.hom.comp σ) 1 :=
  Finsupp.mapDomain_single

/-- The composition with a continuous map commutes with the boundary maps. -/
theorem singularBoundary_comp_pushforward {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    singularBoundary Y k n ∘ₗ singularPushforward k f (n + 1) =
      singularPushforward k f n ∘ₗ singularBoundary X k n := by
  refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, singularPushforward_single,
    singularBoundary_single, map_sum, map_zsmul]
  rfl

/-- The isomorphisms with the free modules are compatible with continuous maps. -/
theorem singularChainXIso_hom_pushforward {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    (singularChainXIso X k n).hom ≫ ModuleCat.ofHom (singularPushforward k f n) =
      (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of k k)).f n ≫
        (singularChainXIso Y k n).hom := by
  refine SSet.chainComplex_hom_ext fun s => ?_
  obtain ⟨σ, rfl⟩ := (singularSimplexEquiv X n).surjective s
  have h : (TopCat.toSSet.obj X).ιChainComplex (singularSimplexEquiv X n σ) ≫
      (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of k k)).f n =
        (TopCat.toSSet.obj Y).ιChainComplex (singularSimplexEquiv Y n (f.hom.comp σ)) :=
    SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map f) (ModuleCat.of k k)
      (singularSimplexEquiv X n σ)
  rw [ιChainComplex_singularChainXIso_hom_assoc, ← Category.assoc, h,
    ιChainComplex_singularChainXIso_hom]
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  exact (Finsupp.mapDomain_single (f := fun σ => f.hom.comp σ) (a := σ) (b := (1 : k)))

/-- The singular `n`-cycles: in degree `0` all chains, in positive degrees the kernel of the
boundary map. -/
def singularCycles (n : ℕ) : Submodule k (C(StdSimplex ℝ (Fin (n + 1)), X) →₀ k) :=
  match n with
  | 0 => ⊤
  | n + 1 => LinearMap.ker (singularBoundary X k n)

private theorem inv_boundary {n : ℕ} (z : C(StdSimplex ℝ (Fin (n + 2)), X) →₀ k) :
    (singularChainXIso X k n).inv (singularBoundary X k n z) =
      (singularChains X k).d (n + 1) n ((singularChainXIso X k (n + 1)).inv z) := by
  have h : ModuleCat.ofHom (singularBoundary X k n) ≫ (singularChainXIso X k n).inv =
      (singularChainXIso X k (n + 1)).inv ≫ (singularChains X k).d (n + 1) n := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact singularChainXIso_hom_boundary X k n
  exact congrArg (fun g => g.hom z) h

/-- A chain is a cycle of the singular chain complex if and only if the corresponding element of the
free module is a cycle. -/
theorem singularChains_d_inv_eq_zero_iff {n m : ℕ} (hm : (ComplexShape.down ℕ).next n = m)
    (z : C(StdSimplex ℝ (Fin (n + 1)), X) →₀ k) :
    (singularChains X k).d n m ((singularChainXIso X k n).inv z) = 0 ↔
      z ∈ singularCycles X k n := by
  cases n with
  | zero =>
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    rw [(singularChains X k).shape 0 m (by simp)]
    rfl
  | succ n =>
    obtain rfl : n = m := (ChainComplex.next_nat_succ n).symm.trans hm
    rw [← inv_boundary, singularCycles, LinearMap.mem_ker]
    exact map_eq_zero_iff _ (singularChainXIso X k n).toLinearEquiv.symm.injective

/-- The inclusion of the singular cycles into the chains of the singular chain complex. -/
def singularCyclesInclusion (n : ℕ) : singularCycles X k n →ₗ[k] (singularChains X k).X n :=
  (singularChainXIso X k n).inv.hom ∘ₗ (singularCycles X k n).subtype

/-- The homology class of a singular cycle. It identifies the singular homology with the quotient of
the cycles by the boundaries: see `singularCycleClass_surjective` and
`singularCycleClass_eq_zero_iff`. -/
def singularCycleClass (n : ℕ) : singularCycles X k n →ₗ[k]
    ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj X :=
  (singularChains X k).moduleCatHomologyClass (Z := singularCycles X k n)
    (rfl : (ComplexShape.down ℕ).next n = _)
    (singularCyclesInclusion X k n)
    fun z => (singularChains_d_inv_eq_zero_iff X k rfl z.1).2 z.2

/-- Every singular homology class is the class of a cycle. -/
theorem singularCycleClass_surjective (n : ℕ) : Function.Surjective (singularCycleClass X k n) := by
  refine (singularChains X k).moduleCatHomologyClass_surjective (Z := singularCycles X k n)
    (rfl : (ComplexShape.down ℕ).next n = _) (singularCyclesInclusion X k n) _ fun x hx => ?_
  have h : (singularChainXIso X k n).inv ((singularChainXIso X k n).hom x) = x :=
    (singularChainXIso X k n).hom_inv_id_apply x
  exact ⟨⟨(singularChainXIso X k n).hom x,
    (singularChains_d_inv_eq_zero_iff X k rfl _).1 (by rwa [h])⟩, h⟩

/-- The homology class of a singular cycle vanishes if and only if the cycle is a boundary. -/
theorem singularCycleClass_eq_zero_iff {n : ℕ} (z : singularCycles X k n) :
    singularCycleClass X k n z = 0 ↔ z.1 ∈ LinearMap.range (singularBoundary X k n) := by
  refine ((singularChains X k).moduleCatHomologyClass_eq_zero_iff (Z := singularCycles X k n)
    (rfl : (ComplexShape.down ℕ).next n = _) (singularCyclesInclusion X k n) _
      (ChainComplex.prev ℕ n) z).trans ?_
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(singularChainXIso X k (n + 1)).hom y,
      (singularChainXIso X k n).toLinearEquiv.symm.injective ?_⟩
    refine (inv_boundary X k _).trans (Eq.trans ?_ hy)
    exact congrArg _ ((singularChainXIso X k (n + 1)).hom_inv_id_apply y)
  · rintro ⟨y, hy⟩
    exact ⟨(singularChainXIso X k (n + 1)).inv y, (inv_boundary X k y).symm.trans
      (congrArg _ hy)⟩

/-- The image of a singular cycle under a continuous map is a cycle, and the map induced on the
singular homology sends the class of the cycle to the class of its image. -/
theorem singularHomologyMap_singularCycleClass {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ}
    (z : singularCycles X k n) : ∃ hz : singularPushforward k f n z.1 ∈ singularCycles Y k n,
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map f
        (singularCycleClass X k n z) = singularCycleClass Y k n ⟨_, hz⟩ := by
  let φ : singularChains X k ⟶ singularChains Y k :=
    SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of k k)
  have hφ : ∀ z, φ.f n ((singularChainXIso X k n).inv z) =
      (singularChainXIso Y k n).inv (singularPushforward k f n z) := fun z => by
    have h : (singularChainXIso X k n).inv ≫ φ.f n =
        ModuleCat.ofHom (singularPushforward k f n) ≫ (singularChainXIso Y k n).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact (singularChainXIso_hom_pushforward k f n).symm
    exact congrArg (fun g => g.hom z) h
  have hz : ∀ z : singularCycles X k n, singularPushforward k f n z.1 ∈ singularCycles Y k n :=
    fun z => by
      rw [← singularChains_d_inv_eq_zero_iff Y k rfl, ← hφ]
      exact φ.d_apply_eq_zero_of_d_apply_eq_zero _ _ _
        ((singularChains_d_inv_eq_zero_iff X k rfl _).2 z.2)
  have key := HomologicalComplex.homologyMap_moduleCatHomologyClass
    (Z := singularCycles X k n) (Z' := singularCycles Y k n)
    (rfl : (ComplexShape.down ℕ).next n = _) (singularCyclesInclusion X k n)
    (fun z => (singularChains_d_inv_eq_zero_iff X k rfl z.1).2 z.2) φ
    (singularCyclesInclusion Y k n)
    (fun z => (singularChains_d_inv_eq_zero_iff Y k rfl z.1).2 z.2)
    ((singularPushforward k f n).restrict fun z h => hz ⟨z, h⟩) (fun z => hφ z.1) z
  exact ⟨hz z, key⟩

end TopComb
