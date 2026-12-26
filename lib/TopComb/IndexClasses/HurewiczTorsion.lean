module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Relative
public import TopComb.StableTorsion.StableRange
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.AlgebraicTopology.Cellular.Homology
import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Basic
import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import TauCeti.Topology.CWComplex.Abstract.Classical
import TauCeti.Topology.UnitInterval.Contractible

@[expose] public section

/-!
# The Hurewicz homomorphism in the stable range is an isomorphism up to torsion

Let `X` be a space with `πₖ(X) = 0` for `k < N`, where `N ≥ 2`. The Hurewicz homomorphism
`π_L(X, x) → H_L(X; ℤ)` has the following properties.

* **The kernel is torsion** (`TopComb.IndexClasses.isOfFinAddOrder_of_hurewicz`): if
  `N ≤ L ≤ 2 N - 2` and the Hurewicz class of `a` has finite order, then so has `a`.
* **The cokernel is torsion** (`TopComb.IndexClasses.exists_hurewicz_eq_zsmul`): if
  `N ≤ L ≤ 2 N - 1`, then every class of `H_L(X; ℤ)` has a nonzero multiple that is a Hurewicz
  class.

The second statement follows from the first one for the `(L - 1)`-skeleton `A` of a CW
approximation: a class of `H_L(X, A)` is the Hurewicz class of an element of `π_L(X, A)`, whose
boundary has finite order in `π_{L-1}(A)`.
-/

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti MonoidalCategory Set Limits
open scoped Topology.Homotopy

namespace TopComb.IndexClasses

open StableTorsion

/-- The homomorphism `Hₙ(X; ℤ) → Hₙ(Y; ℤ)` of a map. -/
abbrev intMap {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X →ₗ[ℤ]
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj Y :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map f).hom

/-- **Rational isomorphisms have torsion kernel on integral homology.** -/
theorem isOfFinAddOrder_of_intMap {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (hf : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).map f))
    {z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X}
    (hz : IsOfFinAddOrder (intMap f n z)) : IsOfFinAddOrder z := by
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  let e₁ := Functor.singularHomologyFunctorObjCompIso (tensorLeft (ModuleCat.of ℤ ℚ))
    (ModuleCat.of ℤ ℤ) n
  let e₂ := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
    (TensorProduct.rid ℤ ℚ).toModuleIso
  let e₃ := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
      (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ℚ) ℚ).symm ≪≫
    (Functor.singularHomologyFunctorObjCompIso
      (ModuleCat.restrictScalars.{0} (algebraMap ℤ ℚ)) (ModuleCat.of ℚ ℚ) n).symm
  let e := e₁ ≪≫ e₂ ≪≫ e₃
  have h₁ : IsIso ((((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)) ⋙
      ModuleCat.restrictScalars.{0} (algebraMap ℤ ℚ)).map f) := by
    rw [Functor.comp_map]
    infer_instance
  have h₂ : IsIso ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)) ⋙
      tensorLeft (ModuleCat.of ℤ ℚ)).map f) := (NatIso.isIso_map_iff e f).2 h₁
  have h₃ : Function.Injective ((intMap f n).lTensor ℚ) :=
    ((ConcreteCategory.isIso_iff_bijective _).1 h₂).1
  have key (Z : TopCat.{0})
      (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj Z) :
      IsOfFinAddOrder z ↔ TensorProduct.mk ℤ ℚ _ 1 z = 0 := by
    rw [IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ), isOfFinAddOrder_iff_zsmul_eq_zero]
    constructor
    · rintro ⟨a, ha, h⟩
      exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, (int_smul_eq_zsmul _ _ _).trans h⟩
    · rintro ⟨a, h⟩
      exact ⟨a, nonZeroDivisors.coe_ne_zero a, (int_smul_eq_zsmul _ _ _).symm.trans h⟩
  rw [key] at hz ⊢
  exact h₃ ((LinearMap.lTensor_tmul ..).trans (hz.trans (map_zero _).symm))

/-- The induction on `d = L - N`, with `N = n + 2`. -/
private theorem isOfFinAddOrder_of_hurewicz_of_add (d : ℕ) :
    ∀ (n l : ℕ) {Z : Type} [TopologicalSpace Z] (z : Z), ConnectedBelow (n + 2) Z →
      l + 1 = n + 2 + d → l + 1 ≤ 2 * (n + 2) - 2 →
      ∀ a : Additive (HomotopyGroup (Fin (l + 1)) Z z),
        IsOfFinAddOrder (HomotopyGroup.hurewiczIntHom Z z l a) → IsOfFinAddOrder a := by
  induction d with
  | zero =>
    intro n l Z _ z hZ hl _ a ha
    obtain rfl : l = n + 1 := by omega
    let e := HomotopyGroup.hurewiczAddEquiv fun k hk ↦ hZ.subsingleton k hk z
    have h : e a = HomotopyGroup.hurewiczIntHom Z z (n + 1) a :=
      HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom _ _
    rw [← h] at ha
    exact (e.injective.isOfFinAddOrder_iff (f := e.toAddMonoidHom)).1 ha
  | succ d ih =>
    intro n l Z _ z hZ hl hl' a₀ ha₀
    have := hZ.pathConnectedSpace (by omega)
    let X := cwApproximation (TopCat.of Z) z
    let f := (cwApproximationMap (TopCat.of Z) z).hom
    let x := cwApproximationBasepoint (TopCat.of Z) z
    have hfx : f x = z := cwApproximationMap_cwApproximationBasepoint (TopCat.of Z) z
    have hf : f.IsWeakHomotopyEquivalence :=
      isWeakHomotopyEquivalence_cwApproximationMap (TopCat.of Z) z
    have hX : ConnectedBelow (n + 2) X := ⟨⟨x⟩, fun k hk y ↦ by
      have := hZ.subsingleton k hk (f y)
      exact (hf.bijective k y).injective.subsingleton⟩
    obtain ⟨a, ha⟩ := ((HomotopyGroup.bijective_map_congr rfl rfl hfx).1
      (hf.bijective (l + 1) x)).surjective (Additive.toMul a₀)
    have haX : IsOfFinAddOrder (HomotopyGroup.hurewiczIntHom X x l (Additive.ofMul a)) := by
      have h₁ := hf.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) (l + 1)
      have h₂ := HomotopyGroup.hurewiczIntHom_map f hfx a
      rw [show Additive.ofMul (HomotopyGroup.map f hfx a) = a₀ from congrArg _ ha] at h₂
      rw [h₂] at ha₀
      exact (((ConcreteCategory.isIso_iff_bijective _).1 h₁).1.isOfFinAddOrder_iff
        (f := (intMap (TopCat.ofHom f) (l + 1)).toAddMonoidHom)).1 ha₀
    suffices h : IsOfFinOrder a by
      have h1 := (HomotopyGroup.mapHom f hfx).isOfFinOrder h
      exact (isOfFinAddOrder_ofMul_iff (x := Additive.toMul a₀)).2 (ha ▸ h1)
    -- attach cells along a maximal independent family
    obtain ⟨ι, p, hp, hπ⟩ := exists_isAddTorsion_homotopyGroup_cellAttachment (n := n) x
    let φ : ι → (TopCat.diskBoundary (n + 2 + 1) ⟶ X) :=
      fun i ↦ _root_.GenLoop.diskBoundaryMap (p i)
    let Y := cellAttachment φ
    let y : Y := cellAttachmentIncl φ x
    have hY : ConnectedBelow (n + 2) Y := hX.cellAttachment φ
    have := hY.pathConnectedSpace (by omega)
    -- the kernel of `π_L(X) → π_L(Y)` is a torsion group
    refine (hasTorsionKernel_cellAttachmentIncl_of_lt (m := l) φ hX (by omega) hl').isOfFinOrder
      (x := x) ?_
    let b := HomotopyGroup.map (cellAttachmentIncl φ).hom (rfl : _ = y) a
    have hb : IsOfFinAddOrder (HomotopyGroup.hurewiczIntHom Y y l (Additive.ofMul b)) := by
      rw [HomotopyGroup.hurewiczIntHom_map]
      exact (intMap (cellAttachmentIncl φ) (l + 1)).toAddMonoidHom.isOfFinAddOrder haX
    change IsOfFinOrder b
    -- the `(n + 2)`-connected cover of `Y`
    let C := nConnectedCover (n + 2) Y y
    let c := nConnectedCoverBasepoint (n + 2) Y y
    have hC : ConnectedBelow (n + 1 + 2) C := .of_basepoint c fun k hk ↦
      subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace (n + 2) Y y c (by omega)
    let e := nConnectedCoverHomotopyGroupMulEquiv (n + 2) Y y (l + 1) (by omega)
    have he : HomotopyGroup.map (nConnectedCoverProj (n + 2) Y y).hom
        (nConnectedCoverProj_nConnectedCoverBasepoint (n + 2) Y y) (e.symm b) = b :=
      (nConnectedCoverHomotopyGroupMulEquiv_apply _ _ _ _ _ _).symm.trans (e.apply_symm_apply b)
    have hc := ih (n + 1) l c hC (by omega) (by omega) (Additive.ofMul (e.symm b)) (by
      refine isOfFinAddOrder_of_intMap (nConnectedCoverProj (n + 2) Y y) (l + 1)
        (isIso_singularHomologyMap_nConnectedCoverProj_rat Y y n
          (fun k _ hk ↦ hY.subsingleton k hk y) hπ (l + 1)) ?_
      rw [← he, HomotopyGroup.hurewiczIntHom_map] at hb
      exact hb)
    exact (e.symm.injective.isOfFinOrder_iff (f := e.symm.toMonoidHom)).1
      (isOfFinAddOrder_ofMul_iff.1 hc)

/-- **The kernel of the Hurewicz homomorphism in the stable range.** Let `X` be a space and `N ≥ 2`
with `πₖ(X, x) = 0` for all `k < N`. If `N ≤ l + 1 ≤ 2 N - 2`, then every element of `πₗ₊₁(X, x)`
whose Hurewicz class in `Hₗ₊₁(X; ℤ)` has finite order has finite order. -/
theorem isOfFinAddOrder_of_hurewicz {X : Type} [TopologicalSpace X] (x : X) {N l : ℕ} (hN : 2 ≤ N)
    (hX : ConnectedBelow N X) (hNL : N ≤ l + 1) (hL : l + 1 ≤ 2 * N - 2)
    {a : Additive (HomotopyGroup (Fin (l + 1)) X x)}
    (ha : IsOfFinAddOrder (HomotopyGroup.hurewiczIntHom X x l a)) : IsOfFinAddOrder a := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  exact isOfFinAddOrder_of_hurewicz_of_add (l + 1 - (n + 2)) n l x hX (by omega) hL a ha

/-- **The boundary of a relative class.** Every class of `πₙ₊₂(X, A, a₀)` can be replaced by a class
`b` with the same Hurewicz class in `Hₙ₊₂(X, A; ℤ)` such that the Hurewicz class of the boundary of
`b` is a multiple of the boundary of the Hurewicz class. -/
theorem exists_hurewicz_boundary {X : TopCat.{0}} {A : Set X} (a₀ : A) {n : ℕ}
    (a : RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset A, a₀⟩) :
    ∃ (b : RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset A, a₀⟩) (k : ℤ),
      RelHomotopyGroup.hurewicz (ModuleCat.of ℤ ℤ) (n + 1) b =
        RelHomotopyGroup.hurewicz (ModuleCat.of ℤ ℤ) (n + 1) a ∧
      HomotopyGroup.hurewiczIntHom A a₀ n (Additive.ofMul (RelHomotopyGroup.boundary b)) =
        k • ((TopPair.ofSubset A).singularHomologyδ (ModuleCat.of ℤ ℤ) (n + 2) (n + 1)).hom
          ((RelHomotopyGroup.hurewicz (ModuleCat.of ℤ ℤ) (n + 1) a).hom 1) := by
  obtain ⟨r, rfl⟩ := RelHomotopyGroup.mk_surjective a
  let R := ModuleCat.of ℤ ℤ
  let Y : TopCat.{0} := TopCat.of (unitInterval × (Fin (n + 1) → unitInterval))
  let B : Set Y := Cube.prodBoundary (Fin (n + 1))
  -- the identity of the cube is homotopic to a relative cube
  obtain ⟨b₀, hb₀, p, hp⟩ := exists_homotopicWith_relGenLoop (B := B) (.id Y) fun _ h ↦ h
  let e := cubeSplitHomeomorph (n + 1)
  have he : MapsTo ((ContinuousMap.id Y).comp (e : C(_, _))) (Cube.boundary (Fin (n + 1 + 1)))
      (range (TopPair.ofSubset B).map) :=
    fun x hx ↦ TopPair.range_ofSubset_map.superset (cubeSplitHomeomorph_mem_prodBoundary_iff.2 hx)
  let S := cubeBoundaryPairHom (P := TopPair.ofSubset B) _ he
  have hr : MapsTo (TopCat.ofHom r.1 : Y ⟶ X) B A := fun x hx ↦
    TopPair.range_ofSubset_map.subset (RelGenLoop.mapsTo_prodBoundary r.2 hx)
  let f := TopPair.ofSubsetMap (B := B) (B' := A) (TopCat.ofHom r.1) hr
  have hSf : RelGenLoop.toCubeBoundaryPairHom r = S ≫ f := TopPair.hom_ext_of_fst _ (by
    ext z
    rw [RelGenLoop.toCubeBoundaryPairHom_def]
    refine (cubeBoundaryPairHom_fst_apply (P := TopPair.ofSubset A) _ _ z).trans ?_
    refine Eq.trans ?_ (TopPair.ofSubsetMap_fst_apply (TopCat.ofHom r.1) hr _).symm
    exact congrArg r.1 (cubeBoundaryPairHom_fst_apply (P := TopPair.ofSubset B) _ he z).symm)
  have hS : IsIso S := by
    have : IsIso (TopPair.Hom.fst S) := by
      have h : TopPair.Hom.fst S = (TopCat.isoOfHomeo
          (X := (cubeBoundaryPair.{0} (n + 2)).fst) (Y := Y) (Homeomorph.ulift.trans e)).hom :=
        TopCat.hom_ext (cubeBoundaryPairHom_fst_hom (P := TopPair.ofSubset B) _ he)
      rw [h]
      exact Iso.isIso_hom _
    refine TopPair.isIso_of_isIso_fst_of_surjective_snd S fun z ↦ ?_
    have hz : e.symm z.1 ∈ Cube.boundary (Fin (n + 1 + 1)) :=
      cubeSplitHomeomorph_symm_mem_boundary z.2
    refine ⟨⟨⟨e.symm z.1⟩, hz⟩, (TopPair.ofSubset B).isEmbedding_map.injective ?_⟩
    refine (TopPair.Hom.w_apply S _).trans ?_
    exact (cubeBoundaryPairHom_fst_apply (P := TopPair.ofSubset B) _ he _).trans
      (e.apply_symm_apply z.1)
  let F : (⟨TopPair.ofSubset B, b₀⟩ : BasedTopPair) ⟶ ⟨TopPair.ofSubset A, a₀⟩ :=
    ⟨f, Subtype.ext ((TopPair.ofSubsetMap_snd_apply _ hr b₀).trans <|
      (congrArg r.1 hb₀).trans (RelGenLoop.mem_iff.1 r.2 |>.2 _ _ (.inl rfl)))⟩
  -- the Hurewicz class of `p` generates the homology of the cube modulo its boundary
  have hu : RelHomotopyGroup.hurewicz R (n + 1) (RelHomotopyGroup.mk p) =
      (singularHomologyCubeBoundaryPairIso R (n + 2)).inv ≫
        TopPair.singularHomologyMap S R (n + 2) := by
    rw [RelHomotopyGroup.hurewicz_mk, RelGenLoop.hurewicz_def,
      RelGenLoop.toCubeBoundaryPairHom_def]
    refine congrArg (_ ≫ ·) ?_
    refine (singularHomologyMap_cubeBoundaryPairHom_eq (P := TopPair.ofSubset B) R ?_ he
      (RelGenLoop.mapsTo_comp_cubeSplitHomeomorph p) (n + 2)).symm
    rw [TopPair.range_ofSubset_map]
    exact hp
  have hS' : IsIso (TopPair.singularHomologyMap S R (n + 2)) :=
    Functor.map_isIso (TopPair.toSSetPair ⋙ SSetPair.homologyFunctor R (n + 2)) S
  let u := (RelHomotopyGroup.hurewicz R (n + 1) (RelHomotopyGroup.mk p)).hom 1
  have hgen (w) : ∃ k : ℤ, k • u = w := by
    let e' := (singularHomologyCubeBoundaryPairIso R (n + 2)).symm ≪≫
      asIso (TopPair.singularHomologyMap S R (n + 2))
    have he' : e'.hom.hom 1 = u := congrArg (fun φ ↦ φ.hom 1) hu.symm
    obtain ⟨k, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective e'.hom).1 inferInstance).2 w
    refine ⟨k, ?_⟩
    rw [← he', ← map_zsmul]
    exact congrArg e'.hom ((smul_eq_mul ..).trans (mul_one k))
  obtain ⟨w, hw⟩ : ∃ w, ((TopPair.ofSubset B).singularHomologyδ R (n + 2) (n + 1)).hom w =
      HomotopyGroup.hurewiczIntHom B b₀ n (Additive.ofMul
        (RelHomotopyGroup.boundary (RelHomotopyGroup.mk p))) := by
    refine (ShortComplex.moduleCat_exact_iff_ker_sub_range _).1
      ((TopPair.ofSubset B).singularHomology_exact_subspace R (n + 2) (n + 1)) ?_
    have : ContractibleSpace Y :=
      inferInstanceAs (ContractibleSpace (unitInterval × (Fin (n + 1) → unitInterval)))
    have h : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj R).obj Y) :=
      isZero_singularHomologyFunctor_of_contractibleSpace R Y n.succ_ne_zero
    exact (ModuleCat.subsingleton_of_isZero h).elim _ _
  obtain ⟨k, rfl⟩ := hgen w
  have hF : RelHomotopyGroup.hurewicz R (n + 1) (RelHomotopyGroup.map F (.mk p)) =
      RelHomotopyGroup.hurewicz R (n + 1) (RelHomotopyGroup.mk r) := by
    rw [RelHomotopyGroup.hurewicz_map, hu, RelHomotopyGroup.hurewicz_mk, RelGenLoop.hurewicz_def,
      hSf]
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact (TopPair.singularHomologyMap_comp _ _ _ _).symm
  refine ⟨RelHomotopyGroup.map F (.mk p), k, hF, ?_⟩
  rw [RelHomotopyGroup.boundary_map, ← hF, RelHomotopyGroup.hurewicz_map]
  refine (HomotopyGroup.hurewiczIntHom_map _ _ _).trans ?_
  have h := congrArg (fun φ ↦ φ.hom (k • u))
    (TopPair.singularHomologyδ_naturality R f (n + 2) (n + 1))
  refine (congrArg _ hw.symm).trans (h.trans ?_)
  exact map_zsmul (((TopPair.singularHomologyMap f R (n + 2)) ≫
    (TopPair.ofSubset A).singularHomologyδ R (n + 2) (n + 1)).hom.toAddMonoidHom) k u

/-- **The homology of a skeleton** vanishes above its dimension. -/
theorem subsingleton_homology_skeletonLT {X : Type} [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (univ : Set X)] {n k : ℕ} (hk : n < k) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Topology.RelCWComplex.skeletonLT (univ : Set X) ((n + 1 : ℕ) : ℕ∞) :
        Set X))) := by
  have h₁ := isZero_singularHomology_skeletonBasePair_of_lt (univ : Set X) (ModuleCat.of ℤ ℤ) hk
  have h₂ : IsEmpty (skeletonBasePair (univ : Set X) n).snd := by
    refine isEmpty_coe_sort.2 ?_
    exact (congrArg (fun m : ℕ∞ ↦ (Topology.RelCWComplex.skeletonLT (univ : Set X) m : Set X))
      Nat.cast_zero).trans Topology.RelCWComplex.skeletonLT_zero_eq_base
  have h₃ : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
      (skeletonBasePair (univ : Set X) n).snd) := by
    cases k with
    | zero => exact isZero_singularHomologyFunctor_zero_of_isEmpty _ _
    | succ k =>
      exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat.{0} ℤ) (k + 1) (ModuleCat.of ℤ ℤ) _ k.succ_ne_zero
  refine ModuleCat.subsingleton_of_isZero ?_
  exact ((skeletonBasePair (univ : Set X) n).singularHomology_exact_space
    (ModuleCat.of ℤ ℤ) k).isZero_of_both_zeros (h₃.eq_of_src _ _) (h₁.eq_of_tgt _ _)

/-- **The cokernel of the Hurewicz homomorphism, from a subspace.** Let `A ⊆ X` be connected below
the degree `N` and such that `A → X` is `(l + 1)`-connected and `Hₗ₊₂(A; ℤ) = 0`, `N ≤ l + 1` and
`l + 1 ≤ 2 N - 2`. Then a nonzero multiple of every class of `Hₗ₊₂(X; ℤ)` is a Hurewicz class. -/
theorem exists_hurewicz_eq_zsmul_of_subspace {X : TopCat.{0}} [PathConnectedSpace X] {A : Set X}
    (a₀ : A) {N l : ℕ} (hN : 2 ≤ N) (hA : ConnectedBelow N A) (hNL : N ≤ l + 1)
    (hL : l + 1 ≤ 2 * N - 2) (hAX : (ContinuousMap.subtypeVal A).IsNConnected (l + 1))
    (hH : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (l + 2)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of A)))
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (l + 2)).obj (ModuleCat.of ℤ ℤ)).obj X) :
    ∃ (m : ℤ) (a : Additive (HomotopyGroup (Fin (l + 2)) X a₀)), m ≠ 0 ∧
      HomotopyGroup.hurewiczIntHom X a₀ (l + 1) a = m • z := by
  let R := ModuleCat.of ℤ ℤ
  have := hA.pathConnectedSpace (by omega)
  let P : TopPair := TopPair.ofSubset A
  let zr := (P.singularHomologyπ R (l + 2)).hom z
  obtain ⟨a, ha : _ = zr⟩ := RelHomotopyGroup.surjective_hurewicz a₀
    (fun y ↦ ⟨a₀, a₀.2, PathConnectedSpace.joined _ _⟩)
    (isPathConnected_iff_pathConnectedSpace.2 inferInstance) (fun k hk ↦
      RelHomotopyGroup.subsingleton_of_injective_of_surjective
        (hAX.map_injective (Fin k) (by simp; omega) a₀)
        (hAX.map_surjective (Option (Fin k)) (by simp; omega) a₀)) zr
  obtain ⟨b, k, hb, hbk⟩ := exists_hurewicz_boundary a₀ a
  have hδ : (P.singularHomologyδ R (l + 2) (l + 1)).hom zr = 0 :=
    congrArg (fun φ ↦ φ.hom z) (P.singularHomologyπ_comp_singularHomologyδ R (l + 2) (l + 1))
  have h₀ := hbk.trans ((congrArg (fun y ↦ k •
    (P.singularHomologyδ R (l + 2) (l + 1)).hom y) ha).trans
      ((congrArg (k • ·) hδ).trans (zsmul_zero k)))
  have ht := isOfFinAddOrder_of_hurewicz a₀ hN hA hNL hL (h₀ ▸ IsOfFinAddOrder.zero)
  obtain ⟨m, hm, hmb⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinAddOrder_ofMul_iff.1 ht)
  have h₁ : RelHomotopyGroup.boundary (b ^ m) = 1 :=
    (RelHomotopyGroup.boundaryHom_apply _).symm.trans
      ((map_pow RelHomotopyGroup.boundaryHom b m).trans
        ((congrArg (· ^ m) (RelHomotopyGroup.boundaryHom_apply b)).trans hmb))
  obtain ⟨c, hc⟩ := RelHomotopyGroup.mem_range_ofHomotopyGroup_iff.2 h₁
  let c' : HomotopyGroup (Fin (l + 2)) X a₀ :=
    (HomotopyGroup.congrEquiv (finSuccEquiv (l + 1))).symm c
  refine ⟨m, .ofMul c', by exact_mod_cast hm.ne', ?_⟩
  -- the difference of the two classes comes from `A`
  let q : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (l + 2)).obj (ModuleCat.of ℤ ℤ)).obj X →+
      (P.singularHomology R (l + 2) : ModuleCat ℤ) :=
    (P.singularHomologyπ R (l + 2)).hom.toAddMonoidHom
  have h₂ : q (HomotopyGroup.hurewiczIntHom X a₀ (l + 1) (.ofMul c')) = (m : ℤ) • zr := by
    have h₃ := congrArg (fun φ ↦ ModuleCat.Hom.hom φ 1)
      (RelHomotopyGroup.hurewicz_ofHomotopyGroup R (l + 1) c)
    rw [hc] at h₃
    refine (congrArg q (HomotopyGroup.hurewiczIntHom_apply ..)).trans (h₃.symm.trans ?_)
    have h₄ := map_nsmul (RelHomotopyGroup.hurewiczIntHom ⟨P, a₀⟩ l) m (Additive.ofMul b)
    rw [RelHomotopyGroup.hurewiczIntHom_apply, RelHomotopyGroup.hurewiczIntHom_apply] at h₄
    refine h₄.trans ?_
    rw [natCast_zsmul]
    exact congrArg (m • ·) ((congrArg (fun φ ↦ ModuleCat.Hom.hom φ 1) hb).trans ha)
  have h₅ : q (HomotopyGroup.hurewiczIntHom X a₀ (l + 1) (.ofMul c') - (m : ℤ) • z) = 0 := by
    rw [map_sub, h₂, map_zsmul]
    exact sub_self _
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff_ker_sub_range _).1
    (P.singularHomology_exact_space R (l + 2)) h₅
  have h₆ : y = 0 := (ModuleCat.subsingleton_of_isZero hH).elim _ _
  rw [h₆] at hy
  exact sub_eq_zero.1 (hy.symm.trans (map_zero _))

/-- **The cokernel of the Hurewicz homomorphism in the stable range.** Let `X` be a space and
`N ≥ 2` with `πₖ(X, x) = 0` for all `k < N`. If `N ≤ l + 1 ≤ 2 N - 1`, then a nonzero multiple of
every class of `Hₗ₊₁(X; ℤ)` is the Hurewicz class of an element of `πₗ₊₁(X, x)`. -/
theorem exists_hurewicz_eq_zsmul {X : Type} [TopologicalSpace X] (x : X) {N l : ℕ} (hN : 2 ≤ N)
    (hX : ConnectedBelow N X) (hNL : N ≤ l + 1) (hL : l + 1 ≤ 2 * N - 1)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (l + 1)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X)) :
    ∃ (m : ℤ) (a : Additive (HomotopyGroup (Fin (l + 1)) X x)), m ≠ 0 ∧
      HomotopyGroup.hurewiczIntHom X x l a = m • z := by
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  rcases hNL.eq_or_lt with rfl | hlt
  · obtain ⟨a, ha⟩ :=
      (HomotopyGroup.hurewiczAddEquiv fun k hk ↦ hX.subsingleton k hk x).surjective z
    exact ⟨1, a, one_ne_zero,
      (HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom _ _).symm.trans
      (ha.trans (one_zsmul _).symm)⟩
  have := hX.pathConnectedSpace (by omega)
  let Y := cwApproximation (TopCat.of X) x
  let f := (cwApproximationMap (TopCat.of X) x).hom
  have hf : f.IsWeakHomotopyEquivalence :=
    isWeakHomotopyEquivalence_cwApproximationMap (TopCat.of X) x
  have hY (k : ℕ) (hk : k < N) (y : Y) : Subsingleton (HomotopyGroup (Fin k) Y y) := by
    have := hX.subsingleton k hk (f y)
    exact (hf.bijective k y).injective.subsingleton
  let := (cwApproximationCWComplex (TopCat.of X) x).toCWComplex
  let A : Set Y := (Topology.RelCWComplex.skeletonLT (univ : Set Y) ((l + 1 + 1 : ℕ) : ℕ∞) : Set Y)
  have hA : (ContinuousMap.subtypeVal A).IsNConnected (l + 1) :=
    ((Homeomorph.Set.univ Y).toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected (l + 1)).comp
      (isNConnected_inclusion_skeletonLT (C := (univ : Set Y)) (A := A) rfl (subset_univ _))
  obtain ⟨a₀, -⟩ := hA.exists_joined (cwApproximationBasepoint (TopCat.of X) x)
  have hAc : ConnectedBelow N A := ⟨⟨a₀⟩, fun k hk a ↦ by
    have : Subsingleton (HomotopyGroup (Fin k) Y (ContinuousMap.subtypeVal A a)) := hY k hk a
    exact (hA.injective k (by omega) a).subsingleton⟩
  have h₁ := ((ConcreteCategory.isIso_iff_bijective _).1
    (hf.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) (l + 2))).2
  obtain ⟨z, rfl⟩ := h₁ z
  obtain ⟨m, a, hm, ha⟩ := exists_hurewicz_eq_zsmul_of_subspace a₀ hN hAc (by omega) (by omega) hA
    (ModuleCat.isZero_iff_subsingleton.2
      (subsingleton_homology_skeletonLT (X := Y) (l + 1).lt_succ_self)) z
  let γ : Path (f a₀) x := PathConnectedSpace.somePath _ _
  refine ⟨m, .ofMul (homotopyGroupTransport γ (HomotopyGroup.map f rfl a.toMul)), hm, ?_⟩
  rw [HomotopyGroup.hurewiczIntHom_homotopyGroupTransport, HomotopyGroup.hurewiczIntHom_map]
  refine (congrArg _ ha).trans ?_
  exact map_zsmul (intMap (TopCat.ofHom f) (l + 2)).toAddMonoidHom m z

end TopComb.IndexClasses
