module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.TensorModels
public import TauCeti.AlgebraicTopology.Singular.Cubical.CrossProduct.Complex
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Pairing
public import TauCeti.Algebra.Homology.Monoidal.KoszulBraiding

/-!
# The natural homotopy between a cross product and its transpose

For spaces `X` and `Y` the cross product `N(X) ⊗ N(Y) ⟶ N(X × Y)` of normalized cubical chains and
the composite of the Koszul braiding, the cross product of `Y` and `X` and the interchange of
factors `Y × X → X × Y` are natural chain maps with the same augmentation.  The method of acyclic
models gives a natural chain homotopy between them.  Over a ring of characteristic two it is
recorded as a natural bilinear operator on the direct sums of chains.

## Main definitions

* `TopComb.LoopHomology.crossSwapHomotopy R X`: the natural chain homotopy.
* `TopComb.LoopHomology.crossSwap R X Y`: the homotopy as a bilinear operator on direct sums.

## Main results

* `TopComb.LoopHomology.crossSwap_spec`: in characteristic two,
  `a × b = D(∂ a, b) + D(a, ∂ b) + ∂ D(a, b) + τ_* (b × a)`, where `D = crossSwap R X Y` and `τ` is
  the interchange of factors.
* `TopComb.LoopHomology.crossSwap_map`: the operator is natural in both spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti HomologicalComplex TensorProduct DirectSum

universe u

namespace TopComb.LoopHomology

variable (R : Type u) [CommRing R]

/-- The normalized cubical chains of the product of two spaces, as a functor on pairs of spaces. -/
abbrev cubicalChainsProduct :
    TopCat.{u} × TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  MonoidalCategory.tensor TopCat.{u} ⋙ normalizedCubicalChainComplex R

/-- The cross product of normalized cubical chains, as a natural transformation. -/
def crossNat : cubicalTensor.{u} R ⟶ cubicalChainsProduct R where
  app X := cubicalCrossProduct R X.1 X.2
  naturality _ _ f := cubicalCrossProduct_naturality f.1 f.2

/-- The Koszul braiding, followed by the cross product of the interchanged spaces and the
interchange of factors, as a natural transformation. -/
def crossSwapNat : cubicalTensor.{u} R ⟶ cubicalChainsProduct R where
  app X := TauCeti.NatChainComplex.koszulBraidingHom _ _ ≫ cubicalCrossProduct R X.2 X.1 ≫
    (normalizedCubicalChainComplex R).map (β_ X.2 X.1).hom
  naturality X Y f := by
    have h1 := TauCeti.NatChainComplex.koszulBraidingHom_naturality _ _
      ((normalizedCubicalChainComplex R).map f.1) ((normalizedCubicalChainComplex R).map f.2)
    have h2 := cubicalCrossProduct_naturality (R := R) f.2 f.1
    have h3 := BraidedCategory.braiding_naturality f.2 f.1
    have e1 := congrArg (· ≫ cubicalCrossProduct R Y.2 Y.1 ≫
      (normalizedCubicalChainComplex R).map (β_ Y.2 Y.1).hom) h1
    have e2 := congrArg (· ≫ (normalizedCubicalChainComplex R).map (β_ Y.2 Y.1).hom) h2
    have e3 := congrArg (normalizedCubicalChainComplex R).map h3
    rw [Functor.map_comp, Functor.map_comp] at e3
    simp only [Category.assoc] at e1 e2
    refine e1.trans ?_
    rw [Category.assoc, Category.assoc]
    refine congrArg _ (e2.trans (congrArg _ e3))

/-- The cubical chains of the product are acyclic on the pairs of cubes. -/
theorem isAcyclicOnMulti_cubicalChainsProduct :
    AcyclicModels.IsAcyclicOnMulti (cubicalChainsProduct R)
      (cubicalTensorModelPresentation.{u} R).model
      (fun X ↦ cubicalAugment R (X.1 ⊗ X.2)) where
  exists_d_eq_of_d_eq_zero n i q z hz := by
    have := (isAcyclicOn_normalizedCubicalChainComplex (k := R)
      (fun _ ↦ (MonoidalCategory.tensor TopCat.{u}).obj (cubicalBidegreeModel.{u} n i)))
    exact this.exists_d_eq_of_d_eq_zero n q z hz
  exists_d_eq_of_augment_eq_zero n i z hz := by
    have := (isAcyclicOn_normalizedCubicalChainComplex (k := R)
      (fun _ ↦ (MonoidalCategory.tensor TopCat.{u}).obj (cubicalBidegreeModel.{u} n i)))
    exact this.exists_d_eq_of_augment_eq_zero n z hz

/-- The cross product on a pure tensor. -/
theorem crossNat_app_ι (X : TopCat.{u} × TopCat.{u}) {p q n : ℕ} (h : p + q = n)
    (a : NormalizedCubicalChain X.1 R p) (b : NormalizedCubicalChain X.2 R q) :
    ((crossNat R).app X).f n ((ιTensorObj ((normalizedCubicalChainComplex.{u} R).obj X.1)
          ((normalizedCubicalChainComplex.{u} R).obj X.2) p q n h).hom (a ⊗ₜ[R] b)) =
      NormalizedCubicalChain.cast R h (NormalizedCubicalChain.crossProduct X.1 X.2 R p q a b) :=
  (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ι_cubicalCrossProduct_f h)) _).trans
    (cubicalCrossProductSummand_apply R X.1 X.2 p q n h a b)

/-- The transposed cross product on a pure tensor. -/
theorem crossSwapNat_app_ι (X : TopCat.{u} × TopCat.{u}) {p q n : ℕ} (h : p + q = n)
    (a : NormalizedCubicalChain X.1 R p) (b : NormalizedCubicalChain X.2 R q) :
    ((crossSwapNat R).app X).f n ((ιTensorObj ((normalizedCubicalChainComplex.{u} R).obj X.1)
          ((normalizedCubicalChainComplex.{u} R).obj X.2) p q n h).hom (a ⊗ₜ[R] b)) =
      ((-1 : ℤ) ^ (p * q)) • NormalizedCubicalChain.map R
        (ContinuousMap.prodSwap : C(X.2 × X.1, X.1 × X.2)) n
        (NormalizedCubicalChain.cast R ((add_comm q p).trans h)
          (NormalizedCubicalChain.crossProduct X.2 X.1 R q p b a)) := by
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (TauCeti.NatChainComplex.ιTensorObj_koszulBraidingHom_f
      ((normalizedCubicalChainComplex.{u} R).obj X.1)
      ((normalizedCubicalChainComplex.{u} R).obj X.2) p q n h)) (a ⊗ₜ[R] b)
  refine (congrArg (((normalizedCubicalChainComplex R).map (β_ X.2 X.1).hom).f n)
    ((congrArg ((cubicalCrossProduct R X.2 X.1).f n) h1).trans
      ((map_zsmul _ _ _).trans (congrArg _
        ((LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (ι_cubicalCrossProduct_f ((add_comm q p).trans h))) (b ⊗ₜ[R] a)).trans
          (cubicalCrossProductSummand_apply R X.2 X.1 q p n _ b a)))))).trans ?_
  exact map_zsmul _ _ _

/-- In degree zero, the cross product and its transpose have the same augmentation. -/
theorem augment_crossProduct_swap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : NormalizedCubicalChain X R 0) (b : NormalizedCubicalChain Y R 0) :
    NormalizedCubicalChain.augment (X × Y) R
        (NormalizedCubicalChain.cast R (add_zero 0)
          (NormalizedCubicalChain.crossProduct X Y R 0 0 a b)) =
      NormalizedCubicalChain.augment (X × Y) R (((-1 : ℤ) ^ (0 * 0)) •
        NormalizedCubicalChain.map R (ContinuousMap.prodSwap : C(Y × X, X × Y)) 0
          (NormalizedCubicalChain.cast R (add_zero 0)
            (NormalizedCubicalChain.crossProduct Y X R 0 0 b a))) := by
  rw [NormalizedCubicalChain.cast_rfl, NormalizedCubicalChain.cast_rfl, mul_zero, pow_zero,
    one_smul, ← LinearMap.comp_apply (NormalizedCubicalChain.augment _ R)
      (NormalizedCubicalChain.map R _ 0),
    NormalizedCubicalChain.augment_map, NormalizedCubicalChain.augment_crossProduct,
    NormalizedCubicalChain.augment_crossProduct, mul_comm]

/-- The two natural chain maps have the same augmentation. -/
theorem augment_crossNat_eq (X : TopCat.{u} × TopCat.{u}) (x : ((cubicalTensor R).obj X).X 0) :
    cubicalAugment R (X.1 ⊗ X.2) (((crossNat R).app X).f 0 x) =
      cubicalAugment R (X.1 ⊗ X.2) (((crossSwapNat R).app X).f 0 x) := by
  refine (cubicalTensorModelPresentation.{u} R).augment_eq_of_gen
    (G := cubicalChainsProduct R) (εG := fun X ↦ cubicalAugment R (X.1 ⊗ X.2))
    (fun f x ↦ cubicalAugment_map _ x) (crossNat R) (crossSwapNat R) (fun i ↦ ?_) X x
  obtain rfl := BidegreeIndex.eq_mk_zero_zero i
  have hg : (cubicalTensorModelPresentation.{u} R).gen 0 ⟨(0, 0), rfl⟩ = _ :=
    cubicalTensorGen_def 0 ⟨(0, 0), rfl⟩
  rw [hg]
  refine (congrArg (NormalizedCubicalChain.augment _ R) (crossNat_app_ι R
    (cubeModel.{u} 0, cubeModel.{u} 0) (p := 0) (q := 0) rfl _ _)).trans
    (Eq.trans ?_ (congrArg (NormalizedCubicalChain.augment _ R) (crossSwapNat_app_ι R
      (cubeModel.{u} 0, cubeModel.{u} 0) (p := 0) (q := 0) rfl _ _)).symm)
  exact augment_crossProduct_swap R _ _

/-- The natural chain homotopy between the cross product and its transpose. -/
def crossSwapHomotopy (X : TopCat.{u} × TopCat.{u}) :
    Homotopy ((crossNat R).app X) ((crossSwapNat R).app X) :=
  (cubicalTensorModelPresentation.{u} R).homotopy (isAcyclicOnMulti_cubicalChainsProduct R)
    (crossNat R) (crossSwapNat R) (augment_crossNat_eq R) X

section Total

variable (X Y : TopCat.{u})

/-- The degree `n` component of the homotopy, with values in the direct sum of chains. -/
def crossSwapDegree (n : ℕ) :
    ((cubicalTensor R).obj (X, Y)).X n →ₗ[R] normalizedCubicalChainAlgebra (X × Y) R :=
  (cubicalChainLof (X × Y) R (n + 1)).comp
    ((crossSwapHomotopy R (X, Y)).hom n (n + 1)).hom

/-- The inclusion of the summand of bidegree `(p, q)` into the tensor product of the cubical chain
complexes, as a bilinear map. -/
def tensorInclusion (p q n : ℕ) (h : p + q = n) :
    NormalizedCubicalChain X R p →ₗ[R] NormalizedCubicalChain Y R q →ₗ[R]
      ((cubicalTensor R).obj (X, Y)).X n :=
  (TensorProduct.mk R _ _).compr₂ (ιTensorObj ((normalizedCubicalChainComplex.{u} R).obj X)
          ((normalizedCubicalChainComplex.{u} R).obj Y) p q n h).hom

/-- The homotopy between the cross product and its transpose, as a bilinear operator on the direct
sums of normalized cubical chains. -/
def crossSwap : normalizedCubicalChainAlgebra X R →ₗ[R] normalizedCubicalChainAlgebra Y R →ₗ[R]
    normalizedCubicalChainAlgebra (X × Y) R :=
  DirectSum.toModule R ℕ _ fun p ↦ (DirectSum.toModule R ℕ _ fun q ↦
    ((tensorInclusion R X Y p q (p + q) rfl).compr₂ (crossSwapDegree R X Y (p + q))).flip).flip

/-- The operator on homogeneous chains. -/
theorem crossSwap_lof_lof {p q n : ℕ} (h : p + q = n) (a : NormalizedCubicalChain X R p)
    (b : NormalizedCubicalChain Y R q) :
    crossSwap R X Y (cubicalChainLof X R p a) (cubicalChainLof Y R q b) =
      crossSwapDegree R X Y n (tensorInclusion R X Y p q n h a b) := by
  subst h
  rw [crossSwap, toModule_lof, LinearMap.flip_apply, toModule_lof]
  rfl

/-- The homotopy identity in degree zero. -/
theorem crossSwapDegree_spec_zero (t : ((cubicalTensor R).obj (X, Y)).X 0) :
    cubicalChainLof (X × Y) R 0 (((crossNat R).app (X, Y)).f 0 t) =
      cubicalChainDifferential (X × Y) R (crossSwapDegree R X Y 0 t) +
        cubicalChainLof (X × Y) R 0 (((crossSwapNat R).app (X, Y)).f 0 t) := by
  have h := (crossSwapHomotopy R (X, Y)).comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add] at h
  have h' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) t
  refine (congrArg _ h').trans ((map_add _ _ _).trans (congrArg₂ _ ?_ rfl))
  exact (congrArg (cubicalChainLof (X × Y) R 0)
    (normalizedCubicalChainComplex_obj_d_apply (X ⊗ Y) 0 _)).trans
      (cubicalChainDifferential_lof_succ (X × Y) R 0 _).symm

/-- The homotopy identity in positive degrees. -/
theorem crossSwapDegree_spec_succ (n : ℕ) (t : ((cubicalTensor R).obj (X, Y)).X (n + 1)) :
    cubicalChainLof (X × Y) R (n + 1) (((crossNat R).app (X, Y)).f (n + 1) t) =
      crossSwapDegree R X Y n (((cubicalTensor R).obj (X, Y)).d (n + 1) n t) +
      cubicalChainDifferential (X × Y) R (crossSwapDegree R X Y (n + 1) t) +
        cubicalChainLof (X × Y) R (n + 1) (((crossSwapNat R).app (X, Y)).f (n + 1) t) := by
  have h := (crossSwapHomotopy R (X, Y)).comm (n + 1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at h
  have h' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) t
  refine (congrArg _ h').trans ((map_add _ _ _).trans
    (congrArg₂ _ ((map_add _ _ _).trans (congrArg₂ _ rfl ?_)) rfl))
  exact (congrArg (cubicalChainLof (X × Y) R (n + 1))
    (normalizedCubicalChainComplex_obj_d_apply (X ⊗ Y) (n + 1) _)).trans
      (cubicalChainDifferential_lof_succ (X × Y) R (n + 1) _).symm

variable {X Y}

/-- The differential of the first factor on a pure tensor. -/
theorem whiskerRight_tensorInclusion {p q n : ℕ} (h : p + q = n)
    (a : NormalizedCubicalChain X R (p + 1)) (b : NormalizedCubicalChain Y R q) :
    (((normalizedCubicalChainComplex R).obj X).d (p + 1) p ▷
        ((normalizedCubicalChainComplex R).obj Y).X q ≫
      ιTensorObj ((normalizedCubicalChainComplex R).obj X)
        ((normalizedCubicalChainComplex R).obj Y) p q n h).hom (a ⊗ₜ[R] b) =
      tensorInclusion R X Y p q n h (NormalizedCubicalChain.boundary X R p a) b := by
  have h1 := ModuleCat.MonoidalCategory.whiskerRight_apply
    (((normalizedCubicalChainComplex R).obj X).d (p + 1) p)
    (((normalizedCubicalChainComplex R).obj Y).X q) a b
  rw [normalizedCubicalChainComplex_obj_d_apply] at h1
  exact congrArg (ιTensorObj ((normalizedCubicalChainComplex R).obj X)
        ((normalizedCubicalChainComplex R).obj Y) p q n h).hom h1

/-- The differential of the second factor on a pure tensor. -/
theorem whiskerLeft_tensorInclusion {p q n : ℕ} (h : p + q = n)
    (a : NormalizedCubicalChain X R p) (b : NormalizedCubicalChain Y R (q + 1)) :
    (((normalizedCubicalChainComplex R).obj X).X p ◁
        ((normalizedCubicalChainComplex R).obj Y).d (q + 1) q ≫
      ιTensorObj ((normalizedCubicalChainComplex R).obj X)
        ((normalizedCubicalChainComplex R).obj Y) p q n h).hom (a ⊗ₜ[R] b) =
      tensorInclusion R X Y p q n h a (NormalizedCubicalChain.boundary Y R q b) := by
  have h1 := ModuleCat.MonoidalCategory.whiskerLeft_apply
    (((normalizedCubicalChainComplex R).obj X).X p)
    (((normalizedCubicalChainComplex R).obj Y).d (q + 1) q) a b
  rw [normalizedCubicalChainComplex_obj_d_apply] at h1
  exact congrArg (ιTensorObj ((normalizedCubicalChainComplex R).obj X)
        ((normalizedCubicalChainComplex R).obj Y) p q n h).hom h1

/-- The differential of a pure tensor is the sum of its two parts. -/
theorem d_tensorInclusion_eq {p q n : ℕ} (h : p + q = n + 1)
    (a : NormalizedCubicalChain X R p) (b : NormalizedCubicalChain Y R q) :
    ((cubicalTensor R).obj (X, Y)).d (n + 1) n (tensorInclusion R X Y p q (n + 1) h a b) =
      (ιTensorObj ((normalizedCubicalChainComplex R).obj X)
          ((normalizedCubicalChainComplex R).obj Y) p q (n + 1) h ≫
        mapBifunctor.D₁ _ _ (curriedTensor (ModuleCat R)) (ComplexShape.down ℕ) (n + 1) n).hom
          (a ⊗ₜ[R] b) +
      (ιTensorObj ((normalizedCubicalChainComplex R).obj X)
          ((normalizedCubicalChainComplex R).obj Y) p q (n + 1) h ≫
        mapBifunctor.D₂ _ _ (curriedTensor (ModuleCat R)) (ComplexShape.down ℕ) (n + 1) n).hom
          (a ⊗ₜ[R] b) := by
  have hd : ((normalizedCubicalChainComplex R).obj X ⊗
        (normalizedCubicalChainComplex R).obj Y).d (n + 1) n =
      mapBifunctor.D₁ _ _ (curriedTensor (ModuleCat R)) (ComplexShape.down ℕ) (n + 1) n +
        mapBifunctor.D₂ _ _ (curriedTensor (ModuleCat R)) (ComplexShape.down ℕ) (n + 1) n :=
    mapBifunctor.d_eq _ _ _ _ _ _
  have e := (congrArg (ιTensorObj ((normalizedCubicalChainComplex R).obj X)
    ((normalizedCubicalChainComplex R).obj Y) p q (n + 1) h ≫ ·) hd).trans
      (Preadditive.comp_add _ _ _ _ _ _)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) (a ⊗ₜ[R] b)

/-- The differential of a pure tensor of chains of positive degrees. -/
theorem d_tensorInclusion_succ_succ {p q n : ℕ} (h : p + 1 + (q + 1) = n + 1)
    (a : NormalizedCubicalChain X R (p + 1)) (b : NormalizedCubicalChain Y R (q + 1)) :
    ((cubicalTensor R).obj (X, Y)).d (n + 1) n (tensorInclusion R X Y (p + 1) (q + 1) (n + 1) h a b)
      = tensorInclusion R X Y p (q + 1) n (by omega) (NormalizedCubicalChain.boundary X R p a) b +
        ((-1 : ℤ) ^ (p + 1)) • tensorInclusion R X Y (p + 1) q n (by omega) a
          (NormalizedCubicalChain.boundary Y R q b) := by
  rw [d_tensorInclusion_eq, ChainComplex.ιTensorObj_D₁_succ, ChainComplex.ιTensorObj_D₂_succ]
  exact congrArg₂ _ (whiskerRight_tensorInclusion R _ a b)
    (congrArg _ (whiskerLeft_tensorInclusion R _ a b))

/-- The differential of a pure tensor whose first factor has degree zero. -/
theorem d_tensorInclusion_zero_succ {n : ℕ} (h : 0 + (n + 1) = n + 1)
    (a : NormalizedCubicalChain X R 0) (b : NormalizedCubicalChain Y R (n + 1)) :
    ((cubicalTensor R).obj (X, Y)).d (n + 1) n (tensorInclusion R X Y 0 (n + 1) (n + 1) h a b)
      = tensorInclusion R X Y 0 n n (by omega) a (NormalizedCubicalChain.boundary Y R n b) := by
  rw [d_tensorInclusion_eq, ChainComplex.ιTensorObj_D₁_zero, ChainComplex.ιTensorObj_D₂_succ,
    pow_zero, one_smul]
  exact (zero_add _).trans (whiskerLeft_tensorInclusion R _ a b)

/-- The differential of a pure tensor whose second factor has degree zero. -/
theorem d_tensorInclusion_succ_zero {n : ℕ} (h : n + 1 + 0 = n + 1)
    (a : NormalizedCubicalChain X R (n + 1)) (b : NormalizedCubicalChain Y R 0) :
    ((cubicalTensor R).obj (X, Y)).d (n + 1) n (tensorInclusion R X Y (n + 1) 0 (n + 1) h a b)
      = tensorInclusion R X Y n 0 n (by omega) (NormalizedCubicalChain.boundary X R n a) b := by
  rw [d_tensorInclusion_eq, ChainComplex.ιTensorObj_D₁_succ, ChainComplex.ιTensorObj_D₂_zero]
  exact (add_zero _).trans (whiskerRight_tensorInclusion R _ a b)

/-- In characteristic two, signs act trivially. -/
theorem neg_one_pow_zsmul [CharP R 2] {M : Type*} [AddCommGroup M] [Module R M] (n : ℕ) (x : M) :
    ((-1 : ℤ) ^ n) • x = x := by
  have h : -x = x := by
    rw [neg_eq_iff_add_eq_zero, ← two_smul R x, CharTwo.two_eq_zero, zero_smul]
  rcases neg_one_pow_eq_or ℤ n with e | e <;> simp [e, h]

/-- The cross product of homogeneous chains in the direct sum. -/
theorem lof_crossNat {p q n : ℕ} (h : p + q = n) (a : NormalizedCubicalChain X R p)
    (b : NormalizedCubicalChain Y R q) :
    cubicalChainLof (X × Y) R n
        (((crossNat R).app (X, Y)).f n (tensorInclusion R X Y p q n h a b)) =
      cubicalChainSumPairing R (ContinuousMap.id (X × Y)) (cubicalChainLof X R p a)
        (cubicalChainLof Y R q b) := by
  refine (congrArg (cubicalChainLof (X × Y) R n) (crossNat_app_ι R (X, Y) h a b)).trans ?_
  rw [cubicalChainLof_cast, cubicalChainSumPairing_lof_lof, NormalizedCubicalChain.map_id]
  rfl

/-- The transposed cross product of homogeneous chains in the direct sum. -/
theorem lof_crossSwapNat [CharP R 2] {p q n : ℕ} (h : p + q = n) (a : NormalizedCubicalChain X R p)
    (b : NormalizedCubicalChain Y R q) :
    cubicalChainLof (X × Y) R n
        (((crossSwapNat R).app (X, Y)).f n (tensorInclusion R X Y p q n h a b)) =
      cubicalChainSumPairing R (ContinuousMap.prodSwap : C(Y × X, X × Y)) (cubicalChainLof Y R q b)
        (cubicalChainLof X R p a) := by
  refine (congrArg (cubicalChainLof (X × Y) R n) ((crossSwapNat_app_ι R (X, Y) h a b).trans
    (neg_one_pow_zsmul R _ _))).trans ?_
  rw [← cubicalChainSumMap_lof, cubicalChainLof_cast, cubicalChainSumMap_lof,
    cubicalChainSumPairing_lof_lof]

/-- In characteristic two, `a × b = D(∂ a, b) + D(a, ∂ b) + ∂ D(a, b) + τ_* (b × a)` for the
operator `D = crossSwap R X Y`. -/
theorem crossSwap_spec [CharP R 2] (a : normalizedCubicalChainAlgebra X R)
    (b : normalizedCubicalChainAlgebra Y R) :
    cubicalChainSumPairing R (ContinuousMap.id (X × Y)) a b =
      crossSwap R X Y (cubicalChainDifferential X R a) b +
      crossSwap R X Y a (cubicalChainDifferential Y R b) +
      cubicalChainDifferential (X × Y) R (crossSwap R X Y a b) +
      cubicalChainSumPairing R (ContinuousMap.prodSwap : C(Y × X, X × Y)) b a := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' ha ha' =>
    simp only [map_add, LinearMap.add_apply, ha, ha']
    abel
  | of p a =>
    rw [← lof_eq_of R]
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b b' hb hb' =>
      simp only [map_add, LinearMap.add_apply, hb, hb']
      abel
    | of q b =>
      rw [← lof_eq_of R]
      rcases p with _ | p <;> rcases q with _ | q
      · rw [cubicalChainDifferential_lof_zero, cubicalChainDifferential_lof_zero, map_zero,
          map_zero, LinearMap.zero_apply, zero_add, zero_add,
          crossSwap_lof_lof R X Y (add_zero 0), ← lof_crossNat R (add_zero 0),
          ← lof_crossSwapNat R (add_zero 0)]
        exact crossSwapDegree_spec_zero R X Y _
      · rw [cubicalChainDifferential_lof_zero, cubicalChainDifferential_lof_succ, map_zero,
          LinearMap.zero_apply, zero_add,
          crossSwap_lof_lof R X Y (zero_add (q + 1)), ← lof_crossNat R (zero_add (q + 1)),
          ← lof_crossSwapNat R (zero_add (q + 1)), crossSwap_lof_lof R X Y (zero_add q),
          ← d_tensorInclusion_zero_succ]
        exact crossSwapDegree_spec_succ R X Y _ _
      · rw [cubicalChainDifferential_lof_zero, cubicalChainDifferential_lof_succ, map_zero,
          add_zero,
          crossSwap_lof_lof R X Y (add_zero (p + 1)), ← lof_crossNat R (add_zero (p + 1)),
          ← lof_crossSwapNat R (add_zero (p + 1)), crossSwap_lof_lof R X Y (add_zero p),
          ← d_tensorInclusion_succ_zero]
        exact crossSwapDegree_spec_succ R X Y _ _
      · have h : p + 1 + (q + 1) = p + q + 1 + 1 := by omega
        rw [cubicalChainDifferential_lof_succ, cubicalChainDifferential_lof_succ,
          crossSwap_lof_lof R X Y h, ← lof_crossNat R h, ← lof_crossSwapNat R h,
          crossSwap_lof_lof R X Y (n := p + q + 1) (by omega),
          crossSwap_lof_lof R X Y (n := p + q + 1) (by omega), ← map_add,
          ← neg_one_pow_zsmul R (p + 1) (tensorInclusion R X Y (p + 1) q _ _ _ _),
          ← d_tensorInclusion_succ_succ]
        exact crossSwapDegree_spec_succ R X Y _ _

/-- The components of the homotopy are natural. -/
theorem crossSwapDegree_map {X' Y' : TopCat.{u}} (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ)
    (t : ((cubicalTensor R).obj (X, Y)).X n) :
    crossSwapDegree R X' Y' n (((cubicalTensor R).map ((f, g) : (X, Y) ⟶ (X', Y'))).f n t) =
      cubicalChainSumMap R (f.hom.prodMap g.hom) (crossSwapDegree R X Y n t) := by
  have h := (cubicalTensorModelPresentation.{u} R).homotopy_hom_naturality
    (isAcyclicOnMulti_cubicalChainsProduct R)
    (crossNat R) (crossSwapNat R) (augment_crossNat_eq R) ((f, g) : (X, Y) ⟶ (X', Y')) n (n + 1)
  refine Eq.trans ?_ (cubicalChainSumMap_lof (f.hom.prodMap g.hom) _).symm
  exact congrArg (cubicalChainLof (X' × Y') R (n + 1))
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) t)

/-- The operator `crossSwap` is natural in both spaces. -/
theorem crossSwap_map {X' Y' : TopCat.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (a : normalizedCubicalChainAlgebra X R) (b : normalizedCubicalChainAlgebra Y R) :
    crossSwap R X' Y' (cubicalChainSumMap R f.hom a) (cubicalChainSumMap R g.hom b) =
      cubicalChainSumMap R (f.hom.prodMap g.hom) (crossSwap R X Y a b) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | of p a =>
    rw [← lof_eq_of R]
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b b' hb hb' => simp only [map_add, hb, hb']
    | of q b =>
      rw [← lof_eq_of R, cubicalChainSumMap_lof, cubicalChainSumMap_lof,
        crossSwap_lof_lof R _ _ rfl, crossSwap_lof_lof R _ _ rfl, ← crossSwapDegree_map]
      exact congrArg _ (cubicalTensor_map_ι ((f, g) : (X, Y) ⟶ (X', Y')) _ p q rfl a b).symm

end Total

end TopComb.LoopHomology
