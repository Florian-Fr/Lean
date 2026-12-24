module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TopComb.Trisp.HomologyComparison
public import TopComb.Trisp.Map
public import TopComb.Trisp.Realization

/-!
# Homology of trisps

The simplicial chain complex of a trisp with gluing data `S` and with coefficients in an object `R`
has in degree `n` the coproduct of copies of `R` indexed by the `n`-simplices of `S`, and the
boundary of an `n`-simplex is the alternating sum of its faces
(`TopComb.GluingData.chainComplex`, `TopComb.GluingData.ιChain_d`). It is the normalized chain
complex of the simplicial set `S.toSSet`. For a ring `k` it is the complex of the free modules on
the simplices (`TopComb.GluingData.freeChains`, `TopComb.GluingData.freeChainsIso`).

## Main statements

* `TopComb.homologyIsoSingular`: the homology of the normalized chain complex of a simplicial set
  is the singular homology of its realization;
* `TopComb.GluingData.homologyIso`: the homology of a trisp is the singular homology of its space,
  and `TopComb.GluingData.homologyIso_naturality`: the isomorphism commutes with trisp maps;
* `TopComb.GluingData.chainMap`: the chain map of a trisp map; it is functorial, and it maps a
  simplex to its image, or to `0` if the simplex is collapsed
  (`TopComb.GluingData.TrispMap.ιChain_chainMap`);
* `TopComb.GluingData.reducedHomology`: the homology of the augmented chain complex; it is compared
  with reduced singular homology in `TopComb.Trisp.ReducedHomology`.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Chapter 3.
-/

@[expose] public noncomputable section

universe v u u'

open CategoryTheory Limits Opposite SSet TauCeti

open scoped Simplicial

namespace TopComb

section Comparison

variable {A : Type u'} [Category.{v} A] [HasCoproducts.{u} A] [Abelian A] (R : A)

/-- The map from the normalized chains of a simplicial set to the singular chains of its
realization: a simplex is mapped to its characteristic map. -/
def normalizedToSingular (X : SSet.{u}) :
    X.normalizedChainComplex R ⟶ (TopCat.toSSet.obj |X|).chainComplex R :=
  X.fromNormalizedChainComplex R ≫ SSet.chainComplexMap (sSetTopAdj.unit.app X) R

/-- After the quotient map to the normalized chains, the comparison map on chains is homotopic to
the map induced by the unit `X ⟶ Sing |X|`. -/
theorem homologyMap_toNormalized_comp (X : SSet.{u}) (n : ℕ) :
    HomologicalComplex.homologyMap (X.toNormalizedChainComplex R) n ≫
      HomologicalComplex.homologyMap (normalizedToSingular R X) n =
        HomologicalComplex.homologyMap (SSet.chainComplexMap (sSetTopAdj.unit.app X) R) n := by
  have h : HomologicalComplex.homologyMap (X.toNormalizedChainComplex R) n ≫
      HomologicalComplex.homologyMap (X.fromNormalizedChainComplex R) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_id]
    exact (X.homotopyEquivNormalizedChainComplex R).homotopyHomInvId.homologyMap_eq n
  have h' : HomologicalComplex.homologyMap (normalizedToSingular R X) n =
      HomologicalComplex.homologyMap (X.fromNormalizedChainComplex R) n ≫
        HomologicalComplex.homologyMap (SSet.chainComplexMap (sSetTopAdj.unit.app X) R) n :=
    HomologicalComplex.homologyMap_comp (X.fromNormalizedChainComplex R)
      (SSet.chainComplexMap (sSetTopAdj.unit.app X) R) n
  rw [h', ← Category.assoc, h, Category.id_comp]

/-- The comparison map from normalized chains to singular chains is natural on homology. -/
theorem homologyMap_normalizedToSingular_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    HomologicalComplex.homologyMap (normalizedChainComplexMap f R) n ≫
      HomologicalComplex.homologyMap (normalizedToSingular R Y) n =
        HomologicalComplex.homologyMap (normalizedToSingular R X) n ≫
          HomologicalComplex.homologyMap
            (SSet.chainComplexMap (TopCat.toSSet.map (SSet.toTop.map f)) R) n := by
  have h := (X.homotopyEquivNormalizedChainComplex R).quasiIso_hom
  have : IsIso (HomologicalComplex.homologyMap (X.toNormalizedChainComplex R) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (h.quasiIsoAt n)
  have h₁ : SSet.chainComplexMap f R ≫ SSet.chainComplexMap (sSetTopAdj.unit.app Y) R =
      SSet.chainComplexMap (sSetTopAdj.unit.app X) R ≫
        SSet.chainComplexMap (TopCat.toSSet.map (SSet.toTop.map f)) R :=
    (((SSet.chainComplexFunctor A).obj R).map_comp _ _).symm.trans
      ((congrArg ((SSet.chainComplexFunctor A).obj R).map (sSetTopAdj.unit.naturality f)).trans
        (((SSet.chainComplexFunctor A).obj R).map_comp _ _))
  rw [← cancel_epi (HomologicalComplex.homologyMap (X.toNormalizedChainComplex R) n),
    ← Category.assoc, ← HomologicalComplex.homologyMap_comp,
    toNormalizedChainComplex_normalizedChainComplexMap, HomologicalComplex.homologyMap_comp,
    Category.assoc, homologyMap_toNormalized_comp, ← Category.assoc,
    homologyMap_toNormalized_comp, ← HomologicalComplex.homologyMap_comp, h₁,
    HomologicalComplex.homologyMap_comp]

variable [AB4OfSize.{u} A] [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A]

instance quasiIso_unit (X : SSet.{u}) :
    QuasiIso (SSet.chainComplexMap (sSetTopAdj.unit.app X) R) :=
  (quasiIso_chainComplexMap_iff _ R).mpr (isIso_homologyMap_unit X R)

instance quasiIso_normalizedToSingular (X : SSet.{u}) : QuasiIso (normalizedToSingular R X) :=
  quasiIso_comp _ _

/-- The comparison map from normalized chains to singular chains induces isomorphisms on homology.
-/
theorem isIso_homologyMap_normalizedToSingular (X : SSet.{u}) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (normalizedToSingular R X) n) :=
  (quasiIsoAt_iff_isIso_homologyMap _ _).mp inferInstance

/-- **Simplicial and singular homology**: the homology of the normalized chain complex of a
simplicial set, which is generated by the nondegenerate simplices, is isomorphic to the singular
homology of the realization. -/
def homologyIsoSingular (X : SSet.{u}) (n : ℕ) : (X.normalizedChainComplex R).homology n ≅
    ((AlgebraicTopology.singularHomologyFunctor A n).obj R).obj |X| :=
  have := isIso_homologyMap_normalizedToSingular R X n
  @asIso _ _ _ _ (HomologicalComplex.homologyMap (normalizedToSingular R X) n) this

/-- The isomorphism of simplicial and singular homology is natural. -/
@[reassoc]
theorem homologyIsoSingular_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    HomologicalComplex.homologyMap (normalizedChainComplexMap f R) n ≫
      (homologyIsoSingular R Y n).hom = (homologyIsoSingular R X n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor A n).obj R).map (SSet.toTop.map f) :=
  homologyMap_normalizedToSingular_naturality R f n

end Comparison

namespace GluingData

variable {S T U : GluingData.{u}}

section ChainComplex

variable {C : Type u'} [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C] (R : C)

variable (S) in
/-- The **simplicial chain complex of a trisp** with coefficients in `R`. In degree `n` it is the
coproduct of copies of `R` indexed by the `n`-simplices. -/
def chainComplex : ChainComplex C ℕ := S.toSSet.normalizedChainComplex R

/-- The summand of an `n`-simplex in the module of `n`-chains. -/
def ιChain {n : ℕ} (s : S.Simplex n) : R ⟶ (S.chainComplex R).X n :=
  S.toSSet.ιNormalizedChainComplex (ofSimplex s)

variable (S) in
/-- The `n`-chains are the coproduct of copies of `R` indexed by the `n`-simplices. -/
def isColimitChainCofan (n : ℕ) :
    IsColimit (Cofan.mk ((S.chainComplex R).X n) fun s : S.Simplex n => ιChain R s) :=
  have h := S.toSSet.isColimitCofanNormalizedChainComplex R n
  Cofan.IsColimit.mk _
    (fun c => Cofan.IsColimit.desc h fun x => c.inj ((nonDegenerateEquiv n).symm x))
    (fun c s => (Cofan.IsColimit.fac h _ (nonDegenerateEquiv n s)).trans
      (congrArg c.inj ((nonDegenerateEquiv n).symm_apply_apply s)))
    (fun c m hm => Cofan.IsColimit.hom_ext h _ _ fun x => by
      obtain ⟨s, rfl⟩ := (nonDegenerateEquiv n).surjective x
      refine (hm s).trans (Eq.symm ((Cofan.IsColimit.fac h _ (nonDegenerateEquiv n s)).trans ?_))
      exact congrArg c.inj ((nonDegenerateEquiv n).symm_apply_apply s))

/-- Morphisms out of the chains are determined by their values on the simplices. -/
theorem chain_hom_ext {n : ℕ} {Z : C} {f g : (S.chainComplex R).X n ⟶ Z}
    (h : ∀ s : S.Simplex n, ιChain R s ≫ f = ιChain R s ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (isColimitChainCofan S R n) _ _ h

/-- **The boundary of a simplex** is the alternating sum of its faces. -/
theorem ιChain_d {n : ℕ} (s : S.Simplex (n + 1)) :
    ιChain R s ≫ (S.chainComplex R).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1) ^ i.val • ιChain R (face (SimplexCategory.δ i) s) := by
  refine (S.toSSet.ιNormalizedChainComplex_d _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg (fun x => (-1) ^ i.val • S.toSSet.ιNormalizedChainComplex (R := R) x)
    (toSSet_map_ofSimplex (SimplexCategory.δ i) s)

/-- The chain map induced by a map of trisps. -/
def chainMap (f : S.toSSet ⟶ T.toSSet) : S.chainComplex R ⟶ T.chainComplex R :=
  normalizedChainComplexMap f R

/-- The identity map induces the identity on chains. -/
@[simp]
theorem chainMap_id : chainMap R (𝟙 S.toSSet) = 𝟙 _ :=
  (normalizedChainComplexFunctorObj R).map_id S.toSSet

/-- A composition of trisp maps induces the composition of the chain maps. -/
@[reassoc]
theorem chainMap_comp (f : S.toSSet ⟶ T.toSSet) (g : T.toSSet ⟶ U.toSSet) :
    chainMap R (f ≫ g) = chainMap R f ≫ chainMap R g :=
  (normalizedChainComplexFunctorObj R).map_comp f g

/-- A trisp map sends a simplex that is not collapsed to its image. -/
theorem TrispMap.ιChain_chainMap (F : TrispMap S T) {n : ℕ} (s : S.Simplex n) (t : T.Simplex n)
    (h : F.image s = ofSimplex t) :
    ιChain R s ≫ (chainMap R F.toHom).f n = ιChain R t := by
  refine (ι_normalizedChainComplexMap_f _ _ _).trans ?_
  rw [toHom_ofSimplex, h]
  rfl

/-- A trisp map sends a simplex that is collapsed to a simplex of lower dimension to `0`. -/
theorem TrispMap.ιChain_chainMap_eq_zero (F : TrispMap S T) {n : ℕ} (s : S.Simplex n)
    (h : F.dim s < n) : ιChain R s ≫ (chainMap R F.toHom).f n = 0 := by
  refine (ι_normalizedChainComplexMap_f _ _ _).trans ?_
  rw [toHom_ofSimplex]
  apply SSet.ιNormalizedChainComplex_eq_zero
  rw [SSet.mem_degenerate_iff_notMem_nonDegenerate, mem_nonDegenerate_iff_len]
  exact h.ne

/-- A map of gluing data sends every simplex to its image. -/
theorem ιChain_chainMap_mapSSet (φ : S ⟶ T) {n : ℕ} (s : S.Simplex n) :
    ιChain R s ≫ (chainMap R (mapSSet φ)).f n = ιChain R (φ.app _ s) := by
  refine (ι_normalizedChainComplexMap_f _ _ _).trans ?_
  rw [mapSSet_ofSimplex]
  rfl

/-! ### The augmented chain complex -/

variable (S) in
/-- The augmentation of the chain complex, which sends every vertex to `1`. -/
def chainAugmentation : (S.chainComplex R).X 0 ⟶ R :=
  Cofan.IsColimit.desc (isColimitChainCofan S R 0) fun _ => 𝟙 R

/-- The augmentation of a vertex. -/
@[reassoc (attr := simp)]
theorem ιChain_chainAugmentation (s : S.Simplex 0) :
    ιChain R s ≫ S.chainAugmentation R = 𝟙 R :=
  Cofan.IsColimit.fac (isColimitChainCofan S R 0) _ s

variable (S) in
/-- The augmentation vanishes on boundaries of edges. -/
theorem d_chainAugmentation : (S.chainComplex R).d 1 0 ≫ S.chainAugmentation R = 0 := by
  refine chain_hom_ext R fun s => ?_
  rw [← Category.assoc, ιChain_d, Preadditive.sum_comp]
  simp [Fin.sum_univ_two]

variable (S) in
/-- The **augmented simplicial chain complex of a trisp**: the chain complex continued by the map
from the vertices to `R`. Its degree is shifted: the module of `n`-chains has degree `n + 1`, and
the summand `R` of the empty simplex has degree `0`. -/
def augmentedChainComplex : ChainComplex C ℕ :=
  ChainComplex.augment (S.chainComplex R) (S.chainAugmentation R) (S.d_chainAugmentation R)

/-- Chain maps of trisp maps are compatible with the augmentations. -/
theorem chainMap_f_zero_chainAugmentation (f : S.toSSet ⟶ T.toSSet) :
    (chainMap R f).f 0 ≫ T.chainAugmentation R = S.chainAugmentation R := by
  refine chain_hom_ext R fun s => ?_
  obtain ⟨t, ht⟩ := (mem_nonDegenerate_iff (f.app _ (ofSimplex s))).mp (by simp)
  have h : ιChain R s ≫ (chainMap R f).f 0 = ιChain R t := by
    refine (ι_normalizedChainComplexMap_f _ _ _).trans ?_
    rw [← ht]
    rfl
  rw [reassoc_of% h, ιChain_chainAugmentation, ιChain_chainAugmentation]

variable (S) in
/-- The augmentation is the boundary of the vertices in the augmented complex. -/
theorem augmentedChainComplex_d_one_zero :
    (S.augmentedChainComplex R).d 1 0 = S.chainAugmentation R := rfl

variable (S) in
/-- In positive degrees the boundary of the augmented complex is the one of the chain complex. -/
theorem augmentedChainComplex_d_succ (m n : ℕ) :
    (S.augmentedChainComplex R).d (m + 1) (n + 1) = (S.chainComplex R).d m n :=
  ChainComplex.augment_d_succ_succ _ _ _ _ _

/-- The chain map of augmented complexes induced by a map of trisps. It is the identity on the
summand of the empty simplex. -/
def augmentedChainMap (f : S.toSSet ⟶ T.toSSet) :
    S.augmentedChainComplex R ⟶ T.augmentedChainComplex R where
  f
    | 0 => 𝟙 R
    | n + 1 => (chainMap R f).f n
  comm' := by
    rintro i j (rfl : j + 1 = i)
    cases j with
    | zero =>
      exact (chainMap_f_zero_chainAugmentation R f).trans (Category.comp_id _).symm
    | succ j => exact (chainMap R f).comm (j + 1) j

/-- The identity map induces the identity on augmented chains. -/
@[simp]
theorem augmentedChainMap_id : augmentedChainMap R (𝟙 S.toSSet) = 𝟙 _ := by
  ext n
  cases n with
  | zero => rfl
  | succ n => exact congrArg (fun φ => HomologicalComplex.Hom.f φ n) (chainMap_id (S := S) R)

/-- A composition of trisp maps induces the composition of the maps of augmented chains. -/
@[reassoc]
theorem augmentedChainMap_comp (f : S.toSSet ⟶ T.toSSet) (g : T.toSSet ⟶ U.toSSet) :
    augmentedChainMap R (f ≫ g) = augmentedChainMap R f ≫ augmentedChainMap R g := by
  ext n
  cases n with
  | zero => exact (Category.comp_id _).symm
  | succ n => exact congrArg (fun φ => HomologicalComplex.Hom.f φ n) (chainMap_comp R f g)

end ChainComplex

/-! ### Homology -/

section Homology

variable {C : Type u'} [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C]
  [CategoryWithHomology C] (R : C)

variable (S) in
/-- The **simplicial homology of a trisp** with coefficients in `R`. -/
def homology (n : ℕ) : C := (S.chainComplex R).homology n

/-- The map on homology induced by a map of trisps. -/
def homologyMap (f : S.toSSet ⟶ T.toSSet) (n : ℕ) : S.homology R n ⟶ T.homology R n :=
  HomologicalComplex.homologyMap (chainMap R f) n

/-- The identity map induces the identity on homology. -/
@[simp]
theorem homologyMap_id (n : ℕ) : homologyMap R (𝟙 S.toSSet) n = 𝟙 _ := by
  rw [homologyMap, chainMap_id]
  exact HomologicalComplex.homologyMap_id _ n

/-- A composition of trisp maps induces the composition of the maps on homology. -/
@[reassoc]
theorem homologyMap_comp (f : S.toSSet ⟶ T.toSSet) (g : T.toSSet ⟶ U.toSSet) (n : ℕ) :
    homologyMap R (f ≫ g) n = homologyMap R f n ≫ homologyMap R g n := by
  rw [homologyMap, chainMap_comp]
  exact HomologicalComplex.homologyMap_comp _ _ n

variable (S) in
/-- The **reduced simplicial homology of a trisp** in degree `n`: the homology of the augmented
chain complex at the `n`-chains. -/
def reducedHomology (n : ℕ) : C := (S.augmentedChainComplex R).homology (n + 1)

/-- The map on reduced homology induced by a map of trisps. -/
def reducedHomologyMap (f : S.toSSet ⟶ T.toSSet) (n : ℕ) :
    S.reducedHomology R n ⟶ T.reducedHomology R n :=
  HomologicalComplex.homologyMap (augmentedChainMap R f) (n + 1)

/-- The identity map induces the identity on reduced homology. -/
@[simp]
theorem reducedHomologyMap_id (n : ℕ) : reducedHomologyMap R (𝟙 S.toSSet) n = 𝟙 _ := by
  rw [reducedHomologyMap, augmentedChainMap_id]
  exact HomologicalComplex.homologyMap_id _ _

/-- A composition of trisp maps induces the composition of the maps on reduced homology. -/
@[reassoc]
theorem reducedHomologyMap_comp (f : S.toSSet ⟶ T.toSSet) (g : T.toSSet ⟶ U.toSSet) (n : ℕ) :
    reducedHomologyMap R (f ≫ g) n = reducedHomologyMap R f n ≫ reducedHomologyMap R g n := by
  rw [reducedHomologyMap, augmentedChainMap_comp]
  exact HomologicalComplex.homologyMap_comp _ _ _

variable (S) in
/-- In positive degrees reduced homology is homology. -/
def reducedHomologySuccIso (n : ℕ) : S.reducedHomology R (n + 1) ≅ S.homology R (n + 1) :=
  (S.augmentedChainComplex R).homologyIsoSc' (n + 1 + 1 + 1) (n + 1 + 1) (n + 1)
      (ChainComplex.prev _ _) (ChainComplex.next_nat_succ _) ≪≫
    ((S.chainComplex R).homologyIsoSc' (n + 1 + 1) (n + 1) n
      (ChainComplex.prev _ _) (ChainComplex.next_nat_succ _)).symm

variable (S) in
/-- The map from homology in degree `0` to `R` which sends the class of every vertex to `1`. -/
def homologyAugmentation : S.homology R 0 ⟶ R :=
  (ChainComplex.isoHomologyι₀ (S.chainComplex R)).hom ≫
    (S.chainComplex R).descOpcycles (S.chainAugmentation R) 1 (ChainComplex.prev _ _)
      (S.d_chainAugmentation R)

end Homology

section Singular

variable {A : Type u'} [Category.{v} A] [HasCoproducts.{u} A] [Abelian A] [AB4OfSize.{u} A]
  [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A] (R : A)

/-- The continuous map of spaces induced by a trisp map. -/
def TrispMap.spaceMap (F : TrispMap S T) : S.Space ⟶ T.Space :=
  (realizationIso S).hom ≫ SSet.toTop.map F.toHom ≫ (realizationIso T).inv

variable (S) in
/-- **The simplicial homology of a trisp is isomorphic to the singular homology of its space.** -/
def homologyIso (n : ℕ) :
    S.homology R n ≅ ((AlgebraicTopology.singularHomologyFunctor A n).obj R).obj S.Space :=
  homologyIsoSingular R S.toSSet n ≪≫
    ((AlgebraicTopology.singularHomologyFunctor A n).obj R).mapIso (realizationIso S).symm

/-- The isomorphism between simplicial and singular homology is compatible with trisp maps. -/
@[reassoc]
theorem homologyIso_naturality (F : TrispMap S T) (n : ℕ) :
    homologyMap R F.toHom n ≫ (T.homologyIso R n).hom = (S.homologyIso R n).hom ≫
      ((AlgebraicTopology.singularHomologyFunctor A n).obj R).map F.spaceMap := by
  have h := homologyIsoSingular_naturality R F.toHom n
  let H := (AlgebraicTopology.singularHomologyFunctor A n).obj R
  change _ ≫ ((homologyIsoSingular R T.toSSet n).hom ≫ H.map (realizationIso T).inv) =
    ((homologyIsoSingular R S.toSSet n).hom ≫ H.map (realizationIso S).inv) ≫
      H.map ((realizationIso S).hom ≫ SSet.toTop.map F.toHom ≫ (realizationIso T).inv)
  rw [Category.assoc, ← H.map_comp, Iso.inv_hom_id_assoc, H.map_comp, ← Category.assoc]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)

end Singular

/-! ### Chains with coefficients in a ring -/

section Ring

variable (k : Type u) [Ring k]

variable (S) in
/-- The boundary map of the free modules on the simplices: the boundary of a simplex is the
alternating sum of its faces. -/
def boundary (n : ℕ) : (S.Simplex (n + 1) →₀ k) →ₗ[k] (S.Simplex n →₀ k) :=
  Finsupp.lsum ℕ fun s => (LinearMap.toSpanSingleton k _
    (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single (face (SimplexCategory.δ i) s) (1 : k)))

/-- The boundary of a simplex is the alternating sum of its faces. -/
@[simp]
theorem boundary_single {n : ℕ} (s : S.Simplex (n + 1)) : S.boundary k n (Finsupp.single s 1) =
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single (face (SimplexCategory.δ i) s) 1 := by
  simp [boundary]

/-- The free module on a set as a coproduct of copies of the ring. -/
def isColimitFinsuppCofan (ι : Type u) :
    IsColimit (Cofan.mk (ModuleCat.of k (ι →₀ k)) fun i : ι =>
      ModuleCat.ofHom (Finsupp.lsingle (R := k) i)) :=
  Cofan.IsColimit.mk _
    (fun c => ModuleCat.ofHom (Finsupp.lsum ℕ fun i => (c.inj i).hom))
    (fun c i => by ext; simp)
    (fun c m hm => by
      refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun i => ?_)
      exact (congrArg ModuleCat.Hom.hom (hm i)).trans (by ext; simp))

variable (S) in
/-- The `n`-chains with coefficients in a ring as the free module on the `n`-simplices. -/
def chainXIso (n : ℕ) : (S.chainComplex (ModuleCat.of k k)).X n ≅
    ModuleCat.of k (S.Simplex n →₀ k) :=
  (isColimitChainCofan S (ModuleCat.of k k) n).coconePointUniqueUpToIso
    (isColimitFinsuppCofan k (S.Simplex n))

/-- The isomorphism of the `n`-chains with the free module sends a simplex to its basis vector. -/
@[reassoc]
theorem ιChain_chainXIso_hom {n : ℕ} (s : S.Simplex n) :
    ιChain (ModuleCat.of k k) s ≫ (S.chainXIso k n).hom =
      ModuleCat.ofHom (Finsupp.lsingle (R := k) s) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (isColimitChainCofan S (ModuleCat.of k k) n)
    (isColimitFinsuppCofan k (S.Simplex n)) ⟨s⟩

/-- The isomorphisms of the `n`-chains with free modules are compatible with the boundary maps. -/
theorem chainXIso_hom_boundary (n : ℕ) :
    (S.chainXIso k (n + 1)).hom ≫ ModuleCat.ofHom (S.boundary k n) =
      (S.chainComplex (ModuleCat.of k k)).d (n + 1) n ≫ (S.chainXIso k n).hom := by
  refine chain_hom_ext _ fun s => ?_
  rw [← Category.assoc, ιChain_chainXIso_hom, ← Category.assoc, ιChain_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ιChain_chainXIso_hom]
  ext
  simp

variable (S) in
/-- The composite of two boundary maps vanishes. -/
theorem boundary_comp (n : ℕ) : S.boundary k n ∘ₗ S.boundary k (n + 1) = 0 := by
  have h : ModuleCat.ofHom (S.boundary k (n + 1)) ≫ ModuleCat.ofHom (S.boundary k n) = 0 := by
    rw [← cancel_epi (S.chainXIso k (n + 1 + 1)).hom, ← Category.assoc,
      chainXIso_hom_boundary, Category.assoc, chainXIso_hom_boundary,
      HomologicalComplex.d_comp_d_assoc, zero_comp, comp_zero]
  exact congrArg ModuleCat.Hom.hom h

variable (S) in
/-- The **simplicial chain complex of a trisp over a ring** `k`: in degree `n` it is the free module
on the `n`-simplices. -/
def freeChains : ChainComplex (ModuleCat.{u} k) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of k (S.Simplex n →₀ k))
    (fun n => ModuleCat.ofHom (S.boundary k n))
    fun n => ModuleCat.hom_ext (S.boundary_comp k n)

variable (S) in
/-- The differential of the complex of free modules on the simplices. -/
theorem freeChains_d (n : ℕ) :
    (S.freeChains k).d (n + 1) n = ModuleCat.ofHom (S.boundary k n) :=
  ChainComplex.of_d (fun n => ModuleCat.of k (S.Simplex n →₀ k))
    (fun n => ModuleCat.ofHom (S.boundary k n)) n

variable (S) in
/-- The free modules on the simplices form the chain complex of the trisp with coefficients in the
ring. -/
def freeChainsIso : S.chainComplex (ModuleCat.of k k) ≅ S.freeChains k :=
  HomologicalComplex.Hom.isoOfComponents (S.chainXIso k) (by
    rintro i j (rfl : j + 1 = i)
    rw [freeChains_d]
    exact chainXIso_hom_boundary k j)

end Ring

end GluingData

end TopComb
