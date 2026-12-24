module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.Algebra.Homology.DerivedCategory.KProjective
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.CategoryTheory.Preadditive.Projective.Basic
public import TopComb.Trisp.Homology

/-!
# Cohomology of trisps

Let `k` be a commutative ring and `M` a `k`-module. An `n`-cochain of a trisp with gluing data `S`
is a function on the `n`-simplices with values in `M`, and the coboundary of a cochain `f` has the
value `∑ᵢ (-1)ⁱ f(∂ᵢ s)` on a simplex `s` (`TopComb.GluingData.coboundary`). The cohomology of the
trisp is the quotient of the cocycles by the coboundaries (`TopComb.GluingData.cohomology`).

## Main statements

* `TopComb.GluingData.linearCombination_coboundary`: the coboundary map is adjoint to the boundary
  map;
* `TopComb.GluingData.cohomologyIso`: the cohomology is the cohomology of the complex of
  homomorphisms from the simplicial chain complex to `M`;
* `TopComb.GluingData.cohomologyIsoSingular`: it is isomorphic to the singular cohomology of the
  space of the trisp;
* `TopComb.GluingData.cochainMap`: a trisp map induces a map of cochain complexes in the opposite
  direction, which is functorial.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Sections 3.3 and 3.5.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits Opposite SSet TauCeti

open scoped Simplicial

namespace TopComb.GluingData

variable {S T U : GluingData.{u}} (k : Type u) [CommRing k]

/-! ### Cochains -/

section Cochains

variable (M : Type u) [AddCommGroup M] [Module k M]

variable (S) in
/-- The **coboundary map**: the value of the coboundary of `f` on a simplex is the alternating sum
of the values of `f` on its faces. -/
def coboundary (n : ℕ) : (S.Simplex n → M) →ₗ[k] (S.Simplex (n + 1) → M) where
  toFun f s := ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • f (face (SimplexCategory.δ i) s)
  map_add' f g := by
    ext s
    simp [Finset.sum_add_distrib]
  map_smul' c f := by
    ext s
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- The value of a coboundary on a simplex. -/
@[simp]
theorem coboundary_apply {n : ℕ} (f : S.Simplex n → M) (s : S.Simplex (n + 1)) :
    S.coboundary k M n f s =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • f (face (SimplexCategory.δ i) s) := rfl

/-- **The coboundary map is adjoint to the boundary map**: the value of the coboundary of `f` on a
chain is the value of `f` on the boundary of the chain. -/
theorem linearCombination_coboundary {n : ℕ} (f : S.Simplex n → k) (e : S.Simplex (n + 1) →₀ k) :
    Finsupp.linearCombination k (S.coboundary k k n f) e =
      Finsupp.linearCombination k f (S.boundary k n e) := by
  suffices h : Finsupp.linearCombination k (S.coboundary k k n f) =
      Finsupp.linearCombination k f ∘ₗ S.boundary k n from LinearMap.congr_fun h e
  refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
  simp

/-- **The coboundary of the support function of a simplex** `σ`: its value on a simplex `τ` is the
sum of the signs `(-1)ⁱ` over all `i` for which the `i`-th face of `τ` is `σ`. -/
theorem coboundary_single [∀ n, DecidableEq (S.Simplex n)] {n : ℕ} (s : S.Simplex n)
    (t : S.Simplex (n + 1)) : S.coboundary k k n (Pi.single s 1) t =
      ∑ i : Fin (n + 2) with face (SimplexCategory.δ i) t = s, (-1 : k) ^ i.val := by
  rw [coboundary_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : face (SimplexCategory.δ i) t = s
  · subst h
    simp
  · simp [h]

/-- Cochains of the simplicial chain complex as functions on the simplices. -/
def cochainEquiv (n : ℕ) :
    ((S.chainComplex (ModuleCat.of k k)).X n ⟶ ModuleCat.of k M) ≃ₗ[k] (S.Simplex n → M) where
  toFun g s := (ιChain (ModuleCat.of k k) s ≫ g).hom (1 : k)
  map_add' g h := by ext s; simp
  map_smul' c g := by ext s; simp
  invFun f := Cofan.IsColimit.desc (isColimitChainCofan S (ModuleCat.of k k) n) fun s =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton k M (f s))
  left_inv g := by
    refine chain_hom_ext _ fun s => ?_
    refine (Cofan.IsColimit.fac (isColimitChainCofan S (ModuleCat.of k k) n) _ s).trans ?_
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    simp
  right_inv f := by
    ext s
    have h := Cofan.IsColimit.fac (isColimitChainCofan S (ModuleCat.of k k) n)
      (fun s => ModuleCat.ofHom (LinearMap.toSpanSingleton k M (f s))) s
    refine (congrArg (fun g => g.hom (1 : k)) h).trans ?_
    simp

/-- The function which corresponds to a homomorphism on the chains. -/
theorem cochainEquiv_apply {n : ℕ} (g : (S.chainComplex (ModuleCat.of k k)).X n ⟶ ModuleCat.of k M)
    (s : S.Simplex n) :
    cochainEquiv k M n g s = (ιChain (ModuleCat.of k k) s ≫ g).hom (1 : k) := rfl

/-- The boundary map of the chain complex corresponds to the coboundary map. -/
theorem cochainEquiv_d {n : ℕ} (g : (S.chainComplex (ModuleCat.of k k)).X n ⟶ ModuleCat.of k M) :
    cochainEquiv k M (n + 1) ((S.chainComplex (ModuleCat.of k k)).d (n + 1) n ≫ g) =
      S.coboundary k M n (cochainEquiv k M n g) := by
  ext s
  rw [cochainEquiv_apply, ← Category.assoc, ιChain_d, Preadditive.sum_comp, coboundary_apply]
  simp only [Preadditive.zsmul_comp, cochainEquiv_apply]
  simp

variable (S) in
/-- The composite of two coboundary maps vanishes. -/
theorem coboundary_comp (n : ℕ) : S.coboundary k M (n + 1) ∘ₗ S.coboundary k M n = 0 := by
  ext f : 1
  obtain ⟨g, rfl⟩ := (cochainEquiv k M n).surjective f
  rw [LinearMap.comp_apply, ← cochainEquiv_d, ← cochainEquiv_d,
    HomologicalComplex.d_comp_d_assoc, zero_comp, map_zero]
  rfl

variable (S) in
/-- The **simplicial cochain complex of a trisp**: in degree `n` it consists of the functions on the
`n`-simplices. -/
def cochains : CochainComplex (ModuleCat.{u} k) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of k (S.Simplex n → M))
    (fun n => ModuleCat.ofHom (S.coboundary k M n))
    fun n => ModuleCat.hom_ext (S.coboundary_comp k M n)

variable (S) in
/-- The differential of the simplicial cochain complex. -/
theorem cochains_d (n : ℕ) :
    (S.cochains k M).d n (n + 1) = ModuleCat.ofHom (S.coboundary k M n) :=
  CochainComplex.of_d (fun n => ModuleCat.of k (S.Simplex n → M))
    (fun n => ModuleCat.ofHom (S.coboundary k M n)) n

variable (S) in
/-- The cochain complex of functions on the simplices is the complex of homomorphisms from the
simplicial chain complex. -/
def cochainsIso : (S.chainComplex (ModuleCat.of k k)).linearYonedaObj k (ModuleCat.of k M) ≅
    S.cochains k M :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (cochainEquiv k M n).toModuleIso) (by
    rintro i j (rfl : i + 1 = j)
    rw [cochains_d]
    ext g
    exact (cochainEquiv_d k M g).symm)

/-! ### Cohomology -/

variable (S) in
/-- The `n`-cocycles. -/
def cocycles (n : ℕ) : Submodule k (S.Simplex n → M) := LinearMap.ker (S.coboundary k M n)

variable (S) in
/-- The `n`-coboundaries; there are no nonzero ones in degree `0`. -/
def coboundaries (n : ℕ) : Submodule k (S.Simplex n → M) :=
  match n with
  | 0 => ⊥
  | n + 1 => LinearMap.range (S.coboundary k M n)

variable (S) in
/-- Every coboundary is a cocycle. -/
theorem coboundaries_le_cocycles (n : ℕ) : S.coboundaries k M n ≤ S.cocycles k M n :=
  match n with
  | 0 => bot_le
  | n + 1 => by
    rintro _ ⟨f, rfl⟩
    exact LinearMap.congr_fun (S.coboundary_comp k M n) f

variable (S) in
/-- The **cohomology of a trisp** in degree `n`: the quotient of the cocycles by the coboundaries.
-/
abbrev cohomology (n : ℕ) : Type u :=
  S.cocycles k M n ⧸ (S.coboundaries k M n).submoduleOf (S.cocycles k M n)

end Cochains

/-- The homology of a short complex of modules as a quotient of a submodule equal to the kernel by
a submodule equal to the range. -/
def shortComplexHomologyIso (K : ShortComplex (ModuleCat.{u} k)) (Z B : Submodule k K.X₂)
    (hZ : Z = LinearMap.ker K.g.hom) (hB : B = LinearMap.range K.f.hom) :
    K.homology ≅ ModuleCat.of k (Z ⧸ B.submoduleOf Z) :=
  K.moduleCatHomologyIso ≪≫ (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hZ.symm) (by
    subst hZ hB
    ext ⟨x, hx⟩
    simp [Submodule.submoduleOf, Subtype.ext_iff])).toModuleIso

section Cohomology

variable (M : Type u) [AddCommGroup M] [Module k M]

variable (S) in
/-- The coboundaries are the image of the differential of the cochain complex. -/
theorem range_cochains_d (n : ℕ) :
    S.coboundaries k M n = LinearMap.range ((S.cochains k M).sc n).f.hom := by
  cases n with
  | zero =>
    have h : (S.cochains k M).d ((ComplexShape.up ℕ).prev 0) 0 = 0 :=
      (S.cochains k M).shape _ _ (by simp)
    exact ((congrArg (fun f => LinearMap.range f.hom) h).trans LinearMap.range_zero).symm
  | succ n =>
    have h : ∀ i, i = n → LinearMap.range ((S.cochains k M).d i (n + 1)).hom =
        S.coboundaries k M (n + 1) := by
      rintro _ rfl
      rw [cochains_d]
      rfl
    exact (h _ (CochainComplex.prev_nat_succ n)).symm

variable (S) in
/-- The cocycles are the kernel of the differential of the cochain complex. -/
theorem ker_cochains_d (n : ℕ) :
    S.cocycles k M n = LinearMap.ker ((S.cochains k M).sc n).g.hom := by
  have h : ∀ i, i = n + 1 → LinearMap.ker ((S.cochains k M).d n i).hom = S.cocycles k M n := by
    rintro _ rfl
    rw [cochains_d]
    rfl
  exact (h _ (CochainComplex.next _ _)).symm

variable (S) in
/-- The quotient of the cocycles by the coboundaries is the cohomology of the cochain complex. -/
def cohomologyCochainsIso (n : ℕ) :
    (S.cochains k M).homology n ≅ ModuleCat.of k (S.cohomology k M n) :=
  shortComplexHomologyIso k ((S.cochains k M).sc n) (S.cocycles k M n) (S.coboundaries k M n)
    (S.ker_cochains_d k M n) (S.range_cochains_d k M n)

variable (S) in
/-- The cohomology of a trisp is the cohomology of the complex of homomorphisms from the simplicial
chain complex. -/
def cohomologyIso (n : ℕ) :
    ((S.chainComplex (ModuleCat.of k k)).linearYonedaObj k (ModuleCat.of k M)).homology n ≅
      ModuleCat.of k (S.cohomology k M n) :=
  HomologicalComplex.homologyMapIso (S.cochainsIso k M) n ≪≫ S.cohomologyCochainsIso k M n

end Cohomology

/-! ### Functoriality -/

section Functoriality

variable (M : Type u) [AddCommGroup M] [Module k M]

/-- The map of complexes of homomorphisms from the simplicial chain complexes induced by a map of
trisps. -/
def homChainMap (f : S.toSSet ⟶ T.toSSet) :
    (T.chainComplex (ModuleCat.of k k)).linearYonedaObj k (ModuleCat.of k M) ⟶
      (S.chainComplex (ModuleCat.of k k)).linearYonedaObj k (ModuleCat.of k M) :=
  (TauCeti.ChainComplex.linearYonedaFunctor k (ModuleCat.of k M)).map
    (X := op (T.chainComplex (ModuleCat.of k k))) (Y := op (S.chainComplex (ModuleCat.of k k)))
    (chainMap (ModuleCat.of k k) f).op

/-- The map of homomorphisms on chains is the composition with the chain map. -/
theorem homChainMap_f_apply (f : S.toSSet ⟶ T.toSSet) (n : ℕ)
    (g : (T.chainComplex (ModuleCat.of k k)).X n ⟶ ModuleCat.of k M) :
    (homChainMap k M f).f n g = (chainMap (ModuleCat.of k k) f).f n ≫ g := rfl

/-- The identity map induces the identity on homomorphisms on chains. -/
@[simp]
theorem homChainMap_id : homChainMap k M (𝟙 S.toSSet) = 𝟙 _ := by
  rw [homChainMap, chainMap_id]
  exact CategoryTheory.Functor.map_id _ _

/-- Compositions of trisp maps are reversed on homomorphisms on chains. -/
theorem homChainMap_comp (f : S.toSSet ⟶ T.toSSet) (g : T.toSSet ⟶ U.toSSet) :
    homChainMap k M (f ≫ g) = homChainMap k M g ≫ homChainMap k M f := by
  rw [homChainMap, chainMap_comp]
  exact CategoryTheory.Functor.map_comp _ _ _

/-- The map of cochain complexes induced by a map of trisps, in the opposite direction. -/
def cochainMap (f : S.toSSet ⟶ T.toSSet) : T.cochains k M ⟶ S.cochains k M :=
  (T.cochainsIso k M).inv ≫ homChainMap k M f ≫ (S.cochainsIso k M).hom

/-- The map of cochain complexes in terms of homomorphisms on chains. -/
theorem cochainsIso_hom_cochainMap (f : S.toSSet ⟶ T.toSSet) :
    (T.cochainsIso k M).hom ≫ cochainMap k M f = homChainMap k M f ≫ (S.cochainsIso k M).hom :=
  Iso.hom_inv_id_assoc _ _

/-- The identity map induces the identity on cochains. -/
@[simp]
theorem cochainMap_id : cochainMap k M (𝟙 S.toSSet) = 𝟙 _ := by
  rw [cochainMap, homChainMap_id, Category.id_comp, Iso.inv_hom_id]

/-- A composition of trisp maps induces the composition of the cochain maps in the opposite order.
-/
theorem cochainMap_comp (f : S.toSSet ⟶ T.toSSet) (g : T.toSSet ⟶ U.toSSet) :
    cochainMap k M (f ≫ g) = cochainMap k M g ≫ cochainMap k M f := by
  simp [cochainMap, homChainMap_comp]

/-- The linear map on `n`-cochains induced by a map of trisps. -/
def cochainPullback (f : S.toSSet ⟶ T.toSSet) (n : ℕ) :
    (T.Simplex n → M) →ₗ[k] (S.Simplex n → M) :=
  (cochainEquiv k M n).toLinearMap ∘ₗ ((homChainMap k M f).f n).hom ∘ₗ
    (cochainEquiv k M n).symm.toLinearMap

/-- The components of the map of cochain complexes. -/
theorem cochainMap_f (f : S.toSSet ⟶ T.toSSet) (n : ℕ) :
    (cochainMap k M f).f n = ModuleCat.ofHom (cochainPullback k M f n) := rfl

/-- The map on cochains is the composition with the chain map. -/
theorem cochainPullback_cochainEquiv (f : S.toSSet ⟶ T.toSSet) {n : ℕ}
    (g : (T.chainComplex (ModuleCat.of k k)).X n ⟶ ModuleCat.of k M) :
    cochainPullback k M f n (cochainEquiv k M n g) =
      cochainEquiv k M n ((chainMap (ModuleCat.of k k) f).f n ≫ g) :=
  congrArg (fun g => cochainEquiv k M n ((chainMap (ModuleCat.of k k) f).f n ≫ g))
    ((cochainEquiv k M n).symm_apply_apply g)

/-- The maps on cochains commute with the coboundary maps. -/
theorem coboundary_cochainPullback (f : S.toSSet ⟶ T.toSSet) {n : ℕ} (c : T.Simplex n → M) :
    S.coboundary k M n (cochainPullback k M f n c) =
      cochainPullback k M f (n + 1) (T.coboundary k M n c) := by
  obtain ⟨g, rfl⟩ := (cochainEquiv k M n).surjective c
  rw [cochainPullback_cochainEquiv, ← cochainEquiv_d, ← cochainEquiv_d,
    cochainPullback_cochainEquiv, HomologicalComplex.Hom.comm_assoc]

/-- **The cochain map of a trisp map**: the value of the image of `c` on a simplex `s` is the value
of `c` on the image of `s` if `s` is mapped to a simplex of the same dimension. -/
theorem TrispMap.cochainPullback_apply (F : TrispMap S T) {n : ℕ} (c : T.Simplex n → M)
    (s : S.Simplex n) (t : T.Simplex n) (h : F.image s = ofSimplex t) :
    cochainPullback k M F.toHom n c s = c t := by
  obtain ⟨g, rfl⟩ := (cochainEquiv k M n).surjective c
  rw [cochainPullback_cochainEquiv, cochainEquiv_apply, cochainEquiv_apply, ← Category.assoc,
    F.ιChain_chainMap _ s t h]

/-- **The cochain map of a trisp map**: the value of the image of `c` on a simplex `s` is `0` if `s`
is mapped to a simplex of lower dimension. -/
theorem TrispMap.cochainPullback_apply_eq_zero (F : TrispMap S T) {n : ℕ} (c : T.Simplex n → M)
    (s : S.Simplex n) (h : F.dim s < n) : cochainPullback k M F.toHom n c s = 0 := by
  obtain ⟨g, rfl⟩ := (cochainEquiv k M n).surjective c
  rw [cochainPullback_cochainEquiv, cochainEquiv_apply, ← Category.assoc,
    F.ιChain_chainMap_eq_zero _ s h, zero_comp]
  rfl

/-- The map on cohomology induced by a map of trisps, in the opposite direction. -/
def cohomologyMap (f : S.toSSet ⟶ T.toSSet) (n : ℕ) :
    ModuleCat.of k (T.cohomology k M n) ⟶ ModuleCat.of k (S.cohomology k M n) :=
  (T.cohomologyCochainsIso k M n).inv ≫ HomologicalComplex.homologyMap (cochainMap k M f) n ≫
    (S.cohomologyCochainsIso k M n).hom

/-- The identity map induces the identity on cohomology. -/
@[simp]
theorem cohomologyMap_id (n : ℕ) : cohomologyMap k M (𝟙 S.toSSet) n = 𝟙 _ := by
  rw [cohomologyMap, cochainMap_id, HomologicalComplex.homologyMap_id, Category.id_comp,
    Iso.inv_hom_id]

/-- A composition of trisp maps induces the composition of the maps on cohomology in the
opposite
order. -/
theorem cohomologyMap_comp (f : S.toSSet ⟶ T.toSSet) (g : T.toSSet ⟶ U.toSSet) (n : ℕ) :
    cohomologyMap k M (f ≫ g) n = cohomologyMap k M g n ≫ cohomologyMap k M f n := by
  rw [cohomologyMap, cochainMap_comp, HomologicalComplex.homologyMap_comp]
  simp [cohomologyMap]

end Functoriality

/-! ### Singular cohomology -/

section Singular

variable (M : Type u) [AddCommGroup M] [Module k M]

/-- A ring is a projective module over itself. -/
theorem projective_moduleCat_self : Projective (ModuleCat.of k k) :=
  (IsProjective.iff_projective k).mp inferInstance

/-- The simplicial chains with coefficients in a ring are projective. -/
instance projective_chainComplex_X (n : ℕ) :
    Projective ((S.chainComplex (ModuleCat.of k k)).X n) :=
  have := projective_moduleCat_self k
  Projective.of_isColimit_cofan (c := Cofan.mk _ fun s : S.Simplex n => ιChain (ModuleCat.of k k) s)
    (isColimitChainCofan S (ModuleCat.of k k) n)

/-- The chains of a simplicial set with coefficients in a ring are projective. -/
theorem projective_singularChainComplex_X (X : SSet.{u}) (n : ℕ) :
    Projective ((X.chainComplex (ModuleCat.of k k)).X n) :=
  have := projective_moduleCat_self k
  Projective.of_isColimit_cofan (c := X.chainComplexXCofan (ModuleCat.of k k) n)
    (X.isColimitChainComplexXCofan (ModuleCat.of k k) n)

variable (S) in
/-- The map from the homomorphisms on simplicial chains to the homomorphisms on all chains of the
simplicial set, which vanish on the degenerate simplices. -/
def homChainsToSSet : (S.chainComplex (ModuleCat.of k k)).linearYonedaObj k (ModuleCat.of k M) ⟶
    (S.toSSet.chainComplex (ModuleCat.of k k)).linearYonedaObj k (ModuleCat.of k M) :=
  (TauCeti.ChainComplex.linearYonedaFunctor k (ModuleCat.of k M)).map
    (X := op (S.chainComplex (ModuleCat.of k k)))
    (Y := op (S.toSSet.chainComplex (ModuleCat.of k k)))
    (Quiver.Hom.op (Y := S.chainComplex (ModuleCat.of k k))
      (S.toSSet.toNormalizedChainComplex (ModuleCat.of k k)))

/-- The normalized chains have the same cohomology as all chains. -/
theorem quasiIso_homChainsToSSet : QuasiIso (S.homChainsToSSet k M) := by
  have h₁ : ∀ n, Projective ((S.chainComplex (ModuleCat.of k k)).X n) := inferInstance
  have h₂ := projective_singularChainComplex_X k S.toSSet
  exact @ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective _ _ _
    (S.toSSet.chainComplex (ModuleCat.of k k)) (S.chainComplex (ModuleCat.of k k)) h₂ h₁
    (S.toSSet.toNormalizedChainComplex (ModuleCat.of k k))
    (S.toSSet.homotopyEquivNormalizedChainComplex _).quasiIso_hom k _ _ (ModuleCat.of k M)

/-- The map from the homomorphisms on simplicial chains is natural. -/
theorem homChainMap_homChainsToSSet (f : S.toSSet ⟶ T.toSSet) :
    homChainMap k M f ≫ S.homChainsToSSet k M =
      T.homChainsToSSet k M ≫ SSet.cochainComplexMap f := by
  refine (CategoryTheory.Functor.map_comp _ _ _).symm.trans
    (Eq.trans ?_ (CategoryTheory.Functor.map_comp _ _ _))
  exact congrArg (fun φ => (TauCeti.ChainComplex.linearYonedaFunctor k (ModuleCat.of k M)).map
    (Quiver.Hom.op φ)) (toNormalizedChainComplex_normalizedChainComplexMap f _)

/-- The unit `X ⟶ Sing |X|` induces a quasi-isomorphism on cochains. -/
theorem quasiIso_cochainComplexMap_unit (X : SSet.{u}) :
    QuasiIso (SSet.cochainComplexMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k M)
      (sSetTopAdj.unit.app X)) := by
  have h₁ := projective_singularChainComplex_X k X
  have h₂ := projective_singularChainComplex_X k (TopCat.toSSet.obj |X|)
  exact @ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective _ _ _ _ _ h₁ h₂ _
    (quasiIso_unit _ X) k _ _ (ModuleCat.of k M)

/-- The isomorphism from the singular cohomology of the realization to the cohomology of a
simplicial set. -/
def singularCohomologyIsoSSet (X : SSet.{u}) (n : ℕ) :
    |X|.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k M) n ≅
      ((X.chainComplex (ModuleCat.of k k)).linearYonedaObj k (ModuleCat.of k M)).homology n :=
  have := quasiIso_cochainComplexMap_unit k M X
  @asIso _ _ _ _ (HomologicalComplex.homologyMap (SSet.cochainComplexMap (R := ModuleCat.of k k)
    (k := k) (M := ModuleCat.of k M) (sSetTopAdj.unit.app X)) n)
    ((quasiIsoAt_iff_isIso_homologyMap _ _).mp inferInstance)

variable (S) in
/-- The isomorphism from the cohomology of a trisp to the cohomology of its simplicial set. -/
def cohomologyIsoSSet (n : ℕ) : ModuleCat.of k (S.cohomology k M n) ≅
    ((S.toSSet.chainComplex (ModuleCat.of k k)).linearYonedaObj k
      (ModuleCat.of k M)).homology n :=
  have := quasiIso_homChainsToSSet (S := S) k M
  (S.cohomologyIso k M n).symm ≪≫
    @asIso _ _ _ _ (HomologicalComplex.homologyMap (S.homChainsToSSet k M) n)
      ((quasiIsoAt_iff_isIso_homologyMap _ _).mp inferInstance)

/-- The isomorphism `TopComb.GluingData.singularCohomologyIsoSSet` is natural. -/
theorem singularCohomologyIsoSSet_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    TopCat.singularCohomologyMap (SSet.toTop.map f) n ≫ (singularCohomologyIsoSSet k M X n).hom =
      (singularCohomologyIsoSSet k M Y n).hom ≫
        HomologicalComplex.homologyMap (SSet.cochainComplexMap f) n := by
  refine (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
    (Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ _))
  refine congrArg (fun φ => HomologicalComplex.homologyMap φ n) ?_
  refine (cochainComplexMap_comp _ _).symm.trans (Eq.trans ?_ (cochainComplexMap_comp _ _))
  exact congrArg _ (sSetTopAdj.unit.naturality f).symm

/-- The isomorphism `TopComb.GluingData.cohomologyIsoSSet` is natural. -/
theorem cohomologyIsoSSet_naturality (f : S.toSSet ⟶ T.toSSet) (n : ℕ) :
    cohomologyMap k M f n ≫ (S.cohomologyIsoSSet k M n).hom =
      (T.cohomologyIsoSSet k M n).hom ≫
        HomologicalComplex.homologyMap (SSet.cochainComplexMap f) n := by
  have h₁ : cochainMap k M f ≫ (S.cochainsIso k M).inv ≫ S.homChainsToSSet k M =
      (T.cochainsIso k M).inv ≫ T.homChainsToSSet k M ≫ SSet.cochainComplexMap f := by
    rw [← homChainMap_homChainsToSSet, cochainMap, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc]
  have h₂ := congrArg (fun φ => (T.cohomologyCochainsIso k M n).inv ≫
    HomologicalComplex.homologyMap φ n) h₁
  simp only [HomologicalComplex.homologyMap_comp] at h₂
  change ((T.cohomologyCochainsIso k M n).inv ≫
    HomologicalComplex.homologyMap (cochainMap k M f) n ≫ (S.cohomologyCochainsIso k M n).hom) ≫
    ((S.cohomologyCochainsIso k M n).inv ≫
      HomologicalComplex.homologyMap (S.cochainsIso k M).inv n) ≫
        HomologicalComplex.homologyMap (S.homChainsToSSet k M) n =
    (((T.cohomologyCochainsIso k M n).inv ≫
      HomologicalComplex.homologyMap (T.cochainsIso k M).inv n) ≫
        HomologicalComplex.homologyMap (T.homChainsToSSet k M) n) ≫
          HomologicalComplex.homologyMap (SSet.cochainComplexMap f) n
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact h₂

variable (S) in
/-- **The simplicial cohomology of a trisp is isomorphic to the singular cohomology of its space.**
-/
def cohomologyIsoSingular (n : ℕ) : ModuleCat.of k (S.cohomology k M n) ≅
    S.Space.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k M) n :=
  S.cohomologyIsoSSet k M n ≪≫ (singularCohomologyIsoSSet k M S.toSSet n).symm ≪≫
    ((singularCohomologyFunctor (ModuleCat.of k k) k (ModuleCat.of k M) n).mapIso
      (realizationIso S).op)

/-- Three commutative squares, the middle one with two isomorphisms that point to the left. -/
theorem comp_inv_comp_eq {C : Type*} [Category* C] {A A' B B' D D' E E' : C} (a : A ⟶ B)
    (a' : A' ⟶ B') (b : D ≅ B) (b' : D' ≅ B') (r : D ⟶ E) (r' : D' ⟶ E') (c : A ⟶ A')
    (m : B ⟶ B') (t : D ⟶ D') (u : E ⟶ E') (h₁ : c ≫ a' = a ≫ m) (h₂ : t ≫ b'.hom = b.hom ≫ m)
    (h₃ : r ≫ u = t ≫ r') : c ≫ a' ≫ b'.inv ≫ r' = (a ≫ b.inv ≫ r) ≫ u := by
  have h : m ≫ b'.inv = b.inv ≫ t := by
    rw [Iso.comp_inv_eq, Category.assoc, h₂, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc m, h]
  simp [h₃]

/-- The isomorphism with singular cohomology is compatible with trisp maps. -/
theorem cohomologyIsoSingular_naturality (F : TrispMap S T) (n : ℕ) :
    cohomologyMap k M F.toHom n ≫ (S.cohomologyIsoSingular k M n).hom =
      (T.cohomologyIsoSingular k M n).hom ≫ TopCat.singularCohomologyMap F.spaceMap n := by
  have h₁ := cohomologyIsoSSet_naturality k M F.toHom n
  have h₂ := singularCohomologyIsoSSet_naturality k M F.toHom n
  have h₃ : TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k M)
      (realizationIso T).hom n ≫ TopCat.singularCohomologyMap F.spaceMap n =
      TopCat.singularCohomologyMap (SSet.toTop.map F.toHom) n ≫
        TopCat.singularCohomologyMap (realizationIso S).hom n := by
    rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp,
      TrispMap.spaceMap]
    simp
  exact comp_inv_comp_eq _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃

end Singular

end TopComb.GluingData
