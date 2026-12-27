module

public import TopComb.EquivariantGoreskyMacPherson.CellularNaturality
public import TopComb.Arrangement.HomComplex
public import TauCeti.Algebra.Homology.PrincipalIdealRing
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient

/-!
# Cohomology with coefficients as homomorphisms from the integral homology

Let `R` be a commutative ring and `X` a topological space. The evaluation of cocycles on integral
cycles is an `R`-linear map from `Hⁿ(X; R)` to the `R`-module of the additive homomorphisms from
`H_n(X; ℤ)` to `R`. It is natural, and it is bijective if `H_{n-1}(X; ℤ)` is a free abelian group.

* `TopComb.EquivariantGM.homEvaluation`: the evaluation map for the complex `Hom(K, N)` of a chain
  complex of abelian groups, with values in an `R`-module `N`.
* `TopComb.EquivariantGM.injective_homEvaluation_succ`,
  `TopComb.EquivariantGM.surjective_homEvaluation`: the conditions for bijectivity.
* `TopComb.EquivariantGM.evaluation`: the evaluation map for a topological space, with
  `TopComb.EquivariantGM.evaluation_naturality` and
  `TopComb.EquivariantGM.bijective_evaluation_succ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex TauCeti SSet
open scoped Simplicial

namespace TopComb.EquivariantGM

section Algebra

variable (R : Type) [CommRing R] (N : Type) [AddCommGroup N] [Module R N]
  (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)

/-- The homomorphism of a cocycle of the complex `Hom(K, N)`. -/
def cocycleHom : (homComplex R N K).cycles n →ₗ[R] (K.X n →+ N) :=
  ((homComplex R N K).iCycles n).hom

variable {R N K n}

theorem cocycleHom_d (φ : (homComplex R N K).cycles n) (x : K.X (n + 1)) :
    cocycleHom R N K n φ (K.d (n + 1) n x) = 0 := by
  have h := (homComplex R N K).moduleCat_d_iCycles_apply n (n + 1) φ
  exact DFunLike.congr_fun (F := K.X (n + 1) →+ N) h x

theorem exists_cocycle_of_hom (f : K.X n →+ N) (hf : ∀ x, f (K.d (n + 1) n x) = 0) :
    ∃ φ, cocycleHom R N K n φ = f :=
  ⟨(homComplex R N K).moduleCatCyclesMk (n := n) f (n + 1) (by simp)
    (AddMonoidHom.ext (M := K.X (n + 1)) (N := N) hf),
      (homComplex R N K).iCycles_moduleCatCyclesMk (n := n) f (n + 1) (by simp) _⟩

variable (R N K n)

/-- The restriction of a cocycle to the cycles, as a homomorphism on the homology. -/
theorem exists_homEvaluation : ∃ e : (homComplex R N K).homology n →ₗ[R] (K.homology n →+ N),
    ∀ φ c, e ((homComplex R N K).homologyπ n φ) (K.homologyπ n c) =
      cocycleHom R N K n φ (K.iCycles n c) := by
  have hπ := K.moduleCat_homologyπ_surjective n
  have h₁ : ∀ φ : (homComplex R N K).cycles n, ∃ f : K.homology n →+ N, ∀ c,
      f (K.homologyπ n c) = cocycleHom R N K n φ (K.iCycles n c) := fun φ => by
    let g : K.cycles n →+ N :=
      (cocycleHom R N K n φ).comp (K.iCycles n).hom.toAddMonoidHom
    have hg : ∀ c, K.homologyπ n c = 0 → g c = 0 := fun c hc => by
      obtain ⟨y, rfl⟩ := (K.moduleCat_homologyπ_eq_zero_iff
        (show (ComplexShape.down ℕ).prev n = n + 1 by simp) c).1 hc
      refine Eq.trans ?_ (cocycleHom_d φ y)
      exact congrArg (cocycleHom R N K n φ) (K.moduleCat_iCycles_toCycles_apply n (n + 1) y)
    refine ⟨AddMonoidHom.liftOfSurjective (K.homologyπ n).hom.toAddMonoidHom hπ
      ⟨g, fun c hc => hg c hc⟩, fun c => ?_⟩
    exact AddMonoidHom.liftOfRightInverse_comp_apply (K.homologyπ n).hom.toAddMonoidHom _ _
      ⟨g, fun c hc => hg c hc⟩ c
  choose f hf using h₁
  let q : (homComplex R N K).cycles n →ₗ[R] (K.homology n →+ N) :=
    { toFun := f
      map_add' := fun φ ψ => AddMonoidHom.ext fun z => by
        obtain ⟨c, rfl⟩ := hπ z
        rw [hf, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hf, hf]
      map_smul' := fun r φ => AddMonoidHom.ext fun z => by
        obtain ⟨c, rfl⟩ := hπ z
        rw [hf, map_smul]
        exact congrArg (r • ·) (hf φ c).symm }
  have hq : ∀ φ, (homComplex R N K).homologyπ n φ = 0 → q φ = 0 := fun φ hφ => by
    refine AddMonoidHom.ext fun z => ?_
    obtain ⟨c, rfl⟩ := hπ z
    refine (hf φ c).trans ?_
    cases n with
    | zero =>
      rw [(homComplex R N K).moduleCat_eq_zero_of_homologyπ_eq_zero (by simp) φ hφ, map_zero]
      rfl
    | succ m =>
      obtain ⟨ψ, rfl⟩ := ((homComplex R N K).moduleCat_homologyπ_eq_zero_iff
        (show (ComplexShape.up ℕ).prev (m + 1) = m by simp) φ).1 hφ
      have h₂ : cocycleHom R N K (m + 1) ((homComplex R N K).toCycles m (m + 1) ψ) =
          (homComplex R N K).d m (m + 1) ψ :=
        (homComplex R N K).moduleCat_iCycles_toCycles_apply (m + 1) m ψ
      rw [h₂]
      refine (homComplex_d_apply R N K m (m + 1) ψ _).trans ?_
      rw [K.moduleCat_d_iCycles_apply]
      exact map_zero (show K.X m →+ N from ψ)
  obtain ⟨e, he⟩ := exists_factor R ((homComplex R N K).homologyπ n).hom
    ((homComplex R N K).moduleCat_homologyπ_surjective n) q hq
  exact ⟨e, fun φ c => (DFunLike.congr_fun (he φ) _).trans (hf φ c)⟩

/-- **The evaluation map** from the cohomology of `Hom(K, N)` to the homomorphisms from the homology
of `K` to `N`. -/
def homEvaluation : (homComplex R N K).homology n →ₗ[R] (K.homology n →+ N) :=
  (exists_homEvaluation R N K n).choose

variable {R N K n}

theorem homEvaluation_homologyπ (φ : (homComplex R N K).cycles n) (c : K.cycles n) :
    homEvaluation R N K n ((homComplex R N K).homologyπ n φ) (K.homologyπ n c) =
      cocycleHom R N K n φ (K.iCycles n c) := (exists_homEvaluation R N K n).choose_spec φ c

/-- The evaluation map is natural. -/
theorem homEvaluation_naturality {L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : K ⟶ L)
    (z : (homComplex R N L).homology n) (c : K.homology n) :
    homEvaluation R N K n (homologyMap (homComplexMap R N f) n z) c =
      homEvaluation R N L n z (homologyMap f n c) := by
  obtain ⟨φ, rfl⟩ := (homComplex R N L).moduleCat_homologyπ_surjective n z
  obtain ⟨c, rfl⟩ := K.moduleCat_homologyπ_surjective n c
  have h₁ := ConcreteCategory.congr_hom (homologyπ_naturality (homComplexMap R N f) n) φ
  have h₂ := ConcreteCategory.congr_hom (homologyπ_naturality f n) c
  refine (congrArg (fun u => homEvaluation R N K n u _) h₁).trans ?_
  refine Eq.trans ?_ (congrArg (homEvaluation R N L n _) h₂).symm
  refine (homEvaluation_homologyπ _ _).trans (Eq.trans ?_ (homEvaluation_homologyπ _ _).symm)
  have h₃ := (homComplex R N L).moduleCat_iCycles_cyclesMap_apply n (homComplexMap R N f) φ
  refine (DFunLike.congr_fun (F := K.X n →+ N) h₃ _).trans ?_
  exact congrArg (cocycleHom R N L n φ) (K.moduleCat_iCycles_cyclesMap_apply n f c).symm

variable [∀ i, Module.Projective ℤ (K.X i)]

/-- The evaluation map is surjective for a complex of free abelian groups. -/
theorem surjective_homEvaluation : Function.Surjective (homEvaluation R N K n) := fun f => by
  have := isSplitMono_iCycles_of_isPrincipalIdealRing K n
  let r := retraction (K.iCycles n)
  have hr : ∀ c, r (K.iCycles n c) = c := fun c =>
    ConcreteCategory.congr_hom (IsSplitMono.id (K.iCycles n)) c
  obtain ⟨φ, hφ⟩ := exists_cocycle_of_hom (R := R)
    (f.comp ((r ≫ K.homologyπ n).hom.toAddMonoidHom)) fun x => by
      have h : r (K.d (n + 1) n x) = K.toCycles (n + 1) n x := by
        rw [← K.moduleCat_iCycles_toCycles_apply, hr]
      change f (K.homologyπ n (r (K.d (n + 1) n x))) = 0
      rw [h, (K.moduleCat_homologyπ_eq_zero_iff
        (show (ComplexShape.down ℕ).prev n = n + 1 by simp) _).2 ⟨x, rfl⟩, map_zero]
  refine ⟨(homComplex R N K).homologyπ n φ, AddMonoidHom.ext fun c => ?_⟩
  obtain ⟨c, rfl⟩ := K.moduleCat_homologyπ_surjective n c
  refine (homEvaluation_homologyπ _ _).trans ?_
  rw [hφ]
  exact congrArg (fun u => f (K.homologyπ n u)) (hr c)

omit [∀ i, Module.Projective ℤ (K.X i)] in
/-- In degree zero the evaluation map is bijective. -/
theorem injective_homEvaluation_zero : Function.Injective (homEvaluation R N K 0) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨φ, rfl⟩ := (homComplex R N K).moduleCat_homologyπ_surjective 0 z
  have h : φ = 0 := by
    refine (homComplex R N K).moduleCat_iCycles_injective 0
      (AddMonoidHom.ext (M := K.X 0) fun x => ?_)
    obtain ⟨c, rfl⟩ : ∃ c, K.iCycles 0 c = x :=
      ⟨K.moduleCatCyclesMk x _ rfl (by rw [K.shape _ _ (by simp)]; rfl), by simp⟩
    refine (homEvaluation_homologyπ φ c).symm.trans ?_
    rw [hz, map_zero]
    rfl
  rw [h, map_zero]

/-- **The evaluation map is injective in degree `n + 1`** if the homology in degree `n` is free. -/
theorem injective_homEvaluation_succ [Module.Free ℤ (K.homology n)] :
    Function.Injective (homEvaluation R N K (n + 1)) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨φ, rfl⟩ := (homComplex R N K).moduleCat_homologyπ_surjective (n + 1) z
  let f : K.X (n + 1) →+ N := cocycleHom R N K (n + 1) φ
  have hf : ∀ x, K.d (n + 1) n x = 0 → f x = 0 := fun x hx => by
    obtain ⟨c, rfl⟩ : ∃ c, K.iCycles (n + 1) c = x :=
      ⟨K.moduleCatCyclesMk x n (by simp) hx, by simp⟩
    refine (homEvaluation_homologyπ φ c).symm.trans ?_
    rw [hz]
    rfl
  -- a retraction of `K.X n` onto the boundaries
  have := isSplitMono_iCycles_of_isPrincipalIdealRing K n
  let r := retraction (K.iCycles n)
  have hr : ∀ c, r (K.iCycles n c) = c := fun c =>
    ConcreteCategory.congr_hom (IsSplitMono.id (K.iCycles n)) c
  have hP : Module.Projective ℤ (K.homology n) := Module.Projective.of_free
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (K.homologyπ n).hom
    (LinearMap.id : K.homology n →ₗ[ℤ] K.homology n) (K.moduleCat_homologyπ_surjective n)
  have hs' : ∀ c, K.homologyπ n (s c) = c := fun c => LinearMap.congr_fun hs c
  have hb : ∀ x : K.X n, ∃ y : K.X (n + 1),
      K.toCycles (n + 1) n y = r x - s (K.homologyπ n (r x)) := fun x =>
    (K.moduleCat_homologyπ_eq_zero_iff (show (ComplexShape.down ℕ).prev n = n + 1 by simp) _).1
      (by rw [map_sub, hs', sub_self])
  choose y hy using hb
  have hy' : ∀ x, K.d (n + 1) n (y x) = K.iCycles n (r x - s (K.homologyπ n (r x))) := fun x => by
    rw [← hy, K.moduleCat_iCycles_toCycles_apply]
  let g : K.X n →+ N :=
    { toFun := fun x => f (y x)
      map_zero' := hf _ (by rw [hy']; simp)
      map_add' := fun a b => by
        rw [← map_add, ← sub_eq_zero, ← map_sub]
        refine hf _ ?_
        rw [map_sub, map_add, hy', hy', hy', ← map_add, ← map_sub]
        refine (congrArg _ ?_).trans (map_zero _)
        rw [map_add, map_add, map_add]
        abel }
  have hg : ∀ x, g (K.d (n + 1) n x) = f x := fun x => by
    refine sub_eq_zero.1 ((map_sub f _ _).symm.trans (hf _ ?_))
    have h₁ : r (K.d (n + 1) n x) = K.toCycles (n + 1) n x := by
      rw [← K.moduleCat_iCycles_toCycles_apply, hr]
    have h₂ : K.homologyπ n (K.toCycles (n + 1) n x) = 0 :=
      (K.moduleCat_homologyπ_eq_zero_iff (show (ComplexShape.down ℕ).prev n = n + 1 by simp) _).2
        ⟨x, rfl⟩
    rw [map_sub, hy', h₁, h₂, map_zero, sub_zero, K.moduleCat_iCycles_toCycles_apply, sub_self]
  refine ((homComplex R N K).moduleCat_homologyπ_eq_zero_iff
    (show (ComplexShape.up ℕ).prev (n + 1) = n by simp) φ).2 ⟨g, ?_⟩
  refine (homComplex R N K).moduleCat_iCycles_injective (n + 1) ?_
  refine ((homComplex R N K).moduleCat_iCycles_toCycles_apply (n + 1) n g).trans ?_
  exact AddMonoidHom.ext (M := K.X (n + 1)) hg

end Algebra

/-! ### Singular cohomology -/

section Singular

variable (R : Type) [CommRing R] (N : Type) [AddCommGroup N] [Module R N]

/-- The values of a homomorphism from the integral chains on the simplices. -/
def chainHomValues (X : SSet.{0}) (n : ℕ) :
    ((X.chainComplex (ModuleCat.of ℤ ℤ)).X n →+ N) →ₗ[R] (X _⦋n⦌ → N) where
  toFun f t := f (X.ιChainComplex (R := ModuleCat.of ℤ ℤ) t (1 : ℤ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {R N} in
theorem cochainValuesEquiv_linearOfAdd {X : SSet.{0}} {n : ℕ}
    (f : (X.chainComplex (ModuleCat.of ℤ ℤ)).X n →+ N) :
    cochainValuesEquiv ℤ (ModuleCat.of ℤ N) X n (ModuleCat.ofHom (linearOfAdd f)) =
      chainHomValues R N X n f :=
  funext fun t => cochainValuesEquiv_apply ℤ (ModuleCat.of ℤ N) X n _ t

theorem bijective_chainHomValues (X : SSet.{0}) (n : ℕ) :
    Function.Bijective (chainHomValues R N X n) := by
  let e := cochainValuesEquiv ℤ (ModuleCat.of ℤ N) X n
  constructor
  · intro f g h
    rw [← cochainValuesEquiv_linearOfAdd, ← cochainValuesEquiv_linearOfAdd] at h
    have h₁ : ModuleCat.ofHom (linearOfAdd f) = ModuleCat.ofHom (linearOfAdd g) := e.injective h
    exact AddMonoidHom.ext fun x => ConcreteCategory.congr_hom h₁ x
  · intro v
    refine ⟨(e.symm v).hom.toAddMonoidHom, ?_⟩
    exact (cochainValuesEquiv_linearOfAdd (R := R) _).symm.trans (e.apply_symm_apply v)

/-- **The cochains with values in `N` as homomorphisms from the integral chains**: a cochain is
determined by its values on the simplices. -/
def cochainHomEquiv (X : SSet.{0}) (n : ℕ) :
    ((X.chainComplex (ModuleCat.of R R)).X n ⟶ ModuleCat.of R N) ≃ₗ[R]
      ((X.chainComplex (ModuleCat.of ℤ ℤ)).X n →+ N) :=
  cochainValuesLinearEquiv R (ModuleCat.of R N) X n ≪≫ₗ
    (LinearEquiv.ofBijective _ (bijective_chainHomValues R N X n)).symm

variable {R N} in
theorem chainHomValues_cochainHomEquiv {X : SSet.{0}} {n : ℕ}
    (φ : (X.chainComplex (ModuleCat.of R R)).X n ⟶ ModuleCat.of R N) :
    chainHomValues R N X n (cochainHomEquiv R N X n φ) =
      cochainValuesEquiv R (ModuleCat.of R N) X n φ := by
  rw [← coe_cochainValuesLinearEquiv]
  exact (LinearEquiv.ofBijective _ (bijective_chainHomValues R N X n)).apply_symm_apply _

/-- The complex of the cochains with values in `N` is the complex of the homomorphisms from the
integral chains to `N`. -/
def cochainHomIso (X : SSet.{0}) :
    (X.chainComplex (ModuleCat.of R R)).linearYonedaObj R (ModuleCat.of R N) ≅
      homComplex R N (X.chainComplex (ModuleCat.of ℤ ℤ)) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (cochainHomEquiv R N X n).toModuleIso)
    fun n m h => by
      obtain rfl : n + 1 = m := h
      refine ModuleCat.hom_ext (LinearMap.ext fun φ => ?_)
      let φ' : (X.chainComplex (ModuleCat.of R R)).X n ⟶ ModuleCat.of R N := φ
      let f := cochainHomEquiv R N X n φ'
      have h₁ := cochainValuesEquiv_d ℤ (ModuleCat.of ℤ N) X n (ModuleCat.ofHom (linearOfAdd f))
      have h₂ := cochainValuesEquiv_d R (ModuleCat.of R N) X n φ'
      refine (bijective_chainHomValues R N X (n + 1)).1 (funext fun t => ?_)
      refine Eq.trans (((cochainValuesEquiv_apply ℤ (ModuleCat.of ℤ N) X (n + 1) _ t).symm.trans
        (h₁ t)).trans (Eq.trans ?_ (h₂ t).symm))
        (congrFun (chainHomValues_cochainHomEquiv _) t).symm
      refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
      refine (congrFun (cochainValuesEquiv_linearOfAdd (R := R) f) _).trans ?_
      exact congrFun (chainHomValues_cochainHomEquiv φ') _

theorem cochainHomIso_naturality {X Y : SSet.{0}} (f : X ⟶ Y) :
    cochainComplexMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R N) f ≫
        (cochainHomIso R N X).hom =
      (cochainHomIso R N Y).hom ≫
        homComplexMap R N (chainComplexMap f (ModuleCat.of ℤ ℤ)) := by
  ext n φ
  let φ' : (Y.chainComplex (ModuleCat.of R R)).X n ⟶ ModuleCat.of R N := φ
  let g := cochainHomEquiv R N Y n φ'
  refine (bijective_chainHomValues R N X n).1 (funext fun t => ?_)
  refine (congrFun (chainHomValues_cochainHomEquiv _) t).trans ?_
  refine (cochainValuesEquiv_chainComplexMap R (ModuleCat.of R N) X f n φ' t).trans ?_
  refine Eq.trans ?_ ((cochainValuesEquiv_apply ℤ (ModuleCat.of ℤ N) X n _ t).symm.trans
    (cochainValuesEquiv_chainComplexMap ℤ (ModuleCat.of ℤ N) X f n
      (ModuleCat.ofHom (linearOfAdd g)) t)).symm
  refine (congrFun (chainHomValues_cochainHomEquiv φ') _).symm.trans ?_
  exact (congrFun (cochainValuesEquiv_linearOfAdd (R := R) g) _).symm

/-- The integral singular chain complex. -/
abbrev integralChains (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)

/-- **The evaluation map for a topological space**, `Hⁿ(X; N) → Hom(H_n(X; ℤ), N)`. -/
def evaluation (X : TopCat.{0}) (n : ℕ) :
    X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R N) n →ₗ[R]
      ((integralChains X).homology n →+ N) :=
  homEvaluation R N _ n ∘ₗ (homologyMap (cochainHomIso R N (TopCat.toSSet.obj X)).hom n).hom

/-- The evaluation map is natural. -/
theorem evaluation_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (z : Y.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R N) n)
    (c : (integralChains X).homology n) :
    evaluation R N X n (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
      (M := ModuleCat.of R N) f n z) c =
      evaluation R N Y n z
        (homologyMap (chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of ℤ ℤ)) n c) := by
  have h := congrArg (fun u => homologyMap u n) (cochainHomIso_naturality R N (TopCat.toSSet.map f))
  simp only [HomologicalComplex.homologyMap_comp] at h
  have h₁ := ConcreteCategory.congr_hom h z
  refine Eq.trans ?_ (homEvaluation_naturality _ _ _)
  exact congrArg (fun u => homEvaluation R N _ n u c) h₁

variable {R N}

theorem bijective_homologyMap_cochainHomIso (X : SSet.{0}) (n : ℕ) :
    Function.Bijective (homologyMap (cochainHomIso R N X).hom n) :=
  ConcreteCategory.bijective_of_isIso _

/-- In degree zero the evaluation map is bijective. -/
theorem bijective_evaluation_zero (X : TopCat.{0}) : Function.Bijective (evaluation R N X 0) :=
  Function.Bijective.comp (g := homEvaluation R N (integralChains X) 0)
    ⟨injective_homEvaluation_zero, surjective_homEvaluation⟩
    (bijective_homologyMap_cochainHomIso _ 0)

/-- **The evaluation map is bijective in degree `n + 1`** if the integral homology in degree `n` is
free. -/
theorem bijective_evaluation_succ (X : TopCat.{0}) (n : ℕ)
    (h : Module.Free ℤ ((integralChains X).homology n)) :
    Function.Bijective (evaluation R N X (n + 1)) :=
  Function.Bijective.comp (g := homEvaluation R N (integralChains X) (n + 1))
    ⟨injective_homEvaluation_succ, surjective_homEvaluation⟩
    (bijective_homologyMap_cochainHomIso _ (n + 1))

end Singular

end TopComb.EquivariantGM
