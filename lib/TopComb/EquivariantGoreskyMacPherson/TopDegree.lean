module

public import TopComb.EquivariantGoreskyMacPherson.HomEvaluation
public import TopComb.EquivariantGoreskyMacPherson.NormalSpace
public import TopComb.Arrangement.CochainPairing
public import TopComb.Arrangement.ProductComplex
public import TopComb.Arrangement.ReducedSingular

/-!
# Reduced homology and cohomology in the top degree

Let `X` be a simplicial set with finitely many nondegenerate simplices and without nondegenerate
simplices of dimension greater than `d`. For every module `N` over a commutative ring `R` the
evaluation of integral cocycles on cycles with coefficients in `N` is an isomorphism of `R`-modules
from `H̃_d(X; N)` to the module of the additive homomorphisms `H̃ᵈ(X; ℤ) → N`. It is compatible with
the maps of simplicial sets.

* `TopComb.EquivariantGM.reducedHomologyMap`: the map of the reduced homology that is induced by a
  map of simplicial sets.
* `TopComb.EquivariantGM.exists_topPairing`: the isomorphism in the top degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex SSet Opposite
open scoped Simplicial

namespace TopComb.EquivariantGM

variable (R : Type) [CommRing R] (N : Type) [AddCommGroup N] [Module R N]

/-- The map `H̃_d(X; N) → H̃_d(Y; N)` of the reduced homology that is induced by a map `X → Y` of
simplicial sets. -/
def reducedHomologyMap {X Y : SSet.{0}} (f : X ⟶ Y) (d : ℤ) :
    augCellHomology R N X d →ₗ[R] augCellHomology R N Y d :=
  (HomologicalComplex.homologyMap
    (extendMap (augCellChainsMap R N f) ComplexShape.embeddingDownNat) (-(d + 1))).hom

theorem augCellHomologyNatEquiv_reducedHomologyMap {X Y : SSet.{0}} (f : X ⟶ Y) {d : ℤ} {n : ℕ}
    (h : d + 1 = n) (z : augCellHomology R N X d) :
    augCellHomologyNatEquiv R N Y h (reducedHomologyMap R N f d z) =
      HomologicalComplex.homologyMap (augCellChainsMap R N f) n
        (augCellHomologyNatEquiv R N X h z) :=
  ConcreteCategory.congr_hom (extendHomologyIso_hom_naturality (augCellChainsMap R N f)
    ComplexShape.embeddingDownNat (show -(n : ℤ) = -(d + 1) by lia)) z

theorem reducedHomologyMap_comp {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (d : ℤ)
    (z : augCellHomology R N X d) :
    reducedHomologyMap R N g d (reducedHomologyMap R N f d z) =
      reducedHomologyMap R N (f ≫ g) d z := by
  unfold reducedHomologyMap
  rw [augCellChainsMap_comp, extendMap_comp, HomologicalComplex.homologyMap_comp]
  rfl

theorem reducedHomologyMap_id {X : SSet.{0}} (d : ℤ) (z : augCellHomology R N X d) :
    reducedHomologyMap R N (𝟙 X) d z = z := by
  unfold reducedHomologyMap
  rw [augCellChainsMap_id, extendMap_id, HomologicalComplex.homologyMap_id]
  rfl

/-- The value of a homomorphism at an element. -/
def homEvalAt {C : Type} [AddCommGroup C] (c : C) : (C →+ N) →ₗ[R] N where
  toFun f := f c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {R N}

/-- The evaluation of cochains on chains is compatible with maps of simplicial sets. -/
theorem chainPairing_map {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ) (x : (augCellChains R N X).X n)
    (c : (augCellCochains ℤ ℤ Y).X n) :
    chainPairing R N Y n ((augCellChainsMap R N f).f n x) c =
      chainPairing R N X n x ((augCellCochainsMap ℤ ℤ f).f n c) := by
  cases n with
  | zero => rfl
  | succ n =>
    let F : (X.normalizedChainComplex (ModuleCat.of R N)).X n →ₗ[R] N :=
      homEvalAt R N c ∘ₗ chainPairing R N Y (n + 1) ∘ₗ ((augCellChainsMap R N f).f (n + 1)).hom
    let G : (X.normalizedChainComplex (ModuleCat.of R N)).X n →ₗ[R] N :=
      homEvalAt R N ((augCellCochainsMap ℤ ℤ f).f (n + 1) c) ∘ₗ chainPairing R N X (n + 1)
    refine LinearMap.congr_fun (f := F) (g := G) (cellChains_hom_ext fun t _ y => ?_) x
    have h₁ : (augCellChainsMap R N f).f (n + 1) (cellChain R N X t y) =
        cellChain R N Y (n := n) (f.app (op ⦋n⦌) t) y := normalizedChainComplexMap_cellChain f t y
    refine (congrArg (fun u => chainPairing R N Y (n + 1) u c) h₁).trans ?_
    refine (DFunLike.congr_fun (chainPairing_cellChain (R := R) _ y) c).trans ?_
    exact (DFunLike.congr_fun (chainPairing_cellChain (R := R) t y)
      ((augCellCochainsMap ℤ ℤ f).f (n + 1) c)).symm

/-- A pairing of a chain complex of `R`-modules with a cochain complex of abelian groups that is
compatible with the differentials induces a pairing of the homology with the cohomology. -/
theorem exists_homologyPairing (K : ChainComplex (ModuleCat.{0} R) ℕ)
    (L : CochainComplex (ModuleCat.{0} ℤ) ℕ) (p : ∀ n, K.X n →ₗ[R] (L.X n →+ N))
    (hp : ∀ n x c, p n (K.d (n + 1) n x) c = p (n + 1) x (L.d n (n + 1) c)) (n : ℕ) :
    ∃ P : K.homology n →ₗ[R] (L.homology n →+ N), ∀ x c,
      P (K.homologyπ n x) (L.homologyπ n c) = p n (K.iCycles n x) (L.iCycles n c) := by
  have hπ := L.moduleCat_homologyπ_surjective n
  have h₁ : ∀ x : K.cycles n, ∃ f : L.homology n →+ N, ∀ c,
      f (L.homologyπ n c) = p n (K.iCycles n x) (L.iCycles n c) := fun x => by
    let g : L.cycles n →+ N := (p n (K.iCycles n x)).comp (L.iCycles n).hom.toAddMonoidHom
    have hg : ∀ c, L.homologyπ n c = 0 → g c = 0 := fun c hc => by
      change p n (K.iCycles n x) (L.iCycles n c) = 0
      cases n with
      | zero =>
        rw [L.moduleCat_eq_zero_of_homologyπ_eq_zero (by simp) c hc, map_zero, map_zero]
      | succ m =>
        obtain ⟨y, rfl⟩ := (L.moduleCat_homologyπ_eq_zero_iff
          (show (ComplexShape.up ℕ).prev (m + 1) = m by simp) c).1 hc
        rw [L.moduleCat_iCycles_toCycles_apply, ← hp, K.moduleCat_d_iCycles_apply, map_zero]
        rfl
    exact ⟨AddMonoidHom.liftOfSurjective (L.homologyπ n).hom.toAddMonoidHom hπ
      ⟨g, fun c hc => hg c hc⟩, fun c =>
        AddMonoidHom.liftOfRightInverse_comp_apply (L.homologyπ n).hom.toAddMonoidHom _ _
          ⟨g, fun c hc => hg c hc⟩ c⟩
  choose f hf using h₁
  let q : K.cycles n →ₗ[R] (L.homology n →+ N) :=
    { toFun := f
      map_add' := fun x y => AddMonoidHom.ext fun z => by
        obtain ⟨c, rfl⟩ := hπ z
        rw [hf, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hf, hf]
      map_smul' := fun r x => AddMonoidHom.ext fun z => by
        obtain ⟨c, rfl⟩ := hπ z
        rw [hf, map_smul, map_smul]
        exact congrArg (r • ·) (hf x c).symm }
  have hq : ∀ x, K.homologyπ n x = 0 → q x = 0 := fun x hx => by
    refine AddMonoidHom.ext fun z => ?_
    obtain ⟨c, rfl⟩ := hπ z
    refine (hf x c).trans ?_
    obtain ⟨y, rfl⟩ := (K.moduleCat_homologyπ_eq_zero_iff
      (show (ComplexShape.down ℕ).prev n = n + 1 by simp) x).1 hx
    rw [K.moduleCat_iCycles_toCycles_apply, hp, L.moduleCat_d_iCycles_apply, map_zero]
    rfl
  obtain ⟨e, he⟩ := exists_factor R (K.homologyπ n).hom (K.moduleCat_homologyπ_surjective n) q hq
  exact ⟨e, fun x c => (DFunLike.congr_fun (he x) _).trans (hf x c)⟩

variable (R N)

/-- The restriction of homomorphisms along a homomorphism. -/
def precompAdd {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    (B →+ N) →ₗ[R] (A →+ N) where
  toFun g := g.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bijective_precompAdd {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A ≃+ B) :
    Function.Bijective (precompAdd R N f.toAddMonoidHom) :=
  ⟨fun g h hgh => AddMonoidHom.ext fun b => by
    obtain ⟨a, rfl⟩ := f.surjective b
    exact DFunLike.congr_fun hgh a,
   fun g => ⟨g.comp f.symm.toAddMonoidHom, AddMonoidHom.ext fun a =>
    congrArg g (f.symm_apply_apply a)⟩⟩

/-- **The reduced homology in the top degree**: for `d + 1 = n` there are isomorphisms
`H̃_d(X; N) ≅ Hom(H̃ᵈ(X; ℤ), N)` for all simplicial sets `X` with finitely many nondegenerate
simplices and without nondegenerate simplices of dimension `n`, and they are compatible with maps of
simplicial sets. -/
theorem exists_topPairing (d : ℤ) (n : ℕ) (hd : d + 1 = n) :
    ∃ P : ∀ X : SSet.{0}, augCellHomology R N X d →ₗ[R] (augCellCohomology ℤ ℤ X d →+ N),
      (∀ (X : SSet.{0}) [X.Finite], X.nonDegenerate n = ∅ → Function.Bijective (P X)) ∧
      ∀ {X Y : SSet.{0}} (f : X ⟶ Y) (z : augCellHomology R N X d) (c : augCellCohomology ℤ ℤ Y d),
        P Y (reducedHomologyMap R N f d z) c = P X z (reducedMap ℤ ℤ f d c) := by
  have hp : ∀ (X : SSet.{0}) m x c, chainPairing R N X m ((augCellChains R N X).d (m + 1) m x) c =
      chainPairing R N X (m + 1) x ((augCellCochains ℤ ℤ X).d m (m + 1) c) := fun X m x c =>
    DFunLike.congr_fun (chainPairing_d R N X m x) c
  choose P hP using fun X : SSet.{0} => exists_homologyPairing (augCellChains R N X)
    (augCellCochains ℤ ℤ X) (chainPairing R N X) (hp X) n
  let e := fun X : SSet.{0} => augCellHomologyNatEquiv R N X hd
  let e' := fun X : SSet.{0} => augCellCohomologyNatEquiv ℤ ℤ X hd
  refine ⟨fun X => precompAdd R N (e' X).toLinearMap.toAddMonoidHom ∘ₗ P X ∘ₗ (e X).toLinearMap,
    fun X _ hX => ?_, fun {X Y} f z c => ?_⟩
  · have h₁ : Subsingleton ((augCellCochains ℤ ℤ X).X (n + 1)) := by
      have : IsEmpty (CellsOutside (⊥ : X.Subcomplex) n) := ⟨fun t => hX.le t.2.1⟩
      exact subsingleton_cellCochains_X ℤ ℤ ⊥ n
    have h₂ : Subsingleton ((augCellChains R N X).X (n + 1)) :=
      (bijective_chainPairing R N X (n + 1)).1.subsingleton
    have hc : ∀ c : (augCellCochains ℤ ℤ X).X n, ∃ z, (augCellCochains ℤ ℤ X).iCycles n z = c :=
      fun c => ⟨(augCellCochains ℤ ℤ X).moduleCatCyclesMk c (n + 1) (by simp)
        (Subsingleton.elim _ _), (augCellCochains ℤ ℤ X).iCycles_moduleCatCyclesMk _ _ _ _ _⟩
    have h₃ : Function.Bijective (P X) := by
      constructor
      · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
        obtain ⟨x, rfl⟩ := (augCellChains R N X).moduleCat_homologyπ_surjective n z
        have hx : x = 0 := by
          refine (augCellChains R N X).moduleCat_iCycles_injective n
            ((bijective_chainPairing R N X n).1 (AddMonoidHom.ext fun c => ?_))
          obtain ⟨c, rfl⟩ := hc c
          rw [← hP, hz, map_zero, map_zero]
          rfl
        rw [hx, map_zero]
      · intro g
        choose r hr using hc
        have hr' : ∀ z, r ((augCellCochains ℤ ℤ X).iCycles n z) = z := fun z =>
          (augCellCochains ℤ ℤ X).moduleCat_iCycles_injective n (hr _)
        obtain ⟨x, hx⟩ := (bijective_chainPairing R N X n).2
          { toFun := fun c => g ((augCellCochains ℤ ℤ X).homologyπ n (r c))
            map_zero' := by
              have := hr' 0
              rw [map_zero] at this
              rw [this, map_zero, map_zero]
            map_add' := fun a b => by
              have : r (a + b) = r a + r b := by
                refine (augCellCochains ℤ ℤ X).moduleCat_iCycles_injective n ?_
                rw [map_add, hr, hr, hr]
              rw [this, map_add, map_add] }
        have hx' : ∀ c, chainPairing R N X n x c =
            g ((augCellCochains ℤ ℤ X).homologyπ n (r c)) := fun c => DFunLike.congr_fun hx c
        have hd' : (augCellChains R N X).d n ((ComplexShape.down ℕ).next n) x = 0 := by
          cases n with
          | zero => rw [(augCellChains R N X).shape _ _ (by simp)]; rfl
          | succ m =>
            obtain hm : (ComplexShape.down ℕ).next (m + 1) = m := by simp
            rw [hm]
            refine (bijective_chainPairing R N X m).1 (AddMonoidHom.ext fun c => ?_)
            rw [hp, hx']
            have h₄ : r ((augCellCochains ℤ ℤ X).d m (m + 1) c) =
                (augCellCochains ℤ ℤ X).toCycles m (m + 1) c := by
              rw [← (augCellCochains ℤ ℤ X).moduleCat_iCycles_toCycles_apply, hr']
            rw [h₄, ((augCellCochains ℤ ℤ X).moduleCat_homologyπ_eq_zero_iff
              (show (ComplexShape.up ℕ).prev (m + 1) = m by simp) _).2 ⟨c, rfl⟩, map_zero, map_zero]
            rfl
        refine ⟨(augCellChains R N X).homologyπ n
          ((augCellChains R N X).moduleCatCyclesMk x _ rfl hd'), AddMonoidHom.ext fun z => ?_⟩
        obtain ⟨c, rfl⟩ := (augCellCochains ℤ ℤ X).moduleCat_homologyπ_surjective n z
        rw [hP, (augCellChains R N X).iCycles_moduleCatCyclesMk, hx', hr']
    exact (bijective_precompAdd R N (e' X).toAddEquiv).comp (h₃.comp (e X).bijective)
  · change P Y (e Y _) (e' Y c) = P X (e X z) (e' X (reducedMap ℤ ℤ f d c))
    have h₁ : e Y (reducedHomologyMap R N f d z) = _ :=
      augCellHomologyNatEquiv_reducedHomologyMap R N f hd z
    have h₂ : e' X (reducedMap ℤ ℤ f d c) = _ := augCellCohomologyNatEquiv_reducedMap ℤ ℤ f hd c
    rw [h₁, h₂]
    obtain ⟨x, hx⟩ := (augCellChains R N X).moduleCat_homologyπ_surjective n (e X z)
    obtain ⟨y, hy⟩ := (augCellCochains ℤ ℤ Y).moduleCat_homologyπ_surjective n (e' Y c)
    change P Y (HomologicalComplex.homologyMap (augCellChainsMap R N f) n (e X z)) (e' Y c) =
      P X (e X z) (HomologicalComplex.homologyMap (augCellCochainsMap ℤ ℤ f) n (e' Y c))
    rw [← hx, ← hy]
    have h₃ := ConcreteCategory.congr_hom (homologyπ_naturality (augCellChainsMap R N f) n) x
    have h₄ := ConcreteCategory.congr_hom (homologyπ_naturality (augCellCochainsMap ℤ ℤ f) n) y
    refine (congrArg (fun u => P Y u _) h₃).trans (Eq.trans ?_ (congrArg (P X _) h₄).symm)
    refine (hP Y _ _).trans (Eq.trans ?_ (hP X _ _).symm)
    have h₅ := (augCellChains R N X).moduleCat_iCycles_cyclesMap_apply n
      (augCellChainsMap R N f) x
    have h₆ := (augCellCochains ℤ ℤ Y).moduleCat_iCycles_cyclesMap_apply n
      (augCellCochainsMap ℤ ℤ f) y
    refine (congrArg (fun u => chainPairing R N Y n u _) h₅).trans (Eq.trans ?_
      (congrArg (chainPairing R N X n _) h₆).symm)
    exact chainPairing_map f n _ _

end TopComb.EquivariantGM
