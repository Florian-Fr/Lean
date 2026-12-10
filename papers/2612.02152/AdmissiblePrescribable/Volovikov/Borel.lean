module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Point
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import PaperLib.AlgebraicTopology.Equivariant.BorelConstruction
public import PaperLib.AlgebraicTopology.ClassifyingSpace.BalancedProduct
public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
public import PaperLib.AlgebraicTopology.SimplicialComplex.GroupComplexity
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.Topology.Homotopy.SerreFibration.Connected
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
public import TauCeti.AlgebraicTopology.Singular.Homotopy.ConnectedMap
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
public import TauCeti.Geometry.Sphere.Circle
public import AdmissiblePrescribable.Volovikov.Characters

@[expose] public section

/-!
# Borel constructions: injectivity from connectivity and vanishing on covered spaces

Parts **B** and **C** of the proof of Volovikov's theorem (see `Volovikov/Assembly.lean`).
Everything lives in universe `0`.
Cohomology is TauCeti's singular cohomology `H*(X; F)` with coefficients a commutative ring
(mostly a field) `F`, written with chain and cochain coefficients `𝟙_ (ModuleCat F)` and with the
cup product along the left unitors, exactly as in TauCeti's cup-length file
(`TauCeti.IsPositiveDegreeCupProduct`). The object `𝟙_ (ModuleCat F)` is definitionally
`ModuleCat.of F F`, the coefficients of PaperLib's `borelCohomology`, and lemmas stated with one
form apply to the other by `exact`. Borel constructions are PaperLib's `borelSpace G X` with
`borelBaseProj G X : X_G → BG`.

## C. Injectivity from connectivity

* `injective_borelBaseProj_singularCohomologyMap`: if `X` is `d`-connected
  (`IsConnBelow (d + 1) X`) then `π^* : H^{d+1}(BG; F) → H^{d+1}(X_G; F)` is injective, for a
  field `F`; `injective_borelBaseProj_singularCohomologyMap_of_isNConnected` for `IsNConnected d X`.
  The proof is that of the private lemmas `borelBaseProj_isNConnected` and
  `injective_inclusion_skeleton_singularCohomology` of PaperLib's `SimplicialDold.lean`: `π` is
  `(d + 1)`-connected, hence onto on `H_{d+1}`, and cohomology over a field is the dual of homology.

## B3. Products of classes and open covers

* `cupProd X n m u = u 0 ⌣ (u 1 ⌣ (⋯ ⌣ (u (m - 1) ⌣ 1)))` for `u : Fin m → Hⁿ(X; F)`, a class
  of degree `n * m` (all factors have the same degree `n`, so no casts are needed; the product is
  nested to the right and ends with the unit `TopCat.singularCohomologyZeroOne`). It is natural
  (`singularCohomologyMap_cupProd`).
* `cupProd_ne_zero`, `cupProd_classifyingSpace_ne_zero(')`: if cupping **on the left** with each
  `u j`, `a ↦ u j ⌣ a : H^q → H^{n+q}`, is injective in every degree `q`, then the product is
  nonzero (on a nonempty space, where `1 ≠ 0` in `H⁰`, `singularCohomologyZeroOne_ne_zero`).
* `cupProd_eq_zero_of_iUnion_eq_univ`: if open sets `V j` cover `X` and `u j` restricts to zero
  on `V j`, then `cupProd X n m u = 0` (relative cup products of open sets, following
  `TauCeti.IsPositiveDegreeCupProduct.exists_singularCohomologyπ_eq`).
* `isOpenEmbedding_borelMap_subMulActionIncl`: for an open invariant subset `U` (a
  `SubMulAction`), `U_G → Y_G` is an open embedding.
* `singularCohomologyMap_borelBaseProj_cupProd_eq_zero` (**B3**): if open invariant subsets
  `U j` cover `Y` and `u j ∈ Hⁿ(BG; F)` pulls back to zero on `(U j)_G`, then `cupProd _ n m u`
  pulls back to zero on `Y_G`.

## B2 and B1. Local vanishing

* `singularCohomologyMap_borelBaseProj_classifyingSpaceMap_eq_zero` (**B2**): for `χ : G →* C`
  and `f : U → S` with `f (g • y) = χ g • f y`, if `c` pulls back to zero on `S_C`, then
  `(Bχ)^* c` pulls back to zero on `U_G` (via `borelChangeOfGroup`).
* `singularCohomologyMap_borelBaseProj_eq_zero_of_isQuotientCoveringMap` (**B1**, general): if
  `q : S → B` is a quotient covering map for the `C`-action and `Hⁿ(B; F) = 0`, every class of
  `Hⁿ(BC; F)` pulls back to zero on `S_C` (`S_C ≃ B`, PaperLib's Cartan–Borel theorem).
* The models, for `C = Multiplicative (ZMod p)`:
  - `p` odd: the circle `Circle` with `a • z = ζ p ^ a.val * z` (`instMulActionCircle`,
    `coe_circle_smul`); `z ↦ z ^ p` is a quotient covering onto the circle
    (`isQuotientCoveringMap_circle_pow`), and `Hⁿ(S¹) = 0` for `n ≥ 2`. Result:
    `singularCohomologyMap_borelBaseProj_circle_eq_zero` (`n ≥ 2`).
  - `p = 2`: the two-point space `signSpace = {1, -1} ⊆ Circle`, a `SubMulAction` for the same
    action, i.e. `a • z = (-1)^a.val z`; it covers a point. Result:
    `singularCohomologyMap_borelBaseProj_signSpace_eq_zero` (`n ≥ 1`).
* `singularCohomologyMap_borelBaseProj_classifyingSpaceMap_circle_eq_zero` and
  `singularCohomologyMap_borelBaseProj_classifyingSpaceMap_signSpace_eq_zero`: B1 and B2
  combined.
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti

namespace AdmissiblePrescribable.Volovikov

/-! ### C. Injectivity from connectivity -/

/-- The Borel projection `X_G → BG` of a `d`-connected `G`-space is `(d + 1)`-connected (a copy
of a private lemma of PaperLib's `SimplicialDold.lean`). -/
theorem borelBaseProj_isNConnected {G X : Type} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {d : ℕ}
    (hconn : TopologicalSpace.IsConnBelow (d + 1) X) :
    (borelBaseProj G X).IsNConnected (d + 1) := by
  have hcov := isQuotientCoveringMap_classifyingSpaceProj G
  have hp : TauCeti.TopCat.serreFibrations (TopCat.ofHom (borelBaseProj G X)) :=
    hcov.mem_serreFibrations_balancedProductProj X
  have hiff := TauCeti.TopCat.isNConnected_iff_of_mem_serreFibrations hp (d + 1)
  rw [TopCat.hom_ofHom] at hiff
  rw [hiff]
  intro b
  obtain ⟨e₀, rfl⟩ := classifyingSpaceProj_surjective G b
  let φ : X ≃ₜ (TopCat.ofHom (borelBaseProj G X)).fiber (classifyingSpaceProj G e₀) :=
    hcov.balancedProductFiberHomeomorph X e₀
  refine ⟨⟨φ (Classical.choice hconn.1)⟩, fun e k hk ↦ ?_⟩
  have hsub := hconn.2 (φ.symm e) k hk
  exact (HomotopyGroup.homeomorphEquivOfEq φ.symm rfl).subsingleton

/-- **Part C.** If `X` is `d`-connected, then `π^* : H^{d+1}(BG; F) → H^{d+1}(X_G; F)` is
injective for a field `F`. -/
theorem injective_borelBaseProj_singularCohomologyMap {G X : Type} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] {d : ℕ}
    (hconn : TopologicalSpace.IsConnBelow (d + 1) X) (F : Type) [Field F] :
    Function.Injective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} F)) (k := F)
      (M := 𝟙_ (ModuleCat.{0} F)) (TopCat.ofHom (borelBaseProj G X)) (d + 1)) := by
  have hepi : Epi (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} F) (d + 1)).obj
      (ModuleCat.of F F)).map (TopCat.ofHom (borelBaseProj G X))) :=
    (borelBaseProj_isNConnected hconn).epi_singularHomologyMap F le_rfl
  have hsurj := (ModuleCat.epi_iff_surjective _).mp hepi
  intro α β hab
  apply ((TopCat.of (classifyingSpace G)).singularCohomologyDualEquiv (k := F) (d + 1)).injective
  have hdual := congrArg ((TopCat.of (borelSpace G X)).singularCohomologyDualEquiv
    (k := F) (d + 1)) hab
  rw [TopCat.singularCohomologyDualEquiv_singularCohomologyMap,
    TopCat.singularCohomologyDualEquiv_singularCohomologyMap] at hdual
  ext z
  obtain ⟨w, rfl⟩ := hsurj z
  exact congrArg (fun f : Module.Dual F _ ↦ f w) hdual

/-- Part C, with the hypothesis `TopologicalSpace.IsNConnected d X`. -/
theorem injective_borelBaseProj_singularCohomologyMap_of_isNConnected {G X : Type} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] {d : ℕ}
    (hconn : TopologicalSpace.IsNConnected d X) (F : Type) [Field F] :
    Function.Injective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} F)) (k := F)
      (M := 𝟙_ (ModuleCat.{0} F)) (TopCat.ofHom (borelBaseProj G X)) (d + 1)) := by
  rw [TopologicalSpace.isNConnected_iff] at hconn
  exact injective_borelBaseProj_singularCohomologyMap
    ⟨hconn.1, fun x k hk ↦ hconn.2 k (Nat.lt_succ_iff.mp hk) x⟩ F

/-! ### B3. Products of classes of the same degree and open covers -/

section Cup

variable {F : Type} [CommRing F]

/-- The iterated cup product `u 0 ⌣ (u 1 ⌣ (⋯ ⌣ (u (m - 1) ⌣ 1)))` of `m` classes of the same
degree `n`, a class of degree `n * m`. -/
def cupProd (X : TopCat.{0}) (n : ℕ) : (m : ℕ) →
    (Fin m → X.singularCohomology (𝟙_ (ModuleCat.{0} F)) F (𝟙_ (ModuleCat.{0} F)) n) →
      X.singularCohomology (𝟙_ (ModuleCat.{0} F)) F (𝟙_ (ModuleCat.{0} F)) (n * m)
  | 0, _ => X.singularCohomologyZeroOne
  | m + 1, u => X.singularCup F (λ_ _).inv (λ_ _).hom n (n * m) (n * (m + 1)) (by ring) (u 0)
      (cupProd X n m (Fin.tail u))

/-- The empty product is the unit class. -/
@[simp]
theorem cupProd_zero (X : TopCat.{0}) (n : ℕ)
    (u : Fin 0 → X.singularCohomology (𝟙_ (ModuleCat.{0} F)) F (𝟙_ (ModuleCat.{0} F)) n) :
    cupProd X n 0 u = X.singularCohomologyZeroOne := rfl

/-- The defining recursion of `cupProd`. -/
theorem cupProd_succ (X : TopCat.{0}) (n m : ℕ)
    (u : Fin (m + 1) → X.singularCohomology (𝟙_ (ModuleCat.{0} F)) F (𝟙_ (ModuleCat.{0} F)) n) :
    cupProd X n (m + 1) u = X.singularCup F (λ_ _).inv (λ_ _).hom n (n * m) (n * (m + 1))
      (by ring) (u 0) (cupProd X n m (Fin.tail u)) := rfl

/-- Naturality of `cupProd`. -/
theorem singularCohomologyMap_cupProd {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) : (m : ℕ) →
    (u : Fin m → Y.singularCohomology (𝟙_ (ModuleCat.{0} F)) F (𝟙_ (ModuleCat.{0} F)) n) →
    TopCat.singularCohomologyMap f (n * m) (cupProd Y n m u) =
      cupProd X n m (fun j ↦ TopCat.singularCohomologyMap f n (u j))
  | 0, _ => singularCohomologyMap_singularCohomologyZeroOne f
  | m + 1, u => by
    rw [cupProd_succ, cupProd_succ, ← TopCat.singularCup_naturality,
      singularCohomologyMap_cupProd f n m]
    rfl

/-- If cupping on the left with each `u j` is injective in every degree, and `1 ≠ 0` in
`H⁰(X; F)`, then `cupProd X n m u ≠ 0`. -/
theorem cupProd_ne_zero {X : TopCat.{0}} {n : ℕ}
    (h1 : X.singularCohomologyZeroOne (k := F) ≠ 0) : {m : ℕ} →
    (u : Fin m → X.singularCohomology (𝟙_ (ModuleCat.{0} F)) F (𝟙_ (ModuleCat.{0} F)) n) →
    (hu : ∀ j q, Function.Injective
      (X.singularCup F (λ_ (𝟙_ (ModuleCat.{0} F))).inv (λ_ (𝟙_ (ModuleCat.{0} F))).hom n q (n + q)
        rfl (u j))) →
    cupProd X n m u ≠ 0
  | 0, _, _ => h1
  | m + 1, u, hu => by
    have key : ∀ (q d : ℕ) (h : n + q = d), Function.Injective
        (X.singularCup F (λ_ (𝟙_ (ModuleCat.{0} F))).inv (λ_ (𝟙_ (ModuleCat.{0} F))).hom n q d h
          (u 0)) := by
      intro q d h
      subst h
      exact hu 0 q
    rw [cupProd_succ]
    intro h0
    refine cupProd_ne_zero h1 (Fin.tail u) (fun j q ↦ hu j.succ q) ?_
    exact key _ _ _ (h0.trans (map_zero _).symm)

/-- `1 ≠ 0` in `H⁰(X; F)` for a nonempty space and a nontrivial ring. -/
theorem singularCohomologyZeroOne_ne_zero [Nontrivial F] {X : TopCat.{0}} (x : X) :
    X.singularCohomologyZeroOne (k := F) ≠ 0 := by
  intro h
  have := singularCohomologyZeroEval_singularCohomologyZeroOne (k := F) x
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- A class of `X` restricting to zero on `A` comes from `Hⁿ(X, A)`. -/
theorem exists_singularCohomologyπ_eq_of_restrict_eq_zero {X : TopCat.{0}} (A : Set X) {n : ℕ}
    (x : X.singularCohomology (𝟙_ (ModuleCat.{0} F)) F (𝟙_ (ModuleCat.{0} F)) n)
    (hx : TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal A)) n x = 0) :
    ∃ z, (TopPair.ofSubset A).singularCohomologyπ (𝟙_ (ModuleCat.{0} F)) F
      (𝟙_ (ModuleCat.{0} F)) n z = x := by
  have hex := (TopPair.ofSubset A).singularCohomology_exact_space (𝟙_ (ModuleCat.{0} F)) F
    (𝟙_ (ModuleCat.{0} F)) n
  rw [ShortComplex.moduleCat_exact_iff] at hex
  exact hex x hx

/-- **Relative cup products of open sets.** If each `x j` restricts to zero on the open set
`V j`, then `cupProd X n m x` comes from the cohomology of `X` relative to `⋃ j, V j`. This is the
argument of `TauCeti.IsPositiveDegreeCupProduct.exists_singularCohomologyπ_eq`. -/
theorem exists_singularCohomologyπ_eq_cupProd {X : TopCat.{0}} {n : ℕ} : {m : ℕ} →
    (x : Fin m → X.singularCohomology (𝟙_ (ModuleCat.{0} F)) F (𝟙_ (ModuleCat.{0} F)) n) →
    (V : Fin m → Set X) → (∀ j, IsOpen (V j)) →
    (∀ j, TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal (V j))) n (x j) =
      0) →
    ∃ z, (TopPair.ofSubset (⋃ j, V j)).singularCohomologyπ (𝟙_ (ModuleCat.{0} F)) F
      (𝟙_ (ModuleCat.{0} F)) (n * m) z = cupProd X n m x
  | 0, x, V, _, _ => by
    have : IsEmpty (TopPair.ofSubset (⋃ j, V j)).snd := ⟨fun ⟨y, hy⟩ ↦ by simp at hy⟩
    exact (ModuleCat.epi_iff_surjective _).mp inferInstance _
  | m + 1, x, V, hV, hx => by
    have restrict {S S' : Set X} (hS : S' ⊆ S) {e : ℕ}
        (z : (TopPair.ofSubset S).singularCohomology (𝟙_ (ModuleCat.{0} F)) F
          (𝟙_ (ModuleCat.{0} F)) e) :
        ∃ z', (TopPair.ofSubset S').singularCohomologyπ (𝟙_ (ModuleCat.{0} F)) F
          (𝟙_ (ModuleCat.{0} F)) e z' =
            (TopPair.ofSubset S).singularCohomologyπ (𝟙_ (ModuleCat.{0} F)) F
              (𝟙_ (ModuleCat.{0} F)) e z :=
      ⟨_, ConcreteCategory.congr_hom
        (TopPair.singularCohomologyMap_ofSubsetMap_id_comp_singularCohomologyπ
          (fun _ hx ↦ hS hx) e) z⟩
    obtain ⟨za, hza⟩ := exists_singularCohomologyπ_eq_of_restrict_eq_zero (V 0) (x 0) (hx 0)
    obtain ⟨zy, hzy⟩ := exists_singularCohomologyπ_eq_cupProd (Fin.tail x)
      (fun j : Fin m ↦ V j.succ) (fun j ↦ hV j.succ) (fun j ↦ hx j.succ)
    let W : Set X := ⋃ j : Fin m, V j.succ
    have hU0 : IsOpen ((↑) ⁻¹' (V 0) : Set ↥(V 0 ∪ W)) := (hV 0).preimage continuous_subtype_val
    have hW : IsOpen ((↑) ⁻¹' W : Set ↥(V 0 ∪ W)) :=
      (isOpen_iUnion fun j : Fin m ↦ hV j.succ).preimage continuous_subtype_val
    rw [cupProd_succ, ← hza, ← hzy, ← TopCat.singularCohomologyπ_singularRelativeCup (X := X) F
      (λ_ _).inv (λ_ _).hom (V 0) W hU0 hW n (n * m) (n * (m + 1)) (by ring) za zy]
    refine restrict (Set.iUnion_subset fun i ↦ ?_) _
    induction i using Fin.cases with
    | zero => exact Set.subset_union_left
    | succ i => exact (Set.subset_iUnion (fun j : Fin m ↦ V j.succ) i).trans Set.subset_union_right

/-- If the open sets `V j` cover `X` and each `x j` restricts to zero on `V j`, then
`cupProd X n m x = 0`. -/
theorem cupProd_eq_zero_of_iUnion_eq_univ {X : TopCat.{0}} {n m : ℕ}
    (x : Fin m → X.singularCohomology (𝟙_ (ModuleCat.{0} F)) F (𝟙_ (ModuleCat.{0} F)) n)
    (V : Fin m → Set X) (hV : ∀ j, IsOpen (V j)) (hcover : ⋃ j, V j = Set.univ)
    (hx : ∀ j, TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal (V j))) n
      (x j) = 0) :
    cupProd X n m x = 0 := by
  obtain ⟨z, hz⟩ := exists_singularCohomologyπ_eq_cupProd x V hV hx
  rw [← hz]
  clear hz
  revert z
  rw [hcover]
  intro z
  exact ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_ofSubset_univ _ _) z

end Cup

/-- Functoriality of `singularCohomologyMap` for compositions of continuous maps. -/
theorem singularCohomologyMap_ofHom_comp_apply {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {F : Type} [CommRing F] (f : C(X, Y)) (g : C(Y, Z))
    (n : ℕ)
    (x : (TopCat.of Z).singularCohomology (𝟙_ (ModuleCat.{0} F)) F (𝟙_ (ModuleCat.{0} F)) n) :
    TopCat.singularCohomologyMap (TopCat.ofHom (g.comp f)) n x =
      TopCat.singularCohomologyMap (TopCat.ofHom f) n
        (TopCat.singularCohomologyMap (TopCat.ofHom g) n x) := by
  rw [TopCat.ofHom_comp, TopCat.singularCohomologyMap_comp]
  rfl

/-! ### Borel constructions of open invariant subsets -/

section Subspace

variable {G Y : Type} [Group G] [TopologicalSpace Y] [MulAction G Y]

/-- The inclusion of a `G`-invariant subset as an equivariant map. -/
def subMulActionIncl (U : SubMulAction G Y) : EquivariantMap G U Y where
  toFun := Subtype.val
  continuous_toFun := continuous_subtype_val
  map_smul' _ _ := rfl

/-- The inclusion of a `SubMulAction` is the coercion. -/
@[simp]
theorem subMulActionIncl_apply (U : SubMulAction G Y) (y : U) : subMulActionIncl U y = y := rfl

/-- The Borel construction of an open invariant subset is an open subset of the Borel
construction. -/
theorem isOpenEmbedding_borelMap_subMulActionIncl [ContinuousConstSMul G Y]
    (U : SubMulAction G Y) (hU : IsOpen (U : Set Y)) :
    Topology.IsOpenEmbedding (borelMap (subMulActionIncl U)) := by
  refine .of_continuous_injective_isOpenMap (borelMap _).continuous ?_ ?_
  · intro z z' h
    obtain ⟨⟨e, y⟩, rfl⟩ := borelMk_surjective z
    obtain ⟨⟨e', y'⟩, rfl⟩ := borelMk_surjective z'
    simp only [borelMap_mk, subMulActionIncl_apply, borelMk_eq_borelMk_iff] at h ⊢
    obtain ⟨g, hge, hgy⟩ := h
    exact ⟨g, hge, Subtype.ext hgy⟩
  · exact BalancedProduct.isOpenMap_mapRight _ _ hU.isOpenMap_subtype_val

/-- A class of `Y_G` whose pullback to the Borel construction `U_G` of an open invariant subset
vanishes restricts to zero on the open subset `range (U_G → Y_G)`. -/
theorem singularCohomologyMap_subtypeVal_range_borelMap_eq_zero [ContinuousConstSMul G Y]
    {F : Type} [CommRing F] (U : SubMulAction G Y) (hU : IsOpen (U : Set Y)) {n : ℕ}
    (x : (TopCat.of (borelSpace G Y)).singularCohomology (𝟙_ (ModuleCat.{0} F)) F
      (𝟙_ (ModuleCat.{0} F)) n)
    (hx : TopCat.singularCohomologyMap (TopCat.ofHom (borelMap (subMulActionIncl U))) n x = 0) :
    TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal
      (Set.range (borelMap (subMulActionIncl U))))) n x = 0 := by
  set e := (isOpenEmbedding_borelMap_subMulActionIncl U hU).toIsEmbedding.toHomeomorph
  have hcomp : (ContinuousMap.subtypeVal (Set.range (borelMap (subMulActionIncl U)))).comp
      ((ContinuousMap.mk e e.continuous).comp (ContinuousMap.mk e.symm e.symm.continuous)) =
        ContinuousMap.subtypeVal (Set.range (borelMap (subMulActionIncl U))) := by
    ext z
    simp
  have hcomp' : (ContinuousMap.subtypeVal (Set.range (borelMap (subMulActionIncl U)))).comp
      (ContinuousMap.mk e e.continuous) = borelMap (subMulActionIncl U) := by
    ext z
    simp [e]
  rw [← hcomp, ← ContinuousMap.comp_assoc, singularCohomologyMap_ofHom_comp_apply, hcomp', hx,
    map_zero]

end Subspace

/-- `cupProd` of classes of `H*(BG; F)` along which cupping on the left is injective is nonzero. -/
theorem cupProd_classifyingSpace_ne_zero {G : Type} [Group G] {F : Type} [CommRing F]
    [Nontrivial F] {n m : ℕ}
    (u : Fin m → (TopCat.of (classifyingSpace G)).singularCohomology (𝟙_ (ModuleCat.{0} F)) F
      (𝟙_ (ModuleCat.{0} F)) n)
    (hu : ∀ j q, Function.Injective ((TopCat.of (classifyingSpace G)).singularCup F
      (λ_ (𝟙_ (ModuleCat.{0} F))).inv (λ_ (𝟙_ (ModuleCat.{0} F))).hom n q (n + q) rfl (u j))) :
    cupProd (TopCat.of (classifyingSpace G)) n m u ≠ 0 :=
  cupProd_ne_zero (singularCohomologyZeroOne_ne_zero (X := TopCat.of (classifyingSpace G))
    (classifyingSpaceBasepoint G)) u hu

/-- `cupProd_classifyingSpace_ne_zero` with the injectivity hypothesis in the form of
`Periodicity.lean` (`ne_zero_of_injective_singularCup`): arbitrary target degree `d` with
`h : n + q = d`. -/
theorem cupProd_classifyingSpace_ne_zero' {G : Type} [Group G] {F : Type} [CommRing F]
    [Nontrivial F] {n m : ℕ}
    (u : Fin m → (TopCat.of (classifyingSpace G)).singularCohomology (𝟙_ (ModuleCat.{0} F)) F
      (𝟙_ (ModuleCat.{0} F)) n)
    (hu : ∀ j (q d : ℕ) (h : n + q = d), Function.Injective
      ((TopCat.of (classifyingSpace G)).singularCup F (λ_ (𝟙_ (ModuleCat.{0} F))).inv
        (λ_ (𝟙_ (ModuleCat.{0} F))).hom n q d h (u j))) :
    cupProd (TopCat.of (classifyingSpace G)) n m u ≠ 0 :=
  cupProd_classifyingSpace_ne_zero u fun j q ↦ hu j q (n + q) rfl

/-! ### B3 for Borel constructions -/

section CoverVanishing

variable {G Y : Type} [Group G] [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  {F : Type} [CommRing F]

/-- **(B3) Vanishing on the Borel construction of a covered space.** Let `U 0, …, U (m-1)` be
open `G`-invariant subsets covering `Y`, and `u j ∈ Hⁿ(BG; F)` classes whose pullbacks to the
Borel constructions `(U j)_G` vanish. Then the pullback of the product
`cupProd _ n m u = u 0 ⌣ (u 1 ⌣ (⋯ ⌣ (u (m-1) ⌣ 1)))` to `Y_G` vanishes. -/
theorem singularCohomologyMap_borelBaseProj_cupProd_eq_zero {n m : ℕ}
    (u : Fin m → (TopCat.of (classifyingSpace G)).singularCohomology (𝟙_ (ModuleCat.{0} F)) F
      (𝟙_ (ModuleCat.{0} F)) n)
    (U : Fin m → SubMulAction G Y) (hUo : ∀ j, IsOpen (U j : Set Y))
    (hcover : ∀ y : Y, ∃ j, y ∈ U j)
    (hu : ∀ j, TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G (U j))) n (u j) = 0) :
    TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G Y)) (n * m)
      (cupProd (TopCat.of (classifyingSpace G)) n m u) = 0 := by
  rw [singularCohomologyMap_cupProd]
  refine cupProd_eq_zero_of_iUnion_eq_univ _ (fun j ↦ Set.range (borelMap (subMulActionIncl (U j))))
    (fun j ↦ (isOpenEmbedding_borelMap_subMulActionIncl (U j) (hUo j)).isOpen_range) ?_
    (fun j ↦ singularCohomologyMap_subtypeVal_range_borelMap_eq_zero (U j) (hUo j) _ ?_)
  · refine Set.eq_univ_of_forall fun z ↦ ?_
    obtain ⟨⟨e, y⟩, rfl⟩ := borelMk_surjective z
    obtain ⟨j, hj⟩ := hcover y
    exact Set.mem_iUnion.mpr ⟨j, ⟨borelMk G e ⟨y, hj⟩, by simp⟩⟩
  · rw [← singularCohomologyMap_ofHom_comp_apply, borelBaseProj_comp_borelMap]
    exact hu j

end CoverVanishing

/-! ### B2. Change of group -/

section ChangeOfGroup

variable {G C U S : Type} [Group G] [Group C] [TopologicalSpace U] [TopologicalSpace S]
  [MulAction G U] [MulAction C S] {F : Type} [CommRing F]

/-- **(B2) Vanishing through an equivariant map.** Let `χ : G →* C` and let `f : U → S` be a
continuous map with `f (g • y) = χ g • f y`. If the pullback of `c ∈ Hⁿ(BC; F)` to `S_C` vanishes,
then so does the pullback of `(Bχ)^* c` to `U_G`. -/
theorem singularCohomologyMap_borelBaseProj_classifyingSpaceMap_eq_zero (χ : G →* C)
    (f : C(U, S)) (hf : ∀ (g : G) (y : U), f (g • y) = χ g • f y) {n : ℕ}
    (c : (TopCat.of (classifyingSpace C)).singularCohomology (𝟙_ (ModuleCat.{0} F)) F
      (𝟙_ (ModuleCat.{0} F)) n)
    (hc : TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj C S)) n c = 0) :
    TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G U)) n
      (TopCat.singularCohomologyMap (TopCat.ofHom χ.classifyingSpaceMap) n c) = 0 := by
  rw [← singularCohomologyMap_ofHom_comp_apply,
    ← borelBaseProj_comp_borelChangeOfGroup χ f hf, singularCohomologyMap_ofHom_comp_apply, hc,
    map_zero]

end ChangeOfGroup

/-! ### B1. Free actions with quotient covering maps -/

section QuotientCovering

/-- **(B1), general form.** If `C` acts on `S` with quotient covering map `q : S → B` and
`Hⁿ(B; F) = 0`, then every class of `Hⁿ(BC; F)` pulls back to zero on `S_C`
(`S_C ≃ B` by the Cartan–Borel theorem). -/
theorem singularCohomologyMap_borelBaseProj_eq_zero_of_isQuotientCoveringMap {C S B : Type}
    [Group C] [TopologicalSpace S] [TopologicalSpace B] [MulAction C S] {q : S → B}
    (hq : IsQuotientCoveringMap q C) {F : Type} [Field F] {n : ℕ}
    (hB : Subsingleton ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} F)) F
      (𝟙_ (ModuleCat.{0} F)) n))
    (c : (TopCat.of (classifyingSpace C)).singularCohomology (𝟙_ (ModuleCat.{0} F)) F
      (𝟙_ (ModuleCat.{0} F)) n) :
    TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj C S)) n c = 0 := by
  have : Subsingleton (borelCohomology C S (ModuleCat.of F F) F (ModuleCat.of F F) n) :=
    (borelCohomologyFieldEquivOfQuotientCovering hq F n).symm.injective.subsingleton
  exact Subsingleton.elim (α := borelCohomology C S (ModuleCat.of F F) F (ModuleCat.of F F) n)
    _ _

end QuotientCovering

/-! ### B1. The model spaces: rotations of the circle and the two-point space -/

section Models

/-- `Multiplicative (ZMod p)` acts on the circle by rotations: `a • z = ζ^a z`
(`coe_circle_smul`). -/
instance instMulActionCircle (p : ℕ) [NeZero p] : MulAction (Multiplicative (ZMod p)) Circle :=
  MulAction.compHom Circle (ZMod.toCircle (N := p)).toMonoidHom

/-- The rotation action of `ZMod p` on the circle, as multiplication by `ZMod.toCircle`. -/
theorem circle_smul_def {p : ℕ} [NeZero p] (a : Multiplicative (ZMod p)) (z : Circle) :
    a • z = ZMod.toCircle (Multiplicative.toAdd a) * z := rfl

/-- The rotation action of `a : ZMod p` on the circle is multiplication by `ζ p ^ a.val`. -/
@[simp]
theorem coe_circle_smul {p : ℕ} [NeZero p] (a : Multiplicative (ZMod p)) (z : Circle) :
    ((a • z : Circle) : ℂ) = ζ p ^ (Multiplicative.toAdd a).val * z := by
  rw [circle_smul_def, Circle.coe_mul, ζ_pow_val, ZMod.stdAddChar_apply]

/-- The rotation action is by homeomorphisms. -/
instance instContinuousConstSMulCircle (p : ℕ) [NeZero p] :
    ContinuousConstSMul (Multiplicative (ZMod p)) Circle :=
  ⟨fun _ ↦ continuous_const.mul continuous_id⟩

/-- The `p`-th roots of unity in the circle are the values of `ZMod.toCircle`. -/
theorem pow_eq_one_iff_exists_toCircle {p : ℕ} [NeZero p] {k : Circle} :
    k ^ p = 1 ↔ ∃ a : ZMod p, ZMod.toCircle a = k := by
  constructor
  · intro hk
    let w : rootsOfUnity p Circle := ⟨toUnits k, by
      rw [mem_rootsOfUnity, ← map_pow, hk, map_one]⟩
    obtain ⟨a, ha⟩ := (bijective_rootsOfUnityAddChar p).2 w
    refine ⟨a, ?_⟩
    have := congrArg (fun w : rootsOfUnity p Circle ↦ ((w : Circleˣ) : Circle)) ha
    simpa [w] using this
  · rintro ⟨a, rfl⟩
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]

/-- `z ↦ z ^ p` is a quotient covering map for the rotation action of `ZMod p` on the circle. -/
theorem isQuotientCoveringMap_circle_pow (p : ℕ) [NeZero p] :
    IsQuotientCoveringMap (fun z : Circle ↦ z ^ p) (Multiplicative (ZMod p)) := by
  have h := Circle.isQuotientCoveringMap_npow p
  refine ⟨h.toIsQuotientMap, inferInstance, ?_, ?_⟩
  · intro z₁ z₂
    rw [MulAction.mem_orbit_iff]
    constructor
    · intro h12
      obtain ⟨a, ha⟩ := pow_eq_one_iff_exists_toCircle.mp
        (show (z₁ * z₂⁻¹) ^ p = 1 by rw [mul_pow, inv_pow, h12, mul_inv_cancel])
      exact ⟨Multiplicative.ofAdd a, by rw [circle_smul_def, toAdd_ofAdd, ha, inv_mul_cancel_right]⟩
    · rintro ⟨a, rfl⟩
      simp only [circle_smul_def, mul_pow,
        pow_eq_one_iff_exists_toCircle.mpr ⟨_, rfl⟩, one_mul]
  · intro e
    obtain ⟨V, hV, hdisj⟩ := h.disjoint e
    refine ⟨V, hV, fun a ha ↦ ?_⟩
    let k : (powMonoidHom (α := Circle) p).ker :=
      ⟨ZMod.toCircle (Multiplicative.toAdd a), pow_eq_one_iff_exists_toCircle.mpr ⟨_, rfl⟩⟩
    have hk := hdisj k ha
    have h1 : ZMod.toCircle (Multiplicative.toAdd a) = ZMod.toCircle (0 : ZMod p) := by
      rw [AddChar.map_zero_eq_one]
      exact congrArg Subtype.val hk
    exact ZMod.injective_toCircle h1

/-- `Hⁿ(S¹; F) = 0` for `n ≥ 2`. -/
theorem subsingleton_singularCohomology_circle {F : Type} [CommRing F] {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton ((TopCat.of Circle).singularCohomology (𝟙_ (ModuleCat.{0} F)) F
      (𝟙_ (ModuleCat.{0} F)) n) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  have hz := isZero_singularCohomology_topCatSphere_of_ne F (𝟙_ (ModuleCat.{0} F)) 1 q
    (by omega)
  have hs : Subsingleton ((TopCat.sphere.{0} 1).singularCohomology (𝟙_ (ModuleCat.{0} F)) F
      (𝟙_ (ModuleCat.{0} F)) (q + 1)) := ModuleCat.subsingleton_of_isZero hz
  let e := sphereOneIsoCircleUnlifted
  have key : ∀ x : (TopCat.of Circle).singularCohomology (𝟙_ (ModuleCat.{0} F)) F
      (𝟙_ (ModuleCat.{0} F)) (q + 1), x = TopCat.singularCohomologyMap e.inv (q + 1)
        (TopCat.singularCohomologyMap e.hom (q + 1) x) := by
    intro x
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, e.inv_hom_id,
      TopCat.singularCohomologyMap_id]
    rfl
  refine ⟨fun x y ↦ ?_⟩
  rw [key x, key y, Subsingleton.elim (TopCat.singularCohomologyMap e.hom (q + 1) x)]

/-- **(B1), `p` odd model.** For the rotation action of `ZMod p` on the circle, every class of
`Hⁿ(B(ZMod p); F)` with `n ≥ 2` pulls back to zero on `S¹_{ZMod p}`. -/
theorem singularCohomologyMap_borelBaseProj_circle_eq_zero (p : ℕ) [NeZero p] {F : Type}
    [Field F] {n : ℕ} (hn : 2 ≤ n)
    (c : (TopCat.of (classifyingSpace (Multiplicative (ZMod p)))).singularCohomology
      (𝟙_ (ModuleCat.{0} F)) F (𝟙_ (ModuleCat.{0} F)) n) :
    TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj (Multiplicative (ZMod p)) Circle))
      n c = 0 :=
  singularCohomologyMap_borelBaseProj_eq_zero_of_isQuotientCoveringMap
    (isQuotientCoveringMap_circle_pow p) (subsingleton_singularCohomology_circle hn) c

/-- The values of `ZMod.toCircle` for `p = 2` are `±1`. -/
theorem toCircle_zmod_two (a : ZMod 2) : ZMod.toCircle a = 1 ∨ ZMod.toCircle a = -1 := by
  have ha : a = 0 ∨ a = 1 := by revert a; decide
  rcases ha with rfl | rfl
  · exact Or.inl (AddChar.map_zero_eq_one _)
  · refine Or.inr (Circle.ext ?_)
    rw [← ZMod.stdAddChar_apply, ← ζ_pow_val, show (1 : ZMod 2).val = 1 from rfl, pow_one, ζ,
      show 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
    simp

/-- The two-point space `{1, -1}` of the circle, with `ZMod 2` acting by sign
(`a • z = ζ 2 ^ a z = (-1)^a z`, `coe_circle_smul`). -/
def signSpace : SubMulAction (Multiplicative (ZMod 2)) Circle where
  carrier := {z | z = 1 ∨ z = -1}
  smul_mem' a z hz := by
    change a • z = 1 ∨ a • z = -1
    rw [circle_smul_def]
    rcases toCircle_zmod_two (Multiplicative.toAdd a) with h | h <;> rcases hz with rfl | rfl <;>
      simp [h]

/-- Membership in the two-point space. -/
theorem mem_signSpace {z : Circle} : z ∈ signSpace ↔ z = 1 ∨ z = -1 := Iff.rfl

/-- The two-point space is finite (hence discrete). -/
instance instFiniteSignSpace : Finite signSpace :=
  Set.Finite.to_subtype (s := {z : Circle | z = 1 ∨ z = -1})
    ((({1, -1} : Set Circle).toFinite).subset fun _ hz ↦ hz)

/-- The map from the two-point space to a point is a quotient covering map. -/
theorem isQuotientCoveringMap_signSpace :
    IsQuotientCoveringMap (fun _ : signSpace ↦ ()) (Multiplicative (ZMod 2)) := by
  refine ⟨?_, ⟨fun _ ↦ continuous_of_discreteTopology⟩, ?_, ?_⟩
  · refine Topology.isQuotientMap_iff_isClosed.mpr ⟨fun _ ↦ ⟨⟨1, Or.inl rfl⟩, rfl⟩, fun s ↦ ?_⟩
    exact iff_of_true (isClosed_discrete _) (isClosed_discrete _)
  · intro z₁ z₂
    refine iff_of_true rfl ?_
    rw [MulAction.mem_orbit_iff]
    obtain ⟨z₁, h₁⟩ := z₁
    obtain ⟨z₂, h₂⟩ := z₂
    have hneg : ZMod.toCircle (1 : ZMod 2) = -1 :=
      (toCircle_zmod_two 1).resolve_left fun h ↦ by
        have := ZMod.injective_toCircle (h.trans (AddChar.map_zero_eq_one _).symm)
        exact absurd this (by decide)
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨Multiplicative.ofAdd 1, Subtype.ext (by simp [circle_smul_def, hneg])⟩
    · exact ⟨Multiplicative.ofAdd 1, Subtype.ext (by simp [circle_smul_def, hneg])⟩
    · exact ⟨1, one_smul _ _⟩
  · intro e
    refine ⟨{e}, (isOpen_discrete _).mem_nhds rfl, fun a ⟨_, ⟨y, hy, hya⟩, he⟩ ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hy he
    subst hy he
    have h1 : ZMod.toCircle (Multiplicative.toAdd a) = ZMod.toCircle (0 : ZMod 2) := by
      have := congrArg Subtype.val hya
      rw [AddChar.map_zero_eq_one]
      simpa [circle_smul_def] using this
    exact ZMod.injective_toCircle h1

/-- **(B1), `p = 2` model.** For the sign action of `ZMod 2` on the two-point space, every class
of `Hⁿ(B(ZMod 2); F)` with `n ≥ 1` pulls back to zero on `S⁰_{ZMod 2}`. -/
theorem singularCohomologyMap_borelBaseProj_signSpace_eq_zero {F : Type} [Field F] {n : ℕ}
    (hn : 1 ≤ n)
    (c : (TopCat.of (classifyingSpace (Multiplicative (ZMod 2)))).singularCohomology
      (𝟙_ (ModuleCat.{0} F)) F (𝟙_ (ModuleCat.{0} F)) n) :
    TopCat.singularCohomologyMap
      (TopCat.ofHom (borelBaseProj (Multiplicative (ZMod 2)) signSpace)) n c = 0 :=
  singularCohomologyMap_borelBaseProj_eq_zero_of_isQuotientCoveringMap
    isQuotientCoveringMap_signSpace (ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_of_contractibleSpace _ _ _ (TopCat.of Unit) (by omega))) c

end Models

/-! ### B1 + B2: vanishing on the Borel construction of a set mapping to a model space -/

section LocalVanishing

variable {G U : Type} [Group G] [TopologicalSpace U] [MulAction G U] {F : Type} [Field F]

/-- **(B1 + B2), `p` odd model.** If `f : U → S¹` satisfies `f (g • y) = χ g • f y`, then for
`n ≥ 2` the pullback of `(Bχ)^* c` to `U_G` vanishes, for every `c ∈ Hⁿ(B(ZMod p); F)`. -/
theorem singularCohomologyMap_borelBaseProj_classifyingSpaceMap_circle_eq_zero {p : ℕ}
    [NeZero p] (χ : G →* Multiplicative (ZMod p)) (f : C(U, Circle))
    (hf : ∀ (g : G) (y : U), f (g • y) = χ g • f y) {n : ℕ} (hn : 2 ≤ n)
    (c : (TopCat.of (classifyingSpace (Multiplicative (ZMod p)))).singularCohomology
      (𝟙_ (ModuleCat.{0} F)) F (𝟙_ (ModuleCat.{0} F)) n) :
    TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G U)) n
      (TopCat.singularCohomologyMap (TopCat.ofHom χ.classifyingSpaceMap) n c) = 0 :=
  singularCohomologyMap_borelBaseProj_classifyingSpaceMap_eq_zero χ f hf c
    (singularCohomologyMap_borelBaseProj_circle_eq_zero p hn c)

/-- **(B1 + B2), `p = 2` model.** If `f : U → S⁰` satisfies `f (g • y) = χ g • f y`, then for
`n ≥ 1` the pullback of `(Bχ)^* c` to `U_G` vanishes, for every `c ∈ Hⁿ(B(ZMod 2); F)`. -/
theorem singularCohomologyMap_borelBaseProj_classifyingSpaceMap_signSpace_eq_zero
    (χ : G →* Multiplicative (ZMod 2)) (f : C(U, signSpace))
    (hf : ∀ (g : G) (y : U), f (g • y) = χ g • f y) {n : ℕ} (hn : 1 ≤ n)
    (c : (TopCat.of (classifyingSpace (Multiplicative (ZMod 2)))).singularCohomology
      (𝟙_ (ModuleCat.{0} F)) F (𝟙_ (ModuleCat.{0} F)) n) :
    TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G U)) n
      (TopCat.singularCohomologyMap (TopCat.ofHom χ.classifyingSpaceMap) n c) = 0 :=
  singularCohomologyMap_borelBaseProj_classifyingSpaceMap_eq_zero χ f hf c
    (singularCohomologyMap_borelBaseProj_signSpace_eq_zero hn c)

end LocalVanishing

end AdmissiblePrescribable.Volovikov
