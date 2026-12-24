module

public import TopComb.Cohomology.BorelLocalization
public import TopComb.ClassifyingSpaces.Circle.CohomologyRing
import TauCeti.Algebra.Homology.Monoidal.Cup
import all TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import all TauCeti.Algebra.Homology.LinearYoneda
import all Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

public section

/-!
# The isotropy family of a module theory

Let `S` be a set of homogeneous classes of `H*(BG; k)`, and let `H*_G(-; M)` be the module theory
over `H*_G(-; k)` with coefficients in a `k`-module `M`. The family `annihilatorFamily M S`
consists of the subgroups `H` for which multiplication by some `s ∈ S` annihilates
`H*_G(G/H; M) = H*(BH; M)` (T. tom Dieck, *Transformation Groups*, III.(3.15), Exercise 4,
p. 197).

* `coefficientMap g n`: the map `Hⁿ(X; M) → Hⁿ(X; N)` of a homomorphism `g : M → N`;
  `coefficientMap_singularCup`: it is compatible with products by classes with coefficients in `k`.
* `borelFamily_subset_annihilatorFamily`: the family `𝔉(S)` of the subgroups `H` such that some
  `s ∈ S` vanishes in `H*_G(G/H; k)` is contained in `annihilatorFamily M S`.
* `annihilatorFamily_eq_borelFamily_of_retract`: the two families agree if `k` is a direct summand
  of `M`, in particular for `M = k`, and for every nonzero `M` over a field
  (`annihilatorFamily_eq_borelFamily_of_field`).
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti

namespace TopComb

section Coefficients

variable {k : Type} [CommRing k] {M N P : ModuleCat.{0} k}

/-- The map `Hⁿ(X; M) → Hⁿ(X; N)` induced by a homomorphism `g : M → N` of coefficient
modules. -/
@[expose] def coefficientMap (X : TopCat.{0}) (g : M ⟶ N) (n : ℕ) :
    X.singularCohomology (ModuleCat.of k k) k M n ⟶
      X.singularCohomology (ModuleCat.of k k) k N n :=
  HomologicalComplex.homologyMap (((TopCat.toSSet.obj X).chainComplex
    (ModuleCat.of k k)).linearYonedaObjMap k g) n

/-- The identity of the coefficients induces the identity. -/
theorem coefficientMap_id (X : TopCat.{0}) (n : ℕ) : coefficientMap X (𝟙 M) n = 𝟙 _ := by
  simp only [coefficientMap, _root_.ChainComplex.linearYonedaObjMap_id,
    HomologicalComplex.homologyMap_id]

/-- Coefficient maps compose. -/
theorem coefficientMap_comp (X : TopCat.{0}) (g : M ⟶ N) (g' : N ⟶ P) (n : ℕ) :
    coefficientMap X (g ≫ g') n = coefficientMap X g n ≫ coefficientMap X g' n := by
  simp only [coefficientMap, _root_.ChainComplex.linearYonedaObjMap_comp,
    HomologicalComplex.homologyMap_comp]

/-- Coefficient maps are compatible with products by classes with coefficients in `k`:
`g_*(a ⌣ b) = a ⌣ g_* b`. -/
theorem coefficientMap_singularCup (X : TopCat.{0}) (g : M ⟶ N) {p q d : ℕ} (h : p + q = d)
    (a : X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (b : X.singularCohomology (ModuleCat.of k k) k M q) :
    coefficientMap X g d (X.singularCup k (λ_ (ModuleCat.of k k)).inv (λ_ M).hom p q d h a b) =
      X.singularCup k (λ_ (ModuleCat.of k k)).inv (λ_ N).hom p q d h a
        (coefficientMap X g q b) := by
  let K := (TopCat.toSSet.obj X).chainComplex (ModuleCat.of k k)
  let D : K ⟶ HomologicalComplex.tensorObj K K :=
    X.alexanderWhitneyDiagonal (λ_ (ModuleCat.of k k)).inv
  have ht : (λ_ M).hom ≫ g = ModuleCat.of k k ◁ g ≫ (λ_ N).hom :=
    (leftUnitor_naturality g).symm
  simp only [TauCeti.singularCup_def]
  change HomologicalComplex.homologyMap (K.linearYonedaObjMap k g) d
      (TauCeti.ChainComplex.cup k D (λ_ M).hom p q d h a b) =
    TauCeti.ChainComplex.cup k D (λ_ N).hom p q d h _ _
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective
    (K.linearYonedaObj k (ModuleCat.of k k)) p a
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (K.linearYonedaObj k M) q b
  unfold coefficientMap
  erw [TauCeti.ChainComplex.cup_homologyπ,
    _root_.ChainComplex.homologyMap_linearYonedaObjMap_homologyπ_apply,
    _root_.ChainComplex.homologyMap_linearYonedaObjMap_homologyπ_apply,
    TauCeti.ChainComplex.cup_homologyπ]
  apply congrArg ((K.linearYonedaObj k N).homologyπ d)
  apply HomologicalComplex.moduleCat_iCycles_injective
  erw [_root_.ChainComplex.iCycles_cyclesMap_linearYonedaObjMap_apply,
    TauCeti.ChainComplex.iCycles_cupCycles, TauCeti.ChainComplex.iCycles_cupCycles,
    _root_.ChainComplex.iCycles_cyclesMap_linearYonedaObjMap_apply]
  erw [TauCeti.ChainComplex.cupCochain_apply, TauCeti.ChainComplex.cupCochain_apply,
    Category.assoc, TauCeti.ChainComplex.tensorCochain_comp, ht,
    TauCeti.ChainComplex.tensorCochain_whiskerLeft_comp]

end Coefficients

section Family

variable {G : Type} [Group G] {k : Type} [CommRing k]

/-- **The isotropy family of the module theory `H*_G(-; M)`**: the subgroups `H` such that
multiplication by some `s ∈ S` annihilates `H*_G(G/H; M)`. -/
@[expose] def annihilatorFamily (M : ModuleCat.{0} k) (S : Set (BorelClass G k)) :
    Set (Subgroup G) :=
  {H | ∃ s ∈ S, ∀ q (y : borelCohomology G (DiscreteOrbit H) (ModuleCat.of k k) k M q),
    borelCupAction k M s.1 q (s.1 + q) rfl s.2 y = 0}

/-- A class of `H*(BG; k)` that vanishes on `X` annihilates `H*_G(X; M)`. -/
theorem BorelClass.VanishesOn.borelCupAction_eq_zero {X : Type} [TopologicalSpace X]
    [MulAction G X] {s : BorelClass G k} (hs : s.VanishesOn X) (M : ModuleCat.{0} k) (q : ℕ)
    (y : borelCohomology G X (ModuleCat.of k k) k M q) :
    borelCupAction k M s.1 q (s.1 + q) rfl s.2 y = 0 := by
  have h0 : borelBaseCohomologyPullback G X (ModuleCat.of k k) k (ModuleCat.of k k) s.1 s.2 =
      (0 : (TopCat.of (borelSpace G X)).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k k) s.1) := hs
  rw [borelCupAction_apply, h0, map_zero]
  rfl

/-- The family `𝔉(S)` is contained in the family of every module theory. -/
theorem borelFamily_subset_annihilatorFamily (M : ModuleCat.{0} k) (S : Set (BorelClass G k)) :
    borelFamily k S ⊆ annihilatorFamily M S := fun _ ⟨s, hs, h⟩ =>
  ⟨s, hs, fun q y => h.borelCupAction_eq_zero M q y⟩

/-- If `k` is a direct summand of the coefficient module `M`, a class of `H*(BG; k)` that
annihilates the classes of degree zero in `H*_G(X; M)` vanishes on `X`. -/
theorem BorelClass.vanishesOn_of_borelCupAction_eq_zero {X : Type} [TopologicalSpace X]
    [MulAction G X] {M : ModuleCat.{0} k} (g : ModuleCat.of k k ⟶ M) (r : M ⟶ ModuleCat.of k k)
    (hgr : g ≫ r = 𝟙 _) (s : BorelClass G k)
    (h : ∀ y : borelCohomology G X (ModuleCat.of k k) k M 0,
      borelCupAction k M s.1 0 (s.1 + 0) rfl s.2 y = 0) : s.VanishesOn X := by
  let E := TopCat.of (borelSpace G X)
  let c := TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
    (TopCat.ofHom (borelBaseProj G X)) s.1 s.2
  have h₁ : coefficientMap E g s.1 c = 0 := by
    have h₂ := coefficientMap_singularCup E g (add_zero s.1) c E.singularCohomologyZeroOne
    rw [show E.singularCup k (λ_ (ModuleCat.of k k)).inv (λ_ (ModuleCat.of k k)).hom s.1 0 s.1
      (add_zero s.1) c E.singularCohomologyZeroOne = c from
        E.singularCup_singularCohomologyZeroOne_right (add_zero s.1) c] at h₂
    exact h₂.trans (h (coefficientMap E g 0 E.singularCohomologyZeroOne))
  have h₃ : coefficientMap E (g ≫ r) s.1 c = coefficientMap E r s.1 (coefficientMap E g s.1 c) :=
    ConcreteCategory.congr_hom (coefficientMap_comp E g r s.1) c
  rw [h₁, map_zero, hgr, coefficientMap_id] at h₃
  exact h₃

/-- **The two families agree if `k` is a direct summand of `M`.** -/
theorem annihilatorFamily_eq_borelFamily_of_retract {M : ModuleCat.{0} k}
    (g : ModuleCat.of k k ⟶ M) (r : M ⟶ ModuleCat.of k k) (hgr : g ≫ r = 𝟙 _)
    (S : Set (BorelClass G k)) : annihilatorFamily M S = borelFamily k S :=
  Set.Subset.antisymm
    (fun _ ⟨s, hs, h⟩ => ⟨s, hs, s.vanishesOn_of_borelCupAction_eq_zero g r hgr (h 0)⟩)
    (borelFamily_subset_annihilatorFamily M S)

/-- **Over a field the families of all nonzero coefficient modules agree.** -/
theorem annihilatorFamily_eq_borelFamily_of_field {F : Type} [Field F] (M : ModuleCat.{0} F)
    [Nontrivial M] (S : Set (BorelClass G F)) : annihilatorFamily M S = borelFamily F S := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨r, hr⟩ := (LinearMap.toSpanSingleton F M m).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun a b hab => smul_left_injective F hm hab)
  exact annihilatorFamily_eq_borelFamily_of_retract
    (ModuleCat.ofHom (LinearMap.toSpanSingleton F M m)) (ModuleCat.ofHom r)
    (ModuleCat.hom_ext hr) S

end Family

end TopComb
