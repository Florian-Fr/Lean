module

public import TopComb.ClassifyingSpaces.CircleActions.NaturalGysin
public import TopComb.Cohomology.PairLocalization

/-!
# The natural Gysin sequence of a circle space with coefficients in a module

Let `P` be a principal `S¹`-space with an equivariant map `l : P → ES¹`, and let `M` be a module
over a commutative ring `K`. The Gysin sequence

`⋯ → Hᵖ(P/S¹; M) --(∪ c)--> Hᵖ⁺²(P/S¹; M) → Hᵖ⁺²(P; M) --ψ--> Hᵖ⁺¹(P/S¹; M) → ⋯`

formed with the pullback of the universal Thom class is natural for equivariant maps over `ES¹`.
See T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.2, p. 184, and III.(4.4).

* `TopComb.CircleNumeration.moduleGysin`: the connecting map `ψ`;
* `TopComb.CircleNumeration.exact_cup_moduleProj`,
  `TopComb.CircleNumeration.exact_moduleProj_moduleGysin`,
  `TopComb.CircleNumeration.exact_moduleGysin_cup`: exactness;
* `TopComb.CircleNumeration.moduleGysin_natural`: naturality;
* `TopComb.CircleNumeration.injective_moduleProj`: degrees zero and one;
* `TopComb.cupRight_two_eq`: a class of degree two commutes with classes with coefficients in `M`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set Topology MulAction TauCeti Bundle Module
open TopComb.PairLocalization (H pull)

namespace TopComb

/-- The product with a class of degree two from the right is the product from the left. -/
theorem cupRight_two_eq {K : Type} [CommRing K] (M : ModuleCat.{0} K) {Y : Type}
    [TopologicalSpace Y] (e : H (ModuleCat.of K K) (TopCat.of Y) 2) {p m : ℕ} (h : p + 2 = m)
    (h' : 2 + p = m) (a : H M (TopCat.of Y) p) :
    cupRight M e p m h a =
      (TopCat.of Y).singularCup K (λ_ (ModuleCat.of K K)).inv (λ_ M).hom 2 p m h' e a := by
  have hu : (λ_ (𝟙_ (ModuleCat.{0} K))).inv ≫ (β_ (𝟙_ (ModuleCat.{0} K)) (𝟙_ _)).hom =
      (λ_ (𝟙_ (ModuleCat.{0} K))).inv := by
    simp [unitors_inv_equal]
  have hμ : (β_ (𝟙_ (ModuleCat.{0} K)) M).hom ≫ (ρ_ M).hom = (λ_ M).hom :=
    braiding_rightUnitor M
  have key := TopCat.singularCup_gradedComm (TopCat.of Y) K hu hμ h' e a
  rw [show (-1 : ℤ) ^ (2 * p) = 1 from (even_two_mul p).neg_one_pow, one_smul] at key
  exact key

namespace CircleNumeration

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K) {P : Type} [TopologicalSpace P]
  [MulAction Circle P] [ContinuousSMul Circle P] (N : CircleNumeration P)
  (l : C(P, MilnorJoin Circle)) (hl : ∀ (g : Circle) x, l (g • x) = g • l x)

/-- The pullback `Hⁿ(P/S¹; M) → Hⁿ(P; M)`. -/
abbrev moduleProj (P : Type) [TopologicalSpace P] [MulAction Circle P] (n : ℕ) :
    H M (TopCat.of (orbitRel.Quotient Circle P)) n →ₗ[K] H M (TopCat.of P) n :=
  pull M (TopCat.ofHom ⟨proj (P := P), continuous_quotient_mk'⟩) n

/-- The class `c ∈ H²(P/S¹; K)` of a circle space over `ES¹`. -/
abbrev chern (K : Type) [CommRing K] {P : Type} [TopologicalSpace P] [MulAction Circle P]
    (l : C(P, MilnorJoin Circle)) (hl : ∀ (g : Circle) x, l (g • x) = g • l x) :
    H (ModuleCat.of K K) (TopCat.of (orbitRel.Quotient Circle P)) 2 :=
  TopCat.singularCohomologyMap (TopCat.ofHom (MilnorJoin.onOrbits l hl)) 2 (circleChern K)

/-- The Thom map of the pulled back Thom class is bijective for all coefficients. -/
theorem bijective_thomMap_lineThom_module (p m : ℕ) (h : p + 2 = m) : Function.Bijective
    (thomMap ℂ (N.powerLine 1).Fiber M 2 p m h (lineThom K N l hl)) :=
  bijective_thomMap_of_generatesOnFibers M (N.isCountablyNumerable 1) Complex.finrank_real_complex
    le_rfl (generatesOnFibers_lineThom K N l hl) h

/-- **The connecting map** `ψ : Hⁿ(P; M) → Hᵖ(P/S¹; M)`, `n + 1 = p + 2`, of the Gysin sequence of
`P → P/S¹`, formed with the pullback of the universal Thom class. -/
def moduleGysin (n p : ℕ) (h : n + 1 = p + 2) :
    H M (TopCat.of P) n →ₗ[K] H M (TopCat.of (orbitRel.Quotient Circle P)) p :=
  gysinMap (bijective_thomMap_lineThom_module M N l hl) n p h ∘ₗ
    (homotopyPullback N.puncturedEquiv M n).symm.toLinearMap

/-- The connecting map on the pullback of a class of the nonzero vectors. -/
theorem moduleGysin_homotopyPullback (n p : ℕ) (h : n + 1 = p + 2)
    (z : H M (TopCat.of (zeroSectionCompl ℂ (N.powerLine 1).Fiber)) n) :
    moduleGysin M N l hl n p h (homotopyPullback N.puncturedEquiv M n z) =
      gysinMap (bijective_thomMap_lineThom_module M N l hl) n p h z :=
  congrArg (gysinMap (bijective_thomMap_lineThom_module M N l hl) n p h)
    ((homotopyPullback N.puncturedEquiv M n).symm_apply_apply z)

/-- The pullback to `P` factors through the nonzero vectors. -/
theorem moduleProj_eq (n : ℕ) (x : H M (TopCat.of (orbitRel.Quotient Circle P)) n) :
    moduleProj M P n x = homotopyPullback N.puncturedEquiv M n
      (TopCat.singularCohomologyMap (puncturedProj ℂ (N.powerLine 1).Fiber) n x) := by
  rw [moduleProj, pull, ← N.puncturedEquiv_comp_proj]
  exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp
    (TopCat.ofHom N.puncturedEquiv.toFun) (puncturedProj ℂ (N.powerLine 1).Fiber) n) x

include N in
/-- **Exactness of the Gysin sequence** at `Hᵐ(P/S¹; M)`: the classes that vanish on `P` are the
products with `c`. -/
theorem exact_cup_moduleProj (p m : ℕ) (h : p + 2 = m) :
    Function.Exact (cupRight M (chern K l hl) p m h) (moduleProj M P m) := by
  intro y
  rw [chern, ← eulerOf_lineThom K N l hl, moduleProj_eq M N, LinearEquiv.map_eq_zero_iff]
  exact exact_eulerCup_puncturedProj (bijective_thomMap_lineThom_module M N l hl) p m h y

/-- **Exactness of the Gysin sequence** at `Hⁿ(P; M)`. -/
theorem exact_moduleProj_moduleGysin (n p : ℕ) (h : n + 1 = p + 2) :
    Function.Exact (moduleProj M P n) (moduleGysin M N l hl n p h) := by
  intro y
  refine (exact_puncturedProj_gysinMap (bijective_thomMap_lineThom_module M N l hl) n p h
    ((homotopyPullback N.puncturedEquiv M n).symm y)).trans ?_
  refine exists_congr fun x ↦ ?_
  rw [moduleProj_eq M N, LinearEquiv.eq_symm_apply]

/-- **Exactness of the Gysin sequence** at `Hᵖ(P/S¹; M)`: the image of `ψ` consists of the classes
whose product with `c` vanishes. -/
theorem exact_moduleGysin_cup (n p : ℕ) (h : n + 1 = p + 2) :
    Function.Exact (moduleGysin M N l hl n p h) (cupRight M (chern K l hl) p (n + 1) h.symm) := by
  intro y
  rw [chern, ← eulerOf_lineThom K N l hl]
  refine (exact_gysinMap_eulerCup (bijective_thomMap_lineThom_module M N l hl) n p h y).trans
    ⟨fun ⟨x, hx⟩ ↦ ⟨homotopyPullback N.puncturedEquiv M n x, ?_⟩,
      fun ⟨x, hx⟩ ↦ ⟨(homotopyPullback N.puncturedEquiv M n).symm x, hx⟩⟩
  exact (moduleGysin_homotopyPullback M N l hl n p h x).trans hx

include N in
/-- The pullback to `P` is injective in degrees zero and one. -/
theorem injective_moduleProj {n : ℕ} (hn : n < 2) : Function.Injective (moduleProj M P n) := by
  have hz := isZero_singularCohomology_thomPair (F := ℂ) (E := (N.powerLine 1).Fiber)
    (ModuleCat.of K K) M (n := n) (by rwa [Complex.finrank_real_complex])
  exact injective_of_isZero_thomPair (F := ℂ) (E := (N.powerLine 1).Fiber) hz N.puncturedEquiv _
    N.puncturedEquiv_comp_proj

section Natural

variable {P' : Type} [TopologicalSpace P'] [MulAction Circle P'] [ContinuousSMul Circle P']
  (N' : CircleNumeration P') (l' : C(P', MilnorJoin Circle))
  (hl' : ∀ (g : Circle) x, l' (g • x) = g • l' x) (f : C(P, P'))
  (hf : ∀ (g : Circle) x, f (g • x) = g • f x) (hlf : ∀ x, l' (f x) = l x)

include hlf in
/-- **Naturality of the connecting map** for equivariant maps over `ES¹`:
`ψ(f^* y) = (f/S¹)^* ψ(y)`. -/
theorem moduleGysin_natural (n p : ℕ) (h : n + 1 = p + 2) (y : H M (TopCat.of P') n) :
    moduleGysin M N l hl n p h (pull M (TopCat.ofHom f) n y) =
      pull M (TopCat.ofHom (MilnorJoin.onOrbits f hf)) p (moduleGysin M N' l' hl' n p h y) := by
  obtain ⟨z, rfl⟩ := (homotopyPullback N'.puncturedEquiv M n).surjective y
  have hsq : TopCat.ofHom f ≫ TopCat.ofHom N'.puncturedEquiv.toFun =
      TopCat.ofHom N.puncturedEquiv.toFun ≫ TopPair.Hom.snd (lineMap N N' f hf) := by
    refine TopCat.ext fun x ↦ Subtype.ext ?_
    refine (N'.coe_puncturedEquiv (f x)).trans ?_
    refine Eq.trans ?_ (TopPair.Hom.w_apply (lineMap N N' f hf) (N.puncturedEquiv x)).symm
    refine (lineMap_toLine N N' f hf (x, CirclePowerRep.one 1)).symm.trans ?_
    exact congrArg (TopPair.Hom.fst (lineMap N N' f hf)) (N.coe_puncturedEquiv x).symm
  have h₁ : pull M (TopCat.ofHom f) n (homotopyPullback N'.puncturedEquiv M n z) =
      homotopyPullback N.puncturedEquiv M n
        (TopCat.singularCohomologyMap (TopPair.Hom.snd (lineMap N N' f hf)) n z) := by
    refine (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (TopCat.ofHom f)
      (TopCat.ofHom N'.puncturedEquiv.toFun) n) z).symm.trans ?_
    rw [hsq]
    exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp
      (TopCat.ofHom N.puncturedEquiv.toFun) (TopPair.Hom.snd (lineMap N N' f hf)) n) z
  rw [h₁, moduleGysin_homotopyPullback]
  refine (moduleGysin_homotopyPullback M N l hl n p h _).trans ?_
  refine (bijective_thomMap_lineThom_module M N l hl p (n + 1) h.symm).1 ?_
  refine (thomMap_gysinMap (bijective_thomMap_lineThom_module M N l hl) n p h _).trans ?_
  have h₂ := thomMap_naturality ℂ (N'.powerLine 1).Fiber (lineMap N N' f hf) _
    (lineMap_fst_comp_proj N N' f hf) h.symm (lineThom K N' l' hl')
    (gysinMap (bijective_thomMap_lineThom_module M N' l' hl') n p h z)
  rw [lineThom_natural K N l hl N' l' hl' f hf hlf, thomMap_gysinMap] at h₂
  exact (h₂.trans (ConcreteCategory.congr_hom (TopPair.singularCohomologyδ_naturality
    (R := ModuleCat.of K K) (k := K) (M := M) (lineMap N N' f hf) n (n + 1) rfl) z)).symm

end Natural

end CircleNumeration

end TopComb
