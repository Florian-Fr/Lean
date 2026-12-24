module

public import TopComb.Cohomology.PeriodicExtensions.CyclicPeriodicity
public import TopComb.ClassifyingSpaces.OrbitDimension.LowDegrees

/-!
# Linearity of the Gysin sequence of a circle bundle

Let `P` be a circle space over `ES¹`, let `B` be an invariant subset and `M` a coefficient module.
The connecting map `ψ : Hⁿ⁺¹(P, B; M) → Hⁿ(P/S¹, B/S¹; M)` of the Gysin sequence is linear for the
products with the classes `e ∈ H²(P/S¹; K)`. Consequently, if the Euler class of the bundle is zero
and the product with `e` is injective on `H^*(P/S¹, B/S¹; M)`, then the product with the pullback
of `e` is injective on `H^*(P, B; M)`. Compare T. tom Dieck, *Transformation Groups* (de Gruyter
1987), III.(4.4), p. 198.

* `TopComb.PeriodicExtensions.gysinMap_absCup`, `TopComb.PeriodicExtensions.moduleGysin_absCup`,
  `TopComb.PeriodicExtensions.relativeGysin_relCup`: linearity;
* `TopComb.PeriodicExtensions.injective_relProj_of_chern`: the projection for Euler class zero;
* `TopComb.PeriodicExtensions.injective_relCup_total`: products on the total space.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set Topology MulAction TauCeti Bundle Module
open TopComb.PairLocalization (H R pull rel)
open TopComb.RelativeDouble
open TopComb.CircleNumeration

namespace TopComb.PeriodicExtensions

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K)

/-- The product with a class of degree two from the left on the cohomology of a space. -/
abbrev leftCup (Z : TopCat.{0}) (e : H (ModuleCat.of K K) Z 2) (n : ℕ) :
    H M Z n →ₗ[K] H M Z (n + 2) :=
  Z.singularCup K (λ_ (ModuleCat.of K K)).inv (λ_ M).hom 2 n (n + 2) (add_comm 2 n) e

/-- The product from the left is natural. -/
theorem pull_leftCup {Z Z' : TopCat.{0}} (f : Z ⟶ Z') (e : H (ModuleCat.of K K) Z' 2) (n : ℕ)
    (x : H M Z' n) : pull M f (n + 2) (leftCup M Z' e n x) =
      leftCup M Z (pull (ModuleCat.of K K) f 2 e) n (pull M f n x) :=
  (TopCat.singularCup_naturality f K (λ_ (ModuleCat.of K K)).inv (λ_ M).hom _ _ _
    (add_comm 2 n) e x).symm

section Thom

variable {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] {r : ℕ}
  {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}

omit [NormedSpace ℝ F] [∀ b, Module ℝ (E b)] [VectorBundle ℝ F E] in
/-- The Thom map is linear for the products from the left. -/
theorem thomMap_leftCup (e : H (ModuleCat.of K K) (TopCat.of B) 2) {p m : ℕ} (h : p + r = m)
    (h' : p + 2 + r = m + 2) (a : H M (TopCat.of B) p) :
    thomMap F E M r (p + 2) (m + 2) h' u (leftCup M _ e p a) =
      (thomPair F E).singularCup K (λ_ (ModuleCat.of K K)).inv (λ_ M).hom 2 m (m + 2)
        (add_comm 2 m) (pull (ModuleCat.of K K) (thomPairProj F E) 2 e)
        (thomMap F E M r p m h u a) := by
  rw [thomMap_apply, thomMap_apply]
  have hn := pull_leftCup M (thomPairProj F E) e p a
  refine (congrArg (fun c ↦ (thomPair F E).singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv
    (ρ_ M).hom (p + 2) r (m + 2) h' c u) hn).trans ?_
  exact TopPair.singularCup_assoc K (thomPair F E) (by monoidal) (by monoidal) _ _ _ _ _ _ _

variable (ht : ∀ p m (h : p + r = m), Function.Bijective (thomMap F E M r p m h u))

omit [NormedSpace ℝ F] [∀ b, Module ℝ (E b)] [VectorBundle ℝ F E] in
/-- **Linearity of the Gysin map** of a vector bundle. -/
theorem gysinMap_absCup (e : H (ModuleCat.of K K) (TopCat.of B) 2) (n p : ℕ) (h : n + 1 = p + r)
    (h' : n + 2 + 1 = p + 2 + r) (c : H M (TopCat.of (zeroSectionCompl F E)) n) :
    gysinMap ht (n + 2) (p + 2) h' (leftCup M _
        (pull (ModuleCat.of K K) (puncturedProj F E) 2 e) n c) =
      leftCup M _ e p (gysinMap ht n p h c) := by
  refine (ht (p + 2) (n + 2 + 1) h'.symm).1 ?_
  rw [thomMap_gysinMap]
  refine Eq.trans ?_ (thomMap_leftCup M e h.symm h'.symm (gysinMap ht n p h c)).symm
  rw [thomMap_gysinMap]
  have hs := TopPair.singularCohomologyδ_singularCup K (thomPair F E)
    (λ_ (ModuleCat.of K K)).inv (λ_ M).hom (add_comm 2 n) rfl rfl (add_comm 2 (n + 1))
    (pull (ModuleCat.of K K) (thomPairProj F E) 2 e) c
  rw [neg_one_sq, one_smul] at hs
  refine Eq.trans ?_ hs
  have he : pull (ModuleCat.of K K) (puncturedProj F E) 2 e =
      TopCat.singularCohomologyMap (thomPair F E).map 2
        (pull (ModuleCat.of K K) (thomPairProj F E) 2 e) :=
    (pull_pull (ModuleCat.of K K) (thomPair F E).map (thomPairProj F E) 2 e).symm
  rw [he]
  rfl

end Thom

section Circle

variable {P : Type} [TopologicalSpace P] [MulAction Circle P] [ContinuousSMul Circle P]
  (l : C(P, MilnorJoin Circle)) (hl : ∀ (g : Circle) x, l (g • x) = g • l x)

/-- The orbit projection of a circle space as a morphism. -/
abbrev orbitProj (P : Type) [TopologicalSpace P] [MulAction Circle P] :
    TopCat.of P ⟶ TopCat.of (orbitRel.Quotient Circle P) :=
  TopCat.ofHom ⟨proj (P := P), continuous_quotient_mk'⟩

/-- **Linearity of the Gysin sequence** of a circle bundle for all coefficients. -/
theorem moduleGysin_absCup (N : CircleNumeration P)
    (e : H (ModuleCat.of K K) (TopCat.of (orbitRel.Quotient Circle P)) 2) (n p : ℕ)
    (h : n + 1 = p + 2) (h' : n + 2 + 1 = p + 2 + 2) (y : H M (TopCat.of P) n) :
    moduleGysin M N l hl (n + 2) (p + 2) h'
        (leftCup M _ (pull (ModuleCat.of K K) (orbitProj P) 2 e) n y) =
      leftCup M _ e p (moduleGysin M N l hl n p h y) := by
  obtain ⟨z, rfl⟩ := (homotopyPullback N.puncturedEquiv M n).surjective y
  rw [moduleGysin_homotopyPullback]
  refine Eq.trans ?_ (gysinMap_absCup M (bijective_thomMap_lineThom_module M N l hl) e n p h h' z)
  rw [← moduleGysin_homotopyPullback M N l hl (n + 2) (p + 2) h']
  refine congrArg _ ?_
  refine Eq.trans ?_ (pull_leftCup M (TopCat.ofHom N.puncturedEquiv.toFun) _ n z).symm
  have he : pull (ModuleCat.of K K) (orbitProj P) 2 e =
      pull (ModuleCat.of K K) (TopCat.ofHom N.puncturedEquiv.toFun) 2
        (pull (ModuleCat.of K K) (puncturedProj ℂ (N.powerLine 1).Fiber) 2 e) :=
    moduleProj_eq (ModuleCat.of K K) N 2 e
  rw [he]
  rfl

variable (B : SubMulAction Circle P)

/-- The passage to the double is linear for all classes of degree two. -/
theorem orbitToDouble_leftCup (e : H (ModuleCat.of K K) (TopCat.of (orbitRel.Quotient Circle P)) 2)
    (p : ℕ) (x : R M (pair (orbitSet B)) p) :
    orbitToDouble M B (p + 2) (relCup M (orbitSet B) e p (p + 2) (add_comm 2 p) x) =
      leftCup M _ (orbitOfFold (ModuleCat.of K K) B 2 e) p (orbitToDouble M B p x) := by
  refine (congrArg (homotopyPullback (orbitHomeomorph B).toHomotopyEquiv M (p + 2))
    (toDouble_cup (add_comm 2 p) e x)).trans ?_
  refine (pull_leftCup M (TopCat.ofHom (orbitHomeomorph B).toHomotopyEquiv.toFun) _ p
    (toDouble M (orbitSet B) p x)).trans ?_
  refine congrArg (fun c ↦ leftCup M (TopCat.of (orbitRel.Quotient Circle (Double (B : Set P)))) c
    p (orbitToDouble M B p x)) ?_
  refine (pull_pull (ModuleCat.of K K) _ (TopCat.ofHom (fold (orbitSet B))) 2 _).trans ?_
  refine congrArg (fun f ↦ pull (ModuleCat.of K K) f 2 e) (TopCat.ext fun b ↦ ?_)
  induction b using Quotient.inductionOn with | _ b
  rfl

/-- **Linearity of the Gysin sequence of a pair**: `ψ (π^* e ⌣ y) = e ⌣ ψ y`. -/
theorem relativeGysin_relCup (e : H (ModuleCat.of K K) (TopCat.of (orbitRel.Quotient Circle P)) 2)
    (n p : ℕ) (h : n + 1 = p + 2) (h' : n + 2 + 1 = p + 2 + 2)
    (y : R M (pair (B : Set P)) n) :
    relativeGysin M l hl B (n + 2) (p + 2) h' (relCup M (B : Set P)
        (pull (ModuleCat.of K K) (orbitProj P) 2 e) n (n + 2) (add_comm 2 n) y) =
      relCup M (orbitSet B) e p (p + 2) (add_comm 2 p) (relativeGysin M l hl B n p h y) := by
  refine injective_orbitToDouble M B (p + 2) ?_
  rw [orbitToDouble_relativeGysin, orbitToDouble_leftCup, orbitToDouble_relativeGysin]
  refine Eq.trans ?_ (moduleGysin_absCup M (doubleMap l B) (doubleMap_smul l hl B)
    (doubleNumeration l hl B) (orbitOfFold (ModuleCat.of K K) B 2 e) n p h h'
    (toDouble M (B : Set P) n y))
  refine congrArg _ ((toDouble_cup (add_comm 2 n) _ y).trans ?_)
  have he := moduleProj_orbitOfFold (ModuleCat.of K K) B 2 e
  exact congrArg (fun c ↦ leftCup M (TopCat.of (Double (B : Set P))) c n
    (toDouble M (B : Set P) n y)) he.symm

include l hl

/-- If the Euler class of a circle bundle is zero, the projection is injective in relative
cohomology. -/
theorem injective_relProj_of_chern (hc : chern K l hl = 0) (n : ℕ) :
    Function.Injective (relProj M B n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  by_cases hn : n < 2
  · exact CircleNumeration.injective_relProj M l hl B hn (hx.trans (map_zero _).symm)
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hn)
    obtain ⟨y, rfl⟩ := (exact_relCup_relProj M l hl B p (p + 2) (add_comm 2 p) x).1 hx
    rw [hc]
    exact LinearMap.congr_fun (map_zero _) y

/-- **Products on the total space.** If the Euler class of a circle bundle is zero and the product
with `e` is injective on the relative cohomology of the base, then the product with the pullback
of `e` is injective on the relative cohomology of the total space. -/
theorem injective_relCup_total (hc : chern K l hl = 0)
    (e : H (ModuleCat.of K K) (TopCat.of (orbitRel.Quotient Circle P)) 2)
    (he : ∀ p, Function.Injective (relCup M (orbitSet B) e p (p + 2) (add_comm 2 p))) (n : ℕ) :
    Function.Injective (relCup M (B : Set P) (pull (ModuleCat.of K K) (orbitProj P) 2 e) n (n + 2)
      (add_comm 2 n)) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  have hb : ∃ x, relProj M B n x = y := by
    cases n with
    | zero =>
      exact surjective_relProj_zero M l hl B y
    | succ p =>
      refine (exact_relProj_relativeGysin M l hl B (p + 1) p rfl y).1 (he p ?_)
      rw [map_zero, ← relativeGysin_relCup M l hl B e (p + 1) p rfl rfl y, hy, map_zero]
  obtain ⟨x, rfl⟩ := hb
  have hn := rel_relCup M ⟨Quotient.mk (orbitRel Circle P), continuous_quotient_mk'⟩
    (mapsTo_orbitSet B) e n (n + 2) (add_comm 2 n) x
  have h₀ : relProj M B (n + 2) (relCup M (orbitSet B) e n (n + 2) (add_comm 2 n) x) = 0 :=
    hn.trans hy
  have h₁ := injective_relProj_of_chern M l hl B hc (n + 2) (h₀.trans (map_zero _).symm)
  rw [he n (h₁.trans (map_zero _).symm), map_zero]

end Circle

end TopComb.PeriodicExtensions
