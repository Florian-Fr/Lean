module

public import TopComb.CechBorel.FixedPointModules.CentralEvaluation
public import TopComb.CechBorel.FixedPointModules.FibreLift

/-!
# The evaluation homomorphism and the restriction to the fibre

Let `G` be a discrete group, `ι : C → G` a homomorphism from a cyclic group of prime order `p`, and
`(F, B)` a pair of `G`-spaces on which `C` acts trivially. The homomorphism
`Θ : H*_G(F, B; 𝔽_p) → H*(F, B; 𝔽_p)` maps a class `x` of degree `n` to a sum of classes of degrees
at most `n`, and its component of degree `n` is the restriction of `x` to the fibre
(`TopComb.FixedPointModules.centralPairEvaluation_apply_of_lt`,
`TopComb.FixedPointModules.centralPairEvaluation_apply_self`).

If `H*(F, B; 𝔽_p)` is finite dimensional in each degree and the restriction to the fibre
`H*_G(F, B; 𝔽_p) → H*(F, B; 𝔽_p)` is surjective, it follows that `Θ` induces an isomorphism

`H*_G(F, B; 𝔽_p) ⊗_{H*(BG; 𝔽_p)} (𝔽_p)_η ≅ H*(F, B; 𝔽_p)`

(`TopComb.FixedPointModules.bijective_specializedEvaluation`). If `G` acts trivially on `F`, the
isomorphism respects the residue classes of the degrees modulo `m`, for every `m` such that `η`
vanishes in the degrees that are not divisible by `m`
(`TopComb.FixedPointModules.specializedEvaluation_part_of_trivial`).

This is a part of T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.34).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Set
open scoped DirectSum

namespace TopComb.FixedPointModules

open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing (Coh one)
open BorelCyclicDegrees (Base eta)
open CyclicSpecialization (baseMap fiberMap toFiber evaluation evaluation_mul_of)
open CyclicPairs RelativeDouble

variable {p : ℕ} [Fact p.Prime]

/-! ### Spaces with trivial action of the cyclic group -/

section Cyclic

variable {t : Coh p 2} (ht : t ≠ 0) {s : Coh p 1} (hs : s ≠ 0) {F : Type} [TopologicalSpace F]
  [MulAction (Cg p) F] (hF : ∀ (g : Cg p) (x : F), g • x = x)

/-- The components of the evaluation of a product. -/
theorem evaluation_product_apply {a b : ℕ} (u : CohomologyGroup (ZMod p) (BG p) a)
    (y : CohomologyGroup (ZMod p) (TopCat.of F) b) (i : ℕ) :
    evaluation p ht hs hF (baseMap p F (cohomologyOf a u) * fiberMap p hF (cohomologyOf b y)) i =
      eta p ht hs a u • (cohomologyOf b y : CohomologyRing (ZMod p) (TopCat.of F)) i := by
  rw [evaluation_mul_of]
  exact DirectSum.smul_apply _ _ _

/-- A linear map on `Hⁿ_C(F; K)` is determined by its values on products of classes of `BC` and of
`F`. -/
theorem trivial_ext_ring {N : Type} [AddCommGroup N] [Module (ZMod p) N] {n : ℕ}
    {f g : CohomologyRing (ZMod p) (Base p F) →ₗ[ZMod p] N}
    (h : ∀ (a b : ℕ) (_ : a + b = n) (u : CohomologyGroup (ZMod p) (BG p) a)
      (y : CohomologyGroup (ZMod p) (TopCat.of F) b),
      f (baseMap p F (cohomologyOf a u) * fiberMap p hF (cohomologyOf b y)) =
        g (baseMap p F (cohomologyOf a u) * fiberMap p hF (cohomologyOf b y)))
    (x : CohomologyGroup (ZMod p) (Base p F) n) :
    f (cohomologyOf n x) = g (cohomologyOf n x) := by
  refine LinearMap.congr_fun (f := f ∘ₗ cohomologyOf n) (g := g ∘ₗ cohomologyOf n)
    (BorelCyclicDegrees.trivial_ext p hF fun a b hab u y ↦ ?_) x
  have key : baseMap p F (cohomologyOf a u) * fiberMap p hF (cohomologyOf b y) =
      cohomologyOf n (BorelCyclicDegrees.action p F u b n hab
        (BorelCyclicDegrees.fromFiber p hF b y)) := by
    rw [cohomologyRingMap_of, cohomologyRingMap_of, cohomologyOf_mul hab]
    rfl
  have h' := h a b hab u y
  rw [key] at h'
  exact h'

/-- The evaluation of a class of degree `n` has no components in degrees larger than `n`. -/
theorem evaluation_apply_of_lt {n i : ℕ} (hi : n < i)
    (x : CohomologyGroup (ZMod p) (Base p F) n) :
    evaluation p ht hs hF (cohomologyOf n x) i = 0 := by
  refine trivial_ext_ring hF
    (f := DirectSum.component (ZMod p) ℕ (CohomologyGroup (ZMod p) (TopCat.of F)) i ∘ₗ
      evaluation p ht hs hF) (g := 0) (fun a b hab u y ↦ ?_) x
  refine (evaluation_product_apply ht hs hF u y i).trans ?_
  have h₀ : (cohomologyOf b y : CohomologyRing (ZMod p) (TopCat.of F)) i = 0 :=
    DirectSum.of_eq_of_ne _ _ _ (by omega)
  rw [h₀, smul_zero]
  rfl

/-- Classes of positive degree vanish at a point: the class of a constant map. -/
theorem cohomologyMap_const {K : Type} [Field K] {Y Z : TopCat.{0}} (z : Z) {a : ℕ} (ha : a ≠ 0)
    (u : CohomologyGroup K Z a) :
    cohomologyMap (K := K) (TopCat.ofHom (ContinuousMap.const Y z)) a u = 0 := by
  have h : (TopCat.ofHom (ContinuousMap.const Y z) : Y ⟶ Z) =
      TopCat.ofHom (ContinuousMap.const Y PUnit.unit) ≫
        TopCat.ofHom (ContinuousMap.const PUnit.{1} z) := rfl
  have hB : Subsingleton (CohomologyGroup K (TopCat.of PUnit.{1}) a) :=
    ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularCohomology_of_contractibleSpace _ K _ (TopCat.of PUnit.{1}) ha)
  rw [h]
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (TopCat.singularCohomologyMap_comp _ _ a)) u).trans ?_
  have h₀ : cohomologyMap (K := K) (TopCat.ofHom (ContinuousMap.const PUnit.{1} z)) a u = 0 :=
    hB.elim _ _
  exact (congrArg (cohomologyMap (K := K) (TopCat.ofHom (ContinuousMap.const Y PUnit.unit)) a)
    h₀).trans (map_zero _)

/-- The component of degree `n` of the evaluation of a class of degree `n` is its restriction to the
fibre. -/
theorem evaluation_apply_self {n : ℕ} (x : CohomologyGroup (ZMod p) (Base p F) n) :
    evaluation p ht hs hF (cohomologyOf n x) n =
      cohomologyMap (TopCat.ofHom (borelFiberIncl (Cg p) F)) n x := by
  let j : TopCat.of F ⟶ Base p F := TopCat.ofHom (borelFiberIncl (Cg p) F)
  have h := trivial_ext_ring hF
    (f := DirectSum.component (ZMod p) ℕ (CohomologyGroup (ZMod p) (TopCat.of F)) n ∘ₗ
      evaluation p ht hs hF)
    (g := DirectSum.component (ZMod p) ℕ (CohomologyGroup (ZMod p) (TopCat.of F)) n ∘ₗ
      (cohomologyRingMap (K := ZMod p) j).toLinearMap) (fun a b hab u y ↦ ?_) x
  · refine h.trans ((congrArg (fun z : CohomologyRing (ZMod p) (TopCat.of F) ↦ z n)
      (cohomologyRingMap_of j n x)).trans ?_)
    exact DirectSum.of_eq_same _ _
  · refine (evaluation_product_apply ht hs hF u y n).trans ?_
    have h₁ : cohomologyRingMap j (fiberMap p hF (cohomologyOf b y)) = cohomologyOf b y := by
      refine (cohomologyRingMap_comp _ _ _).symm.trans
        (Eq.trans ?_ (cohomologyRingMap_id _))
      refine congrArg (fun f ↦ cohomologyRingMap (K := ZMod p) f (cohomologyOf b y))
        (TopCat.ext fun z ↦ ?_)
      exact congrArg Prod.snd
        (borelTrivialHomeomorph_mk hF (universalGSpaceBasepoint (Cg p)) z)
    have h₂ : cohomologyRingMap j (baseMap p F (cohomologyOf a u)) =
        cohomologyOf a (cohomologyMap (TopCat.ofHom (ContinuousMap.const (TopCat.of F)
          (classifyingSpaceProj (Cg p) (universalGSpaceBasepoint (Cg p))))) a u) := by
      refine (cohomologyRingMap_comp _ _ _).symm.trans
        (Eq.trans ?_ (cohomologyRingMap_of _ a u))
      exact congrArg (fun f ↦ cohomologyRingMap (K := ZMod p) f (cohomologyOf a u))
        (TopCat.ext fun z ↦ borelBaseProj_mk _ z)
    have h₃ : cohomologyRingMap j
        (baseMap p F (cohomologyOf a u) * fiberMap p hF (cohomologyOf b y)) =
          cohomologyRingMap j (baseMap p F (cohomologyOf a u)) * cohomologyOf b y :=
      (map_mul _ _ _).trans (congrArg (_ * ·) h₁)
    refine Eq.trans ?_ (congrArg (fun z : CohomologyRing (ZMod p) (TopCat.of F) ↦ z n) h₃).symm
    by_cases ha : a = 0
    · subst ha
      have hu : u = eta p ht hs 0 u • one p :=
        ((BorelCyclicDegrees.coordinate p (CyclicCohomologyRing.one_ne_zero p)).apply_symm_apply
          u).symm
      have h₄ : (cohomologyOf 0 (one p) : CohomologyRing (ZMod p) (BG p)) = 1 := by
        rw [← BorelCyclicDegrees.zeroOne_eq_one]
        rfl
      have h₅ : (cohomologyOf 0 u : CohomologyRing (ZMod p) (BG p)) =
          eta p ht hs 0 u • 1 := by
        conv_lhs => rw [hu, map_smul, h₄]
      have h₆ : cohomologyRingMap j (baseMap p F (cohomologyOf 0 u)) * cohomologyOf b y =
          eta p ht hs 0 u • cohomologyOf b y := by
        rw [h₅, map_smul, map_smul, map_one, map_one, smul_one_mul]
      exact (DirectSum.smul_apply _ _ _).symm.trans
        (congrArg (fun z : CohomologyRing (ZMod p) (TopCat.of F) ↦ z n) h₆).symm
    · have h₀ : (cohomologyOf b y : CohomologyRing (ZMod p) (TopCat.of F)) n = 0 :=
        DirectSum.of_eq_of_ne _ _ _ (by omega)
      have h₄ : cohomologyRingMap j (baseMap p F (cohomologyOf a u)) = 0 :=
        h₂.trans ((congrArg (cohomologyOf a) (cohomologyMap_const _ ha u)).trans (map_zero _))
      rw [h₀, smul_zero, h₄, zero_mul]
      rfl

end Cyclic

/-! ### The homomorphism for pairs -/

section Pair

variable {G : Type} [Group G] (ι : Cg p →* G) {t : Coh p 2} (ht : t ≠ 0) {s : Coh p 1} (hs : s ≠ 0)
  {F : Type} [TopologicalSpace F] [MulAction G F] (hF : ∀ (a : Cg p) (x : F), ι a • x = x)

/-- `Θ` maps a class of degree `n` to a sum of classes of degrees at most `n`. -/
theorem centralEvaluation_apply_of_lt {n i : ℕ} (hi : n < i)
    (x : CohomologyGroup (ZMod p) (TopCat.of (borelSpace G F)) n) :
    centralEvaluation ι ht hs hF (cohomologyOf n x) i = 0 := by
  rw [centralEvaluation_apply, alongRing, cohomologyRingMap_of]
  exact evaluation_apply_of_lt ht hs (F := Along ι F) hF hi _

variable [ContinuousConstSMul G F]

omit [ContinuousConstSMul G F] in
/-- The component of degree `n` of `Θ(x)` for a class `x` of degree `n` is the restriction of `x` to
the fibre. -/
theorem centralEvaluation_apply_self {n : ℕ}
    (x : CohomologyGroup (ZMod p) (TopCat.of (borelSpace G F)) n) :
    centralEvaluation ι ht hs hF (cohomologyOf n x) n =
      cohomologyMap (TopCat.ofHom (borelFiberIncl G F)) n x := by
  rw [centralEvaluation_apply, alongRing, cohomologyRingMap_of]
  refine (evaluation_apply_self ht hs (F := Along ι F) hF _).trans ?_
  have h₁ : TopCat.ofHom (borelFiberIncl (Cg p) (Along ι F)) ≫ TopCat.ofHom (alongBorel ι F) =
      TopCat.ofHom (borelFiberInclAt (X := F)
        (ι.universalGSpaceMap (universalGSpaceBasepoint (Cg p)))) := rfl
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (TopCat.singularCohomologyMap_comp (R := ModuleCat.of (ZMod p) (ZMod p)) (k := ZMod p)
      (M := ModuleCat.of (ZMod p) (ZMod p)) _ _ n)) x).symm.trans ?_
  rw [h₁]
  exact ConcreteCategory.congr_hom (singularCohomologyMap_borelFiberInclAt (ZMod p) _ n) x

variable (B : SubMulAction G F)

/-- `Θ` maps a relative class of degree `n` to a sum of classes of degrees at most `n`. -/
theorem centralPairEvaluation_apply_of_lt {n i : ℕ} (hi : n < i)
    (x : PairCohomology.Group (ZMod p) (borelPair B) n) :
    centralPairEvaluation ι ht hs hF B (PairCohomology.of n x) i = 0 := by
  refine injective_toDegree (K := ZMod p) (P := pair (B : Set F))
    (subsetDoubleHomeomorph (B : Set F)) i ?_
  rw [map_zero, ← toTotal_apply, toTotal_centralPairEvaluation, toTotal_of]
  exact centralEvaluation_apply_of_lt ι ht hs _ hi _

/-- The component of degree `n` of `Θ(x)` for a relative class `x` of degree `n` is the restriction
of `x` to the fibre. -/
theorem centralPairEvaluation_apply_self {n : ℕ}
    (x : PairCohomology.Group (ZMod p) (borelPair B) n) :
    centralPairEvaluation ι ht hs hF B (PairCohomology.of n x) n =
      fibreRestriction (ZMod p) B n x := by
  refine injective_toDegree (K := ZMod p) (P := pair (B : Set F))
    (subsetDoubleHomeomorph (B : Set F)) n ?_
  rw [← toTotal_apply, toTotal_centralPairEvaluation, toTotal_of, centralEvaluation_apply_self]
  refine (toDegree_map (K := ZMod p) (P := borelPair B) (Q := pair (B : Set F))
    (borelDoubleHomeomorph B) (subsetDoubleHomeomorph (B : Set F))
    (borelPairFiberInclAt B (universalGSpaceBasepoint G))
    (borelFiberIncl G (Double (B : Set F))) (fun v ↦ ?_) n x).symm
  refine (borelDoubleHomeomorph_mk B (universalGSpaceBasepoint G) v).trans ?_
  exact Subtype.ext rfl

variable (hfin : ∀ n, Module.Finite (ZMod p) (PlainGroup (ZMod p) B n))

section Lift

variable (l : ∀ n, PlainGroup (ZMod p) B n →ₗ[ZMod p]
    PairCohomology.Group (ZMod p) (borelPair B) n)
  (hl : ∀ n y, fibreRestriction (ZMod p) B n (l n y) = y)

include hl

/-- The composition of `Θ` with a linear section of the restriction to the fibre is an
automorphism of `H*(F, B; K)`. -/
theorem bijective_centralPairEvaluation_liftClasses :
    Function.Bijective (centralPairEvaluation ι ht hs hF B ∘ₗ liftClasses l) := by
  refine bijective_of_triangular (fun n i y hi ↦ ?_) fun n y ↦ ?_
  · exact (congrArg (fun z ↦ centralPairEvaluation ι ht hs hF B z i) (liftClasses_of l n y)).trans
      (centralPairEvaluation_apply_of_lt ι ht hs hF B hi _)
  · exact (congrArg (fun z ↦ centralPairEvaluation ι ht hs hF B z n) (liftClasses_of l n y)).trans
      ((centralPairEvaluation_apply_self ι ht hs hF B _).trans (hl n y))

include hfin hF

/-- **Lifts and the extension of scalars**: a linear section of the restriction to the fibre induces
an isomorphism `H*(F, B; K) ≅ H*_G(F, B; K) ⊗_{H*(BG; K)} K_η`. By
`TopComb.FixedPointModules.map_liftSpecialized` it respects the residue classes of the degrees
modulo `m` if `η` vanishes in the degrees that are not divisible by `m`. -/
theorem bijective_liftSpecialized :
    Function.Bijective (liftSpecialized l (centralEta ι ht hs)) := by
  refine ⟨?_, surjective_liftSpecialized l _ hl hfin⟩
  refine Function.Injective.of_comp (f := specializedEvaluation ι ht hs hF B) ?_
  exact (bijective_centralPairEvaluation_liftClasses ι ht hs hF B l hl).1

/-- `Θ` induces an isomorphism on the extension of scalars, if the restriction to the fibre has a
linear section. -/
theorem bijective_specializedEvaluation_of_lift :
    Function.Bijective (specializedEvaluation ι ht hs hF B) := by
  have h₁ := bijective_centralPairEvaluation_liftClasses ι ht hs hF B l hl
  have h₂ := bijective_liftSpecialized ι ht hs hF B hfin l hl
  exact (Function.Bijective.of_comp_iff (specializedEvaluation ι ht hs hF B) h₂).1 h₁

end Lift

include hfin

/-- **The extension of scalars for a surjective restriction to the fibre**: let `C → G` be a
homomorphism from a cyclic group of prime order `p`, and let `(F, B)` be a pair of `G`-spaces on
which `C` acts trivially, with finite dimensional groups `Hⁿ(F, B; 𝔽_p)`. If the restriction
`H*_G(F, B; 𝔽_p) → H*(F, B; 𝔽_p)` to the fibre is surjective, then `Θ` induces an isomorphism
`H*_G(F, B; 𝔽_p) ⊗_{H*(BG; 𝔽_p)} (𝔽_p)_η ≅ H*(F, B; 𝔽_p)`. -/
theorem bijective_specializedEvaluation
    (h : ∀ n, Function.Surjective (fibreRestriction (ZMod p) B n)) :
    Function.Bijective (specializedEvaluation ι ht hs hF B) := by
  choose l hl using fun n ↦ exists_rightInverse_of_surjective_projective _ (h n)
  exact bijective_specializedEvaluation_of_lift ι ht hs hF B hfin l
    fun n y ↦ LinearMap.congr_fun (hl n) y

end Pair

/-! ### Trivial actions -/

section Trivial

variable {G : Type} [Group G] {F : Type} [TopologicalSpace F] [MulAction G F]
  [ContinuousConstSMul G F] (hG : ∀ (g : G) (x : F), g • x = x) (B : SubMulAction G F)

/-- The projection `F_G → F` for a trivial action. -/
def trivialProjection {F : Type} [TopologicalSpace F] [MulAction G F]
    (hG : ∀ (g : G) (x : F), g • x = x) : C(borelSpace G F, F) :=
  ⟨fun z ↦ (borelTrivialHomeomorph hG z).2,
    continuous_snd.comp (borelTrivialHomeomorph hG).continuous⟩

/-- The projection on the class of a point. -/
theorem trivialProjection_mk {F : Type} [TopologicalSpace F] [MulAction G F]
    (hG : ∀ (g : G) (x : F), g • x = x) (e : universalGSpace G) (x : F) :
    trivialProjection hG (borelMk G e x) = x :=
  congrArg Prod.snd (borelTrivialHomeomorph_mk hG e x)

/-- The projection of pairs `(F_G, B_G) → (F, B)` for a trivial action. -/
def trivialPairProjection : borelPair B ⟶ pair (B : Set F) :=
  TopPair.ofHom (X := borelPair B) (Y := pair (B : Set F))
    (TopCat.ofHom (trivialProjection hG))
    (TopCat.ofHom (trivialProjection fun g (x : B) ↦ Subtype.ext (hG g x.1)))
    (TopCat.ext fun z ↦ by
      obtain ⟨⟨e, w⟩, rfl⟩ := borelMk_surjective z
      change ((trivialProjection (fun g (x : B) ↦ Subtype.ext (hG g x.1)) (borelMk G e w) : B) :
        F) = trivialProjection hG (borelMap (Volovikov.subMulActionIncl B) (borelMk G e w))
      rw [borelMap_mk, trivialProjection_mk, trivialProjection_mk]
      rfl)

/-- The lifts of the classes of the fibre along the projection `F_G → F`. -/
def trivialLift (K : Type) [Field K] (n : ℕ) :
    PlainGroup K B n →ₗ[K] PairCohomology.Group K (borelPair B) n :=
  (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
    (trivialPairProjection hG B) n).hom

/-- The lifts restrict to the given classes on the fibre. -/
theorem fibreRestriction_trivialLift (K : Type) [Field K] (n : ℕ) (y : PlainGroup K B n) :
    fibreRestriction K B n (trivialLift hG B K n y) = y := by
  have h : borelPairFiberInclAt B (universalGSpaceBasepoint G) ≫ trivialPairProjection hG B =
      𝟙 _ := TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦
      trivialProjection_mk hG (universalGSpaceBasepoint G) z)
  refine (TopPair.singularCohomologyMap_comp_apply _ _ n y).symm.trans ?_
  rw [h, TopPair.singularCohomologyMap_id]
  rfl

variable (ι : Cg p →* G) {t : Coh p 2} (ht : t ≠ 0) {s : Coh p 1} (hs : s ≠ 0)

/-- For a trivial action `Θ` is the identity on the classes of the fibre. -/
theorem centralPairEvaluation_trivialLift (y : PlainTotal p B) :
    centralPairEvaluation ι ht hs (fun a x ↦ hG (ι a) x) B
      (liftClasses (trivialLift hG B (ZMod p)) y) = y := by
  refine LinearMap.congr_fun (f := centralPairEvaluation ι ht hs (fun a x ↦ hG (ι a) x) B ∘ₗ
    liftClasses (trivialLift hG B (ZMod p))) (g := LinearMap.id)
    (DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun z ↦ ?_) y
  refine (congrArg (centralPairEvaluation ι ht hs (fun a x ↦ hG (ι a) x) B)
    (liftClasses_of _ n z)).trans ?_
  have h₁ : alongPair ι B (PairCohomology.of n (trivialLift hG B (ZMod p) n z)) =
      PairCohomology.map (pairToFiber p (F := Along ι F) (fun a x ↦ hG (ι a) x) (alongPart ι B))
        (PairCohomology.of n z) := by
    refine (congrArg _ (PairCohomology.map_of (trivialPairProjection hG B) n z)).symm.trans ?_
    refine (PairCohomology.map_comp _ _ _).symm.trans ?_
    refine congrArg (fun φ ↦ PairCohomology.map (K := ZMod p) φ (PairCohomology.of n z))
      (TopPair.hom_ext_of_fst _ (TopCat.ext fun w ↦ ?_))
    obtain ⟨⟨e, w⟩, rfl⟩ := borelMk_surjective w
    refine (congrArg (trivialProjection hG) (alongBorel_mk ι F e w)).trans ?_
    refine (trivialProjection_mk hG _ w).trans ?_
    exact (congrArg Prod.snd (borelTrivialHomeomorph_mk (X := Along ι F)
      (fun a x ↦ hG (ι a) x) e w)).symm
  exact (congrArg _ h₁).trans (pairEvaluation_pairToFiber p ht hs (F := Along ι F)
    (fun a x ↦ hG (ι a) x) (alongPart ι B) _)

variable (hfin : ∀ n, Module.Finite (ZMod p) (PlainGroup (ZMod p) B n))

include hfin

/-- For a trivial action of `G` on `F`, `Θ` induces an isomorphism
`H*_G(F, B; 𝔽_p) ⊗_{H*(BG; 𝔽_p)} (𝔽_p)_η ≅ H*(F, B; 𝔽_p)`. -/
theorem bijective_specializedEvaluation_of_trivial :
    Function.Bijective (specializedEvaluation ι ht hs (fun a x ↦ hG (ι a) x) B) :=
  bijective_specializedEvaluation_of_lift ι ht hs _ B hfin (trivialLift hG B (ZMod p))
    (fibreRestriction_trivialLift hG B (ZMod p))

/-- **The grading for a trivial action**: let `η` vanish in the degrees that are not divisible by
`m`. For a trivial action of `G` on `F` the isomorphism `Θ` maps the part of
`H*_G(F, B; 𝔽_p) ⊗_{H*(BG; 𝔽_p)} (𝔽_p)_η` in a residue class `d` modulo `m` onto the sum of the
groups `Hⁿ(F, B; 𝔽_p)` with `n` in `d`. -/
theorem specializedEvaluation_part_of_trivial {m : ℕ}
    (hη : ∀ a, ¬ m ∣ a → ∀ b, centralEta ι ht hs (cohomologyOf a b) = 0) (d : ZMod m) :
    (PairSpecialized.part (ZMod p) (A := B) m d).map
        (specializedEvaluation ι ht hs (fun a x ↦ hG (ι a) x) B) =
      LinearMap.range (residueProjection (K := ZMod p) m (PlainGroup (ZMod p) B) d) := by
  rw [← map_liftSpecialized (trivialLift hG B (ZMod p)) (centralEta ι ht hs)
    (fibreRestriction_trivialLift hG B (ZMod p)) hfin hη d, ← Submodule.map_comp]
  have h : specializedEvaluation ι ht hs (fun a x ↦ hG (ι a) x) B ∘ₗ
      liftSpecialized (trivialLift hG B (ZMod p)) (centralEta ι ht hs) = LinearMap.id :=
    LinearMap.ext fun y ↦ centralPairEvaluation_trivialLift hG B ι ht hs y
  rw [h, Submodule.map_id]

end Trivial

end TopComb.FixedPointModules
