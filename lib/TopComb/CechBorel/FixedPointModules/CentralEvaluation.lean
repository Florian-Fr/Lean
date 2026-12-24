module

public import TopComb.CechBorel.FixedPointModules.PairLocalization
public import TopComb.Cohomology.CirclePairRestriction.CyclicDoubles

/-!
# Evaluation of equivariant cohomology for spaces fixed by a cyclic subgroup

Let `G` be a discrete group, `C` a cyclic group of prime order `p` and `ι : C → G` a homomorphism.
Let `K = 𝔽_p`, and let `η_C : H*(BC; K) → K` be the homomorphism with `t ↦ 1` and, for `p = 2`,
`s ↦ 1`. Let `F` be a `G`-space on which `C` acts trivially and `B` an invariant subset. Restriction
to `C` followed by the evaluation of the factor `H*(BC; K)` of
`H*_C(F, B; K) = H*(BC; K) ⊗ H*(F, B; K)` is a homomorphism

`Θ : H*_G(F, B; K) → H*(F, B; K)`.

It exists for every action of `G` on `F`; no assumption on the action of `G` on `H*(F, B; K)` is
made.

* `TopComb.FixedPointModules.centralEta`: the functional `η_C ∘ (Bι)^*` on `H*(BG; K)`;
* `TopComb.FixedPointModules.centralEvaluation`: the homomorphism of algebras
  `Θ : H*_G(F; K) → H*(F; K)`;
* `TopComb.FixedPointModules.centralPairEvaluation`: the homomorphism `Θ` for a pair, with its
  compatibility with products (`centralPairEvaluation_smul`), with the classes of `BG`
  (`centralPairEvaluation_pairAction`), with equivariant maps (`centralPairEvaluation_natural`) and
  with the exact sequence of the pair (`forget_centralPairEvaluation`,
  `centralPairEvaluation_delta`).

This is the homomorphism of T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.34),
for a pair of spaces fixed by the centre of a quaternion group.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Set
open scoped DirectSum

namespace TopComb.FixedPointModules

open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing (Coh)
open BorelCyclicDegrees (Base eta)
open CyclicSpecialization (baseMap fiberMap evaluation evaluation_mul evaluation_mul_of
  evaluation_one)
open CyclicPairs RelativeDouble

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (ι : Cg p →* G)

/-! ### Restriction along a homomorphism -/

/-- A `G`-space with the action of `C` through `ι : C → G`. -/
def Along (_ : Cg p →* G) (X : Type) : Type := X

section Along

variable (X : Type) [TopologicalSpace X] [MulAction G X]

instance : TopologicalSpace (Along ι X) := inferInstanceAs (TopologicalSpace X)

instance : MulAction (Cg p) (Along ι X) := MulAction.compHom X ι

instance [ContinuousConstSMul G X] : ContinuousConstSMul (Cg p) (Along ι X) :=
  ⟨fun a ↦ continuous_const_smul (T := X) (ι a)⟩

omit [TopologicalSpace X] in
/-- The action of `C` is the action of `G` through `ι`. -/
theorem along_smul (a : Cg p) (x : X) :
    a • (show Along ι X from x) = (show Along ι X from ι a • x) := rfl

variable {X}

/-- An invariant subset for `G` is invariant for `C`. -/
def alongPart (A : SubMulAction G X) : SubMulAction (Cg p) (Along ι X) where
  carrier := {x | (show X from x) ∈ A}
  smul_mem' a _ hx := A.smul_mem (ι a) hx

/-- An equivariant map for `G` is equivariant for `C`. -/
def alongMap {Y : Type} [TopologicalSpace Y] [MulAction G Y] (f : EquivariantMap G Y X) :
    EquivariantMap (Cg p) (Along ι Y) (Along ι X) where
  toContinuousMap := f.toContinuousMap
  map_smul' a y := f.map_smul' (ι a) y

variable (X)

/-- The map `X_C → X_G`, `[e, x] ↦ [Eι(e), x]`. -/
def alongBorel : C(borelSpace (Cg p) (Along ι X), borelSpace G X) :=
  borelChangeOfGroup (X := X) (X' := Along ι X) ι ⟨fun x ↦ x, continuous_id⟩ fun _ _ ↦ rfl

omit [TopologicalSpace X] in
/-- The map `X_C → X_G` on the class of a point. -/
theorem alongBorel_mk [TopologicalSpace X] (e : universalGSpace (Cg p)) (x : X) :
    alongBorel ι X (borelMk (Cg p) (X := Along ι X) e x) =
      borelMk G (ι.universalGSpaceMap e) x := rfl

/-- The restriction `H*_G(X; K) → H*_C(X; K)`. -/
def alongRing : CohomologyRing (ZMod p) (TopCat.of (borelSpace G X)) →ₐ[ZMod p]
    CohomologyRing (ZMod p) (Base p (Along ι X)) :=
  cohomologyRingMap (TopCat.ofHom (alongBorel ι X))

/-- The restriction `H*(BG; K) → H*(BC; K)`. -/
def alongBase : BaseRing (ZMod p) G →ₐ[ZMod p] CohomologyRing (ZMod p) (BG p) :=
  cohomologyRingMap (TopCat.ofHom ι.classifyingSpaceMap)

/-- The restriction to `C` is compatible with the projections to the classifying spaces. -/
theorem alongRing_base (b : BaseRing (ZMod p) G) :
    alongRing ι X (cohomologyRingMap (TopCat.ofHom (borelBaseProj G X)) b) =
      baseMap p (Along ι X) (alongBase ι b) := by
  refine (cohomologyRingMap_comp _ _ b).symm.trans
    (Eq.trans ?_ (cohomologyRingMap_comp _ _ b))
  exact congrArg (fun f ↦ cohomologyRingMap (TopCat.ofHom f) b)
    (borelBaseProj_comp_borelChangeOfGroup (X := X) (X' := Along ι X) ι
      ⟨fun x ↦ x, continuous_id⟩ fun _ _ ↦ rfl)

variable {X}

/-- The restriction to `C` is natural. -/
theorem alongRing_natural {Y : Type} [TopologicalSpace Y] [MulAction G Y]
    (f : EquivariantMap G Y X) (x : CohomologyRing (ZMod p) (TopCat.of (borelSpace G X))) :
    alongRing ι Y (cohomologyRingMap (TopCat.ofHom (borelMap f)) x) =
      borelPull p (alongMap ι f) (alongRing ι X x) := by
  refine (cohomologyRingMap_comp _ _ x).symm.trans
    (Eq.trans ?_ (cohomologyRingMap_comp _ _ x))
  refine congrArg (fun g ↦ cohomologyRingMap g x) (TopCat.ext fun z ↦ ?_)
  obtain ⟨⟨e, w⟩, rfl⟩ := borelMk_surjective z
  refine (congrArg (borelMap f) (alongBorel_mk ι Y e w)).trans ((borelMap_mk f _ w).trans ?_)
  exact ((congrArg (alongBorel ι X) (borelMap_mk (alongMap ι f) e w)).trans
    (alongBorel_mk ι X e (f w))).symm

end Along

/-! ### The functional on the cohomology of the classifying space -/

section Eta

variable {t : Coh p 2} (ht : t ≠ 0) {s : Coh p 1} (hs : s ≠ 0)

/-- The functional `η_C : H*(BC; K) → K`. -/
def cyclicEta : CohomologyRing (ZMod p) (BG p) →ₗ[ZMod p] ZMod p :=
  DirectSum.toModule (ZMod p) ℕ _ (eta p ht hs)

/-- The functional on a homogeneous class. -/
theorem cyclicEta_of {a : ℕ} (u : CohomologyGroup (ZMod p) (BG p) a) :
    cyclicEta ht hs (cohomologyOf a u) = eta p ht hs a u :=
  DirectSum.toModule_lof (ZMod p) a u

/-- **The functional** `η : H*(BG; K) → K`: restriction to `C` followed by `η_C`. -/
def centralEta : BaseRing (ZMod p) G →ₗ[ZMod p] ZMod p :=
  cyclicEta ht hs ∘ₗ (alongBase ι).toLinearMap

/-- The functional on a homogeneous class. -/
theorem centralEta_of {a : ℕ} (b : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace G)) a) :
    centralEta ι ht hs (cohomologyOf a b) =
      eta p ht hs a (cohomologyMap (TopCat.ofHom ι.classifyingSpaceMap) a b) := by
  refine Eq.trans ?_ (cyclicEta_of ht hs _)
  exact congrArg (cyclicEta ht hs) (cohomologyRingMap_of _ a b)

end Eta

/-! ### The evaluation for single spaces -/

variable {t : Coh p 2} (ht : t ≠ 0) {s : Coh p 1} (hs : s ≠ 0)

section Space

variable {F : Type} [TopologicalSpace F] [MulAction G F] (hF : ∀ (a : Cg p) (x : F), ι a • x = x)

/-- **The homomorphism of algebras** `Θ : H*_G(F; K) → H*(F; K)` for a `G`-space `F` on which `C`
acts trivially: restriction to `C` followed by the evaluation of the factor `H*(BC; K)` of
`H*_C(F; K)` at `η_C`. -/
def centralEvaluation : CohomologyRing (ZMod p) (TopCat.of (borelSpace G F)) →ₐ[ZMod p]
    CohomologyRing (ZMod p) (TopCat.of F) :=
  (CyclicSpecialization.trivialEvaluation p ht hs (F := Along ι F) hF).comp (alongRing ι F)

/-- The evaluation of a class. -/
theorem centralEvaluation_apply (x : CohomologyRing (ZMod p) (TopCat.of (borelSpace G F))) :
    centralEvaluation ι ht hs hF x = evaluation p ht hs (F := Along ι F) hF (alongRing ι F x) := rfl

/-- The evaluation for a trivial action, on a class of the classifying space. -/
theorem evaluation_baseMap (u : CohomologyRing (ZMod p) (BG p)) :
    evaluation p ht hs (F := Along ι F) hF (baseMap p (Along ι F) u) =
      algebraMap (ZMod p) (CohomologyRing (ZMod p) (TopCat.of F)) (cyclicEta ht hs u) := by
  refine LinearMap.congr_fun
    (f := evaluation p ht hs (F := Along ι F) hF ∘ₗ (baseMap p (Along ι F)).toLinearMap)
    (g := (Algebra.linearMap (ZMod p) (CohomologyRing (ZMod p) (TopCat.of F))) ∘ₗ
      cyclicEta ht hs) (DirectSum.linearMap_ext _ fun a ↦ LinearMap.ext fun u ↦ ?_) u
  have h := evaluation_mul_of p ht hs (F := Along ι F) hF u
    (cohomologyOne (K := ZMod p) (X := TopCat.of (Along ι F)))
  rw [cohomologyOf_one, map_one, mul_one] at h
  refine h.trans ?_
  refine (Algebra.algebraMap_eq_smul_one _).symm.trans ?_
  exact congrArg (algebraMap (ZMod p) (CohomologyRing (ZMod p) (TopCat.of F)))
    (cyclicEta_of ht hs u).symm

/-- The value of `Θ` on a class `b` of `BG` is `η(b)`. -/
theorem centralEvaluation_base (b : BaseRing (ZMod p) G) :
    centralEvaluation ι ht hs hF (cohomologyRingMap (TopCat.ofHom (borelBaseProj G F)) b) =
      algebraMap (ZMod p) _ (centralEta ι ht hs b) :=
  (congrArg (evaluation p ht hs (F := Along ι F) hF) (alongRing_base ι F b)).trans
    (evaluation_baseMap ι ht hs hF (alongBase ι b))

/-- **Naturality** of `Θ` for equivariant maps. -/
theorem centralEvaluation_natural {F' : Type} [TopologicalSpace F'] [MulAction G F']
    (hF' : ∀ (a : Cg p) (x : F'), ι a • x = x) (f : EquivariantMap G F' F)
    (x : CohomologyRing (ZMod p) (TopCat.of (borelSpace G F))) :
    centralEvaluation ι ht hs hF' (cohomologyRingMap (TopCat.ofHom (borelMap f)) x) =
      cohomologyRingMap (TopCat.ofHom f.toContinuousMap) (centralEvaluation ι ht hs hF x) :=
  (congrArg (evaluation p ht hs (F := Along ι F') hF') (alongRing_natural ι f x)).trans
    (evaluation_borelPull p ht hs (F := Along ι F') (F' := Along ι F) hF' hF (alongMap ι f) _)

end Space

/-! ### The evaluation for pairs -/

section Pair

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  (A : SubMulAction G X)

/-- The map of pairs `(X_C, A_C) → (X_G, A_G)`. -/
def alongPairMap : borelPair (alongPart ι A) ⟶ borelPair A :=
  TopPair.ofHom (X := borelPair (alongPart ι A)) (Y := borelPair A)
    (TopCat.ofHom (alongBorel ι X)) (TopCat.ofHom (alongBorel ι A))
    (TopCat.ext fun z ↦ by
      obtain ⟨⟨e, a⟩, rfl⟩ := borelMk_surjective z
      have h₁ := alongBorel_mk ι A e a
      have h₂ := alongBorel_mk ι X e a.1
      have h₃ := (congrArg (alongBorel ι X) (borelMap_mk (Volovikov.subMulActionIncl
        (alongPart ι A)) e a)).trans h₂
      exact ((congrArg (borelMap (Volovikov.subMulActionIncl A)) h₁).trans
        (borelMap_mk (Volovikov.subMulActionIncl A) _ _)).trans h₃.symm)

/-- The restriction `H*_G(X, A; K) → H*_C(X, A; K)`. -/
def alongPair : PairTotal (ZMod p) A →ₗ[ZMod p] BorelTotal p (alongPart ι A) :=
  PairCohomology.map (alongPairMap ι A)

/-- The restriction to `C` for the double and for the pair. -/
theorem alongPairMap_double (v : borelSpace (Cg p) (Double (alongPart ι A : Set (Along ι X)))) :
    borelDoubleHomeomorph A (alongBorel ι (Double (A : Set X)) v) =
      RelativeDouble.map (TopPair.Hom.fst (alongPairMap ι A)).hom
        (mapsTo_rangeSet (alongPairMap ι A)) (borelDoubleHomeomorph (alongPart ι A) v) := by
  obtain ⟨⟨e, d⟩, rfl⟩ := borelMk_surjective v
  refine (congrArg (borelDoubleHomeomorph A)
    (alongBorel_mk ι (Double (A : Set X)) e d)).trans ?_
  refine (borelDoubleHomeomorph_mk A _ _).trans ?_
  rw [borelDoubleHomeomorph_mk]
  exact Subtype.ext (Prod.ext (alongBorel_mk ι X e d.1.1).symm rfl)

/-- The restriction to `C` in the cohomology of the double. -/
theorem borelDoubleMap_alongPair (x : PairTotal (ZMod p) A) :
    borelDoubleMap p (alongPart ι A) (alongPair ι A x) =
      alongRing ι (Double (A : Set X)) (toTotal (borelDoubleHomeomorph A) x) :=
  toTotal_map (borelDoubleHomeomorph A) (borelDoubleHomeomorph (alongPart ι A))
    (alongPairMap ι A) (alongBorel ι (Double (A : Set X))) (alongPairMap_double ι A) x

/-- The restriction to `C` is compatible with the products with classes of the ambient space. -/
theorem alongPair_smul (a : CohomologyRing (ZMod p) (TopCat.of (borelSpace G X)))
    (x : PairTotal (ZMod p) A) :
    alongPair ι A ((show CohomologyRing (ZMod p) (borelPair A).fst from a) • x) =
      borelProduct p (alongPart ι A) (alongRing ι X a) (alongPair ι A x) :=
  PairCohomology.map_smul_along (alongPairMap ι A) a x

/-- The restriction to `C` is natural for equivariant maps of pairs. -/
theorem alongPair_natural {Y : Type} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousConstSMul G Y] {B : SubMulAction G Y} (f : EquivariantMap G Y X)
    (h : ∀ y ∈ B, f y ∈ A) (x : PairTotal (ZMod p) A) :
    alongPair ι B (pairPullback (ZMod p) f h x) =
      pairPull p (A := alongPart ι A) (B := alongPart ι B) (alongMap ι f) h
        (alongPair ι A x) := by
  refine (PairCohomology.map_comp _ _ x).symm.trans
    (Eq.trans ?_ (PairCohomology.map_comp _ _ x))
  refine congrArg (fun φ ↦ PairCohomology.map (K := ZMod p) φ x)
    (TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ ?_))
  obtain ⟨⟨e, w⟩, rfl⟩ := borelMk_surjective z
  refine (congrArg (borelMap f) (alongBorel_mk ι Y e w)).trans ((borelMap_mk f _ w).trans ?_)
  exact ((congrArg (alongBorel ι X) (borelMap_mk (alongMap ι f) e w)).trans
    (alongBorel_mk ι X e (f w))).symm

variable {F : Type} [TopologicalSpace F] [MulAction G F] [ContinuousConstSMul G F]
  (hF : ∀ (a : Cg p) (x : F), ι a • x = x) (B : SubMulAction G F)

/-- The total relative cohomology `H*(F, B; K)`, without group action. -/
abbrev PlainTotal (p : ℕ) {G F : Type} [Group G] [TopologicalSpace F] [MulAction G F]
    (B : SubMulAction G F) : Type :=
  PairCohomology.Total (ZMod p) (pair (B : Set F))

/-- **The homomorphism** `Θ : H*_G(F, B; K) → H*(F, B; K)` for a pair of `G`-spaces on which `C`
acts trivially: restriction to `C` followed by the evaluation of the factor `H*(BC; K)` of
`H*_C(F, B; K)` at `η_C`. -/
def centralPairEvaluation : PairTotal (ZMod p) B →ₗ[ZMod p] PlainTotal p B :=
  pairEvaluation p ht hs (F := Along ι F) hF (alongPart ι B) ∘ₗ alongPair ι B

/-- The homomorphism `Θ` for a pair in terms of `Θ` for the double. -/
theorem toTotal_centralPairEvaluation (x : PairTotal (ZMod p) B) :
    toTotal (subsetDoubleHomeomorph (B : Set F)) (centralPairEvaluation ι ht hs hF B x) =
      centralEvaluation ι ht hs (F := Double (B : Set F))
        (fun a x ↦ Subtype.ext (Prod.ext (hF a x.1.1) rfl))
        (toTotal (borelDoubleHomeomorph B) x) :=
  (ordinaryDoubleMap_pairEvaluation p ht hs (F := Along ι F) hF (alongPart ι B) _).trans
    (congrArg _ (borelDoubleMap_alongPair ι B x))

/-- **Products**: `Θ(a x) = Θ(a) Θ(x)` for `a ∈ H*_G(F; K)` and `x ∈ H*_G(F, B; K)`. -/
theorem centralPairEvaluation_smul (a : CohomologyRing (ZMod p) (TopCat.of (borelSpace G F)))
    (x : PairTotal (ZMod p) B) :
    centralPairEvaluation ι ht hs hF B
        ((show CohomologyRing (ZMod p) (borelPair B).fst from a) • x) =
      (show CohomologyRing (ZMod p) (pair (B : Set F)).fst from centralEvaluation ι ht hs hF a) •
        centralPairEvaluation ι ht hs hF B x :=
  (congrArg _ (alongPair_smul ι B a x)).trans
    (pairEvaluation_borelProduct p ht hs (F := Along ι F) hF (alongPart ι B) _ _)

/-- The value of `Θ` on a product with a class `b` of `BG` is `η(b) Θ(x)`. -/
theorem centralPairEvaluation_pairAction (b : BaseRing (ZMod p) G) (x : PairTotal (ZMod p) B) :
    centralPairEvaluation ι ht hs hF B (pairAction (ZMod p) B b x) =
      centralEta ι ht hs b • centralPairEvaluation ι ht hs hF B x := by
  refine (centralPairEvaluation_smul ι ht hs hF B
    (cohomologyRingMap (TopCat.ofHom (borelBaseProj G F)) b) x).trans ?_
  rw [centralEvaluation_base]
  let P : TopPair := pair (B : Set F)
  exact algebraMap_smul (CohomologyRing (ZMod p) P.fst) (centralEta ι ht hs b)
    (show PairCohomology.Total (ZMod p) P from centralPairEvaluation ι ht hs hF B x)

/-- **Naturality** of `Θ` for equivariant maps `(F', B') → (F, B)`. -/
theorem centralPairEvaluation_natural {F' : Type} [TopologicalSpace F'] [MulAction G F']
    [ContinuousConstSMul G F'] (hF' : ∀ (a : Cg p) (x : F'), ι a • x = x)
    {B' : SubMulAction G F'} {B : SubMulAction G F} (f : EquivariantMap G F' F)
    (h : ∀ x ∈ B', f x ∈ B) (x : PairTotal (ZMod p) B) :
    centralPairEvaluation ι ht hs hF' B' (pairPullback (ZMod p) f h x) =
      PairCohomology.map (pairMap (B := (B' : Set F')) (B' := (B : Set F)) f.toContinuousMap h)
        (centralPairEvaluation ι ht hs hF B x) :=
  (congrArg _ (alongPair_natural ι B f h x)).trans
    (pairEvaluation_pairPull p ht hs (F := Along ι F') hF' (alongPart ι B') (F' := Along ι F) hF
      (alongPart ι B) (alongMap ι f) h _)

/-- `Θ` is compatible with the maps `H*(F, B) → H*(F)`. -/
theorem forget_centralPairEvaluation (x : PairTotal (ZMod p) B) :
    PairCohomology.forget (ZMod p) (pair (B : Set F)) (centralPairEvaluation ι ht hs hF B x) =
      centralEvaluation ι ht hs hF (PairCohomology.forget (ZMod p) (borelPair B) x) :=
  (forget_pairEvaluation p ht hs (F := Along ι F) hF (alongPart ι B) _).trans
    (congrArg (evaluation p ht hs (F := Along ι F) hF)
      (PairCohomology.forget_map (alongPairMap ι B) x))

/-- `Θ` is compatible with the connecting maps `H*(B) → H*(F, B)`. -/
theorem centralPairEvaluation_delta
    (y : CohomologyRing (ZMod p) (TopCat.of (borelSpace G B))) :
    centralPairEvaluation ι ht hs hF B (PairCohomology.delta (ZMod p) (borelPair B) y) =
      PairCohomology.delta (ZMod p) (pair (B : Set F))
        (centralEvaluation ι ht hs (F := B) (fun a x ↦ Subtype.ext (hF a x.1)) y) :=
  (congrArg _ (PairCohomology.map_delta (alongPairMap ι B) y)).trans
    (pairEvaluation_delta p ht hs (F := Along ι F) hF (alongPart ι B) _)

/-- `Θ` is compatible with the products of relative classes. -/
theorem centralPairEvaluation_relative_product (x y : PairTotal (ZMod p) B) :
    centralPairEvaluation ι ht hs hF B (PairCohomology.forget (ZMod p) (borelPair B) x • y) =
      PairCohomology.forget (ZMod p) (pair (B : Set F)) (centralPairEvaluation ι ht hs hF B x) •
        centralPairEvaluation ι ht hs hF B y := by
  rw [forget_centralPairEvaluation]
  exact centralPairEvaluation_smul ι ht hs hF B _ y

/-- The homomorphism `Θ` on the extension of scalars
`H*_G(F, B; K) ⊗_{H*(BG; K)} K_η → H*(F, B; K)`. -/
def specializedEvaluation :
    PairSpecialized (ZMod p) B (centralEta ι ht hs) →ₗ[ZMod p] PlainTotal p B :=
  ScalarQuotient.lift (centralPairEvaluation ι ht hs hF B)
    (centralPairEvaluation_pairAction ι ht hs hF B)

/-- The homomorphism on the class of `x`. -/
theorem specializedEvaluation_mk (x : PairTotal (ZMod p) B) :
    specializedEvaluation ι ht hs hF B (Submodule.Quotient.mk x) =
      centralPairEvaluation ι ht hs hF B x := rfl

end Pair

end TopComb.FixedPointModules
