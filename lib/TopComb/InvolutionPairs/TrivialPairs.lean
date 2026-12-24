module

public import TopComb.ClassifyingSpaces.FiniteSkeleta.CyclicPairSpecialization
public import TopComb.Cohomology.BorelInvolution.Complexes

/-!
# Borel cohomology of pairs with trivial action of the group of order two

Let `G = ℤ/2` act trivially on a space `F` with a subset `B`, and let `R` be a ring with a reduction
to `𝔽₂` as in `TopComb.ResidueTwo`, for example `R = ℤ`. The double `D` of `F` along `B` is a space
with trivial action, and `H*(F, B)` is the kernel of the restriction of `H*(D)` to one copy of `F`.
We carry the even part `Hᶜ_G(D; R) → H*(D; 𝔽₂)` and the evaluation at `s = 1` over to the pair.

* `TopComb.InvolutionPairs.evenPart_map`: the even part is natural;
* `TopComb.InvolutionPairs.evenPartPair`: the even part `Hᶜ_G(F, B; R) → H*(F, B; 𝔽₂)`, with
  `evenPartPair_pairAction`, `evenPartPair_component`, `classT_pairAction_eq_zero` and
  `exists_evenPartPair_eq`;
* `TopComb.InvolutionPairs.evalPair`: the reduction modulo two, evaluated at `s = 1`, with
  `evalPair_cup`; it is the even part followed by `1 + β` (`evalPair_eq`).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology Set
open scoped DirectSum

namespace TopComb.InvolutionPairs

open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing BorelCyclicDegrees ResidueTwo BorelInvolution
open RelativeDouble
open CyclicPairs (borelPairMap smul_double ordinaryProduct)

/-! ### Naturality for maps of spaces with trivial action -/

section Naturality

variable {R : Type} [CommRing R] (π : ResidueTwo R) {s : Coh 2 1} (hs : s ≠ 0)
  {F F' : Type} [TopologicalSpace F] [MulAction (Cg 2) F] [TopologicalSpace F']
  [MulAction (Cg 2) F'] (hF : ∀ (g : Cg 2) (x : F), g • x = x)
  (hF' : ∀ (g : Cg 2) (x : F'), g • x = x)

/-- The pullback `Hᶜ_G(F'; R) → Hᶜ_G(F; R)` of an equivariant map. -/
abbrev borelMapR (R : Type) [CommRing R] (f : EquivariantMap (Cg 2) F F') (c : ℕ) :
    Coho R (Base 2 F') c →ₗ[R] Coho R (Base 2 F) c :=
  (TopCat.singularCohomologyMap (TopCat.ofHom (borelMap f)) c).hom

/-- The pullback of classes of the fibre is natural. -/
theorem fromFiber_map (f : EquivariantMap (Cg 2) F F') (b : ℕ) (y : H 2 (TopCat.of F') b) :
    borelMapR (ZMod 2) f b (fromFiber 2 hF' b y) =
      fromFiber 2 hF b (cohomologyMap (TopCat.ofHom f.toContinuousMap) b y) := by
  refine (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp _ _ b) y).symm.trans
    (Eq.trans ?_ (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp _ _ b) y))
  refine congrArg (fun q ↦ TopCat.singularCohomologyMap q b y) (TopCat.ext fun z ↦ ?_)
  obtain ⟨⟨e, w⟩, rfl⟩ := borelMk_surjective z
  change (borelTrivialHomeomorph hF' (borelMap f (borelMk (Cg 2) e w))).2 =
    f (borelTrivialHomeomorph hF (borelMk (Cg 2) e w)).2
  rw [borelMap_mk, borelTrivialHomeomorph_mk, borelTrivialHomeomorph_mk]

/-- The evaluation of the first Künneth factor is natural. -/
theorem contract_map (χ : ∀ a, Coh 2 a →ₗ[ZMod 2] ZMod 2) (f : EquivariantMap (Cg 2) F F') (c : ℕ)
    (z : H 2 (Base 2 F') c) :
    contract 2 hF χ c (borelMapR (ZMod 2) f c z) =
      cohomologyRingMap (K := ZMod 2) (TopCat.ofHom f.toContinuousMap)
        (contract 2 hF' χ c z) := by
  refine LinearMap.congr_fun (f := contract 2 hF χ c ∘ₗ borelMapR (ZMod 2) f c)
    (g := (cohomologyRingMap (K := ZMod 2) (TopCat.ofHom f.toContinuousMap)).toLinearMap ∘ₗ
      contract 2 hF' χ c) (trivial_ext 2 hF' fun a b hab x y ↦ ?_) z
  have h₁ : borelMapR (ZMod 2) f c (action 2 F' x b c hab (fromFiber 2 hF' b y)) =
      action 2 F x b c hab (fromFiber 2 hF b
        (cohomologyMap (TopCat.ofHom f.toContinuousMap) b y)) := by
    refine (cupH_map (R := ZMod 2) (TopCat.ofHom (borelMap f)) hab _ _).trans ?_
    refine congrArg₂ (fun u v ↦ cupH (R := ZMod 2) hab u v) ?_ ?_
    · refine (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp _ _ a) x).symm.trans ?_
      exact congrArg (fun q ↦ TopCat.singularCohomologyMap q a x)
        (congrArg TopCat.ofHom (borelBaseProj_comp_borelMap f))
    · exact fromFiber_map hF hF' f b y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h₁, contract_action, contract_action, map_smul]
  exact congrArg (χ a x • ·) (cohomologyRingMap_of _ b y).symm

/-- The even part is natural. -/
theorem evenPart_map (f : EquivariantMap (Cg 2) F F') (c : ℕ) (x : Coho R (Base 2 F') c) :
    evenPart π hs hF c (borelMapR R f c x) =
      cohomologyRingMap (K := ZMod 2) (TopCat.ofHom f.toContinuousMap)
        (evenPart π hs hF' c x) := by
  rw [evenPart_apply, evenPart_apply, ← contract_map hF hF', reduce_map]

omit [MulAction (Cg 2) F] [MulAction (Cg 2) F'] in
/-- The total Bockstein operation is natural. -/
theorem squareTotal_map (f : C(F, F')) (z : TotalOrdinary 2 F') :
    squareTotal π F (cohomologyRingMap (K := ZMod 2) (TopCat.ofHom f) z) =
      cohomologyRingMap (K := ZMod 2) (TopCat.ofHom f) (squareTotal π F' z) := by
  refine LinearMap.congr_fun
    (f := squareTotal π F ∘ₗ (cohomologyRingMap (K := ZMod 2) (TopCat.ofHom f)).toLinearMap)
    (g := (cohomologyRingMap (K := ZMod 2) (TopCat.ofHom f)).toLinearMap ∘ₗ squareTotal π F')
    (DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun y ↦ ?_) z
  change squareTotal π F (cohomologyRingMap (K := ZMod 2) (TopCat.ofHom f) (cohomologyOf i y)) =
    cohomologyRingMap (K := ZMod 2) (TopCat.ofHom f) (squareTotal π F' (inclOrdinary 2 F' i y))
  rw [squareTotal_incl, cohomologyRingMap_of]
  refine (squareTotal_incl π i _).trans ?_
  refine Eq.trans ?_ (cohomologyRingMap_of _ (i + 1) _).symm
  exact congrArg _ (π.square_map (TopCat.ofHom f) y)

end Naturality

/-! ### Pairs -/

section Pairs

variable {R : Type} [CommRing R] (π : ResidueTwo R) {s : Coh 2 1} (hs : s ≠ 0)
  {F : Type} [TopologicalSpace F] [MulAction (Cg 2) F] [ContinuousConstSMul (Cg 2) F]
  (hF : ∀ (g : Cg 2) (x : F), g • x = x) (B : SubMulAction (Cg 2) F)

/-- The relative cohomology groups `Hⁿ_G(F, B; R)`. -/
abbrev BorelRel (R : Type) [CommRing R] (B : SubMulAction (Cg 2) F) (n : ℕ) : Type :=
  PairCohomology.Group R (borelPair B) n

/-- The total relative cohomology `H*(F, B; 𝔽₂)`. -/
abbrev OrdinaryRel (B : Set F) : Type := PairCohomology.Total (ZMod 2) (pair B)

/-- The map `Hⁿ_G(F, B; R) → Hⁿ_G(D; R)` to the cohomology of the double `D`. -/
abbrev toBorelDouble (R : Type) [CommRing R] (B : SubMulAction (Cg 2) F) (n : ℕ) :
    BorelRel R B n →ₗ[R] Coho R (Base 2 (Double (B : Set F))) n :=
  toDegree (borelDoubleHomeomorph B) n

/-- The map `H*(F, B; 𝔽₂) → H*(D; 𝔽₂)` to the cohomology of the double `D`. -/
abbrev toOrdinaryDouble (B : Set F) :
    OrdinaryRel B →ₗ[ZMod 2] CohomologyRing (ZMod 2) (TopCat.of (Double B)) :=
  toTotal (subsetDoubleHomeomorph B)

/-- The projection `H*(D; 𝔽₂) → H*(F, B; 𝔽₂)`. -/
abbrev fromOrdinaryDouble (B : Set F) :
    CohomologyRing (ZMod 2) (TopCat.of (Double B)) →ₗ[ZMod 2] OrdinaryRel B :=
  fromTotal (subsetDoubleHomeomorph B)

omit [ContinuousConstSMul (Cg 2) F] [MulAction (Cg 2) F] in
/-- The projection on classes that vanish on the bottom copy. -/
theorem toOrdinaryDouble_fromOrdinaryDouble (B : Set F)
    {z : CohomologyRing (ZMod 2) (TopCat.of (Double B))}
    (hz : cohomologyRingMap (K := ZMod 2) (TopCat.ofHom (bottom B)) z = 0) :
    toOrdinaryDouble B (fromOrdinaryDouble B z) = z := by
  refine (toTotal_fromTotal (subsetDoubleHomeomorph B) z).trans ?_
  refine (congrArg (fun w ↦ z - cohomologyRingMap (K := ZMod 2)
    (retraction (P := pair B) (subsetDoubleHomeomorph B)) w) hz).trans ?_
  exact (congrArg (z - ·) (map_zero _)).trans (sub_zero z)

/-- The classes of the pair vanish on the bottom copy. -/
theorem bottom_toBorelDouble (n : ℕ) (x : BorelRel R B n) :
    borelMapR R (bottomMap B) n (toBorelDouble R B n x) = 0 := by
  have h := (exact_toDegree (K := R) (P := borelPair B) (borelDoubleHomeomorph B) n _).2 ⟨x, rfl⟩
  rwa [section_borelDouble] at h

/-- Classes of the double that vanish on the bottom copy come from the pair. -/
theorem exists_toBorelDouble_eq (n : ℕ) (z : Coho R (Base 2 (Double (B : Set F))) n)
    (hz : borelMapR R (bottomMap B) n z = 0) : ∃ x, toBorelDouble R B n x = z :=
  (exact_toDegree (K := R) (P := borelPair B) (borelDoubleHomeomorph B) n z).1 (by
    rw [section_borelDouble]
    exact hz)

/-- The action of `H*(BG; R)` on `H*_G(F, B; R)`. -/
abbrev pairAction (B : SubMulAction (Cg 2) F) {a b c : ℕ} (h : a + b = c) (u : Coho R (BG 2) a) :
    BorelRel R B b →ₗ[R] BorelRel R B c :=
  PairCohomology.cup (P := borelPair B) h (cohomologyMap (projB 2 F) a u)

/-- The map to the double is compatible with products with classes of `F`. -/
theorem toBorelDouble_cup {a b c : ℕ} (h : a + b = c) (u : Coho R (Base 2 F) a)
    (x : BorelRel R B b) :
    toBorelDouble R B c (PairCohomology.cup (P := borelPair B) h u x) =
      cupH h (borelMapR R (foldMap B) a u) (toBorelDouble R B b x) := by
  refine (toDegree_cup (borelDoubleHomeomorph B) h u x).trans ?_
  rw [retraction_borelDouble]
  rfl

/-- The map to the double is linear over `H*(BG; R)`. -/
theorem toBorelDouble_pairAction {a b c : ℕ} (h : a + b = c) (u : Coho R (BG 2) a)
    (x : BorelRel R B b) :
    toBorelDouble R B c (pairAction B h u x) =
      actionR (Double (B : Set F)) h u (toBorelDouble R B b x) := by
  refine (toBorelDouble_cup B h _ x).trans (congrArg (fun v ↦ cupH h v _) ?_)
  refine (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp _ _ a) u).symm.trans ?_
  exact congrArg (fun q ↦ TopCat.singularCohomologyMap q a u)
    (congrArg TopCat.ofHom (borelBaseProj_comp_borelMap (foldMap B)))

/-- **The even part for a pair** with trivial action, `Hᶜ_G(F, B; R) → H*(F, B; 𝔽₂)`: reduction
modulo two, then evaluation at `s = 1` of the Künneth summands with even exponent of `s`. -/
def evenPartPair (c : ℕ) : BorelRel R B c →+ OrdinaryRel (B : Set F) :=
  (fromOrdinaryDouble (B : Set F)).toAddMonoidHom.comp
    ((evenPart π hs (smul_double 2 hF B) c).comp (toBorelDouble R B c).toAddMonoidHom)

/-- The even part for a pair is the even part for the double. -/
theorem toOrdinaryDouble_evenPartPair (c : ℕ) (x : BorelRel R B c) :
    toOrdinaryDouble (B : Set F) (evenPartPair π hs hF B c x) =
      evenPart π hs (smul_double 2 hF B) c (toBorelDouble R B c x) := by
  refine toOrdinaryDouble_fromOrdinaryDouble (B : Set F) ?_
  refine (evenPart_map π hs hF (smul_double 2 hF B) (bottomMap B) c _).symm.trans ?_
  exact (congrArg _ (bottom_toBorelDouble B c x)).trans (map_zero _)

/-- The Bockstein operation on `H*(F, B; 𝔽₂)`: the restriction of the Bockstein operation of the
double. -/
def squarePair (B : Set F) : OrdinaryRel B →ₗ[ZMod 2] OrdinaryRel B :=
  fromOrdinaryDouble B ∘ₗ squareTotal π (Double B) ∘ₗ toOrdinaryDouble B

omit [ContinuousConstSMul (Cg 2) F] [MulAction (Cg 2) F] in
/-- The Bockstein operation of the pair in the cohomology of the double. -/
theorem toOrdinaryDouble_squarePair (B : Set F) (y : OrdinaryRel B) :
    toOrdinaryDouble B (squarePair π B y) =
      squareTotal π (Double B) (toOrdinaryDouble B y) := by
  refine toOrdinaryDouble_fromOrdinaryDouble B ?_
  have h := (exact_toTotal (K := ZMod 2) (subsetDoubleHomeomorph B) _).2 ⟨y, rfl⟩
  rw [section_subsetDouble] at h
  refine (squareTotal_map π (bottom B) _).symm.trans ?_
  refine (congrArg _ h).trans (map_zero _)

omit [ContinuousConstSMul (Cg 2) F] [MulAction (Cg 2) F] in
/-- The composition of the Bockstein operation of a pair with itself is zero. -/
theorem squarePair_squarePair (B : Set F) (y : OrdinaryRel B) :
    squarePair π B (squarePair π B y) = 0 := by
  refine injective_toTotal (subsetDoubleHomeomorph B) ?_
  rw [map_zero]
  refine (toOrdinaryDouble_squarePair π B _).trans ?_
  rw [toOrdinaryDouble_squarePair, squareTotal_squareTotal]

/-- **The evaluation at** `s = 1` **for a pair** with trivial action,
`Hᶜ_G(F, B; R) → H*(F, B; 𝔽₂)`: the reduction modulo two followed by the evaluation of all
Künneth summands. -/
def evalPair (c : ℕ) : BorelRel R B c →+ OrdinaryRel (B : Set F) :=
  (LinearMap.id + squarePair π (B : Set F)).toAddMonoidHom.comp (evenPartPair π hs hF B c)

/-- The evaluation is the even part followed by `1 + β`. -/
theorem evalPair_eq (c : ℕ) (x : BorelRel R B c) : evalPair π hs hF B c x =
    evenPartPair π hs hF B c x + squarePair π (B : Set F) (evenPartPair π hs hF B c x) := rfl

/-- The evaluation for a pair is the evaluation for the double. -/
theorem toOrdinaryDouble_evalPair (c : ℕ) (x : BorelRel R B c) :
    toOrdinaryDouble (B : Set F) (evalPair π hs hF B c x) =
      contract 2 (smul_double 2 hF B) (ev hs) c (π.reduce _ c (toBorelDouble R B c x)) := by
  rw [evalPair_eq, map_add, toOrdinaryDouble_squarePair, toOrdinaryDouble_evenPartPair,
    contract_eta_reduce]

/-- The even part is semilinear along `η`. -/
theorem evenPartPair_pairAction {a b c : ℕ} (h : a + b = c) (u : Coho R (BG 2) a)
    (x : BorelRel R B b) :
    evenPartPair π hs hF B c (pairAction B h u x) =
      evR π hs a u • evenPartPair π hs hF B b x := by
  refine injective_toTotal (subsetDoubleHomeomorph (B : Set F)) ?_
  refine (toOrdinaryDouble_evenPartPair π hs hF B _ _).trans ?_
  rw [toBorelDouble_pairAction, evenPart_actionR, map_smul]
  exact congrArg _ (toOrdinaryDouble_evenPartPair π hs hF B _ _).symm

/-- The even part of a multiple. -/
theorem evenPartPair_smul {c : ℕ} (r : R) (x : BorelRel R B c) :
    evenPartPair π hs hF B c (r • x) = π.red r • evenPartPair π hs hF B c x := by
  refine injective_toTotal (subsetDoubleHomeomorph (B : Set F)) ?_
  refine (toOrdinaryDouble_evenPartPair π hs hF B _ _).trans ?_
  rw [map_smul, evenPart_apply, reduce_smul, map_smul, map_smul, ← evenPart_apply]
  exact congrArg _ (toOrdinaryDouble_evenPartPair π hs hF B _ _).symm

/-- The even part of a class of degree `c` has components in the degrees congruent to `c` modulo
two only. -/
theorem evenPartPair_component {b c : ℕ} (h : ¬ Even (b + c)) (x : BorelRel R B c) :
    evenPartPair π hs hF B c x b = 0 := by
  refine injective_toDegree (K := ZMod 2) (P := pair (B : Set F))
    (subsetDoubleHomeomorph (B : Set F)) b ?_
  rw [map_zero, ← toTotal_apply]
  exact (congrArg (fun z : CohomologyRing (ZMod 2) (TopCat.of (Double (B : Set F))) ↦ z b)
    (toOrdinaryDouble_evenPartPair π hs hF B c x)).trans
      (evenPart_component π hs (smul_double 2 hF B) h _)

/-- **The kernel of the even part** is annihilated by `t`. -/
theorem classT_pairAction_eq_zero {c : ℕ} {x : BorelRel R B c}
    (h : evenPartPair π hs hF B c x = 0) :
    pairAction B (show 2 + c = c + 2 by omega) (classT π s) x = 0 := by
  refine injective_toDegree (K := R) (P := borelPair B) (borelDoubleHomeomorph B) (c + 2) ?_
  refine (toBorelDouble_pairAction B _ _ x).trans ?_
  rw [map_zero]
  refine classT_action_eq_zero π hs (smul_double 2 hF B) ?_
  rw [← toOrdinaryDouble_evenPartPair π hs hF, h, map_zero]

/-- **Every class of the pair is an even part.** -/
theorem exists_evenPartPair_eq (b : ℕ) (y : PairCohomology.Group (ZMod 2) (pair (B : Set F)) b) :
    ∃ x : BorelRel R B (b + 1 + 1),
      evenPartPair π hs hF B (b + 1 + 1) x = PairCohomology.of b y := by
  let y' : H 2 (TopCat.of (Double (B : Set F))) b :=
    toDegree (subsetDoubleHomeomorph (B : Set F)) b y
  have hy' : cohomologyMap (TopCat.ofHom (bottomMap B).toContinuousMap) b y' = 0 :=
    (exact_toDegree (K := ZMod 2) (subsetDoubleHomeomorph (B : Set F)) b _).2 ⟨y, rfl⟩
  obtain ⟨x, hx⟩ := exists_toBorelDouble_eq B (R := R) (b + 1 + 1)
    (π.bockstein _ (b + 1) (action 2 (Double (B : Set F)) s b (b + 1) (add_comm 1 b)
      (fromFiber 2 (smul_double 2 hF B) b y'))) (by
        refine (π.bockstein_map _ _).symm.trans ?_
        refine (congrArg (π.bockstein _ (b + 1)) ?_).trans (map_zero _)
        refine (cupH_map (R := ZMod 2) (TopCat.ofHom (borelMap (bottomMap B)))
          (add_comm 1 b) _ _).trans ?_
        have h := (fromFiber_map hF (smul_double 2 hF B) (bottomMap B) b y').trans
          ((congrArg _ hy').trans (map_zero _))
        exact (congrArg (fun v ↦ cupH (R := ZMod 2) (add_comm 1 b) _ v) h).trans (map_zero _))
  refine ⟨x, injective_toTotal (subsetDoubleHomeomorph (B : Set F)) ?_⟩
  refine (toOrdinaryDouble_evenPartPair π hs hF B _ _).trans ?_
  rw [hx, evenPart_bockstein]
  exact (toTotal_of _ b y).symm

/-- The product of total classes is the product of the cohomology ring. -/
theorem ordinaryCup_eq_mul (Y : Type) [TopologicalSpace Y]
    (a b : CohomologyRing (ZMod 2) (TopCat.of Y)) : ordinaryCup Y a b = a * b := by
  have h : ordinaryCup Y = LinearMap.mul (ZMod 2) (CohomologyRing (ZMod 2) (TopCat.of Y)) := by
    refine DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun x ↦
      DirectSum.linearMap_ext _ fun j ↦ LinearMap.ext fun y ↦ ?_
    change ordinaryCup Y (inclOrdinary 2 Y i x) (inclOrdinary 2 Y j y) =
      cohomologyOf i x * cohomologyOf j y
    rw [ordinaryCup_incl, cohomologyOf_mul rfl]
    rfl
  exact LinearMap.congr_fun (LinearMap.congr_fun h a) b

/-- The evaluation at `s = 1` of the reduction modulo two for a space with trivial action,
`Hᶜ_G(F; R) → H*(F; 𝔽₂)`. -/
def evalSpace (c : ℕ) : Coho R (Base 2 F) c →+ CohomologyRing (ZMod 2) (TopCat.of F) :=
  (contract 2 hF (ev hs) c).toAddMonoidHom.comp (π.reduce (Base 2 F) c)

/-- **Products**: the evaluation at `s = 1` preserves the products of classes of `F` with classes of
the pair. -/
theorem evalPair_cup {a b c : ℕ} (h : a + b = c) (u : Coho R (Base 2 F) a) (x : BorelRel R B b) :
    evalPair π hs hF B c (PairCohomology.cup (P := borelPair B) h u x) =
      ordinaryProduct 2 B (evalSpace π hs hF a u) (evalPair π hs hF B b x) := by
  refine injective_toTotal (subsetDoubleHomeomorph (B : Set F)) ?_
  refine (toOrdinaryDouble_evalPair π hs hF B _ _).trans ?_
  rw [toBorelDouble_cup, reduce_cup, contract_cup, ← toOrdinaryDouble_evalPair, ordinaryCup_eq_mul,
    reduce_map]
  refine Eq.trans ?_ (toTotal_smul (subsetDoubleHomeomorph (B : Set F)) _ _).symm
  exact congrArg (· * toOrdinaryDouble (B : Set F) (evalPair π hs hF B b x))
    (contract_map (smul_double 2 hF B) hF (ev hs) (foldMap B) a _)

/-- The evaluation at `s = 1` is compatible with the passage to absolute cohomology. -/
theorem forget_evalPair (c : ℕ) (x : BorelRel R B c) :
    PairCohomology.forget (ZMod 2) (pair (B : Set F)) (evalPair π hs hF B c x) =
      evalSpace π hs hF c (PairLocalization.forget (ModuleCat.of R R) (borelPair B) c x) := by
  rw [← top_toTotal (subsetDoubleHomeomorph (B : Set F))]
  refine (congrArg _ (toOrdinaryDouble_evalPair π hs hF B c x)).trans ?_
  refine (contract_map hF (smul_double 2 hF B) (ev hs) (topMap B) c _).symm.trans ?_
  refine congrArg (contract 2 hF (ev hs) c) ((π.reduce_map _ _).symm.trans (congrArg _ ?_))
  have h : cohomologyMap (topSection (P := borelPair B) (borelDoubleHomeomorph B)) c
      (toBorelDouble R B c x) = PairLocalization.forget (ModuleCat.of R R) (borelPair B) c x :=
    DirectSum.of_injective (β := CohomologyGroup R (borelPair B).fst) c
      ((cohomologyRingMap_of _ c _).symm.trans ((congrArg _ (toTotal_of _ c x).symm).trans
        ((top_toTotal (borelDoubleHomeomorph B) _).trans (PairCohomology.forget_of c x))))
  rwa [topSection_borelDouble] at h

end Pairs

end TopComb.InvolutionPairs
