module

public import TopComb.ClassifyingSpaces.FiniteSkeleta.RelativeGysin
public import TopComb.ClassifyingSpaces.OrbitDimension.OrbitPairs
public import TopComb.ClassifyingSpaces.OrbitDimension.ScalarGysin

/-!
# The Gysin sequence of the sphere bundles of a pair of circle spaces

Let `P` be a circle space with an equivariant map to `ES¹`, let `B ⊆ P` be an invariant subset, let
`F` be a complex vector space of dimension `d` and `r = 2 d`. Then there is a long exact sequence

`⋯ → Hᵖ(P/S¹, B/S¹; M) --(e ∪)--> Hᵖ⁺ʳ(P/S¹, B/S¹; M) → Hᵖ⁺ʳ(P ×_{S¹} S(F), B ×_{S¹} S(F); M)
  → Hᵖ⁺¹(P/S¹, B/S¹; M) → ⋯`,

where `e` is the Euler class of `P ×_{S¹} F`. As for `d = 1` it is the summand of the sequence of
the double of `P` along `B` that vanishes on one of the two copies of `P`. See T. tom Dieck,
*Transformation Groups* (de Gruyter 1987), III.6, p. 219.

* `TopComb.CircleNumeration.exact_relEuler_relScalarProj`,
  `TopComb.CircleNumeration.exact_relScalarProj_relScalarGysin`,
  `TopComb.CircleNumeration.exact_relScalarGysin_relEuler`: the exact sequence.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology MulAction TauCeti Module
open TopComb.PairLocalization (H R pull rel)

namespace TopComb

/-- For a class of even degree the product from the right is the product from the left. -/
theorem cupRight_even_eq {K : Type} [CommRing K] (M : ModuleCat.{0} K) {Y : Type}
    [TopologicalSpace Y] {r : ℕ} (hr : Even r) (e : H (ModuleCat.of K K) (TopCat.of Y) r) {p m : ℕ}
    (h : p + r = m) (h' : r + p = m) (a : H M (TopCat.of Y) p) :
    cupRight M e p m h a =
      (TopCat.of Y).singularCup K (λ_ (ModuleCat.of K K)).inv (λ_ M).hom r p m h' e a := by
  have hu : (λ_ (𝟙_ (ModuleCat.{0} K))).inv ≫ (β_ (𝟙_ (ModuleCat.{0} K)) (𝟙_ _)).hom =
      (λ_ (𝟙_ (ModuleCat.{0} K))).inv := by
    simp [unitors_inv_equal]
  have hμ : (β_ (𝟙_ (ModuleCat.{0} K)) M).hom ≫ (ρ_ M).hom = (λ_ M).hom :=
    braiding_rightUnitor M
  have key := TopCat.singularCup_gradedComm (TopCat.of Y) K hu hμ h' e a
  rw [show (-1 : ℤ) ^ (r * p) = 1 from (hr.mul_right p).neg_one_pow, one_smul] at key
  exact key

/-- Composition with a surjective map from the right preserves exactness. -/
theorem exact_comp_of_surjective {K A B C D : Type*} [Semiring K] [AddCommMonoid A] [Module K A]
    [AddCommMonoid B] [Module K B] [AddCommMonoid C] [Module K C] [AddCommMonoid D] [Module K D]
    {f : B →ₗ[K] C} {g : C →ₗ[K] D} (h : Function.Exact f g) {e : A →ₗ[K] B}
    (he : Function.Surjective e) : Function.Exact (f ∘ₗ e) g := fun x ↦
  (h x).trans ⟨fun ⟨y, hy⟩ ↦ (he y).imp fun _ hz ↦ (congrArg f hz).trans hy,
    fun ⟨z, hz⟩ ↦ ⟨e z, hz⟩⟩

namespace RelativeDouble

/-- The product of relative classes with a class `e` of degree `r`. -/
abbrev classCup {K : Type} [CommRing K] (M : ModuleCat.{0} K) {Z : Type} [TopologicalSpace Z]
    (B : Set Z) {r : ℕ} (e : H (ModuleCat.of K K) (TopCat.of Z) r) (p m : ℕ) (h : r + p = m) :
    R M (pair B) p →ₗ[K] R M (pair B) m :=
  (pair B).singularCup K (λ_ (ModuleCat.of K K)).inv (λ_ M).hom r p m h e

end RelativeDouble

namespace CircleNumeration

open RelativeDouble OrbitPairs

section Equivariant

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K) {E P : Type} [TopologicalSpace E]
  [TopologicalSpace P] [MulAction Circle E] [MulAction Circle P]
  {C : SubMulAction Circle E} {B : SubMulAction Circle P} (f : C(E, P))
  (hf : ∀ (g : Circle) x, f (g • x) = g • f x) (h : ∀ x ∈ C, f x ∈ B)

/-- The map of doubles of an equivariant map of pairs. -/
abbrev doubleOf : C(Double (C : Set E), Double (B : Set P)) := RelativeDouble.map f h

include hf in
/-- The map of doubles is equivariant. -/
theorem doubleOf_smul (g : Circle) (x : Double (C : Set E)) :
    doubleOf f h (g • x) = g • doubleOf f h x := Subtype.ext (Prod.ext (hf g x.1.1) rfl)

variable [ContinuousSMul Circle E] [ContinuousSMul Circle P]

/-- The embedding of the relative cohomology of the orbit spaces in the cohomology of the orbit
space of the double is natural. -/
theorem orbitToDouble_rel (n : ℕ) (x : R M (pair (orbitSet B)) n) :
    orbitToDouble M C n (rel M (orbitPairMap f hf h) n x) =
      pull M (TopCat.ofHom (MilnorJoin.onOrbits (doubleOf f h) (doubleOf_smul f hf h))) n
        (orbitToDouble M B n x) := by
  change pull M _ n (toDouble M (orbitSet C) n (rel M (orbitPairMap f hf h) n x)) =
    pull M _ n (pull M _ n (toDouble M (orbitSet B) n x))
  rw [toDouble_rel, pull_pull, pull_pull]
  refine congrArg (fun φ ↦ pull M φ n _) (TopCat.ext fun b ↦ ?_)
  induction b using Quotient.inductionOn with | _ b
  rfl

end Equivariant

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K) {P : Type} [TopologicalSpace P]
  [MulAction Circle P] [ContinuousSMul Circle P]
  (l : C(P, MilnorJoin Circle)) (hl : ∀ (g : Circle) x, l (g • x) = g • l x)
  (B : SubMulAction Circle P) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [ContinuousSMul Circle P] in
variable {B} in
/-- The invariant subset `B × S(F)` of `P × S(F)`. -/
def sphereSub (B : SubMulAction Circle P) :
    SubMulAction Circle (P × Metric.sphere (0 : F) 1) where
  carrier := {z | z.1 ∈ B}
  smul_mem' g _ hz := B.smul_mem g hz

/-- The map `Double(P) × S(F) → Double(P × S(F))`. -/
def sphereDouble : C(Double (B : Set P) × Metric.sphere (0 : F) 1,
    Double (sphereSub F B : Set (P × Metric.sphere (0 : F) 1))) where
  toFun z := ⟨((z.1.1.1, z.2), z.1.1.2), z.1.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.prodMk ?_ continuous_snd) ?_) _
    · exact continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    · exact continuous_snd.comp (continuous_subtype_val.comp continuous_fst)

/-- The map `Double(P × S(F)) → Double(P) × S(F)`. -/
def sphereDoubleInv : C(Double (sphereSub F B : Set (P × Metric.sphere (0 : F) 1)),
    Double (B : Set P) × Metric.sphere (0 : F) 1) where
  toFun z := (⟨(z.1.1.1, z.1.2), z.2⟩, z.1.1.2)
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) ?_
    · exact continuous_fst.comp (continuous_fst.comp continuous_subtype_val)
    · exact continuous_snd.comp continuous_subtype_val
    · exact continuous_snd.comp (continuous_fst.comp continuous_subtype_val)

omit [ContinuousSMul Circle P] in
/-- The map `Double(P) × S(F) → Double(P × S(F))` is equivariant. -/
theorem sphereDouble_smul (g : Circle) (x : Double (B : Set P) × Metric.sphere (0 : F) 1) :
    sphereDouble B F (g • x) = g • sphereDouble B F x := by
  obtain ⟨⟨⟨x, t⟩, h⟩, z⟩ := x
  rfl

omit [ContinuousSMul Circle P] in
/-- The map `Double(P × S(F)) → Double(P) × S(F)` is equivariant. -/
theorem sphereDoubleInv_smul (g : Circle)
    (x : Double (sphereSub F B : Set (P × Metric.sphere (0 : F) 1))) :
    sphereDoubleInv B F (g • x) = g • sphereDoubleInv B F x := by
  obtain ⟨⟨⟨x, z⟩, t⟩, h⟩ := x
  rfl

omit [ContinuousSMul Circle P] in
variable (P) in
/-- The projection `P × S(F) → P` is equivariant. -/
theorem fst_sphere_smul (g : Circle) (x : P × Metric.sphere (0 : F) 1) :
    (ContinuousMap.fst : C(P × Metric.sphere (0 : F) 1, P)) (g • x) =
      g • (ContinuousMap.fst : C(P × Metric.sphere (0 : F) 1, P)) x := rfl

/-- The cohomology of the two descriptions of the sphere bundle of the double. -/
abbrev sphereSwap (n : ℕ) :
    H M (TopCat.of (orbitRel.Quotient Circle
      (Double (sphereSub F B : Set (P × Metric.sphere (0 : F) 1))))) n →ₗ[K]
    H M (TopCat.of (orbitRel.Quotient Circle (Double (B : Set P) × Metric.sphere (0 : F) 1))) n :=
  pull M (TopCat.ofHom (MilnorJoin.onOrbits (sphereDouble B F) (sphereDouble_smul B F))) n

omit [ContinuousSMul Circle P] in
/-- The comparison of the two descriptions is bijective. -/
theorem bijective_sphereSwap (n : ℕ) : Function.Bijective (sphereSwap M B F n) := by
  let i := pull M (TopCat.ofHom (MilnorJoin.onOrbits (sphereDoubleInv B F)
    (sphereDoubleInv_smul B F))) n
  have hid (Y : TopCat.{0}) (x : H M Y n) : pull M (𝟙 Y) n x = x :=
    ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id (R := ModuleCat.of K K)
      (k := K) (M := M) Y n) x
  refine Function.bijective_iff_has_inverse.2 ⟨i, fun x ↦ ?_, fun x ↦ ?_⟩
  · refine (pull_pull M _ _ n x).trans (Eq.trans ?_ (hid _ x))
    refine congrArg (fun φ ↦ pull M φ n x) (TopCat.ext fun b ↦ ?_)
    induction b using Quotient.inductionOn with | _ b
    rfl
  · refine (pull_pull M _ _ n x).trans (Eq.trans ?_ (hid _ x))
    refine congrArg (fun φ ↦ pull M φ n x) (TopCat.ext fun b ↦ ?_)
    induction b using Quotient.inductionOn with | _ b
    rfl

/-- The projection of pairs `(P ×_{S¹} S(F), B ×_{S¹} S(F)) → (P/S¹, B/S¹)`. -/
abbrev relScalarProj (n : ℕ) :
    R M (pair (orbitSet B)) n →ₗ[K] R M (pair (orbitSet (sphereSub F B))) n :=
  rel M (orbitPairMap (C := sphereSub F B) (B := B) ContinuousMap.fst
    (fst_sphere_smul P F) fun _ h ↦ h) n

variable {F}

/-- The projection of the double after the comparison is the projection of the sphere bundle. -/
theorem sphereSwap_orbitToDouble (n : ℕ) (x : R M (pair (orbitSet B)) n) :
    sphereSwap M B F n (orbitToDouble M (sphereSub F B) n (relScalarProj M B F n x)) =
      pull M (TopCat.ofHom (scalarProj (Double (B : Set P)) F)) n (orbitToDouble M B n x) := by
  refine (congrArg _ (orbitToDouble_rel M ContinuousMap.fst (fst_sphere_smul P F)
    (fun _ h ↦ h) n x)).trans ?_
  rw [sphereSwap, pull_pull]
  refine congrArg (fun φ ↦ pull M φ n _) (TopCat.ext fun b ↦ ?_)
  induction b using Quotient.inductionOn with | _ b
  rfl

omit [ContinuousSMul Circle P] in
/-- The restriction to the bottom copy after the comparison. -/
theorem bottom_sphereSwap (n : ℕ)
    (x : H M (TopCat.of (orbitRel.Quotient Circle
      (Double (sphereSub F B : Set (P × Metric.sphere (0 : F) 1))))) n) :
    pull M (TopCat.ofHom (scalarSphereMap F (bottom (B : Set P)) (bottom_smul B))) n
      (sphereSwap M B F n x) = orbitToBottom M (sphereSub F B) n x := by
  rw [sphereSwap, pull_pull]
  refine congrArg (fun φ ↦ pull M φ n _) (TopCat.ext fun b ↦ ?_)
  induction b using Quotient.inductionOn with | _ b
  rfl

omit [ContinuousSMul Circle P] in
/-- The pullback along the retraction after the comparison. -/
theorem sphereSwap_orbitOfFold (n : ℕ)
    (x : H M (TopCat.of (orbitRel.Quotient Circle (P × Metric.sphere (0 : F) 1))) n) :
    sphereSwap M B F n (orbitOfFold M (sphereSub F B) n x) =
      pull M (TopCat.ofHom (scalarSphereMap F (fold (B : Set P)) (fold_smul B))) n x := by
  rw [sphereSwap, orbitOfFold, pull_pull]
  refine congrArg (fun φ ↦ pull M φ n _) (TopCat.ext fun b ↦ ?_)
  induction b using Quotient.inductionOn with | _ b
  rfl

/-! ### The products with the Euler class -/

variable {r : ℕ} {u : (thomPair F (universalNumeration.scalarBundle F).Fiber).singularCohomology
    (ModuleCat.of K K) K (ModuleCat.of K K) r}

omit [ContinuousSMul Circle P] in
/-- The Euler class of the double is the pullback along the retraction. -/
theorem orbitOfFold_scalarEuler : orbitOfFold (ModuleCat.of K K) B r (scalarEuler u l hl) =
    scalarEuler u (doubleMap l B) (doubleMap_smul l hl B) := by
  refine (pull_pull (ModuleCat.of K K) _ _ r (universalEuler u)).trans ?_
  refine congrArg (fun f ↦ pull (ModuleCat.of K K) f r (universalEuler u)) (TopCat.ext fun b ↦ ?_)
  induction b using Quotient.inductionOn with | _ b
  rfl

/-- The product with the Euler class corresponds to the product in the double. -/
theorem orbitToDouble_classCup (he : Even r) (p m : ℕ) (h : p + r = m) (h' : r + p = m)
    (x : R M (pair (orbitSet B)) p) :
    orbitToDouble M B m (classCup M (orbitSet B) (scalarEuler u l hl) p m h' x) =
      cupRight M (scalarEuler u (doubleMap l B) (doubleMap_smul l hl B)) p m h
        (orbitToDouble M B p x) := by
  rw [cupRight_even_eq M he _ h h', ← orbitOfFold_scalarEuler l hl B]
  refine (congrArg (homotopyPullback (orbitHomeomorph B).toHomotopyEquiv M m)
    (toDouble_cup h' (scalarEuler u l hl) x)).trans ?_
  refine (TopCat.singularCup_naturality (TopCat.ofHom (orbitHomeomorph B).toHomotopyEquiv.toFun) K
    (λ_ (ModuleCat.of K K)).inv (λ_ M).hom r p m h' _ _).symm.trans ?_
  refine congrArg (fun e ↦ (TopCat.of (orbitRel.Quotient Circle (Double (B : Set P)))).singularCup K
    (λ_ (ModuleCat.of K K)).inv (λ_ M).hom r p m h' e (orbitToDouble M B p x)) ?_
  refine (pull_pull (ModuleCat.of K K) _ (TopCat.ofHom (fold (orbitSet B))) r _).trans ?_
  refine congrArg (fun f ↦ pull (ModuleCat.of K K) f r (scalarEuler u l hl))
    (TopCat.ext fun b ↦ ?_)
  induction b using Quotient.inductionOn with | _ b
  rfl

omit [ContinuousSMul Circle P] in
/-- The restriction to the bottom copy commutes with the product with the Euler class. -/
theorem orbitToBottom_cupEuler (p m : ℕ) (h : p + r = m)
    (a : H M (TopCat.of (orbitRel.Quotient Circle (Double (B : Set P)))) p) :
    orbitToBottom M B m
      (cupRight M (scalarEuler u (doubleMap l B) (doubleMap_smul l hl B)) p m h a) =
        cupRight M (scalarEuler u l hl) p m h (orbitToBottom M B p a) := by
  rw [← orbitOfFold_scalarEuler l hl B]
  refine (TopCat.singularCup_naturality (TopCat.ofHom (MilnorJoin.onOrbits
    (bottom (B : Set P)) (bottom_smul B))) K _ _ p r m h a _).symm.trans ?_
  exact congrArg (fun e ↦ cupRight M e p m h (orbitToBottom M B p a))
    (orbitToBottom_orbitOfFold (ModuleCat.of K K) B r (scalarEuler u l hl))

omit [ContinuousSMul Circle P] in
/-- The pullback along the retraction commutes with the product with the Euler class. -/
theorem cupEuler_orbitOfFold (p m : ℕ) (h : p + r = m)
    (a : H M (TopCat.of (orbitRel.Quotient Circle P)) p) :
    cupRight M (scalarEuler u (doubleMap l B) (doubleMap_smul l hl B)) p m h
        (orbitOfFold M B p a) =
      orbitOfFold M B m (cupRight M (scalarEuler u l hl) p m h a) := by
  rw [← orbitOfFold_scalarEuler l hl B]
  exact TopCat.singularCup_naturality (TopCat.ofHom (MilnorJoin.onOrbits
    (fold (B : Set P)) (fold_smul B))) K _ _ p r m h a (scalarEuler u l hl)

/-! ### The exact sequence -/

variable [FiniteDimensional ℂ F] (hr : finrank ℝ F = r) (h2 : 2 ≤ r)
  (hu : GeneratesOnFibers F (universalNumeration.scalarBundle F).Fiber u)

/-- The connecting map of the sphere bundle of the double. -/
def doubleScalarGysin (n p : ℕ) (h : n + 1 = p + r) :
    H M (TopCat.of (orbitRel.Quotient Circle
      (Double (sphereSub F B : Set (P × Metric.sphere (0 : F) 1))))) n →ₗ[K]
      H M (TopCat.of (orbitRel.Quotient Circle (Double (B : Set P)))) p :=
  (doubleNumeration l hl B).scalarGysin (doubleMap l B) (doubleMap_smul l hl B) hr h2 hu M n p h ∘ₗ
    sphereSwap M B F n

/-- The connecting map of the double commutes with the restriction to the bottom copy. -/
theorem orbitToBottom_doubleScalarGysin (N : CircleNumeration P) (n p : ℕ) (h : n + 1 = p + r)
    (y : H M (TopCat.of (orbitRel.Quotient Circle
      (Double (sphereSub F B : Set (P × Metric.sphere (0 : F) 1))))) n) :
    orbitToBottom M B p (doubleScalarGysin M l hl B hr h2 hu n p h y) =
      N.scalarGysin l hl hr h2 hu M n p h (orbitToBottom M (sphereSub F B) n y) := by
  rw [← bottom_sphereSwap]
  exact (scalarGysin_natural N l hl hr h2 hu M (doubleNumeration l hl B) (doubleMap l B)
    (doubleMap_smul l hl B) (bottom (B : Set P)) (bottom_smul B) (fun _ ↦ rfl) n p h _).symm

/-- The connecting map of the double commutes with the pullback along the retraction. -/
theorem doubleScalarGysin_orbitOfFold (N : CircleNumeration P) (n p : ℕ) (h : n + 1 = p + r)
    (y : H M (TopCat.of (orbitRel.Quotient Circle (P × Metric.sphere (0 : F) 1))) n) :
    doubleScalarGysin M l hl B hr h2 hu n p h (orbitOfFold M (sphereSub F B) n y) =
      orbitOfFold M B p (N.scalarGysin l hl hr h2 hu M n p h y) := by
  refine (congrArg ((doubleNumeration l hl B).scalarGysin (doubleMap l B) (doubleMap_smul l hl B)
    hr h2 hu M n p h) (sphereSwap_orbitOfFold M B n y)).trans ?_
  exact scalarGysin_natural (doubleNumeration l hl B) (doubleMap l B) (doubleMap_smul l hl B)
    hr h2 hu M N l hl (fold (B : Set P)) (fold_smul B) (fun _ ↦ rfl) n p h y

/-- The connecting map of the double maps relative classes to relative classes. -/
theorem doubleScalarGysin_mem (n p : ℕ) (h : n + 1 = p + r)
    (y : R M (pair (orbitSet (sphereSub F B))) n) :
    doubleScalarGysin M l hl B hr h2 hu n p h (orbitToDouble M (sphereSub F B) n y) ∈
      LinearMap.range (orbitToDouble M B p) := by
  refine (exact_orbitToDouble M B p _).1 ?_
  rw [orbitToBottom_doubleScalarGysin M l hl B hr h2 hu
    (CircleNumeration.nonempty ⟨l, hl⟩).some, (exact_orbitToDouble M _ n _).2 ⟨y, rfl⟩, map_zero]

/-- **The connecting map** `Hⁿ(P ×_{S¹} S(F), B ×_{S¹} S(F); M) → Hᵖ(P/S¹, B/S¹; M)`,
`n + 1 = p + r`, of the Gysin sequence of a pair. -/
def relScalarGysin (n p : ℕ) (h : n + 1 = p + r) :
    R M (pair (orbitSet (sphereSub F B))) n →ₗ[K] R M (pair (orbitSet B)) p :=
  (LinearEquiv.ofInjective _ (injective_orbitToDouble M B p)).symm.toLinearMap ∘ₗ
    (doubleScalarGysin M l hl B hr h2 hu n p h ∘ₗ
      orbitToDouble M (sphereSub F B) n).codRestrict _
        (doubleScalarGysin_mem M l hl B hr h2 hu n p h)

/-- The connecting map of a pair corresponds to that of the double. -/
theorem orbitToDouble_relScalarGysin (n p : ℕ) (h : n + 1 = p + r)
    (y : R M (pair (orbitSet (sphereSub F B))) n) :
    orbitToDouble M B p (relScalarGysin M l hl B hr h2 hu n p h y) =
      doubleScalarGysin M l hl B hr h2 hu n p h (orbitToDouble M (sphereSub F B) n y) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective _ (injective_orbitToDouble M B p)).apply_symm_apply
    ⟨_, doubleScalarGysin_mem M l hl B hr h2 hu n p h y⟩)

/-- The projection of doubles. -/
abbrev doubleScalarProj (n : ℕ) :
    H M (TopCat.of (orbitRel.Quotient Circle (Double (B : Set P)))) n →ₗ[K]
      H M (TopCat.of (orbitRel.Quotient Circle
        (Double (sphereSub F B : Set (P × Metric.sphere (0 : F) 1))))) n :=
  pull M (TopCat.ofHom (MilnorJoin.onOrbits (doubleOf (C := sphereSub F B) (B := B)
    ContinuousMap.fst fun _ h ↦ h) (doubleOf_smul _ (fst_sphere_smul P F) _))) n

omit [ContinuousSMul Circle P] [FiniteDimensional ℂ F] in
/-- The projection of doubles after the comparison. -/
theorem sphereSwap_doubleScalarProj (n : ℕ)
    (x : H M (TopCat.of (orbitRel.Quotient Circle (Double (B : Set P)))) n) :
    sphereSwap M B F n (doubleScalarProj M B n x) =
      pull M (TopCat.ofHom (scalarProj (Double (B : Set P)) F)) n x := by
  rw [sphereSwap, doubleScalarProj, pull_pull]
  refine congrArg (fun φ ↦ pull M φ n _) (TopCat.ext fun b ↦ ?_)
  induction b using Quotient.inductionOn with | _ b
  rfl

omit [ContinuousSMul Circle P] [FiniteDimensional ℂ F] in
/-- The projection of doubles commutes with the restriction to the bottom copies. -/
theorem orbitToBottom_doubleScalarProj (n : ℕ)
    (x : H M (TopCat.of (orbitRel.Quotient Circle (Double (B : Set P)))) n) :
    orbitToBottom M (sphereSub F B) n (doubleScalarProj M B n x) =
      pull M (TopCat.ofHom (scalarProj P F)) n (orbitToBottom M B n x) := by
  rw [orbitToBottom, doubleScalarProj, pull_pull, orbitToBottom, pull_pull]
  refine congrArg (fun φ ↦ pull M φ n _) (TopCat.ext fun b ↦ ?_)
  induction b using Quotient.inductionOn with | _ b
  rfl

omit [ContinuousSMul Circle P] [FiniteDimensional ℂ F] in
/-- The projection of doubles commutes with the pullbacks along the retractions. -/
theorem doubleScalarProj_orbitOfFold (n : ℕ)
    (x : H M (TopCat.of (orbitRel.Quotient Circle P)) n) :
    doubleScalarProj M B n (orbitOfFold M B n x) =
      orbitOfFold M (sphereSub F B) n (pull M (TopCat.ofHom (scalarProj P F)) n x) := by
  rw [orbitOfFold, doubleScalarProj, pull_pull, orbitOfFold, pull_pull]
  refine congrArg (fun φ ↦ pull M φ n _) (TopCat.ext fun b ↦ ?_)
  induction b using Quotient.inductionOn with | _ b
  rfl

include hr h2 hu in
/-- **Exactness** at `Hᵐ(P/S¹, B/S¹; M)`. -/
theorem exact_relEuler_relScalarProj (he : Even r) (p m : ℕ) (h : r + p = m) : Function.Exact
    (classCup M (orbitSet B) (scalarEuler u l hl) p m h) (relScalarProj M B F m) := by
  have h' : p + r = m := (add_comm p r).trans h
  have hex : Function.Exact (cupRight M (scalarEuler u (doubleMap l B) (doubleMap_smul l hl B))
      p m h') (doubleScalarProj (F := F) M B m) := fun x ↦ by
    rw [← exact_cup_scalarProj (doubleNumeration l hl B) (doubleMap l B) (doubleMap_smul l hl B)
      hr h2 hu M p m h' x, ← sphereSwap_doubleScalarProj, map_eq_zero_iff _
        (bijective_sphereSwap M B F m).1]
  have hk (z : R M (pair (orbitSet B)) m) : orbitToDouble M (sphereSub F B) m
      (relScalarProj M B F m z) = doubleScalarProj M B m (orbitToDouble M B m z) :=
    orbitToDouble_rel M ContinuousMap.fst (fst_sphere_smul P F) (fun _ h ↦ h) m z
  intro x
  constructor
  · intro hx
    have h₀ : doubleScalarProj (F := F) M B m (orbitToDouble M B m x) = 0 := by
      rw [← hk, hx, map_zero]
    obtain ⟨a, ha, hax⟩ := exists_preimage_of_split hex
      (orbitToBottom_cupEuler M l hl B p m h') (cupEuler_orbitOfFold M l hl B p m h')
      (orbitToBottom_orbitOfFold M B p) ((exact_orbitToDouble M B m _).2 ⟨x, rfl⟩) h₀
    obtain ⟨z, rfl⟩ := (exact_orbitToDouble M B p a).1 ha
    exact ⟨z, injective_orbitToDouble M B m
      ((orbitToDouble_classCup M l hl B he p m h' h z).trans hax)⟩
  · rintro ⟨z, rfl⟩
    refine injective_orbitToDouble M (sphereSub F B) m ?_
    rw [map_zero, hk, orbitToDouble_classCup M l hl B he p m h' h]
    exact (hex _).2 ⟨_, rfl⟩

/-- **Exactness** at `Hⁿ(P ×_{S¹} S(F), B ×_{S¹} S(F); M)`. -/
theorem exact_relScalarProj_relScalarGysin (n p : ℕ) (h : n + 1 = p + r) :
    Function.Exact (relScalarProj M B F n) (relScalarGysin M l hl B hr h2 hu n p h) := by
  have hex : Function.Exact (doubleScalarProj (F := F) M B n)
      (doubleScalarGysin M l hl B hr h2 hu n p h) := fun y ↦ by
    refine (exact_scalarProj_scalarGysin (doubleNumeration l hl B) (doubleMap l B)
      (doubleMap_smul l hl B) hr h2 hu M n p h (sphereSwap M B F n y)).trans
        (exists_congr fun x ↦ ?_)
    rw [← sphereSwap_doubleScalarProj]
    exact (bijective_sphereSwap M B F n).1.eq_iff
  have hk (z : R M (pair (orbitSet B)) n) : orbitToDouble M (sphereSub F B) n
      (relScalarProj M B F n z) = doubleScalarProj M B n (orbitToDouble M B n z) :=
    orbitToDouble_rel M ContinuousMap.fst (fst_sphere_smul P F) (fun _ h ↦ h) n z
  intro y
  constructor
  · intro hy
    have h₀ : doubleScalarGysin M l hl B hr h2 hu n p h (orbitToDouble M (sphereSub F B) n y) =
        0 := by
      rw [← orbitToDouble_relScalarGysin, hy, map_zero]
    obtain ⟨a, ha, hay⟩ := exists_preimage_of_split hex
      (orbitToBottom_doubleScalarProj M B n) (doubleScalarProj_orbitOfFold M B n)
      (orbitToBottom_orbitOfFold M B n) ((exact_orbitToDouble M _ n _).2 ⟨y, rfl⟩) h₀
    obtain ⟨z, rfl⟩ := (exact_orbitToDouble M B n a).1 ha
    exact ⟨z, injective_orbitToDouble M (sphereSub F B) n ((hk z).trans hay)⟩
  · rintro ⟨z, rfl⟩
    refine injective_orbitToDouble M B p ?_
    rw [map_zero, orbitToDouble_relScalarGysin, hk]
    exact (hex _).2 ⟨_, rfl⟩

/-- **Exactness** at `Hᵖ(P/S¹, B/S¹; M)`: the image of the connecting map consists of the classes
whose product with the Euler class vanishes. -/
theorem exact_relScalarGysin_relEuler (he : Even r) (n p : ℕ) (h : n + 1 = p + r)
    (h' : r + p = n + 1) : Function.Exact (relScalarGysin M l hl B hr h2 hu n p h)
      (classCup M (orbitSet B) (scalarEuler u l hl) p (n + 1) h') := by
  have N := (CircleNumeration.nonempty (P := P) ⟨l, hl⟩).some
  have hex : Function.Exact (doubleScalarGysin M l hl B hr h2 hu n p h)
      (cupRight M (scalarEuler u (doubleMap l B) (doubleMap_smul l hl B)) p (n + 1) h.symm) :=
    exact_comp_of_surjective (exact_scalarGysin_cup (doubleNumeration l hl B) (doubleMap l B)
      (doubleMap_smul l hl B) hr h2 hu M n p h) (bijective_sphereSwap M B F n).2
  intro x
  constructor
  · intro hx
    have h₀ : cupRight M (scalarEuler u (doubleMap l B) (doubleMap_smul l hl B)) p (n + 1) h.symm
        (orbitToDouble M B p x) = 0 := by
      rw [← orbitToDouble_classCup M l hl B he p (n + 1) h.symm h', hx, map_zero]
    obtain ⟨a, ha, hax⟩ := exists_preimage_of_split hex
      (orbitToBottom_doubleScalarGysin M l hl B hr h2 hu N n p h)
      (doubleScalarGysin_orbitOfFold M l hl B hr h2 hu N n p h)
      (orbitToBottom_orbitOfFold M (sphereSub F B) n) ((exact_orbitToDouble M B p _).2 ⟨x, rfl⟩) h₀
    obtain ⟨z, rfl⟩ := (exact_orbitToDouble M (sphereSub F B) n a).1 ha
    exact ⟨z, injective_orbitToDouble M B p
      ((orbitToDouble_relScalarGysin M l hl B hr h2 hu n p h z).trans hax)⟩
  · rintro ⟨z, rfl⟩
    refine injective_orbitToDouble M B (n + 1) ?_
    rw [map_zero, orbitToDouble_classCup M l hl B he p (n + 1) h.symm h',
      orbitToDouble_relScalarGysin]
    exact (hex _).2 ⟨_, rfl⟩

end CircleNumeration

end TopComb
