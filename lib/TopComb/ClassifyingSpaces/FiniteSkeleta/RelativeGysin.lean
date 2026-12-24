module

public import TopComb.ClassifyingSpaces.FiniteSkeleta.CoefficientGysin
public import TopComb.ClassifyingSpaces.FiniteSkeleta.RelativeDoubling

/-!
# The Gysin sequence of a pair of circle spaces

Let `P` be a principal `S¹`-space with an equivariant map to `ES¹`, let `B ⊆ P` be an invariant
subset and let `M` be a module over a commutative ring `K`. Then there is a long exact sequence

`⋯ → Hᵖ(P/S¹, B/S¹; M) --(c ∪)--> Hᵖ⁺²(P/S¹, B/S¹; M) → Hᵖ⁺²(P, B; M) → Hᵖ⁺¹(P/S¹, B/S¹; M) → ⋯`.

It is the summand of the Gysin sequence of the double of `P` along `B` that vanishes on one of the
two copies of `P`. This is T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.4), for
pairs and for all coefficients.

* `TopComb.RelativeDouble.doubleAction`: the circle action on the double;
* `TopComb.RelativeDouble.orbitHomeomorph`: the orbit space of the double is the double of the orbit
  space;
* `TopComb.CircleNumeration.exists_relativeGysin`: the exact sequence.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set Topology MulAction TauCeti Module
open TopComb.PairLocalization (H R pull rel)

namespace TopComb

namespace RelativeDouble

/-! ### The double of a circle space -/

section Action

variable {G : Type} [Group G] {P : Type} [MulAction G P] (B : SubMulAction G P)

/-- The action of a group on the double of a space along an invariant subset. -/
instance doubleAction : MulAction G (Double (B : Set P)) where
  smul g x := ⟨(g • x.1.1, x.1.2), x.2.imp id (Or.imp id fun h ↦ ⟨B.smul_mem g h.1, h.2⟩)⟩
  one_smul x := Subtype.ext (Prod.ext (one_smul G x.1.1) rfl)
  mul_smul g h x := Subtype.ext (Prod.ext (mul_smul g h x.1.1) rfl)

variable [TopologicalSpace G] [TopologicalSpace P]

/-- The action on the double is continuous. -/
instance continuousSMul_double [ContinuousSMul G P] :
    ContinuousSMul G (Double (B : Set P)) where
  continuous_smul := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_fst.smul
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)

omit [TopologicalSpace G] in
/-- The retraction of the double is equivariant. -/
theorem fold_smul (g : G) (x : Double (B : Set P)) :
    fold (B : Set P) (g • x) = g • fold (B : Set P) x := rfl

omit [TopologicalSpace G] in
/-- The bottom copy is equivariant. -/
theorem bottom_smul (g : G) (x : P) :
    bottom (B : Set P) (g • x) = g • bottom (B : Set P) x := rfl

/-- The image `B/G` of an invariant subset in the orbit space. -/
def orbitSet : Set (orbitRel.Quotient G P) := Quotient.mk (orbitRel G P) '' B

omit [TopologicalSpace G] [TopologicalSpace P] in
/-- An orbit lies in `B/G` if and only if it consists of points of `B`. -/
@[simp] theorem mk_mem_orbitSet {x : P} :
    Quotient.mk (orbitRel G P) x ∈ orbitSet B ↔ x ∈ B := by
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨g, hg⟩ := Quotient.exact h
    have h' : g • x ∈ B := (show g • x = y from hg) ▸ hy
    exact (inv_smul_smul g x) ▸ B.smul_mem g⁻¹ h'
  · exact fun h ↦ ⟨x, h, rfl⟩

omit [TopologicalSpace G] in
/-- The orbit projection as a map of pairs. -/
theorem mapsTo_orbitSet :
    MapsTo (⟨Quotient.mk (orbitRel G P), continuous_quotient_mk'⟩ :
      C(P, orbitRel.Quotient G P)) (B : Set P) (orbitSet B) :=
  fun _ hx ↦ (mk_mem_orbitSet B).2 hx

/-- The map of doubles of the orbit projection. -/
abbrev orbitDouble : C(Double (B : Set P), Double (orbitSet B)) :=
  map ⟨Quotient.mk (orbitRel G P), continuous_quotient_mk'⟩ (mapsTo_orbitSet B)

omit [TopologicalSpace G] in
/-- Two points of the double have the same image exactly if they lie in one orbit. -/
theorem orbitDouble_eq_iff {x y : Double (B : Set P)} :
    orbitDouble B x = orbitDouble B y ↔ ∃ g : G, g • y = x := by
  constructor
  · intro h
    have h₁ := congrArg (fun z ↦ z.1.1) h
    have h₂ : x.1.2 = y.1.2 := congrArg (fun z ↦ z.1.2) h
    obtain ⟨g, hg⟩ := Quotient.exact (s := orbitRel G P) h₁
    exact ⟨g, Subtype.ext (Prod.ext hg h₂.symm)⟩
  · rintro ⟨g, rfl⟩
    exact Subtype.ext (Prod.ext (Quotient.sound ⟨g, rfl⟩) rfl)

omit [TopologicalSpace G] in
/-- The map of doubles of the orbit projection is onto. -/
theorem surjective_orbitDouble : Function.Surjective (orbitDouble B) := by
  rintro ⟨⟨b, s⟩, h⟩
  induction b using Quotient.inductionOn with | _ x
  exact ⟨⟨(x, s), h.imp id (Or.imp id fun h ↦ ⟨(mk_mem_orbitSet B).1 h.1, h.2⟩)⟩, rfl⟩

omit [TopologicalSpace G] in
/-- The map of doubles of the orbit projection is open. -/
theorem isOpenMap_orbitDouble [ContinuousConstSMul G P] : IsOpenMap (orbitDouble B) := by
  have hq : IsOpenMap (Prod.map (Quotient.mk (orbitRel G P)) (id : ℝ → ℝ)) :=
    (isOpenQuotientMap_quotientMk (Γ := G) (T := P)).isOpenMap.prodMap .id
  intro W hW
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hW
  refine isOpen_induced_iff.2 ⟨_, hq O hO, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨x, s⟩, hx, hy⟩
    have h₁ : Quotient.mk (orbitRel G P) x = y.1.1 := congrArg Prod.fst hy
    have h₂ : s = y.1.2 := congrArg Prod.snd hy
    refine ⟨⟨(x, s), ?_⟩, hx, Subtype.ext hy⟩
    refine y.2.imp (h₂.trans ·) (Or.imp (h₂.trans ·) fun h ↦ ⟨?_, h₂ ▸ h.2⟩)
    exact (mk_mem_orbitSet B).1 (h₁ ▸ h.1)
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.1, hx, rfl⟩

/-- **The orbit space of the double** is the double of the orbit space along `B/G`. -/
def orbitHomeomorph [ContinuousConstSMul G P] :
    orbitRel.Quotient G (Double (B : Set P)) ≃ₜ Double (orbitSet B) :=
  (Equiv.ofBijective
    (Quotient.lift (orbitDouble B) fun _ _ h ↦ (orbitDouble_eq_iff B).2 h)
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ h ↦ Quotient.sound ((orbitDouble_eq_iff B).1 h),
      fun v ↦ (surjective_orbitDouble B v).imp' (Quotient.mk _)
        fun _ h ↦ h⟩).toHomeomorphOfContinuousOpen
    ((orbitDouble B).continuous.quotient_lift _)
    (IsOpenMap.of_comp (f := Quotient.mk (orbitRel G (Double (B : Set P))))
      continuous_quotient_mk' Quotient.mk_surjective (isOpenMap_orbitDouble B))

end Action

/-- The product of relative classes with a class `e` of degree two. -/
abbrev relCup {K : Type} [CommRing K] (M : ModuleCat.{0} K) {Z : Type} [TopologicalSpace Z]
    (B : Set Z) (e : H (ModuleCat.of K K) (TopCat.of Z) 2) (p m : ℕ) (h : 2 + p = m) :
    R M (pair B) p →ₗ[K] R M (pair B) m :=
  (pair B).singularCup K (λ_ (ModuleCat.of K K)).inv (λ_ M).hom 2 p m h e

end RelativeDouble

namespace CircleNumeration

open RelativeDouble

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K) {P : Type} [TopologicalSpace P]
  [MulAction Circle P] [ContinuousSMul Circle P]
  (l : C(P, MilnorJoin Circle)) (hl : ∀ (g : Circle) x, l (g • x) = g • l x)
  (B : SubMulAction Circle P)

/-- The map from the relative cohomology of the orbit spaces to the cohomology of the orbit space of
the double. -/
def orbitToDouble (n : ℕ) : R M (pair (orbitSet B)) n →ₗ[K]
    H M (TopCat.of (orbitRel.Quotient Circle (Double (B : Set P)))) n :=
  (homotopyPullback (orbitHomeomorph B).toHomotopyEquiv M n).toLinearMap ∘ₗ
    toDouble M (orbitSet B) n

/-- The restriction of a class of the orbit space of the double to the bottom copy. -/
abbrev orbitToBottom (n : ℕ) :
    H M (TopCat.of (orbitRel.Quotient Circle (Double (B : Set P)))) n →ₗ[K]
      H M (TopCat.of (orbitRel.Quotient Circle P)) n :=
  pull M (TopCat.ofHom (MilnorJoin.onOrbits (bottom (B : Set P)) (bottom_smul B))) n

/-- The pullback along the retraction of the orbit space of the double. -/
abbrev orbitOfFold (n : ℕ) : H M (TopCat.of (orbitRel.Quotient Circle P)) n →ₗ[K]
    H M (TopCat.of (orbitRel.Quotient Circle (Double (B : Set P)))) n :=
  pull M (TopCat.ofHom (MilnorJoin.onOrbits (fold (B : Set P)) (fold_smul B))) n

/-- The relative cohomology of the orbit spaces embeds in the cohomology of the orbit space of the
double. -/
theorem injective_orbitToDouble (n : ℕ) : Function.Injective (orbitToDouble M B n) :=
  (homotopyPullback (orbitHomeomorph B).toHomotopyEquiv M n).injective.comp
    (injective_toDouble M (orbitSet B) n)

/-- The restriction to the bottom copy, on classes of the double of the orbit space. -/
theorem orbitToBottom_homotopyPullback (n : ℕ) (x : H M (TopCat.of (Double (orbitSet B))) n) :
    orbitToBottom M B n (homotopyPullback (orbitHomeomorph B).toHomotopyEquiv M n x) =
      toBottom M (orbitSet B) n x := by
  refine (pull_pull M _ (TopCat.ofHom (orbitHomeomorph B).toHomotopyEquiv.toFun) n x).trans ?_
  refine congrArg (fun f ↦ pull M f n x) (TopCat.ext fun b ↦ ?_)
  induction b using Quotient.inductionOn with | _ b
  rfl

/-- The image of the relative cohomology of the orbit spaces consists of the classes that vanish on
the bottom copy. -/
theorem exact_orbitToDouble (n : ℕ) :
    Function.Exact (orbitToDouble M B n) (orbitToBottom M B n) := by
  intro y
  obtain ⟨x, rfl⟩ := (homotopyPullback (orbitHomeomorph B).toHomotopyEquiv M n).surjective y
  rw [orbitToBottom_homotopyPullback]
  refine (exact_toDouble M (orbitSet B) n x).trans (exists_congr fun z ↦ ?_)
  exact ((homotopyPullback (orbitHomeomorph B).toHomotopyEquiv M n).injective.eq_iff
    (a := toDouble M (orbitSet B) n z)).symm

omit [ContinuousSMul Circle P] in
/-- The retraction splits the restriction to the bottom copy. -/
theorem orbitToBottom_orbitOfFold (n : ℕ)
    (x : H M (TopCat.of (orbitRel.Quotient Circle P)) n) :
    orbitToBottom M B n (orbitOfFold M B n x) = x := by
  refine (pull_pull M _ _ n x).trans ?_
  have h : TopCat.ofHom (MilnorJoin.onOrbits (bottom (B : Set P)) (bottom_smul B)) ≫
      TopCat.ofHom (MilnorJoin.onOrbits (fold (B : Set P)) (fold_smul B)) = 𝟙 _ := by
    refine TopCat.ext fun b ↦ ?_
    induction b using Quotient.inductionOn with | _ b
    rfl
  rw [h]
  exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id (R := ModuleCat.of K K)
    (k := K) (M := M) _ n) x

/-- The map of the double to `ES¹`. -/
abbrev doubleMap : C(Double (B : Set P), MilnorJoin Circle) := l.comp (fold (B : Set P))

include hl in
omit [ContinuousSMul Circle P] in
/-- The map of the double to `ES¹` is equivariant. -/
theorem doubleMap_smul (g : Circle) (x : Double (B : Set P)) :
    doubleMap l B (g • x) = g • doubleMap l B x := hl g _

omit [ContinuousSMul Circle P] in
/-- The class `c` of the double is the pullback of the class `c` along the retraction. -/
theorem orbitOfFold_chern : orbitOfFold (ModuleCat.of K K) B 2 (chern K l hl) =
    chern K (doubleMap l B) (doubleMap_smul l hl B) := by
  refine (pull_pull (ModuleCat.of K K) _ _ 2 (circleChern K)).trans ?_
  refine congrArg (fun f ↦ pull (ModuleCat.of K K) f 2 (circleChern K)) (TopCat.ext fun b ↦ ?_)
  induction b using Quotient.inductionOn with | _ b
  rfl

/-- The product with the class `c` corresponds to the product in the double. -/
theorem orbitToDouble_relCup (p m : ℕ) (h : p + 2 = m) (h' : 2 + p = m)
    (x : R M (pair (orbitSet B)) p) :
    orbitToDouble M B m (relCup M (orbitSet B) (chern K l hl) p m h' x) =
      cupRight M (chern K (doubleMap l B) (doubleMap_smul l hl B)) p m h
        (orbitToDouble M B p x) := by
  rw [cupRight_two_eq M _ h h', ← orbitOfFold_chern l hl B]
  refine (congrArg (homotopyPullback (orbitHomeomorph B).toHomotopyEquiv M m)
    (toDouble_cup h' (chern K l hl) x)).trans ?_
  refine (TopCat.singularCup_naturality (TopCat.ofHom (orbitHomeomorph B).toHomotopyEquiv.toFun) K
    (λ_ (ModuleCat.of K K)).inv (λ_ M).hom 2 p m h' _ _).symm.trans ?_
  refine congrArg (fun e ↦ (TopCat.of (orbitRel.Quotient Circle (Double (B : Set P)))).singularCup K
    (λ_ (ModuleCat.of K K)).inv (λ_ M).hom 2 p m h' e (orbitToDouble M B p x)) ?_
  refine (pull_pull (ModuleCat.of K K) _ (TopCat.ofHom (fold (orbitSet B))) 2 _).trans ?_
  refine congrArg (fun f ↦ pull (ModuleCat.of K K) f 2 (chern K l hl)) (TopCat.ext fun b ↦ ?_)
  induction b using Quotient.inductionOn with | _ b
  rfl

/-- The orbit projection as a map of pairs `(P, B) → (P/S¹, B/S¹)`. -/
abbrev relProj (n : ℕ) : R M (pair (orbitSet B)) n →ₗ[K] R M (pair (B : Set P)) n :=
  rel M (pairMap ⟨Quotient.mk (orbitRel Circle P), continuous_quotient_mk'⟩ (mapsTo_orbitSet B)) n

/-- The pullback along the orbit projection corresponds to that of the double. -/
theorem moduleProj_orbitToDouble (n : ℕ) (x : R M (pair (orbitSet B)) n) :
    moduleProj M (Double (B : Set P)) n (orbitToDouble M B n x) =
      toDouble M (B : Set P) n (relProj M B n x) := by
  rw [relProj, toDouble_rel]
  exact pull_pull M _ (TopCat.ofHom (orbitHomeomorph B).toHomotopyEquiv.toFun) n _


omit [ContinuousSMul Circle P] in
/-- The restriction to the bottom copy commutes with the pullback along the orbit projection. -/
theorem toBottom_moduleProj (n : ℕ)
    (x : H M (TopCat.of (orbitRel.Quotient Circle (Double (B : Set P)))) n) :
    toBottom M (B : Set P) n (moduleProj M (Double (B : Set P)) n x) =
      moduleProj M P n (orbitToBottom M B n x) := by
  rw [toBottom, moduleProj, pull_pull, moduleProj, orbitToBottom, pull_pull]
  rfl

omit [ContinuousSMul Circle P] in
/-- The retraction commutes with the pullback along the orbit projection. -/
theorem moduleProj_orbitOfFold (n : ℕ) (x : H M (TopCat.of (orbitRel.Quotient Circle P)) n) :
    moduleProj M (Double (B : Set P)) n (orbitOfFold M B n x) =
      ofFold M (B : Set P) n (moduleProj M P n x) := by
  refine (pull_pull M _ _ n x).trans (Eq.trans ?_ (pull_pull M (TopCat.ofHom (fold (B : Set P)))
    (TopCat.ofHom ⟨proj (P := P), continuous_quotient_mk'⟩) n x).symm)
  rfl

omit [ContinuousSMul Circle P] in
/-- The restriction to the bottom copy commutes with the product with `c`. -/
theorem orbitToBottom_cupRight (p m : ℕ) (h : p + 2 = m)
    (a : H M (TopCat.of (orbitRel.Quotient Circle (Double (B : Set P)))) p) :
    orbitToBottom M B m
      (cupRight M (chern K (doubleMap l B) (doubleMap_smul l hl B)) p m h a) =
        cupRight M (chern K l hl) p m h (orbitToBottom M B p a) := by
  rw [← orbitOfFold_chern l hl B]
  refine (TopCat.singularCup_naturality (TopCat.ofHom (MilnorJoin.onOrbits
    (bottom (B : Set P)) (bottom_smul B))) K _ _ p 2 m h a _).symm.trans ?_
  exact congrArg (fun e ↦ cupRight M e p m h (orbitToBottom M B p a))
    (orbitToBottom_orbitOfFold (ModuleCat.of K K) B 2 (chern K l hl))

omit [ContinuousSMul Circle P] in
/-- The pullback along the retraction commutes with the product with `c`. -/
theorem cupRight_orbitOfFold (p m : ℕ) (h : p + 2 = m)
    (a : H M (TopCat.of (orbitRel.Quotient Circle P)) p) :
    cupRight M (chern K (doubleMap l B) (doubleMap_smul l hl B)) p m h (orbitOfFold M B p a) =
      orbitOfFold M B m (cupRight M (chern K l hl) p m h a) := by
  rw [← orbitOfFold_chern l hl B]
  exact TopCat.singularCup_naturality (TopCat.ofHom (MilnorJoin.onOrbits
    (fold (B : Set P)) (fold_smul B))) K _ _ p 2 m h a (chern K l hl)

/-! ### The exact sequence -/

/-- A numeration of the double. -/
def doubleNumeration : CircleNumeration (Double (B : Set P)) :=
  (CircleNumeration.nonempty ⟨doubleMap l B, doubleMap_smul l hl B⟩).some

/-- The connecting map of the Gysin sequence of the double. -/
abbrev doubleGysin (n p : ℕ) (h : n + 1 = p + 2) :
    H M (TopCat.of (Double (B : Set P))) n →ₗ[K]
      H M (TopCat.of (orbitRel.Quotient Circle (Double (B : Set P)))) p :=
  moduleGysin M (doubleNumeration l hl B) (doubleMap l B) (doubleMap_smul l hl B) n p h

/-- The connecting map of the double commutes with the restriction to the bottom copy. -/
theorem orbitToBottom_doubleGysin (N : CircleNumeration P) (n p : ℕ) (h : n + 1 = p + 2)
    (y : H M (TopCat.of (Double (B : Set P))) n) :
    orbitToBottom M B p (doubleGysin M l hl B n p h y) =
      moduleGysin M N l hl n p h (toBottom M (B : Set P) n y) :=
  (moduleGysin_natural M N l hl (doubleNumeration l hl B) (doubleMap l B) (doubleMap_smul l hl B)
    (bottom (B : Set P)) (bottom_smul B) (fun _ ↦ rfl) n p h y).symm

/-- The connecting map of the double commutes with the pullback along the retraction. -/
theorem doubleGysin_ofFold (N : CircleNumeration P) (n p : ℕ) (h : n + 1 = p + 2)
    (y : H M (TopCat.of P) n) :
    doubleGysin M l hl B n p h (ofFold M (B : Set P) n y) =
      orbitOfFold M B p (moduleGysin M N l hl n p h y) :=
  moduleGysin_natural M (doubleNumeration l hl B) (doubleMap l B) (doubleMap_smul l hl B) N l hl
    (fold (B : Set P)) (fold_smul B) (fun _ ↦ rfl) n p h y

/-- The connecting map of the double maps relative classes to relative classes. -/
theorem doubleGysin_mem (n p : ℕ) (h : n + 1 = p + 2) (y : R M (pair (B : Set P)) n) :
    doubleGysin M l hl B n p h (toDouble M (B : Set P) n y) ∈
      LinearMap.range (orbitToDouble M B p) := by
  refine (exact_orbitToDouble M B p _).1 ?_
  rw [orbitToBottom_doubleGysin M l hl B (CircleNumeration.nonempty ⟨l, hl⟩).some,
    toBottom_toDouble, map_zero]

/-- **The connecting map** `Hⁿ(P, B; M) → Hᵖ(P/S¹, B/S¹; M)`, `n + 1 = p + 2`, of the Gysin sequence
of a pair. -/
def relativeGysin (n p : ℕ) (h : n + 1 = p + 2) :
    R M (pair (B : Set P)) n →ₗ[K] R M (pair (orbitSet B)) p :=
  (LinearEquiv.ofInjective _ (injective_orbitToDouble M B p)).symm.toLinearMap ∘ₗ
    (doubleGysin M l hl B n p h ∘ₗ toDouble M (B : Set P) n).codRestrict _
      (doubleGysin_mem M l hl B n p h)

/-- The connecting map of a pair corresponds to that of the double. -/
theorem orbitToDouble_relativeGysin (n p : ℕ) (h : n + 1 = p + 2)
    (y : R M (pair (B : Set P)) n) :
    orbitToDouble M B p (relativeGysin M l hl B n p h y) =
      doubleGysin M l hl B n p h (toDouble M (B : Set P) n y) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective _
    (injective_orbitToDouble M B p)).apply_symm_apply ⟨_, doubleGysin_mem M l hl B n p h y⟩)

/-- **Exactness of the Gysin sequence of a pair** at `Hᵐ(P/S¹, B/S¹; M)` (T. tom Dieck,
*Transformation Groups*, III.(4.4), p. 197). -/
theorem exact_relCup_relProj (p m : ℕ) (h : 2 + p = m) : Function.Exact
    (relCup M (orbitSet B) (chern K l hl) p m h) (relProj M B m) := by
  have h' : p + 2 = m := (add_comm p 2).trans h
  have hex := exact_cup_moduleProj M (doubleNumeration l hl B) (doubleMap l B)
    (doubleMap_smul l hl B) p m h'
  intro x
  constructor
  · intro hx
    have h₀ : moduleProj M (Double (B : Set P)) m (orbitToDouble M B m x) = 0 := by
      rw [moduleProj_orbitToDouble, hx, map_zero]
    obtain ⟨a, ha, hax⟩ := exists_preimage_of_split hex
      (orbitToBottom_cupRight M l hl B p m h') (cupRight_orbitOfFold M l hl B p m h')
      (orbitToBottom_orbitOfFold M B p) ((exact_orbitToDouble M B m _).2 ⟨x, rfl⟩) h₀
    obtain ⟨z, rfl⟩ := (exact_orbitToDouble M B p a).1 ha
    exact ⟨z, injective_orbitToDouble M B m
      ((orbitToDouble_relCup M l hl B p m h' h z).trans hax)⟩
  · rintro ⟨z, rfl⟩
    refine injective_toDouble M (B : Set P) m ?_
    rw [map_zero, ← moduleProj_orbitToDouble, orbitToDouble_relCup M l hl B p m h' h]
    exact (hex _).2 ⟨_, rfl⟩

/-- **Exactness of the Gysin sequence of a pair** at `Hⁿ(P, B; M)`. -/
theorem exact_relProj_relativeGysin (n p : ℕ) (h : n + 1 = p + 2) :
    Function.Exact (relProj M B n) (relativeGysin M l hl B n p h) := by
  have hex := exact_moduleProj_moduleGysin M (doubleNumeration l hl B) (doubleMap l B)
    (doubleMap_smul l hl B) n p h
  intro y
  constructor
  · intro hy
    have h₀ : doubleGysin M l hl B n p h (toDouble M (B : Set P) n y) = 0 := by
      rw [← orbitToDouble_relativeGysin, hy, map_zero]
    obtain ⟨a, ha, hay⟩ := exists_preimage_of_split hex
      (toBottom_moduleProj M B n) (moduleProj_orbitOfFold M B n)
      (orbitToBottom_orbitOfFold M B n) (toBottom_toDouble M (B : Set P) n y) h₀
    obtain ⟨z, rfl⟩ := (exact_orbitToDouble M B n a).1 ha
    exact ⟨z, injective_toDouble M (B : Set P) n
      ((moduleProj_orbitToDouble M B n z).symm.trans hay)⟩
  · rintro ⟨z, rfl⟩
    refine injective_orbitToDouble M B p ?_
    rw [map_zero, orbitToDouble_relativeGysin, ← moduleProj_orbitToDouble]
    exact (hex _).2 ⟨_, rfl⟩

/-- **Exactness of the Gysin sequence of a pair** at `Hᵖ(P/S¹, B/S¹; M)`: the image of the connecting
map consists of the classes whose product with `c` vanishes. -/
theorem exact_relativeGysin_relCup (n p : ℕ) (h : n + 1 = p + 2) (h' : 2 + p = n + 1) :
    Function.Exact (relativeGysin M l hl B n p h)
      (relCup M (orbitSet B) (chern K l hl) p (n + 1) h') := by
  have hex := exact_moduleGysin_cup M (doubleNumeration l hl B) (doubleMap l B)
    (doubleMap_smul l hl B) n p h
  have N := (CircleNumeration.nonempty (P := P) ⟨l, hl⟩).some
  intro x
  constructor
  · intro hx
    have h₀ : cupRight M (chern K (doubleMap l B) (doubleMap_smul l hl B)) p (n + 1) h.symm
        (orbitToDouble M B p x) = 0 := by
      rw [← orbitToDouble_relCup M l hl B p (n + 1) h.symm h', hx, map_zero]
    obtain ⟨a, ha, hax⟩ := exists_preimage_of_split hex
      (orbitToBottom_doubleGysin M l hl B N n p h) (doubleGysin_ofFold M l hl B N n p h)
      (toBottom_ofFold M (B : Set P) n) ((exact_orbitToDouble M B p _).2 ⟨x, rfl⟩) h₀
    obtain ⟨z, rfl⟩ := (exact_toDouble M (B : Set P) n a).1 ha
    exact ⟨z, injective_orbitToDouble M B p
      ((orbitToDouble_relativeGysin M l hl B n p h z).trans hax)⟩
  · rintro ⟨z, rfl⟩
    refine injective_orbitToDouble M B (n + 1) ?_
    rw [map_zero, orbitToDouble_relCup M l hl B p (n + 1) h.symm h',
      orbitToDouble_relativeGysin]
    exact (hex _).2 ⟨_, rfl⟩

include l hl in
/-- The pullback `Hⁿ(P/S¹, B/S¹; M) → Hⁿ(P, B; M)` is injective in degrees zero and one. -/
theorem injective_relProj {n : ℕ} (hn : n < 2) : Function.Injective (relProj M B n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ injective_orbitToDouble M B n ?_
  refine injective_moduleProj M (doubleNumeration l hl B) hn ?_
  rw [moduleProj_orbitToDouble, hx, map_zero, map_zero, map_zero]

end CircleNumeration

end TopComb
