module

public import TopComb.ChernClasses.CompletionClass

/-!
# The Thom class of a complex vector bundle

Let `E` be a complex vector bundle of rank `r` over an arbitrary space `X`, given as a family of
projections, and `K` a commutative ring.

* `HasRank.thomClass`: the Thom class `u_E ∈ H^{2r}(E, E − 0; K)`, the restriction of the relative
  class over `C_E(x)` of the projective completion along `v ↦ [v : 1]`;
* `HasRank.bijective_thom`: **the Thom isomorphism** `H*(X; K) → H*(E, E − 0; K)`,
  `a ↦ π^*a ⌣ u_E`, over an arbitrary base;
* `HasRank.zeroSection_thomClass`: **the restriction of the Thom class to the zero section is the
  top Chern class** `c_r(E)`;
* `FiberMap.thomMap_thomClass`: **naturality** for maps of bundles that are isomorphisms on the
  fibres;
* `HasRank.bijective_smul_fibre`: the restriction of `u_E` to a fibre `(E_x, E_x − 0)` generates
  the free `K`-module `H^{2r}(E_x, E_x − 0; K)`;
* `HasRank.eq_zero_of_fibres`, `HasRank.eq_zero_of_maps`: a class of
  `H^{2r}(E, E − 0; K)` whose restrictions to the fibres vanish is zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology Module Set TauCeti Polynomial
open scoped ComplexInnerProductSpace

namespace TopComb

section Pairs

open PairCohomology

variable {K : Type} [CommRing K] {P Q : TopPair.{0}} {Y : TopCat.{0}}

/-- Two maps of pairs with the same map of the ambient spaces are equal. -/
theorem pair_hom_ext {f g : P ⟶ Q} (h : ∀ x, TopPair.Hom.fst f x = TopPair.Hom.fst g x) :
    f = g := TopPair.hom_ext_of_fst _ (TopCat.ext h)

/-- The map of the total cohomology of a map of pairs is bijective if it is an isomorphism in every
degree. -/
theorem bijective_pairMap (f : Q ⟶ P) (hf : ∀ n, IsIso (TopPair.singularCohomologyMap
    (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) f n)) :
    Function.Bijective (PairCohomology.map (K := K) f) := by
  have hb (n) : Function.Bijective (PairLocalization.rel (ModuleCat.of K K) f n) :=
    (ConcreteCategory.isIso_iff_bijective _).1 (hf n)
  have happ (x : Total K P) (n : ℕ) :
      PairCohomology.map f x n = PairLocalization.rel (ModuleCat.of K K) f n (x n) := by
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
    | of m a =>
      change PairCohomology.map f (PairCohomology.of m a) n = _
      rw [PairCohomology.map_of]
      by_cases h : m = n
      · subst h
        exact (DirectSum.of_eq_same _ _).trans (congrArg _ (DirectSum.of_eq_same _ _).symm)
      · refine (DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)).trans ?_
        rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero]
    | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add]
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ DFinsupp.ext fun n ↦ (hb n).1 ?_
    exact ((happ x n).symm.trans (congrArg (fun y : Total K Q ↦ y n) hx)).trans (map_zero _).symm
  · intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | of n b =>
      obtain ⟨a, rfl⟩ := (hb n).2 b
      exact ⟨PairCohomology.of n a, PairCohomology.map_of f n a⟩
    | add y z hy hz =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨b, rfl⟩ := hz
      exact ⟨a + b, map_add _ _ _⟩

/-- The components of a product with a homogeneous relative class. -/
theorem baseAct_of_apply (g : P.fst ⟶ Y) {p q n : ℕ} (h : p + q = n) (a : CohomologyRing K Y)
    (w : PairCohomology.Group K P q) : baseAct g a (PairCohomology.of q w) n =
      PairCohomology.cup h (cohomologyMap g p (a p)) w := by
  induction a using DirectSum.induction_on with
  | zero =>
    rw [baseAct_apply, map_zero, zero_smul, DirectSum.zero_apply, DirectSum.zero_apply, map_zero,
      map_zero, LinearMap.zero_apply]
  | add a b ha hb =>
    rw [add_baseAct, DirectSum.add_apply, ha, hb, DirectSum.add_apply, map_add, map_add,
      LinearMap.add_apply]
  | of m a =>
    change (cohomologyRingMap g (cohomologyOf m a) • PairCohomology.of q w) n =
      PairCohomology.cup h (cohomologyMap g p (cohomologyOf m a p)) w
    rw [cohomologyRingMap_of, PairCohomology.cohomologyOf_smul_of (n := m + q) rfl]
    by_cases hm : p = m
    · subst hm
      subst h
      rw [cohomologyOf_apply_same]
      exact DirectSum.of_eq_same _ _
    · rw [cohomologyOf_apply_of_ne hm, map_zero, map_zero, LinearMap.zero_apply]
      exact DirectSum.of_eq_of_ne _ _ _ (by omega)

theorem zero_baseAct (g : P.fst ⟶ Y) (w : Total K P) : baseAct g 0 w = 0 := by
  rw [baseAct_apply, map_zero, zero_smul]

theorem baseAct_of (g : P.fst ⟶ Y) {p q n : ℕ} (h : p + q = n) (a : CohomologyGroup K Y p)
    (w : PairCohomology.Group K P q) : baseAct g (cohomologyOf p a) (PairCohomology.of q w) =
      PairCohomology.of n (PairCohomology.cup h (cohomologyMap g p a) w) := by
  rw [baseAct_apply, cohomologyRingMap_of, PairCohomology.cohomologyOf_smul_of h]

end Pairs

namespace ComplexProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {E : ComplexProjectionBundle X V} {r : ℕ} (hr : E.HasRank r)
  (K : Type) [CommRing K]

/-! ### Forgetting the supports -/

variable (E) in
/-- The map `Hⁿ(P(E ⊕ ℂ), U; K) → Hⁿ(P(E ⊕ ℂ); K)`. -/
def completionForgetDegree (n : ℕ) : PairCohomology.Group K E.completionPair n →ₗ[K]
    CohomologyGroup K (TopCat.of E.plus.Projective) n :=
  PairLocalization.forget (ModuleCat.of K K) E.completionPair n

variable (E) in
/-- The map `Hⁿ(E, E − 0; K) → Hⁿ(E; K)`. -/
def thomForget (n : ℕ) : PairCohomology.Group K E.thomPair n →ₗ[K]
    CohomologyGroup K (TopCat.of E.Tot) n :=
  PairLocalization.forget (ModuleCat.of K K) E.thomPair n

/-! ### The Thom class and the Thom isomorphism -/

/-- **The Thom class** `u_E ∈ H^{2r}(E, E − 0; K)` of a complex vector bundle of rank `r`. -/
def HasRank.thomClass : PairCohomology.Group K E.thomPair (2 * r) :=
  PairLocalization.rel (ModuleCat.of K K) E.affinePairMap (2 * r) (hr.completionClass K)

variable (E) in
/-- The projection of the total space onto the base, on the Thom pair. -/
def thomBase : E.thomPair.fst ⟶ TopCat.of X := TopCat.ofHom E.totBase

omit [FiniteDimensional ℂ V] in
theorem affine_comp_base : TopPair.Hom.fst E.affinePairMap ≫ E.completionBase = E.thomBase :=
  TopCat.ext fun z ↦ toBase_lineOf _ _ (mem_plus z.vec_mem 1) (toLp_ne_zero_of_right _ one_ne_zero)

/-- **The Thom isomorphism** over an arbitrary base: `H*(X; K) → H*(E, E − 0; K)`,
`a ↦ π^*a ⌣ u_E`, is bijective. -/
theorem HasRank.bijective_thom : Function.Bijective fun a : CohomologyRing K (TopCat.of X) ↦
    baseAct E.thomBase a (PairCohomology.of (2 * r) (hr.thomClass K)) := by
  have h := (bijective_pairMap (K := K) E.affinePairMap (E.isIso_affinePairMap K)).comp
    (hr.bijective_smul_completionClass K)
  refine (congrArg Function.Bijective (funext fun a ↦ ?_)).mp h
  rw [Function.comp_apply, map_baseAct, PairCohomology.map_of, affine_comp_base]
  rfl

/-- **The Thom isomorphism** `H^p(X; K) → H^{p+2r}(E, E − 0; K)` in a single degree. -/
theorem HasRank.bijective_thom_degree {p n : ℕ} (h : p + 2 * r = n) :
    Function.Bijective fun a : CohomologyGroup K (TopCat.of X) p ↦
      PairCohomology.cup h (cohomologyMap E.thomBase p a) (hr.thomClass K) := by
  constructor
  · refine (injective_iff_map_eq_zero ((PairCohomology.cup (P := E.thomPair) h).flip
      (hr.thomClass K) ∘ₗ cohomologyMap E.thomBase p)).2 fun a ha ↦ ?_
    refine DirectSum.of_injective p (Eq.trans ((hr.bijective_thom K).1 (a₁ := cohomologyOf p a)
      (a₂ := 0) ?_) (map_zero _).symm)
    refine (baseAct_of E.thomBase h a _).trans ?_
    refine (congrArg (PairCohomology.of n) ha).trans ?_
    exact (map_zero _).trans (zero_baseAct _ _).symm
  · intro x
    obtain ⟨a, ha⟩ := (hr.bijective_thom K).2 (PairCohomology.of n x)
    refine ⟨a p, (baseAct_of_apply E.thomBase h a _).symm.trans ?_⟩
    exact (congrArg (fun y : PairCohomology.Total K _ ↦ y n) ha).trans (DirectSum.of_eq_same _ _)

/-! ### Naturality -/

section Naturality

variable {Y W : Type} [TopologicalSpace Y] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {E' : ComplexProjectionBundle Y W} {g : C(X, Y)} (φ : FiberMap g E E')

/-- The map of the total spaces. -/
def FiberMap.totMap : C(E.Tot, E'.Tot) :=
  ⟨fun z ↦ .of (g z.pt) (φ.op z.pt z.vec) (φ.mem _ _ z.vec_mem), Tot.continuous_iff.2
    ⟨g.continuous.comp Tot.continuous_pt,
      (φ.op.continuous.comp Tot.continuous_pt).clm_apply Tot.continuous_vec⟩⟩

/-- **The map of the Thom pairs** `(E, E − 0) → (E', E' − 0)` of a fibrewise injective map. -/
def FiberMap.thomMap : E.thomPair ⟶ E'.thomPair :=
  pairHom φ.totMap fun a ↦ ⟨⟨φ.totMap a.1, fun h ↦ a.2 (φ.inj _ _ a.1.vec_mem h)⟩, rfl⟩

/-- The sum of a fibrewise injective map with the identity of the trivial line bundle. -/
def FiberMap.plusMap : FiberMap g E.plus E'.plus :=
  φ.sum ⟨.const X (.id ℂ ℂ), fun _ _ _ ↦ (mem_fiber _).2 rfl, fun _ _ _ h ↦ h⟩

omit [FiniteDimensional ℂ V] in
theorem FiberMap.plusMap_mem (y : E.plus.Projective) (hy : y ∈ E.apexCompl) :
    φ.plusMap.projMap y ∈ E'.apexCompl := by
  obtain ⟨z, hz, rfl⟩ := hy
  rw [line_eq_lineOf, FiberMap.projMap_lineOf]
  refine (lineOf_mem_apexCompl _ _).2 fun h ↦ hz ?_
  exact φ.inj z.pt z.vec.fst (E.mem_fiber_sum.1 z.vec_mem).1 h

/-- The map of the pairs `(P(E ⊕ ℂ), U)`. -/
def FiberMap.completionMap : E.completionPair ⟶ E'.completionPair :=
  pairHom φ.plusMap.projMap fun a ↦ ⟨⟨_, φ.plusMap_mem a.1 a.2⟩, rfl⟩

omit [FiniteDimensional ℂ V] in
theorem FiberMap.affine_comp_completionMap :
    E.affinePairMap ≫ φ.completionMap = φ.thomMap ≫ E'.affinePairMap :=
  pair_hom_ext fun z ↦ φ.plusMap.projMap_lineOf _ _ (mem_plus z.vec_mem 1)
    (toLp_ne_zero_of_right _ one_ne_zero)

variable [FiniteDimensional ℂ W] (hr' : E'.HasRank r)

theorem FiberMap.evenMap_completionTheta : evenMap (TopCat.ofHom φ.plusMap.projMap)
    (hr'.completionTheta K) = hr.completionTheta K := by
  rw [HasRank.completionTheta, HasRank.completionTheta, φ.chernPoly_eq K hr hr', eval₂_map]
  refine (hom_eval₂ _ _ (evenMap (TopCat.ofHom φ.plusMap.projMap)).toRingHom _).trans ?_
  exact congrArg₂ (fun f x ↦ eval₂ f x (hr'.chernPoly K)) (RingHom.ext fun a ↦
    φ.plusMap.evenMap_evenBase K a) (φ.plusMap.evenMap_evenTaut K)

theorem FiberMap.completionMap_completionClass :
    PairLocalization.rel (ModuleCat.of K K) φ.completionMap (2 * r) (hr'.completionClass K) =
      hr.completionClass K := by
  refine DirectSum.of_injective (2 * r) (hr.injective_forget_completionPair K ?_)
  refine Eq.trans ?_ (hr.forget_completionClass K).symm
  refine (congrArg (E.completionForget K) (PairCohomology.map_of φ.completionMap _ _).symm).trans ?_
  refine (PairCohomology.forget_map φ.completionMap _).trans ?_
  refine (congrArg _ (hr'.forget_completionClass K)).trans ?_
  exact congrArg EvenCohomology.val (φ.evenMap_completionTheta hr K hr')

/-- **Naturality of the Thom class** for a map of bundles that is an isomorphism on the fibres. -/
theorem FiberMap.thomMap_thomClass : PairLocalization.rel (ModuleCat.of K K) φ.thomMap (2 * r)
    (hr'.thomClass K) = hr.thomClass K := by
  rw [HasRank.thomClass, HasRank.thomClass, ← φ.completionMap_completionClass hr K hr']
  have h (x) := ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_comp
    (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) φ.thomMap E'.affinePairMap (2 * r)) x
  have h' (x) := ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_comp
    (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) E.affinePairMap φ.completionMap
      (2 * r)) x
  rw [φ.affine_comp_completionMap] at h'
  exact (h _).symm.trans (h' _)

end Naturality

/-! ### The zero section -/

variable (E) in
/-- The pullback of the class `x` to the sphere bundle vanishes. -/
theorem cohomologyMap_line_taut : cohomologyMap (TopCat.ofHom E.line) 2 (E.taut K) = 0 := by
  have : ContractibleSpace (MilnorJoin Circle) := Lashof.contractible Circle
  have h : TopCat.ofHom E.line ≫ TopCat.ofHom (E.isOrbitMap_line.classify E.toJoin E.toJoin_smul) =
      TopCat.ofHom E.toJoin ≫ TopCat.ofHom ⟨Quotient.mk (MulAction.orbitRel Circle
        (MilnorJoin Circle)), continuous_quotient_mk'⟩ :=
    TopCat.ext fun z ↦ E.isOrbitMap_line.classify_apply E.toJoin E.toJoin_smul z
  rw [taut, circleOrbitClass, ← cohomologyMap_comp, h, cohomologyMap_comp]
  have : Subsingleton (CohomologyGroup K (TopCat.of (MilnorJoin Circle)) 2) :=
    subsingleton_cohomologyGroup_of_contractible K (TopCat.of (MilnorJoin Circle)) two_ne_zero
  rw [Subsingleton.elim (cohomologyMap _ 2 (chernGenerator K)) 0, map_zero]

variable (E) in
/-- The unit vectors `(0, 1)` of `E ⊕ ℂ`. -/
def apexSection : C(X, E.plus.Sph) :=
  ⟨fun x ↦ .of x (unitVector (WithLp.toLp 2 (0, 1))) ((E.plus.fiber x).smul_mem _
    (mem_plus (E.fiber x).zero_mem 1)) (norm_unitVec (toLp_ne_zero_of_right _ one_ne_zero)),
    Sph.continuous_iff.2 ⟨continuous_id, continuous_const⟩⟩

variable (E) in
/-- The section `x ↦ [0 : 1]` of `P(E ⊕ ℂ)`. -/
def apex : TopCat.of X ⟶ TopCat.of E.plus.Projective :=
  TopCat.ofHom (E.plus.line.comp E.apexSection)

theorem evenMap_apex_evenTaut : evenMap E.apex (E.plus.evenTaut K) = 0 := by
  rw [evenTaut, evenMap_evenClass]
  refine (congrArg _ ((cohomologyMap_comp (TopCat.ofHom E.apexSection)
    (TopCat.ofHom E.plus.line) 2 _).trans ?_)).trans (map_zero _)
  rw [cohomologyMap_line_taut, map_zero]

omit [FiniteDimensional ℂ V] in
theorem evenMap_apex_evenBase (a : EvenCohomology K (TopCat.of X)) :
    evenMap E.apex (E.plus.evenBase K a) = a := by
  have h : E.apex ≫ TopCat.ofHom E.plus.toBase = 𝟙 (TopCat.of X) :=
    TopCat.ext fun x ↦ E.plus.toBase_line (E.apexSection x)
  refine (evenMap_comp E.apex (TopCat.ofHom E.plus.toBase) a).symm.trans ?_
  rw [h, evenMap_id]

theorem HasRank.evenMap_apex_completionTheta :
    evenMap E.apex (hr.completionTheta K) = hr.evenChern K r := by
  have h₁ : (evenMap E.apex).toRingHom.comp (E.plus.evenBase K) =
      RingHom.id (EvenCohomology K (TopCat.of X)) := by
    refine RingHom.ext fun a ↦ ?_
    rw [RingHom.comp_apply, RingHom.id_apply]
    exact evenMap_apex_evenBase K (E := E) a
  have h₂ : (evenMap E.apex).toRingHom (E.plus.evenTaut K) = 0 := evenMap_apex_evenTaut K
  refine (hom_eval₂ _ _ (evenMap E.apex).toRingHom _).trans ?_
  rw [h₁, h₂, ← hr.coeff_chernPoly K le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
  rfl

theorem HasRank.cohomologyMap_apex : cohomologyMap E.apex (2 * r)
    ((hr.completionTheta K).val (2 * r)) = hr.chernClass K r := by
  rw [← cohomologyRingMap_apply, ← val_evenMap, hr.evenMap_apex_completionTheta]
  exact cohomologyOf_apply_same _ _

theorem HasRank.forget_completionClass_eq : E.completionForgetDegree K (2 * r)
    (hr.completionClass K) = (hr.completionTheta K).val (2 * r) := by
  have h := (completionForget_of K _ _).symm.trans (hr.forget_completionClass K)
  exact (cohomologyOf_apply_same _ _).symm.trans
    (congrArg (fun z : CohomologyRing K (TopCat.of E.plus.Projective) ↦ z (2 * r)) h)

/-- The Thom class as a class of the total space. -/
theorem HasRank.forget_thomClass :
    E.thomForget K (2 * r) (hr.thomClass K) =
      cohomologyMap (TopCat.ofHom E.affine) (2 * r) ((hr.completionTheta K).val (2 * r)) := by
  rw [← hr.forget_completionClass_eq K]
  exact (ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality
    (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) E.affinePairMap (2 * r))
      (hr.completionClass K)).symm

/-- **The restriction of the Thom class to the zero section is the top Chern class** `c_r(E)`. -/
theorem HasRank.zeroSection_thomClass : cohomologyMap (TopCat.ofHom E.zeroSection) (2 * r)
    (E.thomForget K (2 * r) (hr.thomClass K)) =
      hr.chernClass K r := by
  rw [hr.forget_thomClass, ← hr.cohomologyMap_apex]
  exact (cohomologyMap_comp (TopCat.ofHom E.zeroSection) (TopCat.ofHom E.affine) _ _).symm

/-! ### The restriction to the fibres -/

variable (E) in
/-- The inclusion of the fibre over a point, as a map of bundles. -/
def fibreMap (x : X) : FiberMap (.const Unit x) (E.pullback (.const Unit x)) E := .ofPullback E _

/-- The Thom class of a bundle over a point is a generator. -/
theorem HasRank.bijective_smul_thomClass {F : ComplexProjectionBundle Unit V} (hF : F.HasRank r) :
    Function.Bijective fun a : K ↦ a • hF.thomClass K := by
  have h := (hF.bijective_thom_degree K (zero_add _)).comp
    (bijective_cohomologyUnit (K := K) (X := TopCat.of Unit))
  refine (congrArg Function.Bijective (funext fun a ↦ ?_)).mp h
  rw [Function.comp_apply]
  change PairCohomology.cup _ (cohomologyMap _ 0 (a • cohomologyOne (K := K))) _ = _
  rw [map_smul, cohomologyMap_one, map_smul, LinearMap.smul_apply]
  exact congrArg (a • ·) (PairCohomology.cup_one _ _)

/-- **The restriction of the Thom class to a fibre is a generator**: `a ↦ a · u_E|_{E_x}` is a
bijection from `K` onto `H^{2r}(E_x, E_x − 0; K)`. -/
theorem HasRank.bijective_smul_fibre (x : X) : Function.Bijective fun a : K ↦
    a • PairLocalization.rel (ModuleCat.of K K) (E.fibreMap x).thomMap (2 * r)
      (hr.thomClass K) := by
  rw [(E.fibreMap x).thomMap_thomClass (hr.pullback _) K hr]
  exact (hr.pullback _).bijective_smul_thomClass K

omit [FiniteDimensional ℂ V] in
/-- The product with a class of the base commutes with the maps of the Thom pairs. -/
theorem FiberMap.thomMap_cup {Y W : Type} [TopologicalSpace Y] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] {E' : ComplexProjectionBundle Y W} {g : C(X, Y)} (φ : FiberMap g E E')
    {p q n : ℕ} (h : p + q = n) (a : CohomologyGroup K (TopCat.of Y) p)
    (w : PairCohomology.Group K E'.thomPair q) :
    PairLocalization.rel (ModuleCat.of K K) φ.thomMap n
      (PairCohomology.cup h (cohomologyMap E'.thomBase p a) w) =
        PairCohomology.cup h (cohomologyMap E.thomBase p (cohomologyMap (TopCat.ofHom g) p a))
          (PairLocalization.rel (ModuleCat.of K K) φ.thomMap q w) := by
  refine DirectSum.of_injective (β := PairCohomology.Group K E.thomPair) n ?_
  refine (PairCohomology.map_of φ.thomMap n _).symm.trans ?_
  refine (congrArg _ (baseAct_of E'.thomBase h a w).symm).trans ?_
  refine (map_baseAct φ.thomMap E'.thomBase _ _).trans ?_
  refine Eq.trans ?_ (baseAct_of E.thomBase h (cohomologyMap (TopCat.ofHom g) p a) _)
  have h₁ : TopPair.Hom.fst φ.thomMap ≫ E'.thomBase = E.thomBase ≫ TopCat.ofHom g := rfl
  rw [PairCohomology.map_of, h₁, baseAct_apply, baseAct_apply, cohomologyRingMap_comp,
    cohomologyRingMap_of (TopCat.ofHom g)]

include hr in
/-- A class of `H^{2r}(E, E − 0; K)` is zero if for every point `p` of the base it vanishes on a
complex vector space of dimension `r` that is mapped isomorphically onto the fibre over `p`. -/
theorem HasRank.eq_zero_of_maps {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {F : X → ComplexProjectionBundle Unit W} (hF : ∀ p, (F p).HasRank r)
    (φ : ∀ p, FiberMap (.const Unit p) (F p) E) (x : PairCohomology.Group K E.thomPair (2 * r))
    (hx : ∀ p, PairLocalization.rel (ModuleCat.of K K) (φ p).thomMap (2 * r) x = 0) : x = 0 := by
  obtain ⟨a, rfl⟩ := (hr.bijective_thom_degree K (zero_add _)).2 x
  have ha (p : X) : cohomologyMap (TopCat.ofHom (.const Unit p)) 0 a = 0 := by
    have h := ((φ p).thomMap_cup K (zero_add _) a (hr.thomClass K)).symm.trans (hx p)
    rw [(φ p).thomMap_thomClass (hF p) K hr] at h
    refine ((hF p).bijective_thom_degree K (zero_add _)).1 (h.trans ?_)
    exact ((congrArg (fun y ↦ PairCohomology.cup _ y _) (map_zero _)).trans
      (congrArg (fun f : _ →ₗ[K] _ ↦ f _) (map_zero _))).symm
  have ha' : a = 0 := by
    refine singularCohomologyZero_ext (k := K) fun p ↦ ?_
    refine (singularCohomologyZeroEval_naturality (k := K) (TopCat.ofHom (.const Unit p)) ()
      a).symm.trans ((congrArg (singularCohomologyZeroEval (k := K) ()) (ha p)).trans ?_)
    rw [map_zero, map_zero]
  subst ha'
  exact (congrArg (fun y ↦ PairCohomology.cup _ y _) (map_zero _)).trans
    (congrArg (fun f : _ →ₗ[K] _ ↦ f _) (map_zero _))

include hr in
/-- **Classes in the degree of the Thom class are determined by the fibres**: a class of
`H^{2r}(E, E − 0; K)` whose restrictions to all fibres vanish is zero. -/
theorem HasRank.eq_zero_of_fibres (x : PairCohomology.Group K E.thomPair (2 * r))
    (hx : ∀ p, PairLocalization.rel (ModuleCat.of K K) (E.fibreMap p).thomMap (2 * r) x = 0) :
    x = 0 :=
  hr.eq_zero_of_maps K (fun _ ↦ hr.pullback _) E.fibreMap x hx

end ComplexProjectionBundle

end TopComb
