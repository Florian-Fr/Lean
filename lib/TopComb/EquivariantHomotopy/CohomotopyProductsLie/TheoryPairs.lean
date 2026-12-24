module

public import TopComb.EquivariantHomotopy.CohomotopyProductsLie.TheoryModules
public import TopComb.EquivariantHomotopy.CohomotopyProducts.PairDiagonals
public import TopComb.EquivariantHomotopy.LocalizationFamilies.ConeSequence
public import TopComb.EquivariantHomotopy.StableCohomotopy.PairMackeyStructure

/-!
# The products of stable cohomotopy and the exact sequence of a pair

Let `𝒜` be a class of complex representations of a topological group `G`, for example the class of
the continuous representations of a compact Lie group, and let `h` be a stable equivariant
cohomology or homology theory with suspension isomorphisms for the representations of `𝒜`. The
groups of a pair `(X, A)` are the groups of the mapping cone `C(A⁺ → X⁺)`. The sums of the groups
form an exact sequence `h(X, A) → h(X) → h(A) → h(X, A)`. All its terms are modules over the stable
cohomotopy ring of `X`, the first two homomorphisms are linear, and the boundary homomorphism is
linear up to the sign `(-1)ⁿ` for the elements of degree `(b, n)` (T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, III §3, p. 193).

* `IsGradedActionStable.pairObj`: the mapping cone of a pair.
* `StableCohomologyTheoryOver.pairDelta`, `StableCohomologyTheoryOver.pairDelta_smul`: the
  homomorphism `δ : ⨁ h^a(A) → ⨁ h^a(X, A)` and the products.
* `StableCohomologyTheoryOver.exact_pairDelta_res`, `StableCohomologyTheoryOver.exact_res_res`,
  `StableCohomologyTheoryOver.exact_res_pairDelta`: the exact sequence.
* `StableHomologyTheoryOver.pairConnecting`, `StableHomologyTheoryOver.pairConnecting_smul` and the
  exact sequence for homology.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

open scoped DirectSum

universe u v w

namespace TopComb

open PointedGSpace GTopPair AdmissibleReps

/-! ### Exactness of the sums -/

/-- Two graded homomorphisms which are exact in each degree are exact on the direct sums. -/
theorem exact_mapHom {A : Type*} [DecidableEq A] {M N P : A → Type*}
    [∀ a, AddCommGroup (M a)] [∀ a, AddCommGroup (N a)] [∀ a, AddCommGroup (P a)]
    {f : ∀ a, M a →+ N a} {g : ∀ a, N a →+ P a} (h : ∀ a, Function.Exact (f a) (g a)) :
    Function.Exact (shiftHom _root_.id f : (⨁ a, M a) →+ ⨁ a, N a)
      (shiftHom _root_.id g : (⨁ a, N a) →+ ⨁ a, P a) := by
  classical
  intro y
  constructor
  · intro hy
    have h2 : ∀ a, ∃ x, f a x = y a := fun a ↦ (h a (y a)).1
      ((shiftHom_apply Function.injective_id g y a).symm.trans
        (congrArg (fun y : ⨁ a, P a ↦ y a) hy))
    choose x hx using h2
    refine ⟨DirectSum.mk _ y.support fun a ↦ x a, DFinsupp.ext fun a ↦ ?_⟩
    refine (shiftHom_apply Function.injective_id f _ a).trans ?_
    by_cases h : a ∈ y.support
    · exact (congrArg _ (DirectSum.mk_apply_of_mem h)).trans (hx a)
    · exact ((congrArg (f a) (DirectSum.mk_apply_of_notMem (β := M) (s := y.support) h)).trans
        (map_zero _)).trans (DFinsupp.notMem_support_iff.1 h).symm
  · rintro ⟨x, rfl⟩
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of a x =>
      rw [shiftHom_of]
      refine (shiftHom_of _ _ _ _).trans ?_
      exact (congrArg _ ((h a _).2 ⟨x, rfl⟩)).trans (map_zero _)
    | add x x' hx hx' => rw [map_add, map_add, hx, hx', add_zero]

variable {G : Type u} [Group G]

/-- The composite `C(f) → S¹ ∧ X → S¹ ∧ Y` is homotopic to the constant map. -/
theorem PointedGSpace.coneToLine_comp_suspension_homotopic {X Y : PointedGSpace.{u} G} (f : X ⟶ Y) :
    Homotopic (coneToLine f ≫ (suspension (TrivialRep G 1)).map f) (constHom _ _) := by
  refine Homotopic.trans (.of_eq ?_) (homotopic_mk
    (f₀ := MappingCone.coneShift X.smul_pt Y.smul_pt (map f) 0)
    (fun p ↦ (MappingCone.coneShift X.smul_pt Y.smul_pt (map f) p.1).1 p.2)
    (MappingCone.continuous_coneShift _ _ _) (fun _ ↦ rfl)
    (fun z ↦ congrArg (fun k ↦ k.1 z)
      (MappingCone.coneShift_one X.smul_pt Y.smul_pt (map f)))
    (fun t g z ↦ (MappingCone.coneShift _ _ _ t).1.map_smul g z)
    fun t ↦ (MappingCone.coneShift _ _ _ t).2)
  exact (MappingCone.coneShift_zero X.smul_pt Y.smul_pt (map f)).symm

variable {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)}

namespace IsGradedActionStable

variable (hC : IsGradedActionStable 𝒜 C) {X Y : C.FullSubcategory}

/-- The mapping cone of a morphism as an object of `C`. -/
abbrev coneObj (f : X ⟶ Y) : C.FullSubcategory :=
  ⟨cone f.hom, hC.cone f.hom X.property Y.property⟩

/-- The map `Y → C(f)` as a morphism of `C`. -/
abbrev coneInclHom (f : X ⟶ Y) : Y ⟶ hC.coneObj f := ObjectProperty.homMk (coneIncl f.hom)

/-- The map `C(f) → S¹ ∧ X` as a morphism of `C`. -/
abbrev coneToLineHom (f : X ⟶ Y) : hC.coneObj f ⟶ hC.lineObj X :=
  ObjectProperty.homMk (coneToLine f.hom)

end IsGradedActionStable

section Pairs

variable [TopologicalSpace G] {P Q : GTopPair G}

namespace GTopPair.IsPairIn

/-- The space `A⁺` of a pair `(X, A)` as an object of `C`. -/
abbrev subObj (hP : IsPairIn C P) : C.FullSubcategory := ⟨addBasepoint P.sub, hP.sub⟩

/-- The space `X⁺` of a pair `(X, A)` as an object of `C`. -/
abbrev spaceObj (hP : IsPairIn C P) : C.FullSubcategory := ⟨addBasepoint P.carrier, hP.space⟩

/-- The inclusion `A⁺ → X⁺` as a morphism of `C`. -/
abbrev inclHom (hP : IsPairIn C P) : hP.subObj ⟶ hP.spaceObj := ObjectProperty.homMk P.plusIncl

end GTopPair.IsPairIn

namespace IsGradedActionStable

variable (hC : IsGradedActionStable 𝒜 C)

/-- The mapping cone `C(A⁺ → X⁺)` as an object of `C`. -/
abbrev pairObj (hP : IsPairIn C P) : C.FullSubcategory := hC.coneObj hP.inclHom

/-- The map of mapping cones as a morphism of `C`. -/
abbrev pairObjMap (hP : IsPairIn C P) (hQ : IsPairIn C Q) (f : P ⟶ Q) :
    hC.pairObj hP ⟶ hC.pairObj hQ := ObjectProperty.homMk (coneSpaceMap f)

/-- The map `X⁺ → C(A⁺ → X⁺)` as a morphism of `C`. -/
abbrev pairIncl (hP : IsPairIn C P) : hP.spaceObj ⟶ hC.pairObj hP := hC.coneInclHom hP.inclHom

/-- The collapse `C(A⁺ → X⁺) → S¹ ∧ A⁺` as a morphism of `C`. -/
abbrev pairCollapse (hP : IsPairIn C P) : hC.pairObj hP ⟶ hC.lineObj hP.subObj :=
  hC.coneToLineHom hP.inclHom

end IsGradedActionStable

end Pairs

variable (hC : IsGradedActionStable 𝒜 C) {A : Type v} [AddCommGroup A] [DecidableEq A]

/-! ### Cohomology -/

namespace StableCohomologyTheoryOver

variable (T : StableCohomologyTheoryOver.{u, u, w} 𝒜 C A)

section Cone

variable {X Y : C.FullSubcategory}

theorem res_eq_zero_of_homotopic_const (hP : ContainsPoints C) {f : X ⟶ Y}
    (h : Homotopic f.hom (constHom X.obj Y.obj)) (y : T.Total Y) : T.res f y = 0 :=
  congrArg (fun k ↦ k.unop.hom y) ((T.totalFunctor_isHalfExact hP).map_const f h)

variable (f : X ⟶ Y)

/-- **Exactness of `⨁ h^a(C(f)) → ⨁ h^a(Y) → ⨁ h^a(X)`.** -/
theorem exact_res_coneIncl : Function.Exact (T.res (hC.coneInclHom f)) (T.res f) :=
  exact_mapHom (f := fun a ↦ ((T.h a).map (hC.coneInclHom f).op).hom)
    (g := fun a ↦ ((T.h a).map f.op).hom) fun a ↦ T.exact a f (hC.coneObj f).property

/-- **Exactness of `⨁ h^a(S¹ ∧ X) → ⨁ h^a(C(f)) → ⨁ h^a(Y)`.** -/
theorem exact_res_coneToLine :
    Function.Exact (T.res (hC.coneToLineHom f)) (T.res (hC.coneInclHom f)) := by
  intro z
  constructor
  · intro hz
    obtain ⟨y, rfl⟩ := (T.exact_res_coneIncl hC (hC.coneInclHom f) z).1 hz
    let l : hC.lineObj X ⟶ hC.coneObj (hC.coneInclHom f) := ObjectProperty.homMk (lineToCone f.hom)
    refine ⟨T.res l y, ?_⟩
    rw [← res_comp]
    exact (DFunLike.congr_fun (T.res_congr (f := hC.coneInclHom (hC.coneInclHom f))
      (g := hC.coneToLineHom f ≫ l) (coneToLine_comp_lineToCone f.hom)) y).symm
  · rintro ⟨y, rfl⟩
    rw [← res_comp]
    exact T.res_eq_zero_of_homotopic_const hC.point (.of_eq (coneIncl_comp_coneToLine f.hom)) y

/-- **Exactness of `⨁ h^a(S¹ ∧ Y) → ⨁ h^a(S¹ ∧ X) → ⨁ h^a(C(f))`.** -/
theorem exact_res_lineHom :
    Function.Exact (T.res (hC.lineHom f)) (T.res (hC.coneToLineHom f)) := by
  intro z
  constructor
  · intro hz
    obtain ⟨y, rfl⟩ := (T.exact_res_coneIncl hC (hC.coneToLineHom f) z).1 hz
    let l : hC.lineObj Y ⟶ hC.coneObj (hC.coneToLineHom f) :=
      ObjectProperty.homMk (lineToCollapseCone f.hom)
    refine ⟨T.res l y, ?_⟩
    rw [← res_comp]
    exact (DFunLike.congr_fun (T.res_congr (f := hC.coneInclHom (hC.coneToLineHom f))
      (g := hC.lineHom f ≫ l) (suspension_comp_lineToCollapseCone f.hom)) y).symm
  · rintro ⟨y, rfl⟩
    rw [← res_comp]
    exact T.res_eq_zero_of_homotopic_const hC.point
      (coneToLine_comp_suspension_homotopic f.hom) y

end Cone

section Pairs

variable [TopologicalSpace G] {P Q : GTopPair G}

/-- **The homomorphism** `δ : ⨁ h^a(A) → ⨁ h^a(X, A)` of a pair, the composite of the suspension
isomorphism and the homomorphism of the map `C(A⁺ → X⁺) → S¹ ∧ A⁺`. -/
def pairDelta (hP : IsPairIn C P) : T.Total hP.subObj →+ T.Total (hC.pairObj hP) :=
  (T.res (hC.pairCollapse hP)).comp (T.lineShift hC hP.subObj)

/-- The homomorphism `δ` raises the degree by `1`. -/
theorem pairDelta_of (hP : IsPairIn C P) (a : A) (x : (T.h a).obj (.op hP.subObj)) :
    T.pairDelta hC hP (.of (fun a ↦ (T.h a).obj (.op hP.subObj)) a x) =
      .of (fun a ↦ (T.h a).obj (.op (hC.pairObj hP))) (a + T.ι 1)
        ((T.h _).map (hC.pairCollapse hP).op
          (T.σ a hP.subObj (hC.lineObj hP.subObj).property x)) :=
  (congrArg (T.res _) (T.lineShift_of hC _ a x)).trans (T.res_of _ _ _)

/-- The homomorphism `δ` is natural. -/
theorem pairDelta_naturality (hP : IsPairIn C P) (hQ : IsPairIn C Q) (f : P ⟶ Q)
    (x : T.Total hQ.subObj) :
    T.res (hC.pairObjMap hP hQ f) (T.pairDelta hC hQ x) =
      T.pairDelta hC hP (T.res (X := hP.subObj) (Y := hQ.subObj)
        (ObjectProperty.homMk (plusHom (subMap f))) x) := by
  change T.res _ (T.res _ (T.lineShift hC _ x)) = T.res _ (T.lineShift hC _ (T.res _ x))
  rw [lineShift_naturality, ← res_comp, ← res_comp]
  exact congrArg (fun k : hC.pairObj hP ⟶ hC.lineObj hQ.subObj ↦ T.res k (T.lineShift hC _ x))
    (ObjectProperty.hom_ext _ (coneMap_comp_coneToLine P.plusIncl Q.plusIncl _ _
      (plusIncl_naturality f)))

/-- **Exactness of `⨁ h^a(A) → ⨁ h^a(X, A) → ⨁ h^a(X)`.** -/
theorem exact_pairDelta_res (hP : IsPairIn C P) :
    Function.Exact (T.pairDelta hC hP) (T.res (hC.pairIncl hP)) := fun z ↦
  (T.exact_res_coneToLine hC hP.inclHom z).trans
    ⟨fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := (T.lineShift_bijective hC hP.subObj).2 y
      ⟨x, (congrArg _ hx).trans hy⟩, fun ⟨_, hx⟩ ↦ ⟨_, hx⟩⟩

/-- **Exactness of `⨁ h^a(X, A) → ⨁ h^a(X) → ⨁ h^a(A)`.** -/
theorem exact_res_res (hP : IsPairIn C P) :
    Function.Exact (T.res (hC.pairIncl hP)) (T.res hP.inclHom) :=
  T.exact_res_coneIncl hC hP.inclHom

/-- **Exactness of `⨁ h^a(X) → ⨁ h^a(A) → ⨁ h^a(X, A)`.** -/
theorem exact_res_pairDelta (hP : IsPairIn C P) :
    Function.Exact (T.res hP.inclHom) (T.pairDelta hC hP) := fun z ↦ by
  refine (T.exact_res_lineHom hC hP.inclHom (T.lineShift hC _ z)).trans ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := (T.lineShift_bijective hC hP.spaceObj).2 y
    exact ⟨x, (T.lineShift_bijective hC hP.subObj).1
      ((T.lineShift_naturality hC hP.inclHom x).trans hy)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, (T.lineShift_naturality hC hP.inclHom x).symm⟩

variable [C.IsClosedUnderIsomorphisms]

/-- **The products and the boundary homomorphism of a pair**: `δ(m · x|_A) = δ(m) · (-1)ⁿ x` for `x`
of degree `(b, n)` in the stable cohomotopy of `X`. -/
theorem pairDelta_smul (hP : IsPairIn C P) (x : SpaceCohomotopyOver 𝒜 P.carrier)
    (m : T.Total hP.subObj) :
    T.pairDelta hC hP ((T.spaceModule hC (Y := hP.subObj) P.subDiagonal).smul (.op x) m) =
      (T.spaceModule hC (Y := hC.pairObj hP) P.coneDiagonal).smul
        (.op (SpaceCohomotopyOver.sign x)) (T.pairDelta hC hP m) := by
  refine (congrArg (T.res (hC.pairCollapse hP)) (T.lineShift_capProduct hC _ x m)).trans ?_
  exact T.res_spaceModule_smul_id hC (Y := hC.pairObj hP) (Y' := hC.lineObj hP.subObj)
    (Δ := P.coneDiagonal) (Δ' := P.subDiagonal.suspend (TrivialRep G 1))
    (β := hC.pairCollapse hP) P.coneToLine_compatible (.op (SpaceCohomotopyOver.sign x)) _

/-- The action of the stable cohomotopy of `X` on `h^*(A)` is given by the restriction to `A`. -/
theorem spaceModule_subDiagonal (hP : IsPairIn C P) (x : SpaceCohomotopyOver 𝒜 P.carrier)
    (m : T.Total hP.subObj) :
    (T.spaceModule hC (Y := hP.subObj) (.self _)).smul
        (.op (SpaceCohomotopyOver.restrict (inclMap P.sub) x)) m =
      (T.spaceModule hC (Y := hP.subObj) P.subDiagonal).smul (.op x) m := by
  have h2 := T.res_capProduct hC (Y := hP.subObj) (Y₁ := hP.subObj)
    (Y' := hP.subObj) (Y₁' := hP.subObj)
    (θ := (DiagonalMap.self (addBasepoint P.sub)).toMap) (θ₁ := P.subDiagonal.toMap)
    (α := P.plusIncl) (β := 𝟙 _) (β' := 𝟙 _) (fun a ↦ ⟨a, a, rfl, rfl⟩) x m
  rw [T.res_id, T.res_id] at h2
  exact h2.symm

end Pairs

end StableCohomologyTheoryOver

/-! ### Homology -/

namespace StableHomologyTheoryOver

variable (T : StableHomologyTheoryOver.{u, u, w} 𝒜 C A)

section Cone

variable {X Y : C.FullSubcategory}

theorem push_eq_zero_of_homotopic_const (hP : ContainsPoints C) {f : X ⟶ Y}
    (h : Homotopic f.hom (constHom X.obj Y.obj)) (x : T.Total X) : T.push f x = 0 :=
  congrArg (fun k ↦ k.hom x) ((T.totalFunctor_isHalfExact hP).map_const f h)

variable (f : X ⟶ Y)

/-- **Exactness of `⨁ h_a(X) → ⨁ h_a(Y) → ⨁ h_a(C(f))`.** -/
theorem exact_push_coneIncl : Function.Exact (T.push f) (T.push (hC.coneInclHom f)) :=
  exact_mapHom (f := fun a ↦ ((T.h a).map f).hom)
    (g := fun a ↦ ((T.h a).map (hC.coneInclHom f)).hom) fun a ↦ T.exact a f (hC.coneObj f).property

/-- **Exactness of `⨁ h_a(Y) → ⨁ h_a(C(f)) → ⨁ h_a(S¹ ∧ X)`.** -/
theorem exact_push_coneToLine :
    Function.Exact (T.push (hC.coneInclHom f)) (T.push (hC.coneToLineHom f)) := by
  intro z
  constructor
  · intro hz
    refine (T.exact_push_coneIncl hC (hC.coneInclHom f) z).1 ?_
    let l : hC.lineObj X ⟶ hC.coneObj (hC.coneInclHom f) := ObjectProperty.homMk (lineToCone f.hom)
    rw [T.push_congr (f := hC.coneInclHom (hC.coneInclHom f)) (g := hC.coneToLineHom f ≫ l)
      (coneToLine_comp_lineToCone f.hom), push_comp, hz, map_zero]
  · rintro ⟨y, rfl⟩
    rw [← push_comp]
    exact T.push_eq_zero_of_homotopic_const hC.point (.of_eq (coneIncl_comp_coneToLine f.hom)) y

/-- **Exactness of `⨁ h_a(C(f)) → ⨁ h_a(S¹ ∧ X) → ⨁ h_a(S¹ ∧ Y)`.** -/
theorem exact_push_lineHom :
    Function.Exact (T.push (hC.coneToLineHom f)) (T.push (hC.lineHom f)) := by
  intro z
  constructor
  · intro hz
    refine (T.exact_push_coneIncl hC (hC.coneToLineHom f) z).1 ?_
    let l : hC.lineObj Y ⟶ hC.coneObj (hC.coneToLineHom f) :=
      ObjectProperty.homMk (lineToCollapseCone f.hom)
    rw [T.push_congr (f := hC.coneInclHom (hC.coneToLineHom f)) (g := hC.lineHom f ≫ l)
      (suspension_comp_lineToCollapseCone f.hom), push_comp, hz, map_zero]
  · rintro ⟨y, rfl⟩
    rw [← push_comp]
    exact T.push_eq_zero_of_homotopic_const hC.point
      (coneToLine_comp_suspension_homotopic f.hom) y

end Cone

section Pairs

variable [TopologicalSpace G] {P : GTopPair G}

/-- **The homomorphism** `∂ : ⨁ h_a(X, A) → ⨁ h_a(A)` of a pair, the composite of the homomorphism
of the map `C(A⁺ → X⁺) → S¹ ∧ A⁺` and the inverse of the suspension isomorphism. -/
def pairConnecting (hP : IsPairIn C P) : T.Total (hC.pairObj hP) →+ T.Total hP.subObj :=
  (AddEquiv.ofBijective _ (T.lineShift_bijective hC hP.subObj)).symm.toAddMonoidHom.comp
    (T.push (hC.pairCollapse hP))

/-- The homomorphism `∂` is characterized by `σ(∂ x) = q_* x` for the map
`q : C(A⁺ → X⁺) → S¹ ∧ A⁺`. -/
theorem lineShift_pairConnecting (hP : IsPairIn C P) (x : T.Total (hC.pairObj hP)) :
    T.lineShift hC hP.subObj (T.pairConnecting hC hP x) = T.push (hC.pairCollapse hP) x :=
  (AddEquiv.ofBijective _ (T.lineShift_bijective hC hP.subObj)).apply_symm_apply _

/-- **Exactness of `⨁ h_a(A) → ⨁ h_a(X) → ⨁ h_a(X, A)`.** -/
theorem exact_push_push (hP : IsPairIn C P) :
    Function.Exact (T.push hP.inclHom) (T.push (hC.pairIncl hP)) :=
  T.exact_push_coneIncl hC hP.inclHom

/-- **Exactness of `⨁ h_a(X) → ⨁ h_a(X, A) → ⨁ h_a(A)`.** -/
theorem exact_push_pairConnecting (hP : IsPairIn C P) :
    Function.Exact (T.push (hC.pairIncl hP)) (T.pairConnecting hC hP) := fun z ↦ by
  refine Iff.trans ?_ (T.exact_push_coneToLine hC hP.inclHom z)
  rw [← T.lineShift_pairConnecting hC hP z]
  exact (map_eq_zero_iff _ (T.lineShift_bijective hC hP.subObj).1).symm

/-- **Exactness of `⨁ h_a(X, A) → ⨁ h_a(A) → ⨁ h_a(X)`.** -/
theorem exact_pairConnecting_push (hP : IsPairIn C P) :
    Function.Exact (T.pairConnecting hC hP) (T.push hP.inclHom) := fun z ↦ by
  refine (map_eq_zero_iff _ (T.lineShift_bijective hC hP.spaceObj).1).symm.trans ?_
  rw [T.lineShift_naturality hC hP.inclHom]
  refine (T.exact_push_lineHom hC hP.inclHom (T.lineShift hC _ z)).trans
    (exists_congr fun y ↦ ?_)
  refine (Iff.of_eq (congrArg (· = _) (T.lineShift_pairConnecting hC hP y).symm)).trans ?_
  exact (T.lineShift_bijective hC hP.subObj).1.eq_iff

variable [C.IsClosedUnderIsomorphisms]

/-- **The cap products and the boundary homomorphism of a pair**: `∂(x · m) = (-1)ⁿ x|_A · ∂(m)` for
`x` of degree `(b, n)` in the stable cohomotopy of `X`. -/
theorem pairConnecting_smul (hP : IsPairIn C P) (x : SpaceCohomotopyOver 𝒜 P.carrier)
    (m : T.Total (hC.pairObj hP)) :
    T.pairConnecting hC hP ((T.spaceModule hC (Y := hC.pairObj hP) P.coneDiagonal).smul x m) =
      (T.spaceModule hC (Y := hP.subObj) P.subDiagonal).smul (SpaceCohomotopyOver.sign x)
        (T.pairConnecting hC hP m) := by
  refine (T.lineShift_bijective hC hP.subObj).1 ?_
  rw [lineShift_pairConnecting]
  refine Eq.trans ?_ (T.lineShift_capProduct hC (Y := hP.subObj) (Y' := hP.subObj)
    P.subDiagonal.toMap (SpaceCohomotopyOver.sign x) (T.pairConnecting hC hP m)).symm
  have h1 : ClassSumOver.sign (SpaceCohomotopyOver.sign x) = x := ClassSumOver.sign_sign x
  rw [h1, lineShift_pairConnecting]
  have h2 := T.capProduct_push hC (Y := hC.pairObj hP) (Y' := hC.pairObj hP)
    (Y₁ := hC.lineObj hP.subObj) (Y₁' := hC.lineObj hP.subObj)
    (θ := P.coneDiagonal.toMap) (θ₁ := (P.subDiagonal.suspend (TrivialRep G 1)).toMap)
    (α := 𝟙 _) (β := hC.pairCollapse hP) (β' := hC.pairCollapse hP)
    (fun y ↦ let ⟨k, h1, h2⟩ := P.coneToLine_compatible y; ⟨k, y, h1, h2⟩) x m
  exact (h2.trans (congrArg (fun z ↦ T.push (hC.pairCollapse hP)
    (T.capProduct hC (Y := hC.pairObj hP) (Y' := hC.pairObj hP) P.coneDiagonal.toMap z m))
      (ClassSumOver.pull_id x))).symm

/-- The action of the stable cohomotopy of `X` on `h_*(A)` is given by the restriction to `A`. -/
theorem spaceModule_subDiagonal (hP : IsPairIn C P) (x : SpaceCohomotopyOver 𝒜 P.carrier)
    (m : T.Total hP.subObj) :
    (T.spaceModule hC (Y := hP.subObj) (.self _)).smul
        (SpaceCohomotopyOver.restrict (inclMap P.sub) x) m =
      (T.spaceModule hC (Y := hP.subObj) P.subDiagonal).smul x m := by
  have h2 := T.capProduct_push hC (Y := hP.subObj) (Y₁ := hP.subObj)
    (Y' := hP.subObj) (Y₁' := hP.subObj)
    (θ := (DiagonalMap.self (addBasepoint P.sub)).toMap) (θ₁ := P.subDiagonal.toMap)
    (α := P.plusIncl) (β := 𝟙 _) (β' := 𝟙 _) (fun a ↦ ⟨a, a, rfl, rfl⟩) x m
  rw [T.push_id, T.push_id] at h2
  exact h2.symm

end Pairs

end StableHomologyTheoryOver

end TopComb
