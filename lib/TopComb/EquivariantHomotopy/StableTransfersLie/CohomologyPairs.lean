module

public import TopComb.EquivariantHomotopy.StablePairs.PairTheory
public import TopComb.Mackey.OrdinaryTheoryLie.CohomologyTheories

/-!
# Cohomology theories on pairs from cohomology theories on pointed spaces

Let `T` be an equivariant cohomology theory on the pointed `G`-spaces. For a pointed `G`-map
`f : X → Y` there is the exact sequence of the mapping cone

  `⋯ → T^n(C(f)) → T^n(Y) → T^n(X) → T^{n+1}(C(f)) → ⋯`,

and if `T` satisfies excision for the mapping cones of pairs, the groups
`h^n(X, A) = T^n(C(A⁺ → X⁺))` form a cohomology theory on the pairs of `G`-spaces. This is the
analogue of `TopComb.UnstableHomologyTheory.pairTheory` for cohomology.

* `TopComb.UnstableCohomologyTheory.boundary`: the boundary map `T^n(X) → T^{n+1}(C(f))`.
* `TopComb.UnstableCohomologyTheory.exact_boundary_incl`, `exact_ind_boundary`: exactness.
* `TopComb.UnstableCohomologyTheory.pairTheory`: the theory on pairs.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Opposite

universe u v w

namespace TopComb

open PointedGSpace

namespace UnstableCohomologyTheory

section Exact

variable {G : Type v} [Group G] {C : ObjectProperty (PointedGSpace.{u} G)}
  (T : UnstableCohomologyTheory.{u, v, w} C)

/-- The homomorphism `h^n(Y) → h^n(X)` induced by a morphism `X → Y`. -/
def ind (n : ℤ) {X Y : C.FullSubcategory} (f : X ⟶ Y) : (T.h n).obj (op Y) →+ (T.h n).obj (op X) :=
  ((T.h n).map f.op).hom

theorem ind_id (n : ℤ) (X : C.FullSubcategory) (x : (T.h n).obj (op X)) : T.ind n (𝟙 X) x = x :=
  ConcreteCategory.congr_hom ((T.h n).map_id (op X)) x

theorem ind_comp (n : ℤ) {X Y Z : C.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z)
    (z : (T.h n).obj (op Z)) : T.ind n (f ≫ g) z = T.ind n f (T.ind n g z) :=
  ConcreteCategory.congr_hom ((T.h n).map_comp g.op f.op) z

theorem ind_congr (n : ℤ) {X Y : C.FullSubcategory} {f g : X ⟶ Y} (h : Homotopic f.hom g.hom) :
    T.ind n f = T.ind n g := congrArg AddCommGrpCat.Hom.hom (T.homotopy_invariance n f g h)

/-- The isomorphism induced by a homotopy equivalence. -/
def indEquiv (n : ℤ) {X Y : C.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ X)
    (h : Homotopic (f ≫ g).hom (𝟙 X : X ⟶ X).hom) (h' : Homotopic (g ≫ f).hom (𝟙 Y : Y ⟶ Y).hom) :
    (T.h n).obj (op Y) ≃+ (T.h n).obj (op X) where
  __ := T.ind n f
  invFun := T.ind n g
  left_inv y := by
    refine (T.ind_comp n g f y).symm.trans ?_
    rw [T.ind_congr n h', ind_id]
  right_inv x := by
    refine (T.ind_comp n f g x).symm.trans ?_
    rw [T.ind_congr n h, ind_id]

/-- A morphism homotopic to a constant one induces the zero homomorphism. -/
theorem ind_eq_zero (hP : ContainsPoints C) (n : ℤ) {X Y : C.FullSubcategory} {f : X ⟶ Y}
    (hf : Homotopic f.hom (constHom X.obj Y.obj)) (y : (T.h n).obj (op Y)) : T.ind n f y = 0 := by
  let P : C.FullSubcategory := ⟨point G, hP _ inferInstance⟩
  have h1 : ∀ x : (T.h n).obj (op P), x = 0 := by
    have h : Subsingleton (cone (𝟙 P : P ⟶ P).hom) :=
      subsingleton_cone (X := point G) (Y := point G) _
    have hQ : C (cone (𝟙 P : P ⟶ P).hom) := hP _ h
    let i : P ⟶ ⟨_, hQ⟩ := ObjectProperty.homMk (coneIncl (𝟙 P : P ⟶ P).hom)
    let j : (⟨_, hQ⟩ : C.FullSubcategory) ⟶ P := ObjectProperty.homMk (constHom _ _)
    have hij : i ≫ j = 𝟙 P := ObjectProperty.hom_ext _
      (Subtype.ext (EquivariantMap.ext fun _ ↦ Subsingleton.elim (α := point.{u} G) _ _))
    intro x
    have h3 : T.ind n i (T.ind n j x) = x := by rw [← ind_comp, hij, ind_id]
    have h4 : T.ind n (𝟙 P) (T.ind n i (T.ind n j x)) = 0 :=
      (T.exact n (𝟙 P) hQ _).2 ⟨T.ind n j x, rfl⟩
    rwa [ind_id, h3] at h4
  let p : X ⟶ P := ObjectProperty.homMk (constHom _ _)
  let q : P ⟶ Y := ObjectProperty.homMk (constHom _ _)
  have h2 : T.ind n f = T.ind n (p ≫ q) := T.ind_congr n hf
  rw [h2, ind_comp, h1 (T.ind n q y), map_zero]

/-- The functors `h^n` of an unstable equivariant cohomology theory, as covariant functors into the
opposite category of the category of abelian groups, are half exact. -/
theorem isHalfExact (hP : ContainsPoints C) (n : ℤ) : IsHalfExact (T.h n).rightOp where
  map_congr f g h := congrArg Quiver.Hom.op (T.homotopy_invariance n f g h)
  map_const f h := congrArg Quiver.Hom.op (AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦
    T.ind_eq_zero hP n h x))
  factor {X Y} i p hi hip Z u hu := by
    refine Quiver.Hom.unop_inj (AddCommGrpCat.hom_ext (AddMonoidHom.ext
      fun (y : (T.h n).obj (op Y)) ↦ ?_))
    have h1 : T.ind n i (T.ind n p (T.ind n i y)) = T.ind n i y := by
      rw [← ind_comp, hip, ind_id]
    obtain ⟨x, hx⟩ := (T.exact n i hi (y - T.ind n p (T.ind n i y))).1
      ((map_sub (T.ind n i) _ _).trans (sub_eq_zero.2 h1.symm))
    have h2 := congrArg (fun f ↦ f.unop.hom x) hu
    change u.unop _ = 0 at h2
    change u.unop (T.ind n p (T.ind n i y)) = u.unop y
    refine (sub_eq_zero.1 ((map_sub u.unop.hom _ _).symm.trans ?_)).symm
    exact (congrArg u.unop.hom hx.symm).trans h2

variable (hC : IsConeStable C)

/-- The suspension isomorphism `σ^n : h^n(X) ≅ h^{n+1}(S¹ ∧ X)`. -/
def lineEquiv (n : ℤ) (X : C.FullSubcategory) :
    (T.h n).obj (op X) ≃+ (T.h (n + 1)).obj (op (hC.lineObj X)) :=
  have := T.isIso_σ n X (hC.line X.property)
  (asIso (T.σ n X (hC.line X.property))).addCommGroupIsoToAddEquiv

theorem lineEquiv_apply (n : ℤ) (X : C.FullSubcategory) (x : (T.h n).obj (op X)) :
    T.lineEquiv hC n X x = T.σ n X (hC.line X.property) x := rfl

theorem lineEquiv_ind (n : ℤ) {X Y : C.FullSubcategory} (f : X ⟶ Y) (y : (T.h n).obj (op Y)) :
    T.lineEquiv hC n X (T.ind n f y) = T.ind (n + 1) (hC.lineHom f) (T.lineEquiv hC n Y y) :=
  ConcreteCategory.congr_hom (T.σ_naturality n f (hC.line X.property) (hC.line Y.property)) y

variable {X Y : C.FullSubcategory} (f : X ⟶ Y)

/-- **The boundary map** `∂ : h^n(X) → h^{n+1}(C(f))` of a pointed `G`-map `f : X → Y`. -/
def boundary (n : ℤ) : (T.h n).obj (op X) →+ (T.h (n + 1)).obj (op (hC.coneObj f)) :=
  (T.ind (n + 1) (hC.collapseHom f)).comp (T.lineEquiv hC n X).toAddMonoidHom

theorem boundary_apply (n : ℤ) (x : (T.h n).obj (op X)) :
    T.boundary hC f n x = T.ind (n + 1) (hC.collapseHom f) (T.lineEquiv hC n X x) := rfl

/-- **Exactness of** `h^n(C(f)) → h^n(Y) → h^n(X)`. -/
theorem exact_incl_ind (n : ℤ) : Function.Exact (T.ind n (hC.inclHom f)) (T.ind n f) :=
  T.exact n f (hC.cone f.hom X.property Y.property)

/-- **Exactness of** `h^n(X) → h^{n+1}(C(f)) → h^{n+1}(Y)`. -/
theorem exact_boundary_incl (n : ℤ) :
    Function.Exact (T.boundary hC f n) (T.ind (n + 1) (hC.inclHom f)) := by
  intro z
  constructor
  · intro hz
    obtain ⟨w, rfl⟩ := (T.exact_incl_ind hC (hC.inclHom f) (n + 1) z).1 hz
    let l : hC.lineObj X ⟶ hC.coneObj (hC.inclHom f) := ObjectProperty.homMk (lineToCone f.hom)
    have h : T.ind (n + 1) (hC.inclHom (hC.inclHom f)) = T.ind (n + 1) (hC.collapseHom f ≫ l) :=
      T.ind_congr _ (coneToLine_comp_lineToCone f.hom)
    refine ⟨(T.lineEquiv hC n X).symm (T.ind (n + 1) l w), ?_⟩
    refine (congrArg (T.ind (n + 1) (hC.collapseHom f))
      ((T.lineEquiv hC n X).apply_symm_apply _)).trans ?_
    rw [h, ind_comp]
  · rintro ⟨x, rfl⟩
    refine (T.ind_comp (n + 1) (hC.inclHom f) (hC.collapseHom f) _).symm.trans ?_
    exact T.ind_eq_zero hC.point _ (.of_eq (coneIncl_comp_coneToLine f.hom)) _

/-- **Exactness of** `h^n(Y) → h^n(X) → h^{n+1}(C(f))`. -/
theorem exact_ind_boundary (n : ℤ) : Function.Exact (T.ind n f) (T.boundary hC f n) := by
  intro x
  constructor
  · intro hx
    obtain ⟨w, hw⟩ := (T.exact_incl_ind hC (hC.collapseHom f) (n + 1)
      (T.lineEquiv hC n X x)).1 hx
    let l : hC.lineObj Y ⟶ hC.coneObj (hC.collapseHom f) :=
      ObjectProperty.homMk (lineToCollapseCone f.hom)
    have h : T.ind (n + 1) (hC.inclHom (hC.collapseHom f)) = T.ind (n + 1) (hC.lineHom f ≫ l) :=
      T.ind_congr _ (suspension_comp_lineToCollapseCone f.hom)
    refine ⟨(T.lineEquiv hC n Y).symm (T.ind (n + 1) l w), (T.lineEquiv hC n X).injective ?_⟩
    rw [lineEquiv_ind, AddEquiv.apply_symm_apply, ← ind_comp, ← h, hw]
  · rintro ⟨y, rfl⟩
    rw [boundary_apply, lineEquiv_ind, ← ind_comp]
    refine T.ind_eq_zero hC.point _ (Homotopic.trans (.of_eq ?_) (homotopic_mk
      (f₀ := MappingCone.coneShift X.obj.smul_pt Y.obj.smul_pt (map f.hom) 0)
      (fun p ↦ (MappingCone.coneShift X.obj.smul_pt Y.obj.smul_pt (map f.hom) p.1).1 p.2)
      (MappingCone.continuous_coneShift _ _ _) (fun _ ↦ rfl)
      (fun z ↦ congrArg (fun k ↦ k.1 z)
        (MappingCone.coneShift_one X.obj.smul_pt Y.obj.smul_pt (map f.hom)))
      (fun t g z ↦ (MappingCone.coneShift _ _ _ t).1.map_smul g z)
      fun t ↦ (MappingCone.coneShift _ _ _ t).2)) _
    exact (MappingCone.coneShift_zero X.obj.smul_pt Y.obj.smul_pt (map f.hom)).symm

/-- **Naturality of the boundary map.** -/
theorem boundary_naturality {X' Y' : C.FullSubcategory} (f' : X' ⟶ Y') (α : X ⟶ X') (β : Y ⟶ Y')
    (h : α.hom ≫ f'.hom = f.hom ≫ β.hom) (n : ℤ) (x : (T.h n).obj (op X')) :
    T.boundary hC f n (T.ind n α x) =
      T.ind (n + 1) (hC.coneHom f f' α β h) (T.boundary hC f' n x) := by
  rw [boundary_apply, boundary_apply, lineEquiv_ind, ← ind_comp, ← ind_comp]
  exact congrArg (fun k ↦ T.ind (n + 1) k (T.lineEquiv hC n X' x))
    (ObjectProperty.hom_ext _ (coneMap_comp_coneToLine f.hom f'.hom α.hom β.hom h).symm)

end Exact

/-! ### The theory on pairs -/

section Pairs

open GTopPair StablePairs UnstableHomologyTheory

variable {G : Type u} [Group G] [TopologicalSpace G]
  (T : UnstableCohomologyTheory.{u, u, w} (⊤ : ObjectProperty (PointedGSpace.{u} G)))

/-- **Excision for the mapping cones of pairs**: if `S` is a `G`-subspace of `X` and the closure of
`X ∖ S` is contained in the interior of `A`, the map `C((S ∩ A)⁺ → S⁺) → C(A⁺ → X⁺)` induces
isomorphisms. -/
def IsConeExcisive : Prop :=
  ∀ (n : ℤ) (P : GTopPair G) (S : SubMulAction G P.carrier),
    closure (S : Set P.carrier)ᶜ ⊆ interior P.sub →
      Function.Bijective (T.ind n (topHom (coneSpaceMap (withinToPair S P.sub : _ ⟶ P))))

/-- **The groups of a space**: `T^n(C(∅⁺ → X⁺)) ≅ T^n(X⁺)`. -/
def pairSpaceEquiv (n : ℤ) (X : Type u) [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] :
    (T.h n).obj (op (topObj (ofSpace X).coneSpace)) ≃+ (T.h n).obj (op (topObj (addBasepoint X))) :=
  T.indEquiv n (topHom (spaceToCone X)) (topHom (coneToSpace X))
    (.of_eq (spaceToCone_comp_coneToSpace X)) (.of_eq (coneToSpace_comp_spaceToCone X))

theorem pairSpaceEquiv_apply (n : ℤ) (X : Type u) [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] (x : (T.h n).obj (op (topObj (ofSpace X).coneSpace))) :
    T.pairSpaceEquiv n X x = T.ind n (topHom (spaceToCone X)) x := rfl

theorem pairSpaceEquiv_naturality (n : ℤ) {X Y : Type u} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (f : EquivariantMap G X Y) (y : (T.h n).obj (op (topObj (ofSpace Y).coneSpace))) :
    T.pairSpaceEquiv n X (T.ind n (topHom (coneSpaceMap (ofMap f))) y) =
      T.ind n (topHom (plusHom f)) (T.pairSpaceEquiv n Y y) := by
  rw [pairSpaceEquiv_apply, pairSpaceEquiv_apply, ← ind_comp, ← ind_comp]
  exact congrArg (fun k ↦ T.ind n k y) (ObjectProperty.hom_ext _ (spaceToCone_naturality f).symm)

variable (n : ℤ) (P : GTopPair G)

/-- The boundary map `T^n(A⁺) → T^{n+1}(C(A⁺ → X⁺))`. -/
def pairBoundary : (T.h n).obj (op (topObj (addBasepoint P.sub))) →+
    (T.h (n + 1)).obj (op (topObj P.coneSpace)) :=
  T.boundary isConeStable_top (inclPlus P) n

theorem pairSpaceEquiv_toPair (x : (T.h n).obj (op (topObj P.coneSpace))) :
    T.pairSpaceEquiv n P.carrier (T.ind n (topHom (coneSpaceMap (toPair P))) x) =
      T.ind n (isConeStable_top.inclHom (inclPlus P)) x := by
  rw [pairSpaceEquiv_apply, ← ind_comp]
  exact congrArg (fun k ↦ T.ind n k x) (ObjectProperty.hom_ext _ (spaceToCone_comp_toPair P))

theorem pairSpaceEquiv_fromSub (x : (T.h n).obj (op (topObj (ofSpace P.carrier).coneSpace))) :
    T.pairSpaceEquiv n P.sub (T.ind n (topHom (coneSpaceMap (fromSub P))) x) =
      T.ind n (inclPlus P) (T.pairSpaceEquiv n P.carrier x) :=
  T.pairSpaceEquiv_naturality n (inclMap P.sub) x

theorem pairBoundary_naturality {P Q : GTopPair G} (f : P ⟶ Q)
    (z : (T.h n).obj (op (topObj (addBasepoint Q.sub)))) :
    T.pairBoundary n P (T.ind n (topHom (plusHom (subMap f))) z) =
      T.ind (n + 1) (topHom (coneSpaceMap f)) (T.pairBoundary n Q z) :=
  T.boundary_naturality isConeStable_top (inclPlus P) (inclPlus Q) (topHom (plusHom (subMap f)))
    (topHom (plusHom f.toMap)) (plusIncl_naturality f) n z

/-- The connecting homomorphism `h^n(A, ∅) ≅ T^n(A⁺) → T^{n+1}(C(A⁺ → X⁺))` of a pair. -/
def pairConnecting : (T.h n).obj (op (topObj (ofSpace P.sub).coneSpace)) →+
    (T.h (n + 1)).obj (op (topObj P.coneSpace)) :=
  (T.pairBoundary n P).comp (T.pairSpaceEquiv n P.sub).toAddMonoidHom

theorem pairConnecting_naturality {P Q : GTopPair G} (f : P ⟶ Q)
    (z : (T.h n).obj (op (topObj (ofSpace Q.sub).coneSpace))) :
    T.pairConnecting n P (T.ind n (topHom (coneSpaceMap (ofMap (subMap f)))) z) =
      T.ind (n + 1) (topHom (coneSpaceMap f)) (T.pairConnecting n Q z) :=
  (congrArg (T.pairBoundary n P) (T.pairSpaceEquiv_naturality n (subMap f) z)).trans
    (T.pairBoundary_naturality n f _)

/-- Exactness of `h^n(A) → h^{n+1}(X, A) → h^{n+1}(X)`. -/
theorem exact_pairConnecting_toPair : Function.Exact (T.pairConnecting n P)
    (T.ind (n + 1) (topHom (coneSpaceMap (toPair P)))) := by
  intro z
  refine (T.pairSpaceEquiv (n + 1) P.carrier).map_eq_zero_iff.symm.trans ?_
  refine (Iff.of_eq (congrArg (· = 0) (T.pairSpaceEquiv_toPair (n + 1) P z))).trans ?_
  refine (T.exact_boundary_incl isConeStable_top (inclPlus P) n z).trans ?_
  exact (T.pairSpaceEquiv n P.sub).surjective.exists

/-- Exactness of `h^n(X, A) → h^n(X) → h^n(A)`. -/
theorem exact_toPair_fromSub : Function.Exact (T.ind n (topHom (coneSpaceMap (toPair P))))
    (T.ind n (topHom (coneSpaceMap (fromSub P)))) := by
  intro x
  refine (T.pairSpaceEquiv n P.sub).map_eq_zero_iff.symm.trans ?_
  refine (Iff.of_eq (congrArg (· = 0) (T.pairSpaceEquiv_fromSub n P x))).trans ?_
  refine (T.exact_incl_ind isConeStable_top (inclPlus P) n _).trans (exists_congr fun z ↦ ?_)
  refine (Iff.of_eq (congrArg (· = _) (T.pairSpaceEquiv_toPair n P z).symm)).trans ?_
  exact (T.pairSpaceEquiv n P.carrier).injective.eq_iff

/-- Exactness of `h^n(X) → h^n(A) → h^{n+1}(X, A)`. -/
theorem exact_fromSub_pairConnecting :
    Function.Exact (T.ind n (topHom (coneSpaceMap (fromSub P)))) (T.pairConnecting n P) := by
  intro x
  refine (T.exact_ind_boundary isConeStable_top (inclPlus P) n _).trans ?_
  refine (T.pairSpaceEquiv n P.carrier).surjective.exists.trans (exists_congr fun z ↦ ?_)
  refine (Iff.of_eq (congrArg (· = _) (T.pairSpaceEquiv_fromSub n P z).symm)).trans ?_
  exact (T.pairSpaceEquiv n P.sub).injective.eq_iff

/-- **The cohomology theory on pairs** `h^n(X, A) = T^n(C(A⁺ → X⁺))` defined by an unstable
cohomology theory `T` on the pointed `G`-spaces which satisfies excision for the mapping cones. The
connecting homomorphism is `h^n(A, ∅) ≅ T^n(A⁺) → T^{n+1}(C(A⁺ → X⁺))`. -/
def pairTheory (hT : T.IsConeExcisive) : GCohomologyTheory.{u, w} G where
  h n :=
    { obj := fun P ↦ (T.h n).obj (op (topObj P.unop.coneSpace))
      map := fun f ↦ (T.h n).map (topHom (coneSpaceMap f.unop)).op
      map_id := fun _ ↦ (congrArg (fun k ↦ (T.h n).map (topHom k).op) coneSpaceMap_id).trans
        ((T.h n).map_id _)
      map_comp := fun f g ↦
        (congrArg (fun k ↦ (T.h n).map (topHom k).op) (coneSpaceMap_comp g.unop f.unop)).trans
        ((T.h n).map_comp (topHom (coneSpaceMap f.unop)).op (topHom (coneSpaceMap g.unop)).op) }
  δ n :=
    { app := fun P ↦ AddCommGrpCat.ofHom (T.pairConnecting n P.unop)
      naturality := fun _ _ f ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
        T.pairConnecting_naturality n f.unop z) }
  exact_pair n P := T.exact_pairConnecting_toPair n P
  exact_space n P := T.exact_toPair_fromSub n P
  exact_sub n P := T.exact_fromSub_pairConnecting n P
  homotopy n _ _ _ _ h := T.homotopy_invariance n _ _ (coneSpaceMap_homotopic h)
  excision n P S h := hT n P S h

variable {T} (hT : T.IsConeExcisive)

theorem pairTheory_map {P Q : GTopPair G} (f : P ⟶ Q) :
    (T.pairTheory hT).map n f = T.ind n (topHom (coneSpaceMap f)) := rfl

theorem pairTheory_d (z : (T.h n).obj (op (topObj (ofSpace P.sub).coneSpace))) :
    (T.pairTheory hT).d n P z = T.pairConnecting n P z := rfl

end Pairs

end UnstableCohomologyTheory

end TopComb
