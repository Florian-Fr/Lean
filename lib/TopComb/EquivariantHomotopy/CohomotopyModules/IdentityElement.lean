module

public import TopComb.EquivariantHomotopy.CohomotopyModules.TotalFunctors
public import TopComb.EquivariantHomotopy.CohomotopyModules.UnstableMaps

/-!
# The operators on stable equivariant homotopy

For stable equivariant homotopy the operator of a stable map `z ∈ ω₀ᴳ(S^U; S^V)` sends the class of
the identity of `S⁰` to the element of the group of degree `U - V` which is given by `z`. Therefore
the operators on this homology theory determine `z`
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, (6.8), p. 144 and III §3, p. 193–194).

* `degreeClass`: the element of `⨁ ω_aᴳ(K; X)` of an element of `ω₀ᴳ(S^U ∧ K; S^V ∧ X)`.
* `sph_degreeClass`: the suspension isomorphisms on these elements.
* `op_degreeClass_id`: the operator of `z` sends the class of the identity to the class of `z`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

open scoped DirectSum

universe u v w

namespace TopComb

open PointedGSpace DegreePair

variable {G : Type u} [Group G] [Finite G] {C : ObjectProperty (PointedGSpace.{u} G)}
  {K : PointedGSpace.{u} G} {P Q : DegreePair G}

/-! ### The suspension isomorphisms of the representations `V ⊕ ℝⁿ` -/

variable (G) in
/-- The pair `(0, 0)`. -/
abbrev GradedRep.zero : GradedRep G := ⟨.zero G, 0⟩

/-- The isomorphism `0 ⊕ A ≅ A`. -/
def SumIso.zeroSum (A : GradedRep G) : SumIso (GradedRep.zero G) A A where
  toEquiv := LinearEquiv.uniqueProd (M₂ := PUnit)
  map_smul _ _ := rfl
  n_eq := Nat.zero_add _

omit [Finite G] in
theorem SumIso.zeroSum_lin (A : GradedRep G) (z : (GradedRep.zero G).Space)
    (a : A.Space) : (SumIso.zeroSum A).lin (z, a) = a := by
  refine Prod.ext rfl (funext fun i ↦ ?_)
  refine (joinCoord_apply (Nat.zero_add A.n) z.2 a.2 i).trans ?_
  rw [dite_eq_right (Nat.not_lt_zero _)]
  rfl

/-- The homeomorphism `S^0 ∧ S^A ∧ X ≅ S^A ∧ X`. -/
abbrev collapse (A : GradedRep G) (X : PointedGSpace.{u} G) :
    (suspension (GradedRep.zero G).Space).obj ((suspension A.Space).obj X) ⟶
      (suspension A.Space).obj X :=
  push (SumIso.zeroSum A).lin (SumIso.zeroSum A).lin_smul X

omit [Finite G] in
theorem collapse_coe (A : GradedRep G) (X : PointedGSpace.{u} G) (z : (GradedRep.zero G).Space)
    (y : (suspension A.Space).obj X) :
    (collapse A X).1 (Smash.mk (z : OnePoint (GradedRep.zero G).Space) y) = y := by
  induction y using Smash.mk_induction with
  | h a x =>
    refine (push_mk _ _ X _ a x).trans (congrArg (Smash.mk · x) ?_)
    cases a with
    | infty => rfl
    | coe a => exact congrArg OnePoint.some (SumIso.zeroSum_lin A z a)

omit [Finite G] in
theorem collapse_naturality {A B : GradedRep G} {X Y : PointedGSpace.{u} G}
    (f : (suspension A.Space).obj X ⟶ (suspension B.Space).obj Y) :
    (suspension (GradedRep.zero G).Space).map f ≫ collapse B Y = collapse A X ≫ f := by
  refine smash_ext fun z y ↦ ?_
  cases z with
  | infty =>
    rw [Smash.mk_left]
    exact ((suspension (GradedRep.zero G).Space).map f ≫ collapse B Y).2.trans
      (collapse A X ≫ f).2.symm
  | coe z =>
    exact (comp_eq_of_eq _ (collapse B Y) (suspension_map_mk f _ rfl) (collapse_coe B Y z _)).trans
      (comp_eq_of_eq (collapse A X) f (collapse_coe A X z y) rfl).symm

/-! ### The elements of pairs -/

variable (K) in
/-- The sum `⨁ ω_aᴳ(K; X)` of the groups of all degrees `a ∈ R(G) × ℤ`. -/
abbrev ClassSum (X : PointedGSpace.{u} G) : Type _ :=
  ⨁ a : repRing ℂ G × ℤ, Classes K X (pairOf a)

open scoped Classical in
variable (K) in
/-- The inclusion of the group of degree `a`. -/
def ofDegree (X : PointedGSpace.{u} G) (a : repRing ℂ G × ℤ) :
    Classes K X (pairOf a) →+ ClassSum K X :=
  DirectSum.of (fun a ↦ Classes K X (pairOf a)) a

theorem ofDegree_transition {X : PointedGSpace.{u} G} {a b : repRing ℂ G × ℤ} (h : a = b)
    (z : (pairOf a).Classes K X) (h' : (pairOf a).degree = (pairOf b).degree) :
    ofDegree K X b (transition K X h' z) = ofDegree K X a z := by
  subst h
  exact congrArg (ofDegree K X a) (transition_refl h' z)

/-- **The element of `⨁ ω_aᴳ(K; X)`** of degree `U - V` which is given by an element of
`ω₀ᴳ(S^U ∧ K; S^V ∧ X)`. -/
def degreeClass (P : DegreePair G) {X : PointedGSpace.{u} G} : P.Classes K X →+ ClassSum K X :=
  (ofDegree K X P.degree).comp (transition K X (degree_pairOf P.degree).symm).toAddMonoidHom

theorem degreeClass_apply {X : PointedGSpace.{u} G} (z : P.Classes K X) : degreeClass P z =
    ofDegree K X P.degree (transition K X (degree_pairOf P.degree).symm z) := rfl

theorem degreeClass_pairOf {X : PointedGSpace.{u} G} (a : repRing ℂ G × ℤ)
    (z : (pairOf a).Classes K X) : degreeClass (pairOf a) z = ofDegree K X a z :=
  ofDegree_transition (degree_pairOf a).symm z _

theorem degreeClass_transition {X : PointedGSpace.{u} G} (h : P.degree = Q.degree)
    (z : P.Classes K X) : degreeClass Q (transition K X h z) = degreeClass P z := by
  refine Eq.trans (congrArg (ofDegree K X Q.degree) ?_)
    (ofDegree_transition h _ (degree_pairOf_eq h))
  exact (transition_trans _ _ _).trans (transition_trans _ _ _).symm

theorem shift_eq_transition {X : PointedGSpace.{u} G} (D : DegreeHom P Q) (z : P.Classes K X) :
    D.shift K X z = transition K X D.degree_eq z := by
  obtain ⟨N, ⟨E⟩, ⟨E'⟩⟩ := exists_common D.degree_eq
  obtain ⟨F, hF⟩ := D.exists_comp E'
  exact eq_transition _ E E' ((hF K X z).symm.trans (by rw [F.shift_eq E]))

theorem degreeClass_shift {X : PointedGSpace.{u} G} (D : DegreeHom P Q) (z : P.Classes K X) :
    degreeClass Q (D.shift K X z) = degreeClass P z := by
  rw [shift_eq_transition, degreeClass_transition]

open scoped Classical in
theorem degreeClass_of_pushSum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] (m : Marking (G := G) E) {U V N : GradedRep G}
    (μ : SumIso V m.rep N) {X : PointedGSpace.{u} G} {a b : repRing ℂ G × ℤ}
    (h : a + m.rep.degree = b) (ha : DegreePair.degree (U, N) = a)
    (y : Classes K ((suspension E).obj X) (U, V)) :
    ofDegree K _ b (degreeSuspend m K X h (transition K X (ha.trans (degree_pairOf a).symm)
      (pushSum K X m U μ y))) = degreeClass (U, V) y := by
  have hb : DegreePair.degree (U, V) = b := by
    subst h ha
    change U.degree - V.degree = U.degree - N.degree + _
    rw [← μ.degree_add]
    abel
  subst hb
  refine congrArg (ofDegree K _ _) ?_
  let ν := SumIso.toSum (pairOf (DegreePair.degree (U, V))).2 m.rep
  refine (pushSum K X m _ ν).injective ((pushSum_degreeSuspend m h ν _).trans ?_)
  refine (transition_trans _ _ _).trans (pushSum_transition m μ ν _ _ y).symm

section Theory

variable {X Y : C.FullSubcategory}

open scoped Classical in
/-- Induced maps on the elements of the pairs. -/
theorem push_degreeClass (f : X ⟶ Y) (z : P.Classes K X.obj) :
    (stableHomotopyTheory C K).push f (degreeClass P z) =
      degreeClass P (StableClasses.map (.id G Smash.base)
        (repSmashMap X.obj.smul_pt Y.obj.smul_pt P.2.Space (map f.hom)) z) := by
  refine (StableHomologyTheory.push_of _ f _ _).trans (congrArg (ofDegree K Y.obj P.degree) ?_)
  have h1 := transition_map (degree_pairOf P.degree).symm (𝟙 K) f.hom z
  have h2 : ∀ W : GradedRep G, repSmashMap K.smul_pt K.smul_pt W.Space (map (𝟙 K)) =
      .id G Smash.base := fun W ↦ repSmashMap_id
  rw [h2, h2] at h1
  exact h1.symm

variable [TopologicalSpace G] [DiscreteTopology G] (hC : IsTransferStable C)

open scoped Classical in
theorem susp_ofDegree (V : ComplexRep G) (a : repRing ℂ G × ℤ) (z : Classes K X.obj (pairOf a)) :
    (stableHomotopyTheory C K).susp hC.suspension V X (ofDegree K X.obj a z) =
      ofDegree K ((suspension V).obj X.obj) _ (degreeSuspend (repMarking V) K X.obj
        (degree_add_repMarking a V) z) :=
  StableHomologyTheory.susp_of (stableHomotopyTheory C K) hC.suspension V X a z

open scoped Classical in
theorem lineSusp_ofDegree (a : repRing ℂ G × ℤ) (z : Classes K X.obj (pairOf a)) :
    (stableHomotopyTheory C K).lineSusp hC.line X (ofDegree K X.obj a z) =
      ofDegree K ((suspension (TrivialRep G 1)).obj X.obj) _ (degreeSuspend (lineMarking G) K X.obj
        (degree_add_lineMarking a) z) :=
  StableHomologyTheory.lineSusp_of (stableHomotopyTheory C K) hC.line X a z

open scoped Classical in
theorem susp_degreeClass (V : ComplexRep G) {U V' N : GradedRep G}
    (μ : SumIso V' (repMarking V).rep N) (y : Classes K ((suspension V).obj X.obj) (U, V')) :
    (stableHomotopyTheory C K).susp hC.suspension V X
      (degreeClass (U, N) (pushSum K X.obj (repMarking V) U μ y)) = degreeClass (U, V') y := by
  rw [degreeClass_apply]
  exact (susp_ofDegree hC V _ _).trans
    (degreeClass_of_pushSum (repMarking V) μ (degree_add_repMarking _ V) rfl y)

open scoped Classical in
theorem lineSusp_degreeClass {U V' N : GradedRep G} (μ : SumIso V' (lineMarking G).rep N)
    (y : Classes K ((suspension (TrivialRep G 1)).obj X.obj) (U, V')) :
    (stableHomotopyTheory C K).lineSusp hC.line X
      (degreeClass (U, N) (pushSum K X.obj (lineMarking G) U μ y)) = degreeClass (U, V') y := by
  rw [degreeClass_apply]
  exact (lineSusp_ofDegree hC _ _).trans
    (degreeClass_of_pushSum (lineMarking G) μ (degree_add_lineMarking _) rfl y)

variable [C.IsClosedUnderIsomorphisms]

/-- The isomorphism `ω₀ᴳ(S^U ∧ K; S^0 ∧ S^A ∧ X) → ω₀ᴳ(S^U ∧ K; S^A ∧ X)`. -/
def collapseClasses (U A : GradedRep G) (X : PointedGSpace.{u} G) :
    Classes K ((suspension A.Space).obj X) (U, .zero G) →+ Classes K X (U, A) :=
  StableClasses.mapHom (.id G Smash.base) (map (collapse A X))

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] in
theorem collapseClasses_classesMap {U A B : GradedRep G} {X Y : PointedGSpace.{u} G}
    (f : (suspension A.Space).obj X ⟶ (suspension B.Space).obj Y)
    (y : Classes K ((suspension A.Space).obj X) (U, .zero G)) :
    collapseClasses U B Y (classesMap (U, .zero G) f y) =
      StableClasses.map (.id G Smash.base) (map f) (collapseClasses U A X y) := by
  refine (StableClasses.map_map _ _ _ _ _).trans
    (Eq.trans ?_ (StableClasses.map_map _ _ _ _ _).symm)
  exact congrArg (fun k ↦ StableClasses.map _ k y) (collapse_naturality f)

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] in
theorem classesMap_surjective (P : DegreePair G) {X Y : PointedGSpace.{u} G} (f : X ⟶ Y) [IsIso f] :
    Function.Surjective (classesMap (K := K) P f) := fun y ↦
  ⟨classesMap P (inv f) y, by
    rw [← classesMap_comp, IsIso.inv_hom_id, classesMap_id]⟩

open scoped Classical in
/-- **The isomorphism** `⨁ ω_aᴳ(K; X) ≅ ⨁ ω_aᴳ(K; S^A ∧ X)` for `A = V ⊕ ℝⁿ`: for a stable map
`y : S^U ∧ K → S^A ∧ X` the class of `y` in degree `U - A` goes to the class of `y` in degree `U`.
-/
theorem sph_degreeClass (U A : GradedRep G) (X : C.FullSubcategory)
    (y : Classes K ((suspension A.Space).obj X.obj) (U, .zero G)) :
    ((stableHomotopyTheory C K).totalSuspension hC).sph A X
      (degreeClass (U, A) (collapseClasses U A X.obj y)) = degreeClass (U, .zero G) y := by
  obtain ⟨V, n⟩ := A
  induction n generalizing X with
  | zero =>
    obtain ⟨y, rfl⟩ := classesMap_surjective _ (repRelabel V X.obj) y
    have h1 : collapseClasses U ⟨V, 0⟩ X.obj (classesMap (U, .zero G) (repRelabel V X.obj) y) =
        pushSum K X.obj (repMarking V) U (SumIso.zeroSum ⟨V, 0⟩) y := by
      refine (StableClasses.map_map _ _ _ _ _).trans ?_
      exact congrArg (fun k ↦ StableClasses.map _ k y) (map_relabel_push (repMarking V).iso
        (repMarking V).map_smul _ (SumIso.zeroSum _).lin_smul _
          ((repMarking V).lin_smul (SumIso.zeroSum _)) (fun _ _ ↦ rfl) X.obj)
    rw [h1]
    exact (congrArg ((stableHomotopyTheory C K).push (hC.repRelabelHom V X))
      (susp_degreeClass (X := X) hC V (SumIso.zeroSum ⟨V, 0⟩) y)).trans
        (push_degreeClass (hC.repRelabelHom V X) y)
  | succ n ih =>
    obtain ⟨y, rfl⟩ := classesMap_surjective _ (linePush V n X.obj) y
    rw [collapseClasses_classesMap]
    refine (congrArg (fun x ↦ (stableHomotopyTheory C K).push (hC.linePushHom V n X)
      (((stableHomotopyTheory C K).totalSuspension hC).sph ⟨V, n⟩ (hC.lineObj X) x))
        (lineSusp_degreeClass (X := X) hC (lineSumIso V n) _)).trans ?_
    exact (congrArg ((stableHomotopyTheory C K).push (hC.linePushHom V n X))
      (ih (hC.lineObj X) y)).trans (push_degreeClass (hC.linePushHom V n X) y)

/-! ### The class of the identity -/

variable (K) in
/-- The class of the identity of `S^A ∧ K` in `ω₀ᴳ(S^A ∧ K; S^A ∧ K)`. -/
def idClass (A : GradedRep G) : Classes K K (A, A) := StableClasses.classOfMap _ _ (.id G _)

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The element of the class of the identity does not depend on `A`. -/
theorem degreeClass_idClass (A : GradedRep G) :
    degreeClass (A, A) (idClass K A) = degreeClass (.zero G, .zero G) (idClass K (.zero G)) := by
  let φ : SumIso A (.zero G) A := ⟨LinearEquiv.prodUnique (M₂ := PUnit), fun _ _ ↦ rfl, rfl⟩
  let D : DegreeHom (.zero G, .zero G) (A, A) := ⟨A, φ, φ⟩
  rw [← degreeClass_shift D]
  refine congrArg (degreeClass (A, A)) ?_
  refine Eq.symm ((congrArg (StableClasses.map _ _) (StableClasses.suspend_classOfMap
    (A := A.Space) (𝟙 ((suspension (GradedRep.zero G).Space).obj K)))).trans ?_)
  refine (StableClasses.map_classOfMap _ _ _ _ _).trans (congrArg (StableClasses.classOfMap _ _) ?_)
  have h1 : (sphereSumInv K.smul_pt φ.lin φ.lin_smul : (suspension A.Space).obj K ⟶
      (suspension A.Space).obj ((suspension (GradedRep.zero G).Space).obj K)) ≫
        (suspension A.Space).map (𝟙 _) ≫ push φ.lin φ.lin_smul K = 𝟙 _ := by
    rw [(suspension A.Space).map_id, Category.id_comp]
    exact hom_ext_apply (sphereSumHomeomorph K.smul_pt φ.lin).apply_symm_apply
  exact h1

variable (h₀ : C (pointedZeroSphere G))

open scoped Classical in
/-- **The operator of a stable map `z ∈ ω₀ᴳ(S^U; S^V)` on stable homotopy sends the class of the
identity to the class of `z`** in degree `U - V`. -/
theorem op_degreeClass_id
    (z : P.Classes (pointedZeroSphere G) (pointedZeroSphere G)) :
    ((stableHomotopyTheory C (pointedZeroSphere G)).totalSuspension hC).op z ⟨_, h₀⟩
      (degreeClass (.zero G, .zero G) (idClass (pointedZeroSphere G) (.zero G))) =
        degreeClass P z := by
  let S := (stableHomotopyTheory C (pointedZeroSphere G)).totalSuspension hC
  let X : C.FullSubcategory := ⟨_, h₀⟩
  obtain ⟨Q, D, h, hz⟩ := exists_shift_eq_classOfMap z
  rw [← S.op_shift D, ← degreeClass_shift D, hz, ← degreeClass_idClass Q.1]
  let y : Classes (pointedZeroSphere G) ((suspension Q.1.Space).obj (pointedZeroSphere G))
    (Q.1, .zero G) := StableClasses.classOfMap _ _
      (sphereSumInv _ (SumIso.zeroSum Q.1).lin (SumIso.zeroSum Q.1).lin_smul)
  have h1 : collapseClasses Q.1 Q.1 _ y = idClass (pointedZeroSphere G) Q.1 := by
    refine (StableClasses.map_classOfMap _ _ _ _ _).trans
      (congrArg (StableClasses.classOfMap _ _) ?_)
    exact Subtype.ext (EquivariantMap.ext
      (sphereSumHomeomorph _ (SumIso.zeroSum Q.1).lin).apply_symm_apply)
  have h2 : collapseClasses Q.1 Q.2 _ (classesMap (Q.1, .zero G) h y) =
      StableClasses.classOfMap _ _ (map h) := by
    rw [collapseClasses_classesMap, h1]
    exact StableClasses.map_classOfMap _ _ _ _ _
  have h3 := S.stableMap_classOfMap (P := Q) (X := X) (Y := X) (ObjectProperty.homMk h)
  have h4 : S.op (P := Q) (StableClasses.classOfMap _ _ (map h)) X =
      S.stableMap (P := Q) (X := X) (Y := X) (StableClasses.classOfMap _ _ (map h)) :=
    congrArg (S.stableMap (P := Q)) (StableClasses.smashSpace_zeroSphere _)
  refine (ConcreteCategory.bijective_of_isIso (S.sph Q.2 X)).1 ?_
  let e := degreeClass (Q.1, Q.1) (idClass (pointedZeroSphere G) Q.1)
  have h5 := congrArg (fun k ↦ k.hom e) h3
  have h8 : (S.op (P := Q) (StableClasses.classOfMap _ _ (map h)) X).hom e =
      (S.stableMap (P := Q) (X := X) (Y := X) (StableClasses.classOfMap _ _ (map h))).hom e :=
    congrArg (fun k ↦ k.hom e) h4
  refine (congrArg (S.sph Q.2 X).hom h8).trans (h5.trans ?_)
  have h6 := sph_degreeClass (K := pointedZeroSphere G) hC Q.1 Q.1 X y
  have h7 := sph_degreeClass (K := pointedZeroSphere G) hC Q.1 Q.2 X
    (classesMap (Q.1, .zero G) h y)
  rw [h1] at h6
  rw [h2] at h7
  refine Eq.trans ?_ h7.symm
  refine (congrArg ((stableHomotopyTheory C (pointedZeroSphere G)).push
    (ObjectProperty.homMk h : hC.sph Q.1 X ⟶ hC.sph Q.2 X)) h6).trans ?_
  exact push_degreeClass (ObjectProperty.homMk h : hC.sph Q.1 X ⟶ hC.sph Q.2 X) y

end Theory

end TopComb
