module

public import TopComb.EquivariantHomotopy.CohomotopyProductsLie.SpaceRings
public import TopComb.EquivariantHomotopy.CohomotopyProducts.SignedProducts
public import TopComb.EquivariantHomotopy.StableTheoryLie.FiniteTheories

/-!
# The graded rings of stable cohomotopy of a finite group

Let `G` be a finite group and let `𝒜` be a class of complex representations of `G`. The inclusion of
`𝒜` into the class of all representations induces ring homomorphisms from the graded ring
`CohomotopyRingOver 𝒜` of the stable maps of spheres to the ring `CohomotopyRing G`, and from the
graded ring `SpaceCohomotopyOver 𝒜 X` of the stable cohomotopy of a `G`-space `X` to the ring
`SpaceCohomotopy G X`. They are isomorphisms if `𝒜` consists of all representations, for example for
the class of the continuous representations of a discrete finite group.

* `ClassSumOver.toClassSum`: the homomorphism on the sums of the groups of stable maps, with the
  rules for the composition, the products of a diagonal map, the induced maps and the sign.
* `CohomotopyRingOver.toCohomotopyRing`, `SpaceCohomotopyOver.toSpaceCohomotopy`: the ring
  homomorphisms.
* `CohomotopyRingOver.finiteEquiv`, `SpaceCohomotopyOver.finiteEquiv`: the ring isomorphisms for the
  continuous representations of a discrete finite group.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

universe u

namespace TopComb

open PointedGSpace AdmissibleReps

variable {G : Type u} [Group G] {𝒜 : AdmissibleReps G}

/-- The comparison of the stable classes commutes with the shift homomorphisms. -/
theorem DegreeHomOver.toStableClasses_shift {P Q : DegreePairOver 𝒜} {K X : PointedGSpace.{u} G}
    (D : DegreeHomOver P Q) (z : P.Classes K X) :
    StableClassesOver.toStableClasses 𝒜 _ _ (D.shift K X z) =
      DegreeHom.shift K X (P := P.toPair) (Q := Q.toPair) ⟨D.A.toGradedRep, D.φ, D.ψ⟩
        (StableClassesOver.toStableClasses 𝒜 _ _ z) :=
  (StableClassesOver.toStableClasses_mapHom _ _ _).trans
    (congrArg _ (StableClassesOver.toStableClasses_suspendHom _ z))

variable [Finite G]

/-- Pairs over a class `𝒜` of the same degree have the same degree in `R(G) × ℤ`. -/
theorem DegreePairOver.degree_toPair_congr {P Q : DegreePairOver 𝒜} (h : P.degree = Q.degree) :
    P.toPair.degree = Q.toPair.degree := by
  obtain ⟨N, ⟨D⟩, ⟨D'⟩⟩ := DegreePairOver.exists_common h
  let E : DegreeHom P.toPair N.toPair := ⟨D.A.toGradedRep, D.φ, D.ψ⟩
  let E' : DegreeHom Q.toPair N.toPair := ⟨D'.A.toGradedRep, D'.φ, D'.ψ⟩
  exact E.degree_eq.trans E'.degree_eq.symm

/-- The comparison of the stable classes commutes with the canonical isomorphisms. -/
theorem DegreePairOver.toStableClasses_transition {P Q : DegreePairOver 𝒜}
    {K X : PointedGSpace.{u} G} (h : P.degree = Q.degree) (z : P.Classes K X) :
    StableClassesOver.toStableClasses 𝒜 _ _ (DegreePairOver.transition K X h z) =
      DegreePair.transition (P := P.toPair) (Q := Q.toPair) K X (degree_toPair_congr h)
        (StableClassesOver.toStableClasses 𝒜 _ _ z) := by
  obtain ⟨N, ⟨D⟩, ⟨D'⟩⟩ := DegreePairOver.exists_common h
  let E : DegreeHom P.toPair N.toPair := ⟨D.A.toGradedRep, D.φ, D.ψ⟩
  let E' : DegreeHom Q.toPair N.toPair := ⟨D'.A.toGradedRep, D'.φ, D'.ψ⟩
  refine DegreePair.eq_transition (R := N.toPair) _ E E' ?_
  refine (D'.toStableClasses_shift _).symm.trans (Eq.trans ?_ (D.toStableClasses_shift z))
  exact congrArg _ (DegreePairOver.transition_spec h D D' z)

theorem DegreePairOver.topEquiv_symm_transition {P Q : DegreePairOver (⊤ : AdmissibleReps G)}
    {K X : PointedGSpace.{u} G} (h : P.degree = Q.degree)
    (h' : P.toPair.degree = Q.toPair.degree) (z : P.toPair.Classes K X) :
    (StableClassesOver.topEquiv.symm (DegreePair.transition K X h' z) : Q.Classes K X) =
      DegreePairOver.transition K X h (StableClassesOver.topEquiv.symm z) := by
  obtain ⟨w, rfl⟩ := (StableClassesOver.topEquiv : P.Classes K X ≃+ _).surjective z
  have h1 : DegreePair.transition K X h' (StableClassesOver.topEquiv w) =
      StableClassesOver.topEquiv (DegreePairOver.transition K X h w) :=
    (toStableClasses_transition h w).symm
  rw [h1, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

namespace ClassSumOver

variable {X X' Y Y' Z K : PointedGSpace.{u} G}

variable (𝒜 X Y) in
/-- **The comparison homomorphism** from the sum of the groups of stable maps over a class `𝒜` of
representations of a finite group to the sum over all representations. -/
def toClassSum : ClassSumOver 𝒜 X Y →+ ClassSum X Y :=
  lift fun a ↦ (TopComb.degreeClass (StableOver.pairOf a).toPair).comp
    (StableClassesOver.toStableClasses 𝒜 _ _)

theorem toClassSum_degreeClass (P : DegreePairOver 𝒜) (z : P.Classes X Y) :
    toClassSum 𝒜 X Y (degreeClass P z) =
      TopComb.degreeClass P.toPair (StableClassesOver.toStableClasses 𝒜 _ _ z) :=
  lift_degreeClass (fun P : DegreePairOver 𝒜 ↦ (TopComb.degreeClass (K := X) (X := Y) P.toPair).comp
    (StableClassesOver.toStableClasses 𝒜 _ _)) (fun {_ Q} h z ↦
      (congrArg (TopComb.degreeClass Q.toPair)
        (DegreePairOver.toStableClasses_transition h z)).trans
          (TopComb.degreeClass_transition _ _)) P z

/-- The comparison is compatible with the composition. -/
theorem toClassSum_comp (x : ClassSumOver 𝒜 Y Z) (y : ClassSumOver 𝒜 X Y) :
    toClassSum 𝒜 X Z (comp x y) = ClassSum.comp (toClassSum 𝒜 Y Z x) (toClassSum 𝒜 X Y y) := by
  induction x, y using induction₂ with
  | of A B D w z =>
    rw [comp_degreeClass, toClassSum_degreeClass, toClassSum_degreeClass, toClassSum_degreeClass]
    refine Eq.trans ?_ (ClassSum.comp_degreeClass (A := A.toGradedRep) (B := B.toGradedRep)
      (D := D.toGradedRep) _ _).symm
    exact congrArg _ (StableClassesOver.toStableClasses_comp w z)
  | add_left x x' y h h' => simp only [map_add, AddMonoidHom.add_apply, h, h']
  | add_right x y y' h h' => simp only [map_add, h, h']

theorem toClassSum_id : toClassSum 𝒜 X X (id X) = ClassSum.id X := by
  refine (toClassSum_degreeClass _ _).trans ?_
  refine Eq.trans ?_ (ClassSum.id_eq (X := X) (GradedRepOver.zero 𝒜).toGradedRep).symm
  exact congrArg _ (StableClassesOver.toStableClasses_ofMap _)

/-- The comparison is compatible with the products of a map `Y → K ∧ Y'`. -/
theorem toClassSum_capSum (θ : SmashMap K Y Y') (x : ClassSumOver 𝒜 K (pointedZeroSphere G)) :
    toClassSum 𝒜 Y Y' (capSum θ x) = ClassSum.capSum θ (toClassSum 𝒜 _ _ x) := by
  induction x using induction_on with
  | of P z =>
    rw [capSum_degreeClass, toClassSum_degreeClass, toClassSum_degreeClass,
      ClassSum.capSum_degreeClass]
    exact congrArg _ (StableClassesOver.toStableClasses_cap _ _ z)
  | add x y h h' => rw [map_add, map_add, map_add, map_add, h, h']

/-- The comparison is compatible with the induced maps. -/
theorem toClassSum_pull (f : X' ⟶ X) (x : ClassSumOver 𝒜 X Y) :
    toClassSum 𝒜 X' Y (pull f x) = ClassSum.pull f (toClassSum 𝒜 X Y x) := by
  induction x using induction_on with
  | of P z =>
    rw [pull_degreeClass, toClassSum_degreeClass, toClassSum_degreeClass,
      ClassSum.pull_degreeClass]
    exact congrArg _ (StableClassesOver.toStableClasses_mapHom _ _ z)
  | add x y h h' => rw [map_add, map_add, map_add, map_add, h, h']

/-- The comparison is compatible with the sign. -/
theorem toClassSum_sign (x : ClassSumOver 𝒜 X Y) :
    toClassSum 𝒜 X Y (sign x) = ClassSum.sign (toClassSum 𝒜 X Y x) := by
  induction x using induction_on with
  | of P z =>
    rw [sign_degreeClass, map_zsmul, toClassSum_degreeClass, ClassSum.sign_degreeClass]
    rfl
  | add x y h h' => rw [map_add, map_add, map_add, map_add, h, h']

/-- The pair `P` as a pair over the class of all representations. -/
abbrev _root_.TopComb.DegreePair.toTop (P : DegreePair G) : DegreePairOver (⊤ : AdmissibleReps G) :=
  (⟨P.1, mem_top _⟩, ⟨P.2, mem_top _⟩)

variable (X Y) in
/-- The element of a stable map over the class of all representations. -/
def topClass (P : DegreePair G) : P.Classes X Y →+ ClassSumOver (⊤ : AdmissibleReps G) X Y :=
  (degreeClass P.toTop).comp
    (StableClassesOver.topEquiv.symm : P.Classes X Y ≃+ P.toTop.Classes X Y).toAddMonoidHom

theorem topClass_transition {P Q : DegreePair G} (h : P.degree = Q.degree) (z : P.Classes X Y) :
    topClass X Y Q (DegreePair.transition X Y h z) = topClass X Y P z := by
  have h1 : P.toTop.degree = Q.toTop.degree := topDegreeEquiv.injective
    ((P.toTop.degree_toPair).symm.trans (h.trans Q.toTop.degree_toPair))
  exact (congrArg (degreeClass Q.toTop) (DegreePairOver.topEquiv_symm_transition
    (P := P.toTop) (Q := Q.toTop) h1 h z)).trans (degreeClass_transition h1 _)

variable (X Y) in
/-- The inverse of the comparison homomorphism for the class of all representations. -/
def ofClassSum : ClassSum X Y →+ ClassSumOver (⊤ : AdmissibleReps G) X Y :=
  ClassSum.lift fun a ↦ topClass X Y (pairOf a)

theorem ofClassSum_degreeClass (P : DegreePair G) (z : P.Classes X Y) :
    ofClassSum X Y (TopComb.degreeClass P z) = topClass X Y P z :=
  ClassSum.lift_degreeClass (topClass X Y) topClass_transition P z

omit [Finite G] in
theorem topClass_toStableClasses (P : DegreePairOver (⊤ : AdmissibleReps G))
    (z : P.Classes X Y) :
    topClass X Y P.toPair (StableClassesOver.toStableClasses ⊤ _ _ z) = degreeClass P z := by
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := P
  have h1 : (StableClassesOver.topEquiv.symm (StableClassesOver.toStableClasses ⊤ _ _ z) :
      DegreePairOver.Classes X Y (⟨A, hA⟩, ⟨B, hB⟩)) = z :=
    StableClassesOver.topEquiv.symm_apply_apply z
  exact congrArg (degreeClass (K := X) (X := Y) (⟨A, hA⟩, ⟨B, hB⟩)) h1

theorem ofClassSum_toClassSum (x : ClassSumOver (⊤ : AdmissibleReps G) X Y) :
    ofClassSum X Y (toClassSum ⊤ X Y x) = x := by
  induction x using induction_on with
  | of P z =>
    exact (congrArg (ofClassSum X Y) (toClassSum_degreeClass P z)).trans
      ((ofClassSum_degreeClass P.toPair _).trans (topClass_toStableClasses P z))
  | add x y h h' => rw [map_add, map_add, h, h']

theorem toClassSum_ofClassSum (x : ClassSum X Y) :
    toClassSum ⊤ X Y (ofClassSum X Y x) = x := by
  induction x using ClassSum.induction_on with
  | of P z =>
    have h1 : StableClassesOver.toStableClasses ⊤ _ _
        (StableClassesOver.topEquiv.symm z : P.toTop.Classes X Y) = z :=
      StableClassesOver.topEquiv.apply_symm_apply z
    exact (congrArg (toClassSum ⊤ X Y) (ofClassSum_degreeClass P z)).trans
      ((toClassSum_degreeClass P.toTop _).trans (congrArg (TopComb.degreeClass P) h1))
  | add x y h h' => rw [map_add, map_add, h, h']

/-- **The comparison is bijective** if all representations are admissible. -/
theorem bijective_toClassSum (h : 𝒜 = ⊤) : Function.Bijective (toClassSum 𝒜 X Y) := by
  subst h
  exact Function.bijective_iff_has_inverse.2
    ⟨ofClassSum X Y, ofClassSum_toClassSum, toClassSum_ofClassSum⟩

end ClassSumOver

namespace CohomotopyRingOver

variable (𝒜) in
/-- **The ring homomorphism** from the graded ring of the stable maps of spheres over a class `𝒜` of
representations of a finite group to the ring over all representations. -/
def toCohomotopyRing : CohomotopyRingOver 𝒜 →+* CohomotopyRing G where
  toFun := ClassSumOver.toClassSum 𝒜 (pointedZeroSphere G) (pointedZeroSphere G)
  map_zero' := map_zero (ClassSumOver.toClassSum 𝒜 (pointedZeroSphere G) (pointedZeroSphere G))
  map_add' := map_add (ClassSumOver.toClassSum 𝒜 (pointedZeroSphere G) (pointedZeroSphere G))
  map_one' := ClassSumOver.toClassSum_id
  map_mul' x y := (ClassSumOver.toClassSum_comp x y).trans (ClassSum.comp_eq_mul _ _)

theorem toCohomotopyRing_ofPair (P : DegreePairOver 𝒜) (z : Maps P) :
    toCohomotopyRing 𝒜 (ofPair P z) =
      CohomotopyRing.ofPair P.toPair (StableClassesOver.toStableClasses 𝒜 _ _ z) :=
  ClassSumOver.toClassSum_degreeClass P z

variable (G) in
/-- **The graded ring of the stable maps of spheres of a discrete finite group** over the continuous
representations is the ring over all representations. -/
def finiteEquiv [TopologicalSpace G] [DiscreteTopology G] :
    CohomotopyRingOver (AdmissibleReps.continuous G) ≃+* CohomotopyRing G :=
  .ofBijective (toCohomotopyRing _) (ClassSumOver.bijective_toClassSum (continuous_eq_top (G := G)))

end CohomotopyRingOver

namespace SpaceCohomotopyOver

variable {X X' : Type u} [TopologicalSpace X] [MulAction G X] [TopologicalSpace X']
  [MulAction G X']

variable (𝒜 X) in
/-- **The ring homomorphism** from the graded ring of the stable cohomotopy of `X` over a class `𝒜`
of representations of a finite group to the ring over all representations. -/
def toSpaceCohomotopy : SpaceCohomotopyOver 𝒜 X →+* SpaceCohomotopy G X where
  toFun := ClassSumOver.toClassSum 𝒜 (addBasepoint X) (pointedZeroSphere G)
  map_zero' := map_zero (ClassSumOver.toClassSum 𝒜 (addBasepoint X) (pointedZeroSphere G))
  map_add' := map_add (ClassSumOver.toClassSum 𝒜 (addBasepoint X) (pointedZeroSphere G))
  map_one' := (ClassSumOver.toClassSum_pull _ _).trans
    (congrArg (ClassSum.pull (counit X)) ClassSumOver.toClassSum_id)
  map_mul' x y := (ClassSumOver.toClassSum_comp (Y := addBasepoint X) x _).trans
    (congrArg (fun z ↦ ClassSum.comp (Y := addBasepoint X)
      (ClassSumOver.toClassSum 𝒜 (addBasepoint X) (pointedZeroSphere G) x) z)
        (ClassSumOver.toClassSum_capSum _ y))

theorem toSpaceCohomotopy_ofPair (P : DegreePairOver 𝒜) (z : Maps X P) :
    toSpaceCohomotopy 𝒜 X (ofPair P z) =
      SpaceCohomotopy.ofPair P.toPair (StableClassesOver.toStableClasses 𝒜 _ _ z) :=
  ClassSumOver.toClassSum_degreeClass P z

/-- The comparison is compatible with the restriction homomorphisms. -/
theorem toSpaceCohomotopy_restrict (f : EquivariantMap G X' X) (x : SpaceCohomotopyOver 𝒜 X) :
    toSpaceCohomotopy 𝒜 X' (restrict f x) =
      SpaceCohomotopy.restrict f (toSpaceCohomotopy 𝒜 X x) := ClassSumOver.toClassSum_pull _ x

/-- The comparison is compatible with the homomorphisms from the stable cohomotopy of a point. -/
theorem toSpaceCohomotopy_ofPoint (r : CohomotopyRingOver 𝒜) :
    toSpaceCohomotopy 𝒜 X (ofPoint 𝒜 X r) =
      SpaceCohomotopy.ofPoint G X (CohomotopyRingOver.toCohomotopyRing 𝒜 r) :=
  ClassSumOver.toClassSum_pull _ r

variable (G X) in
/-- **The graded ring of the stable cohomotopy of `X` for a discrete finite group** over the
continuous representations is the ring over all representations. -/
def finiteEquiv [TopologicalSpace G] [DiscreteTopology G] :
    SpaceCohomotopyOver (AdmissibleReps.continuous G) X ≃+* SpaceCohomotopy G X :=
  .ofBijective (toSpaceCohomotopy _ X)
    (ClassSumOver.bijective_toClassSum (continuous_eq_top (G := G)))

end SpaceCohomotopyOver

end TopComb
