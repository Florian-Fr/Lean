module

public import TopComb.EquivariantHomotopy.CohomotopyProductsLie.TheoryModules

/-!
# The operators on stable homotopy over a class of representations

Let `𝒜` be a class of complex representations of a group `G`. For stable equivariant homotopy over
`𝒜` the operator of a stable map `z : S^U → S^V` sends the class of the identity of `S⁰` to the
element of degree `U - V` which is given by `z`. Therefore the operators on this homology theory
determine `z` (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, (6.8), p. 144 and III §3,
p. 193–194).

* `StableClassesOver.suspendHom_stableClassOver_eq_ofMap`,
  `DegreePairOver.exists_shift_eq_ofMap`: each stable map becomes the class of a map after a
  suspension.
* `ClassSumOver.sph_degreeClass`: the suspension isomorphisms on the elements of stable maps.
* `ClassSumOver.stableMap_id`: the operator of `z` sends the class of the identity to the class of
  `z`.
* `ClassSumOver.total_id`: the operators determine the stable maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

open scoped DirectSum

universe u v w

namespace TopComb

open PointedGSpace DegreePairOver StableClassesOver AdmissibleReps

variable {G : Type u} [Group G] {𝒜 : AdmissibleReps G}

/-! ### Stable maps as classes of maps -/

namespace StableClassesOver

variable {X Y : PointedGSpace.{u} G}

/-- The suspension maps are compatible with isomorphisms of representations. -/
theorem mapHom_relabel_suspendHom {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [DistribMulAction G A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] [DistribMulAction G B]
    (e : A ≃ₗ[ℝ] B) (he : ∀ (g : G) a, e (g • a) = g • e a)
    (e' : B ≃ₗ[ℝ] A) (he' : ∀ (g : G) a, e' (g • a) = g • e' a) (h : ∀ b, e (e' b) = b)
    (z : StableClassesOver 𝒜 X.smul_pt Y.smul_pt) :
    StableClassesOver.mapHom (PointedGSpace.map (relabel e' he' X))
        (PointedGSpace.map (relabel e he Y)) (suspendHom A z) =
      (suspendHom B z : StableClassesOver 𝒜 (suspBase B X.smul_pt) (suspBase B Y.smul_pt)) := by
  induction z using stableClassOver_induction with | _ M hM c
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  refine (congrArg _ (suspendHom_stableClassOver A hM _)).trans
    (Eq.trans ?_ (suspendHom_stableClassOver B hM _).symm)
  refine (mapHom_stableClassOver _ _ _ _).trans
    (congrArg (fun k ↦ stableClassOver hM (.mk k)) ?_)
  have h1 : ∀ {Z : PointedGSpace.{u} G} (a : A) (y : RepSuspension G M Z.smul_pt),
      (repSmashMap (suspBase A Z.smul_pt) (suspBase B Z.smul_pt) M
        (PointedGSpace.map (relabel e he Z))).1 (insertPoint Z.smul_pt a y) =
          insertPoint Z.smul_pt (e a) y :=
      fun {Z} a y ↦ by
    induction y using Smash.mk_induction with
    | h m z =>
      rw [insertPoint_mk_onePoint, insertPoint_mk_onePoint]
      rfl
  have h2 : ∀ {Z : PointedGSpace.{u} G} (b : B) (y : RepSuspension G M Z.smul_pt),
      (repSmashMap (suspBase B Z.smul_pt) (suspBase A Z.smul_pt) M
        (PointedGSpace.map (relabel e' he' Z))).1 (insertPoint Z.smul_pt b y) =
          insertPoint Z.smul_pt (e' b) y :=
      fun {Z} a y ↦ by
    induction y using Smash.mk_induction with
    | h m z =>
      rw [insertPoint_mk_onePoint, insertPoint_mk_onePoint]
      rfl
  refine Subtype.ext (EquivariantMap.ext fun y ↦ ?_)
  obtain ⟨b, y, rfl⟩ := exists_insertPoint_eq X.smul_pt y
  refine (congrArg (fun z ↦ (repSmashMap (suspBase A Y.smul_pt) (suspBase B Y.smul_pt) M
    (PointedGSpace.map (relabel e he Y))).1 ((suspendMap A f).1 z)) (h2 b y)).trans ?_
  refine (congrArg (repSmashMap (suspBase A Y.smul_pt) (suspBase B Y.smul_pt) M
    (PointedGSpace.map (relabel e he Y))).1 (suspendMap_insertPoint f (e' b) y)).trans
      ((h1 _ _).trans ?_)
  rw [h]
  exact (suspendMap_insertPoint f b y).symm

/-- **The suspension of the class of `f : S^M ∧ X → S^M ∧ Y`** with the representation `M` of the
class `𝒜` is the class of the map `f`. -/
theorem suspendHom_stableClassOver_eq_ofMap {M : ComplexRep G} (hM : M ∈ 𝒜)
    (f : PointedEquivariantMap G (RepSuspension G M X.smul_pt) (RepSuspension G M Y.smul_pt)
      Smash.base Smash.base) :
    suspendHom M (stableClassOver hM (.mk f)) =
      ofMap 𝒜 (suspBase M X.smul_pt) (suspBase M Y.smul_pt) f := by
  refine (suspendHom_stableClassOver M hM _).trans
    (Eq.trans ?_ (stableClassOver_mk_repSmashMap hM f))
  refine congrArg (stableClassOver hM) (assocClasses.injective ?_)
  rw [assocClasses_suspendRep]
  refine (stabClasses_eq_of_complex (swapIso M M ℂ) (.refl ℂ (M × M)) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (.mk f)).trans ?_
  refine congrArg PointedEquivariantHomotopyClasses.mk
    (eq_stabMap_of_translate X.smul_pt Y.smul_pt (.refl ℝ (M × M)) (fun _ _ ↦ rfl) _
      fun u z ↦ ?_).symm
  have h1 : ∀ {Z : PointedGSpace.{u} G} (y : RepSuspension G M Z.smul_pt),
      translate Z.smul_pt (.refl ℝ (M × M)) u y =
        (assocMap Z.smul_pt).1 (Smash.mk (u : OnePoint M) y) := fun {Z} y ↦ by
    induction y using RepSuspension.induction with
    | hbase =>
      rw [translate_base]
      exact (((assocMap Z.smul_pt).1.congr_arg (Smash.mk_right _)).trans
        (assocMap Z.smul_pt).2).symm
    | hmk v x => exact (translate_mk ..).trans (assocMap_mk Z.smul_pt u v x).symm
  rw [h1, h1]
  refine (congrArg (fun y ↦ (assocMap Y.smul_pt).1 ((repSmashMap _ _ M f).1 y))
    (assocInv_assocMap X.smul_pt _)).trans ?_
  rfl

/-- The maps induced by `α` and `β` send the class of `f` to the class of `β f α`. -/
theorem mapHom_ofMap {X' Y' : PointedGSpace.{u} G}
    (α : PointedEquivariantMap G X' X X'.pt X.pt) (β : PointedEquivariantMap G Y Y' Y.pt Y'.pt)
    (f : PointedEquivariantMap G X Y X.pt Y.pt) :
    (mapHom α β (ofMap 𝒜 X.smul_pt Y.smul_pt f) : StableClassesOver 𝒜 X'.smul_pt Y'.smul_pt) =
      ofMap 𝒜 _ _ ((β.comp f).comp α) := by
  rw [mapHom_eq_comp, ← ofMap_comp, ← ofMap_comp]
  rfl

end StableClassesOver

/-- **Each element of `ω₀ᴳ(S^U ∧ K; S^V ∧ X)` becomes the class of a map** after suspension with a
representation of the class. -/
theorem DegreePairOver.exists_shift_eq_ofMap {K X : PointedGSpace.{u} G} {P : DegreePairOver 𝒜}
    (z : P.Classes K X) :
    ∃ (Q : DegreePairOver 𝒜) (D : DegreeHomOver P Q)
      (h : (suspension Q.1.Space).obj K ⟶ (suspension Q.2.Space).obj X),
      D.shift K X z = StableClassesOver.ofMap 𝒜 _ _ (map h) := by
  induction z using stableClassOver_induction with | _ M hM c
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  let A : GradedRepOver 𝒜 := ⟨⟨M, 0⟩, hM⟩
  let D : DegreeHomOver P (GradedRepOver.sum A P.1, GradedRepOver.sum A P.2) :=
    ⟨A, GradedRepOver.toSum _ _, GradedRepOver.toSum _ _⟩
  let m := TopComb.repMarking M
  have hm : ∀ (g : G) a, m.iso.symm (g • a) = g • m.iso.symm a := fun _ _ ↦ rfl
  let k : (suspension M).obj ((suspension P.1.Space).obj K) ⟶
    (suspension M).obj ((suspension P.2.Space).obj X) := f
  refine ⟨_, D, (sphereSumInv K.smul_pt D.φ.lin D.φ.lin_smul : _ ⟶ (suspension A.Space).obj
    ((suspension P.1.Space).obj K)) ≫ relabel m.iso.symm hm _ ≫ k ≫ relabel m.iso m.map_smul _ ≫
      push D.ψ.lin D.ψ.lin_smul X, ?_⟩
  refine (congrArg (StableClassesOver.mapHom _ _) (mapHom_relabel_suspendHom
    (X := (suspension P.1.Space).obj K)
    (Y := (suspension P.2.Space).obj X) m.iso m.map_smul m.iso.symm hm
      m.iso.apply_symm_apply (stableClassOver hM (.mk f))).symm).trans ?_
  refine (congrArg (fun y ↦ StableClassesOver.mapHom _ _ (StableClassesOver.mapHom _ _ y))
    (suspendHom_stableClassOver_eq_ofMap (X := (suspension P.1.Space).obj K)
      (Y := (suspension P.2.Space).obj X) hM f)).trans ?_
  refine (congrArg _ (mapHom_ofMap (X := (suspension M).obj ((suspension P.1.Space).obj K))
    (Y := (suspension M).obj ((suspension P.2.Space).obj X)) (X' := (suspension A.Space).obj
      ((suspension P.1.Space).obj K)) (Y' := (suspension A.Space).obj
      ((suspension P.2.Space).obj X)) _ _ _)).trans ?_
  refine (mapHom_ofMap (X := (suspension A.Space).obj ((suspension P.1.Space).obj K))
    (Y := (suspension A.Space).obj ((suspension P.2.Space).obj X))
    (X' := (suspension (GradedRepOver.sum A P.1).Space).obj K)
    (Y' := (suspension (GradedRepOver.sum A P.2).Space).obj X) _ _ _).trans ?_
  rfl

namespace ClassSumOver

variable {C : ObjectProperty (PointedGSpace.{u} G)} {K : PointedGSpace.{u} G}
  {P Q : DegreePairOver 𝒜}

/-! ### The elements of pairs and the suspension isomorphisms -/

open scoped Classical in
/-- The class of a stable map to `S^E ∧ X` in the sum of all degrees, by the suspension isomorphism
of the marking `E`. -/
theorem degreeClass_of_pushSum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DistribMulAction G E] (m : MarkingOver 𝒜 E) {U V N : GradedRepOver 𝒜}
    (μ : SumIsoOver V m.gr N) {X : PointedGSpace.{u} G} {a b : 𝒜.RepGroup × ℤ}
    (h : a + m.gr.degree = b) (ha : DegreePairOver.degree (U, N) = a)
    (y : Classes K ((suspension E).obj X) (U, V)) :
    ofDegree K _ b (StableOver.degreeSuspend m K X h (transition K X
      (ha.trans (StableOver.degree_pairOf a).symm) (pushSum K X m U μ y))) =
        degreeClass (U, V) y := by
  have hb : DegreePairOver.degree (U, V) = b := by
    subst h ha
    change U.degree - V.degree = U.degree - N.degree + _
    rw [← GradedRepOver.degree_add μ]
    abel
  subst hb
  refine congrArg (ofDegree K _ _) ?_
  let ν := GradedRepOver.toSum (StableOver.pairOf (DegreePairOver.degree (U, V))).2 m.gr
  refine (pushSum K X m _ ν).injective ((StableOver.pushSum_degreeSuspend m h ν _).trans ?_)
  refine (transition_trans _ _ _).trans (pushSum_transition m μ ν _ _ y).symm

variable {X Y : C.FullSubcategory}

open scoped Classical in
/-- Induced maps on the elements of the pairs. -/
theorem theory_push_degreeClass (f : X ⟶ Y) (z : P.Classes K X.obj) :
    (stableHomotopyTheoryOver 𝒜 C K).push f (degreeClass P z) =
      degreeClass P (StableOver.classesMap P f.hom z) := by
  refine ((stableHomotopyTheoryOver 𝒜 C K).push_of f P.degree (transition K X.obj
    (StableOver.degree_pairOf P.degree).symm z)).trans (congrArg (ofDegree K Y.obj P.degree) ?_)
  have h1 := transition_map (StableOver.degree_pairOf P.degree).symm (𝟙 K) f.hom z
  rw [repSmashMap_id_hom, repSmashMap_id_hom] at h1
  exact h1.symm

variable (hC : IsGradedActionStable 𝒜 C)

open scoped Classical in
/-- The shift of the degree by `V` on the classes of stable maps to `S^V ∧ X`. -/
theorem repShift_degreeClass {V : ComplexRep G} (hV : V ∈ 𝒜) {U V' N : GradedRepOver 𝒜}
    (μ : SumIsoOver V' (StableOver.repMarking hV).gr N)
    (y : Classes K ((suspension V).obj X.obj) (U, V')) :
    (stableHomotopyTheoryOver 𝒜 C K).repShift hC hV X
      (degreeClass (U, N) (pushSum K X.obj (StableOver.repMarking hV) U μ y)) =
        degreeClass (U, V') y := by
  rw [degreeClass_apply]
  exact (StableHomologyTheoryOver.repShift_of hC (stableHomotopyTheoryOver 𝒜 C K) hV X _ _).trans
    (degreeClass_of_pushSum (StableOver.repMarking hV) μ
      (StableOver.degree_add_repMarking _ hV) rfl y)

open scoped Classical in
/-- The shift of the degree by `1` on the classes of stable maps to `S¹ ∧ X`. -/
theorem lineShift_degreeClass {U V' N : GradedRepOver 𝒜}
    (μ : SumIsoOver V' (StableOver.lineMarking 𝒜).gr N)
    (y : Classes K ((suspension (TrivialRep G 1)).obj X.obj) (U, V')) :
    (stableHomotopyTheoryOver 𝒜 C K).lineShift hC X
      (degreeClass (U, N) (pushSum K X.obj (StableOver.lineMarking 𝒜) U μ y)) =
        degreeClass (U, V') y := by
  rw [degreeClass_apply]
  exact (StableHomologyTheoryOver.lineShift_of hC (stableHomotopyTheoryOver 𝒜 C K) X _ _).trans
    (degreeClass_of_pushSum (StableOver.lineMarking 𝒜) μ
      (StableOver.degree_add_lineMarking _) rfl y)

/-- The isomorphism `ω₀ᴳ(S^U ∧ K; S^0 ∧ S^A ∧ X) → ω₀ᴳ(S^U ∧ K; S^A ∧ X)`. -/
def collapseClasses (U A : GradedRepOver 𝒜) (X : PointedGSpace.{u} G) :
    Classes K ((suspension A.Space).obj X) (U, .zero 𝒜) →+ Classes K X (U, A) :=
  StableClassesOver.mapHom (.id G Smash.base) (map (collapse A.toGradedRep X))

/-- The collapse maps are natural with respect to `G`-maps `S^A ∧ X → S^B ∧ Y`. -/
theorem collapseClasses_classesMap {U A B : GradedRepOver 𝒜} {X Y : PointedGSpace.{u} G}
    (f : (suspension A.Space).obj X ⟶ (suspension B.Space).obj Y)
    (y : Classes K ((suspension A.Space).obj X) (U, .zero 𝒜)) :
    collapseClasses U B Y (StableOver.classesMap (U, .zero 𝒜) f y) =
      StableClassesOver.mapHom (.id G Smash.base) (map f) (collapseClasses U A X y) := by
  refine (StableClassesOver.mapHom_mapHom _ _ _ _ _).trans
    (Eq.trans ?_ (StableClassesOver.mapHom_mapHom _ _ _ _ _).symm)
  exact congrArg (fun k ↦ StableClassesOver.mapHom _ k y) (collapse_naturality f)

/-- An isomorphism `X ≅ Y` induces surjective maps of the groups of stable maps. -/
theorem classesMap_surjective (P : DegreePairOver 𝒜) {X Y : PointedGSpace.{u} G} (f : X ⟶ Y)
    [IsIso f] : Function.Surjective (StableOver.classesMap (K := K) P f) := fun y ↦
  ⟨StableOver.classesMap P (inv f) y, by
    rw [← StableOver.classesMap_comp, IsIso.inv_hom_id, StableOver.classesMap_id]⟩

variable [C.IsClosedUnderIsomorphisms]

open scoped Classical in
/-- **The isomorphism** `⨁ ω_aᴳ(K; X) ≅ ⨁ ω_aᴳ(K; S^A ∧ X)` for `A = V ⊕ ℝⁿ`: for a stable map
`y : S^U ∧ K → S^A ∧ X` the class of `y` in degree `U - A` goes to the class of `y` in degree `U`.
-/
theorem sph_degreeClass (U A : GradedRepOver 𝒜) (X : C.FullSubcategory)
    (y : Classes K ((suspension A.Space).obj X.obj) (U, .zero 𝒜)) :
    ((stableHomotopyTheoryOver 𝒜 C K).totalSuspension hC).sph A X
      (degreeClass (U, A) (collapseClasses U A X.obj y)) = degreeClass (U, .zero 𝒜) y := by
  obtain ⟨⟨V, n⟩, hV⟩ := A
  induction n generalizing X with
  | zero =>
    obtain ⟨y, rfl⟩ := classesMap_surjective _ (repRelabel V X.obj) y
    let ν : SumIsoOver (.zero 𝒜) (StableOver.repMarking hV).gr ⟨⟨V, 0⟩, hV⟩ :=
      SumIso.zeroSum ⟨V, 0⟩
    have h1 : collapseClasses U ⟨⟨V, 0⟩, hV⟩ X.obj
        (StableOver.classesMap (U, .zero 𝒜) (repRelabel V X.obj) y) =
        pushSum K X.obj (StableOver.repMarking hV) U ν y := by
      refine (StableClassesOver.mapHom_mapHom _ _ _ _ _).trans ?_
      exact congrArg (fun k ↦ StableClassesOver.mapHom _ k y)
        (map_relabel_push (TopComb.repMarking V).iso
        (TopComb.repMarking V).map_smul _ (SumIso.zeroSum _).lin_smul _
          ((TopComb.repMarking V).lin_smul (SumIso.zeroSum _)) (fun _ _ ↦ rfl) X.obj)
    rw [h1]
    exact (congrArg ((stableHomotopyTheoryOver 𝒜 C K).push (hC.repRelabelHom hV X))
      (repShift_degreeClass (X := X) hC hV ν y)).trans
        (theory_push_degreeClass (hC.repRelabelHom hV X) y)
  | succ n ih =>
    obtain ⟨y, rfl⟩ := classesMap_surjective _ (linePush V n X.obj) y
    let ν : SumIsoOver ⟨⟨V, n⟩, hV⟩ (StableOver.lineMarking 𝒜).gr ⟨⟨V, n + 1⟩, hV⟩ :=
      lineSumIso V n
    rw [collapseClasses_classesMap (A := ⟨⟨V, n⟩, hV⟩) (B := ⟨⟨V, n + 1⟩, hV⟩)
      (X := (hC.lineObj X).obj)]
    refine (congrArg (fun x ↦ (stableHomotopyTheoryOver 𝒜 C K).push (hC.linePushHom hV n X)
      (((stableHomotopyTheoryOver 𝒜 C K).totalSuspension hC).sph ⟨⟨V, n⟩, hV⟩ (hC.lineObj X) x))
        (lineShift_degreeClass (X := X) hC ν _)).trans ?_
    exact (congrArg ((stableHomotopyTheoryOver 𝒜 C K).push (hC.linePushHom hV n X))
      (ih (hC.lineObj X) hV y)).trans (theory_push_degreeClass (hC.linePushHom hV n X) y)

/-! ### The class of the identity -/

open scoped Classical in
/-- **The operator of a stable map `z ∈ ω₀ᴳ(S^U ∧ K; S^V ∧ X)` on the theory `ω_*ᴳ(K; -)` sends the
class of the identity of `K` to the class of `z`** in degree `U - V`. -/
theorem stableMap_id (hK : C K) (z : P.Classes K X.obj) :
    ((stableHomotopyTheoryOver 𝒜 C K).totalSuspension hC).stableMap (X := ⟨K, hK⟩) (Y := X) z
      (ClassSumOver.id K) = degreeClass P z := by
  let S := (stableHomotopyTheoryOver 𝒜 C K).totalSuspension hC
  let Z : C.FullSubcategory := ⟨K, hK⟩
  obtain ⟨Q, D, h, hz⟩ := DegreePairOver.exists_shift_eq_ofMap z
  rw [← S.stableMap_shift (X := Z) (Y := X) D z, ← degreeClass_shift D, hz, id_eq Q.1]
  let y : Classes K ((suspension Q.1.Space).obj K) (Q.1, .zero 𝒜) := StableClassesOver.ofMap 𝒜 _ _
      (sphereSumInv _ (SumIso.zeroSum Q.1.toGradedRep).lin
        (SumIso.zeroSum Q.1.toGradedRep).lin_smul)
  have h1 : collapseClasses Q.1 Q.1 _ y = DegreePairOver.idClass K Q.1 := by
    refine (mapHom_ofMap (X := (suspension Q.1.Space).obj K) (X' := (suspension Q.1.Space).obj K)
      (Y := (suspension (GradedRepOver.zero 𝒜).Space).obj ((suspension Q.1.Space).obj K))
      (Y' := (suspension Q.1.Space).obj K) _ _ _).trans
      (congrArg (StableClassesOver.ofMap 𝒜 _ _) ?_)
    exact Subtype.ext (EquivariantMap.ext
      (sphereSumHomeomorph _ (SumIso.zeroSum Q.1.toGradedRep).lin).apply_symm_apply)
  have h2 : collapseClasses Q.1 Q.2 _ (StableOver.classesMap (Q.1, .zero 𝒜) h y) =
      StableClassesOver.ofMap 𝒜 _ _ (map h) := by
    rw [collapseClasses_classesMap, h1]
    exact mapHom_ofMap (X := (suspension Q.1.Space).obj K) (X' := (suspension Q.1.Space).obj K)
      (Y := (suspension Q.1.Space).obj K) (Y' := (suspension Q.2.Space).obj X.obj) _ _ _
  have h3 := S.stableMap_ofMap (P := Q) (X := Z) (Y := X) (ObjectProperty.homMk h)
  refine (ConcreteCategory.bijective_of_isIso (S.sph Q.2 X)).1 ?_
  let e := degreeClass (Q.1, Q.1) (DegreePairOver.idClass K Q.1)
  refine (congrArg (fun k ↦ k.hom e) h3).trans ?_
  have h6 := sph_degreeClass (K := K) hC Q.1 Q.1 Z y
  have h7 := sph_degreeClass (K := K) hC Q.1 Q.2 X (StableOver.classesMap (Q.1, .zero 𝒜) h y)
  rw [h1] at h6
  rw [h2] at h7
  refine Eq.trans ?_ h7.symm
  refine (congrArg ((stableHomotopyTheoryOver 𝒜 C K).push
    (ObjectProperty.homMk h : hC.sph Q.1 Z ⟶ hC.sph Q.2 X)) h6).trans ?_
  exact theory_push_degreeClass (ObjectProperty.homMk h : hC.sph Q.1 Z ⟶ hC.sph Q.2 X) y

open scoped Classical in
/-- **The operators determine the stable maps**: the homomorphism
`⨁ ω_aᴳ(K; X) → Hom(⨁ ω_aᴳ(K; K), ⨁ ω_aᴳ(K; X))` sends `x` to an operator with the value `x` on the
class of the identity. -/
theorem total_id (hK : C K) (x : ClassSumOver 𝒜 K X.obj) :
    ((stableHomotopyTheoryOver 𝒜 C K).totalSuspension hC).total
      ((stableHomotopyTheoryOver 𝒜 C K).totalFunctor_isHalfExact hC.point) (X := ⟨K, hK⟩) (Y := X) x
        (ClassSumOver.id K) = x := by
  induction x using induction_on with
  | of P z =>
    rw [SuspensionFunctorOver.total_degreeClass]
    exact stableMap_id hC hK z
  | add x y h h' =>
    rw [map_add]
    exact congrArg₂ (· + ·) h h'

end ClassSumOver

end TopComb
