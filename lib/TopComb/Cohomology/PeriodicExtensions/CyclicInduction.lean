module

public import TopComb.ClassifyingSpaces.FiniteSkeleta.CirclePeriodicity
public import TopComb.ClassifyingSpaces.FiniteSkeleta.RotationPairs
public import TopComb.ClassifyingSpaces.Circle.RootsModel
public import TopComb.ClassifyingSpaces.PeriodicCells.InfiniteSphereCells

/-!
# Induction of actions of finite cyclic groups to the circle

Let `G = ℤ/m`, `m ≥ 1`, act on `X`, and let `G` act on the circle by rotations. The space
`Y = (X × S¹)/G` has an action of `S¹`, and for an invariant subset `A` of `X` the part
`Y_A = (A × S¹)/G` is invariant. The Borel constructions of the `G`-pair `(X, A)` and of the
`S¹`-pair `(Y, Y_A)` have the same cohomology, and the class `t` of `X_G`, the pullback of the
generator of `H²(BS¹)`, corresponds to the class `t` of `Y_{S¹}`. This is the reduction of the
finite cyclic groups to the circle used in T. tom Dieck, *Transformation Groups* (de Gruyter 1987),
III.4, pp. 197–199.

* `TopComb.PeriodicExtensions.borelPart`: the Borel construction of a pair;
* `TopComb.PeriodicExtensions.rel_eq_of_homotopicWith`: homotopies on a space over the source;
* `TopComb.PeriodicExtensions.circleOrbit`: the action of the circle on `Y`;
* `TopComb.PeriodicExtensions.inductionMap`, `TopComb.PeriodicExtensions.inductionEquiv`: the
  comparison of the Borel constructions.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti
open TopComb.PairLocalization (H R pull rel)
open TopComb.RelativeDouble (pair orbitSet pairMap rel_rel mk_mem_orbitSet)
open TopComb.Volovikov.Periodicity (Cg)

namespace TopComb.PeriodicExtensions

/-! ### Borel constructions of pairs -/

section Borel

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

/-- The invariant subset `EG × A` of `EG × X`. -/
def borelTotal (A : SubMulAction G X) : SubMulAction G (MilnorJoin G × X) where
  carrier := {z | z.2 ∈ A}
  smul_mem' g _ hz := A.smul_mem g hz

variable (G X) in
/-- The Borel construction `X_G = (EG × X)/G` with Milnor's countable join `EG`. -/
abbrev BorelQuotient : Type := orbitRel.Quotient G (MilnorJoin G × X)

/-- The part `A_G = (EG × A)/G` of the Borel construction over an invariant subset. -/
def borelPart (A : SubMulAction G X) : Set (BorelQuotient G X) := orbitSet (borelTotal A)

omit [TopologicalSpace G] [TopologicalSpace X] in
/-- The class of `(e, x)` lies over `A` if and only if `x ∈ A`. -/
theorem mk_mem_borelPart {A : SubMulAction G X} {z : MilnorJoin G × X} :
    (Quotient.mk (orbitRel G (MilnorJoin G × X)) z ∈ borelPart A) ↔ z.2 ∈ A :=
  mk_mem_orbitSet (borelTotal A)

variable (G X) in
/-- The projection `X_G → BG`. -/
def borelBase : C(BorelQuotient G X, MilnorJoin.Base G) :=
  MilnorJoin.onOrbits (ContinuousMap.fst : C(MilnorJoin G × X, _)) fun (_ : G) _ ↦ rfl

end Borel

/-! ### Homotopies on a space over the source -/

section Homotopy

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K)

/-- A homotopy `F` from `F₀` to `F₁` on a space `S` that descends to a quotient `Z` of `S` and
preserves the subsets of the pairs gives equal maps in relative cohomology. -/
theorem rel_eq_of_homotopicWith {S W Z Z' : Type} [TopologicalSpace S] [TopologicalSpace W]
    [TopologicalSpace Z] [TopologicalSpace Z'] {π : S → Z} (hπ : IsOpenQuotientMap π)
    (q : C(W, Z')) {P : C(S, W) → Prop} {F₀ F₁ : C(S, W)} {B : Set Z} {B' : Set Z'}
    {f₀ f₁ : C(Z, Z')} (hf₀ : MapsTo f₀ B B') (hf₁ : MapsTo f₁ B B')
    (h₀ : ∀ x, f₀ (π x) = q (F₀ x)) (h₁ : ∀ x, f₁ (π x) = q (F₁ x))
    (H : F₀.HomotopicWith F₁ P) (hP : ∀ p, P p → ∀ x y, π x = π y → q (p x) = q (p y))
    (hB : ∀ p, P p → ∀ x, π x ∈ B → q (p x) ∈ B') (n : ℕ) :
    rel M (pairMap f₀ hf₀) n = rel M (pairMap f₁ hf₁) n := by
  obtain ⟨H⟩ := H
  have hQ : IsQuotientMap (Prod.map id π : unitInterval × S → unitInterval × Z) :=
    (IsOpenQuotientMap.id.prodMap hπ).isQuotientMap
  let s (z : Z) : S := (hπ.surjective z).choose
  have hs (z : Z) : π (s z) = z := (hπ.surjective z).choose_spec
  let L (z : unitInterval × Z) : Z' := q (H (z.1, s z.2))
  have hL (τ : unitInterval) (x : S) : L (τ, π x) = q (H (τ, x)) :=
    hP _ (H.prop' τ) _ _ (hs _)
  let W : f₀.Homotopy f₁ :=
    { toFun := L
      continuous_toFun := hQ.continuous_iff.2 ((q.continuous.comp H.continuous).congr
        fun z ↦ (hL z.1 z.2).symm)
      map_zero_left := hπ.surjective.forall.2 fun x ↦
        (hL 0 x).trans ((congrArg q (H.apply_zero x)).trans (h₀ x).symm)
      map_one_left := hπ.surjective.forall.2 fun x ↦
        (hL 1 x).trans ((congrArg q (H.apply_one x)).trans (h₁ x).symm) }
  have hW (τ : unitInterval) (z : Z) (hz : z ∈ B) : W (τ, z) ∈ B' := by
    obtain ⟨x, rfl⟩ := hπ.surjective z
    have h : L (τ, π x) ∈ B' := by
      rw [hL]
      exact hB _ (H.prop' τ) x hz
    exact h
  exact congrArg ModuleCat.Hom.hom ((TopPair.ofSubsetHomotopy (X := TopCat.of Z)
    (Y := TopCat.of Z') (B := B) (B' := B') (g₀ := TopCat.ofHom f₀) (g₁ := TopCat.ofHom f₁)
    W hW).congr_singularCohomologyMap (ModuleCat.of K K) K M n)

/-- The identity induces the identity in relative cohomology. -/
theorem rel_pairMap_id {Z : Type} [TopologicalSpace Z] {B : Set Z}
    (h : MapsTo (ContinuousMap.id Z) B B) (n : ℕ) (x : R M (pair B) n) :
    rel M (pairMap (ContinuousMap.id Z) h) n x = x := by
  have he : pairMap (ContinuousMap.id Z) h = 𝟙 (pair B) := TopPair.ofSubsetMap_id _
  rw [he]
  exact ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_id (R := ModuleCat.of K K)
    (k := K) (M := M) (pair B) n) x

/-- Relative cohomology of a composite of maps of pairs. -/
theorem rel_pairMap_comp {Z Z' Z'' : Type} [TopologicalSpace Z] [TopologicalSpace Z']
    [TopologicalSpace Z''] {B : Set Z} {B' : Set Z'} {B'' : Set Z''} {f : C(Z, Z')}
    {g : C(Z', Z'')} (hf : MapsTo f B B') (hg : MapsTo g B' B'') (n : ℕ)
    (x : R M (pair B'') n) :
    rel M (pairMap f hf) n (rel M (pairMap g hg) n x) =
      rel M (pairMap (g.comp f) (hg.comp hf)) n x := by
  have he : pairMap f hf ≫ pairMap g hg = pairMap (g.comp f) (hg.comp hf) :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl
  rw [rel_rel, he]

end Homotopy

/-! ### The induced circle space -/

section Induced

variable (m : ℕ) [NeZero m] {X : Type} [TopologicalSpace X] [MulAction (Cg m) X]

/-- The inclusion `ℤ/m → S¹` as rotations. -/
def rotHom : Cg m →ₜ* Circle where
  toMonoidHom := RotationCircle.rot m
  continuous_toFun := continuous_of_discreteTopology

/-- The point `[x, z]` of `(X × S¹)/G`. -/
def orbitMk (x : X) (z : Circle) : RotationCircle.Orbit m X :=
  Quotient.mk (orbitRel (Cg m) (X × RotationCircle m)) (x, z)

omit [TopologicalSpace X] in
variable {m} in
/-- Every point has the form `[x, z]`. -/
theorem orbitMk_surjective (y : RotationCircle.Orbit m X) : ∃ x z, orbitMk m x z = y := by
  obtain ⟨⟨x, z⟩, rfl⟩ := Quotient.mk_surjective y
  exact ⟨x, z, rfl⟩

omit [TopologicalSpace X] in
/-- The relation `[g x, g z] = [x, z]`. -/
theorem orbitMk_smul (g : Cg m) (x : X) (z : Circle) :
    orbitMk m (g • x) (rotHom m g * z) = orbitMk m x z :=
  Quotient.sound ⟨g, rfl⟩

omit [TopologicalSpace X] in
/-- Two pairs have the same class exactly if they lie in one orbit. -/
theorem orbitMk_eq_iff {x x' : X} {z z' : Circle} :
    orbitMk m x z = orbitMk m x' z' ↔ ∃ g : Cg m, g • x' = x ∧ rotHom m g * z' = z := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨g, hg⟩ := Quotient.exact h
    exact ⟨g, congrArg Prod.fst hg, congrArg Prod.snd hg⟩
  · rintro ⟨g, rfl, rfl⟩
    exact orbitMk_smul m g x' z'

/-- **The action of the circle** on `(X × S¹)/G`, `λ [x, z] = [x, λ⁻¹ z]`. -/
instance circleOrbit : MulAction Circle (RotationCircle.Orbit m X) where
  smul c := Quotient.map (fun w : X × RotationCircle m ↦
      (w.1, (c⁻¹ * (show Circle from w.2) : Circle))) (by
    rintro _ w ⟨g, rfl⟩
    exact ⟨g, Prod.ext rfl (mul_left_comm (rotHom m g) c⁻¹ (show Circle from w.2))⟩)
  one_smul y := by
    obtain ⟨x, z, rfl⟩ := orbitMk_surjective y
    exact congrArg (orbitMk m x) (by rw [inv_one, one_mul])
  mul_smul a b y := by
    obtain ⟨x, z, rfl⟩ := orbitMk_surjective y
    exact congrArg (orbitMk m x) (by rw [mul_inv, mul_assoc])

omit [TopologicalSpace X] in
/-- The action on the class of a pair. -/
theorem smul_orbitMk (c : Circle) (x : X) (z : Circle) :
    c • orbitMk m x z = orbitMk m x (c⁻¹ * z) := rfl

variable [ContinuousConstSMul (Cg m) X]

/-- The orbit map of `X × S¹` is an open quotient map. -/
theorem isOpenQuotientMap_orbitMk :
    IsOpenQuotientMap fun w : X × Circle ↦ orbitMk m w.1 w.2 :=
  isOpenQuotientMap_quotientMk (Γ := Cg m) (T := X × RotationCircle m)

instance continuousSMul_circleOrbit : ContinuousSMul Circle (RotationCircle.Orbit m X) := by
  refine ⟨((IsOpenQuotientMap.id.prodMap
    (isOpenQuotientMap_orbitMk m (X := X))).isQuotientMap.continuous_iff).2 ?_⟩
  refine (isOpenQuotientMap_orbitMk m (X := X)).continuous.comp
    (f := fun w : Circle × X × Circle ↦ (w.2.1, w.1⁻¹ * w.2.2)) ?_
  fun_prop

variable (A : SubMulAction (Cg m) X)

omit [TopologicalSpace X] [ContinuousConstSMul (Cg m) X] in
/-- The class `[x, z]` lies over `A` if and only if `x ∈ A`. -/
theorem orbitMk_mem {A : SubMulAction (Cg m) X} {x : X} {z : Circle} :
    orbitMk m x z ∈ orbitPart (RotationCircle m) A ↔ x ∈ A :=
  mk_mem_orbitPart (z := (show RotationCircle m from z))

omit [TopologicalSpace X] [ContinuousConstSMul (Cg m) X] in
/-- **The induced pair**: the invariant subset `(A × S¹)/G` of `(X × S¹)/G`. -/
def inducedPart : SubMulAction Circle (RotationCircle.Orbit m X) where
  carrier := orbitPart (RotationCircle m) A
  smul_mem' c y hy := by
    obtain ⟨x, z, rfl⟩ := orbitMk_surjective y
    exact (orbitMk_mem m).2 ((orbitMk_mem m).1 hy)

omit [TopologicalSpace X] [ContinuousConstSMul (Cg m) X] in
/-- The class `[x, z]` lies in the induced part if and only if `x ∈ A`. -/
theorem orbitMk_mem_inducedPart {A : SubMulAction (Cg m) X} {x : X} {z : Circle} :
    orbitMk m x z ∈ inducedPart m A ↔ x ∈ A := orbitMk_mem m

/-! ### The comparison of the Borel constructions -/

/-- The Borel construction of the induced circle space. -/
abbrev InducedBorel (X : Type) [MulAction (Cg m) X] : Type :=
  BorelQuotient Circle (RotationCircle.Orbit m X)

omit [ContinuousConstSMul (Cg m) X] in
variable (X) in
/-- The comparison map `X_G → Y_{S¹}`, `[e, x] ↦ [Ei(e), [x, 1]]`. -/
def inductionMap : C(BorelQuotient (Cg m) X, InducedBorel m X) where
  toFun := Quotient.lift (fun w : MilnorJoin (Cg m) × X ↦ Quotient.mk _
      (MilnorJoin.mapHom (rotHom m) w.1, orbitMk m w.2 1)) (by
    rintro _ w ⟨g, rfl⟩
    refine Quotient.sound ⟨rotHom m g, Prod.ext (MilnorJoin.mapHom_smul _ g w.1).symm ?_⟩
    refine (orbitMk_smul m g w.2 _).symm.trans ?_
    exact congrArg (orbitMk m (g • w.2)) (mul_inv_cancel_left _ _))
  continuous_toFun := by
    refine (continuous_quotient_mk'.comp (Continuous.prodMk
      ((MilnorJoin.mapHom (rotHom m)).continuous.comp continuous_fst) ?_)).quotient_lift _
    exact continuous_quotient_mk'.comp
      (continuous_snd.prodMk (continuous_const : Continuous fun _ ↦ (1 : Circle)))

omit [ContinuousConstSMul (Cg m) X] in
/-- The comparison map on classes. -/
theorem inductionMap_mk (e : MilnorJoin (Cg m)) (x : X) :
    inductionMap m X (Quotient.mk _ (e, x)) =
      Quotient.mk _ (MilnorJoin.mapHom (rotHom m) e, orbitMk m x 1) := rfl

omit [ContinuousConstSMul (Cg m) X] in
/-- The comparison map preserves the parts over `A`. -/
theorem mapsTo_inductionMap :
    MapsTo (inductionMap m X) (borelPart A) (borelPart (inducedPart m A)) := by
  intro w hw
  induction w using Quotient.inductionOn with | _ w
  exact mk_mem_borelPart.2 ((orbitMk_mem m).2 (mk_mem_borelPart.1 hw))

/-- The isomorphism of `ℤ/m` with the group of the `m`-th roots of unity. -/
def rootsIso : Cg m ≃* circleRoots m :=
  MulEquiv.ofBijective ((rotHom m).toMonoidHom.codRestrict (circleRoots m) fun g ↦
      mem_circleRoots.2 (Cech.mem_circleRoots.1 (TopComb.rootOfUnityHom m g).2))
    ⟨fun _ _ h ↦ Multiplicative.toAdd.injective
      (ZMod.injective_toCircle (congrArg Subtype.val h)), fun z ↦ by
      obtain ⟨g, hg⟩ := TopComb.surjective_rootOfUnityHom m
        ⟨z.1, Cech.mem_circleRoots.2 (mem_circleRoots.1 z.2)⟩
      exact ⟨g, Subtype.ext (congrArg Subtype.val hg)⟩⟩

/-- The isomorphism of the roots of unity with `ℤ/m`, as a continuous homomorphism. -/
def rootsHom : circleRoots m →ₜ* Cg m where
  toMonoidHom := (rootsIso m).symm.toMonoidHom
  continuous_toFun := by
    have : Finite (circleRoots m) := Finite.of_equiv _ (rootsIso m).toEquiv
    exact continuous_of_discreteTopology

/-- An equivariant map `ES¹ → EG`. -/
def rotBackward : C(MilnorJoin Circle, MilnorJoin (Cg m)) :=
  (MilnorJoin.mapHom (rootsHom m)).comp (rootsBackward (NeZero.ne m))

/-- The map `ES¹ → EG` is equivariant. -/
theorem rotBackward_smul (g : Cg m) (e : MilnorJoin Circle) :
    rotBackward m (rotHom m g • e) = g • rotBackward m e := by
  have h : rotHom m g • e = rootsIso m g • e := rfl
  have h' : rootsHom m (rootsIso m g) = g := (rootsIso m).symm_apply_apply g
  rw [h, rotBackward, ContinuousMap.comp_apply, rootsBackward_smul, MilnorJoin.mapHom_smul, h']
  rfl

omit [ContinuousConstSMul (Cg m) X] in
/-- The map `(e, x, z) ↦ [b(z e), x]`. -/
def tripleInv : C(MilnorJoin Circle × X × Circle, BorelQuotient (Cg m) X) where
  toFun w := Quotient.mk _ (rotBackward m (w.2.2 • w.1), w.2.1)
  continuous_toFun := by
    refine continuous_quotient_mk'.comp (Continuous.prodMk ?_ (by fun_prop))
    exact (rotBackward m).continuous.comp (by fun_prop)

omit [ContinuousConstSMul (Cg m) X] in
/-- The projection of `ES¹ × X × S¹` onto the Borel construction of the induced space. -/
def tripleMk (w : MilnorJoin Circle × X × Circle) : InducedBorel m X :=
  Quotient.mk _ (w.1, orbitMk m w.2.1 w.2.2)

/-- The projection of the triple product is an open quotient map. -/
theorem isOpenQuotientMap_tripleMk :
    IsOpenQuotientMap (tripleMk m (X := X)) :=
  (isOpenQuotientMap_quotientMk (Γ := Circle)
    (T := MilnorJoin Circle × RotationCircle.Orbit m X)).comp
      (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_orbitMk m (X := X)))

omit [TopologicalSpace X] [ContinuousConstSMul (Cg m) X] in
/-- Triples with the same image differ by the actions of `S¹` and `G`. -/
theorem exists_of_tripleMk_eq {w w' : MilnorJoin Circle × X × Circle}
    (h : tripleMk m w = tripleMk m w') : ∃ g : Cg m, g • w'.2.1 = w.2.1 ∧
      w.2.2 • w.1 = rotHom m g • w'.2.2 • w'.1 := by
  obtain ⟨c, hc⟩ := Quotient.exact h
  have h₁ : c • w'.1 = w.1 := congrArg Prod.fst hc
  have h₂ : orbitMk m w'.2.1 (c⁻¹ * w'.2.2) = orbitMk m w.2.1 w.2.2 := congrArg Prod.snd hc
  obtain ⟨g, hg, hz⟩ := (orbitMk_eq_iff m).1 h₂.symm
  refine ⟨g, hg, ?_⟩
  rw [← h₁, ← hz, smul_smul, smul_smul]
  congr 1
  rw [mul_assoc, mul_right_comm, inv_mul_cancel, one_mul]

omit [ContinuousConstSMul (Cg m) X] in
/-- The map `(e, x, z) ↦ [b(z e), x]` factors over the Borel construction of the induced space. -/
theorem factorsThrough_tripleInv : Function.FactorsThrough (tripleInv m (X := X)) (tripleMk m) := by
  intro w w' h
  obtain ⟨g, h₁, h₂⟩ := exists_of_tripleMk_eq m h
  refine Quotient.sound ⟨g, Prod.ext ?_ h₁⟩
  change g • rotBackward m (w'.2.2 • w'.1) = rotBackward m (w.2.2 • w.1)
  rw [h₂, rotBackward_smul]

/-- The projection of the triple product as a continuous map. -/
def tripleProj : C(MilnorJoin Circle × X × Circle, InducedBorel m X) :=
  ⟨tripleMk m, (isOpenQuotientMap_tripleMk m).continuous⟩

/-- The inverse comparison map `Y_{S¹} → X_G`, `[e, [x, z]] ↦ [b(z e), x]`. -/
def inductionInv : C(InducedBorel m X, BorelQuotient (Cg m) X) :=
  IsQuotientMap.lift (f := tripleProj m) (isOpenQuotientMap_tripleMk m).isQuotientMap
    (tripleInv m) (factorsThrough_tripleInv m)

/-- The inverse comparison map on classes. -/
theorem inductionInv_mk (w : MilnorJoin Circle × X × Circle) :
    inductionInv m (tripleMk m w) = Quotient.mk _ (rotBackward m (w.2.2 • w.1), w.2.1) :=
  DFunLike.congr_fun (IsQuotientMap.lift_comp (f := tripleProj m)
    (isOpenQuotientMap_tripleMk m).isQuotientMap (tripleInv m) (factorsThrough_tripleInv m)) w

/-- The inverse comparison map preserves the parts over `A`. -/
theorem mapsTo_inductionInv :
    MapsTo (inductionInv m (X := X)) (borelPart (inducedPart m A)) (borelPart A) := by
  intro w hw
  obtain ⟨w, rfl⟩ := (isOpenQuotientMap_tripleMk m (X := X)).surjective w
  rw [inductionInv_mk]
  exact mk_mem_borelPart.2 ((orbitMk_mem m).1 (mk_mem_borelPart.1 hw))

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K)

/-- **The comparison of the Borel constructions** of `(X, A)` and of the induced circle pair: the
map `X_G → Y_{S¹}` induces isomorphisms in relative cohomology. -/
theorem bijective_inductionMap (n : ℕ) :
    Function.Bijective (rel M (pairMap (inductionMap m X) (mapsTo_inductionMap m A)) n) := by
  let act : MulAction (Cg m) Circle := MulAction.compHom Circle (rotHom m).toMonoidHom
  have hs (g : Cg m) (e : MilnorJoin Circle) : g • e = rotHom m g • e := rfl
  let f := inductionMap m X
  let b := inductionInv m (X := X)
  have hf := mapsTo_inductionMap m A
  have hb := mapsTo_inductionInv m A
  have h₁ : rel M (pairMap (b.comp f) (hb.comp hf)) n =
      rel M (pairMap (ContinuousMap.id _) (mapsTo_id _)) n := by
    let F := (rotBackward m).comp (MilnorJoin.mapHom (rotHom m))
    have hF (g : Cg m) (e) : F (g • e) = g • F e := by
      change rotBackward m (MilnorJoin.mapHom _ _) = _
      rw [MilnorJoin.mapHom_smul, rotBackward_smul]
      rfl
    have hF' : F.HomotopicWith (ContinuousMap.id _) fun p ↦
        ∀ (g : Cg m) e, p (g • e) = g • p e :=
      MilnorJoin.equivariant_homotopy hF fun _ _ ↦ rfl
    obtain ⟨T⟩ := hF'
    have hT : (F.prodMap (ContinuousMap.id X)).HomotopicWith (ContinuousMap.id _) fun p ↦
        ∃ p₁ : C(MilnorJoin (Cg m), MilnorJoin (Cg m)),
          (∀ (g : Cg m) e, p₁ (g • e) = g • p₁ e) ∧ p = p₁.prodMap (ContinuousMap.id X) :=
      ⟨{ toFun := fun z ↦ (T (z.1, z.2.1), z.2.2)
         continuous_toFun := by fun_prop
         map_zero_left := fun z ↦ Prod.ext (T.apply_zero z.1) rfl
         map_one_left := fun z ↦ Prod.ext (T.apply_one z.1) rfl
         prop' := fun τ ↦ ⟨_, T.prop' τ, rfl⟩ }⟩
    refine rel_eq_of_homotopicWith M (isOpenQuotientMap_quotientMk (Γ := Cg m)
      (T := MilnorJoin (Cg m) × X)) ⟨Quotient.mk _, continuous_quotient_mk'⟩ _ _ (fun w ↦ ?_)
      (fun w ↦ rfl) hT ?_ ?_ n
    · refine (inductionInv_mk m (MilnorJoin.mapHom (rotHom m) w.1, w.2, 1)).trans ?_
      exact congrArg (fun e ↦ Quotient.mk _ (rotBackward m e, w.2)) (one_smul _ _)
    · rintro _ ⟨p, hp, rfl⟩ x y hxy
      obtain ⟨g, rfl⟩ := Quotient.exact hxy
      exact Quotient.sound ⟨g, Prod.ext (hp g y.1).symm rfl⟩
    · rintro _ ⟨p, hp, rfl⟩ x hx
      have hx' : x.2 ∈ A := mk_mem_borelPart.1 hx
      exact mk_mem_borelPart.2 hx'
  have h₂ : rel M (pairMap (f.comp b) (hf.comp hb)) n =
      rel M (pairMap (ContinuousMap.id _) (mapsTo_id _)) n := by
    let F := (MilnorJoin.mapHom (rotHom m)).comp (rotBackward m)
    have hF (g : Cg m) (e : MilnorJoin Circle) : F (g • e) = g • F e := by
      change MilnorJoin.mapHom _ (rotBackward m (g • e)) = _
      rw [hs, rotBackward_smul, MilnorJoin.mapHom_smul]
      rfl
    have hF' : F.HomotopicWith (ContinuousMap.id _) fun p ↦
        ∀ (g : Cg m) (e : MilnorJoin Circle), p (g • e) = g • p e :=
      MilnorJoin.equivariant_homotopy hF fun _ _ ↦ rfl
    obtain ⟨T⟩ := hF'
    let j (p : C(MilnorJoin Circle, MilnorJoin Circle)) :
        C(MilnorJoin Circle × X × Circle, MilnorJoin Circle × X × Circle) :=
      ⟨fun w ↦ (p (w.2.2 • w.1), w.2.1, 1), by fun_prop⟩
    have hT : (j F).HomotopicWith (j (ContinuousMap.id _)) fun p ↦
        ∃ p₁ : C(MilnorJoin Circle, MilnorJoin Circle),
          (∀ (g : Cg m) (e : MilnorJoin Circle), p₁ (g • e) = g • p₁ e) ∧ p = j p₁ :=
      ⟨{ toFun := fun z ↦ (T (z.1, z.2.2.2 • z.2.1), z.2.2.1, 1)
         continuous_toFun := by fun_prop
         map_zero_left := fun z ↦ Prod.ext (T.apply_zero _) rfl
         map_one_left := fun z ↦ Prod.ext (T.apply_one _) rfl
         prop' := fun τ ↦ ⟨_, T.prop' τ, rfl⟩ }⟩
    refine rel_eq_of_homotopicWith M (isOpenQuotientMap_tripleMk m (X := X))
      ⟨tripleMk m, (isOpenQuotientMap_tripleMk m).continuous⟩ _ _ (fun w ↦ ?_)
      (fun w ↦ ?_) hT ?_ ?_ n
    · exact congrArg f (inductionInv_mk m w)
    · refine Quotient.sound ⟨w.2.2⁻¹, Prod.ext (inv_smul_smul _ _) ?_⟩
      change orbitMk m w.2.1 (w.2.2⁻¹⁻¹ * 1) = _
      rw [inv_inv, mul_one]
    · rintro _ ⟨p, hp, rfl⟩ x y hxy
      obtain ⟨g, h₁, h₂⟩ := exists_of_tripleMk_eq m hxy
      refine Quotient.sound ⟨rotHom m g, Prod.ext ?_ ?_⟩
      · change rotHom m g • p (y.2.2 • y.1) = p (x.2.2 • x.1)
        rw [h₂, ← hs, ← hs, hp]
      · change orbitMk m y.2.1 ((rotHom m g)⁻¹ * 1) = orbitMk m x.2.1 1
        rw [← orbitMk_smul m g, mul_inv_cancel_left, h₁]
    · rintro _ ⟨p, hp, rfl⟩ x hx
      exact mk_mem_borelPart.2 ((orbitMk_mem m).2 ((orbitMk_mem m).1 (mk_mem_borelPart.1 hx)))
  refine Function.bijective_iff_has_inverse.2 ⟨rel M (pairMap b hb) n, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (rel_pairMap_comp M hb hf n x).trans
      ((LinearMap.congr_fun h₂ x).trans (rel_pairMap_id M _ n x))
  · exact (rel_pairMap_comp M hf hb n x).trans
      ((LinearMap.congr_fun h₁ x).trans (rel_pairMap_id M _ n x))

/-- The isomorphism of the relative cohomology of the two Borel constructions. -/
def inductionEquiv (n : ℕ) :
    R M (pair (borelPart (inducedPart m A))) n ≃ₗ[K] R M (pair (borelPart A)) n :=
  LinearEquiv.ofBijective _ (bijective_inductionMap m A M n)

end Induced

end TopComb.PeriodicExtensions
