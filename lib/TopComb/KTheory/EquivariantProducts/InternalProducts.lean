module

public import TopComb.KTheory.EquivariantProducts.PairProducts

/-!
# Internal products of the equivariant K-groups

Let `G` be a finite group, `X` a compact Hausdorff `G`-space and `A` a closed `G`-subspace. The
pullback of the external product along the diagonal map `(X, A) → X × (X, A)` is the **internal
product** `K_G^m(X) × K_G^n(X, A) → K_G^{m+n}(X, A)`, `m, n ∈ ℤ` (`TopComb.integralKCup`); for
`A = ∅` it is the product of the groups `K_G^m(X)`. This file shows:

* the product is associative (`TopComb.integralKCup_assoc`) and natural
  (`TopComb.integralKMap_integralKCup`);
* the class `1 ∈ K_G^0(X)` of the trivial line bundle is a unit (`TopComb.integralKOne_cup`);
* the products of the groups `K_G^m(X)` are graded commutative, with the sign `(-1)^{mn}`
  (`TopComb.integralKCup_comm`);
* the isomorphism `K_G^0(X) ≅ K_G(X)` is multiplicative, for the tensor product of vector bundles in
  `K_G(X)` (`TopComb.degreeZeroEquiv_cup`);
* the products commute with the periodicity isomorphisms (`TopComb.integralKBott_cup_left`,
  `_right`), and the connecting homomorphism is `K_G^*(X)`-linear: `δ(x|_A · a) = x · δ(a)`
  (`TopComb.integralKBoundary_cup`).

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV.10, p. 291, and G. Segal,
*Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §3.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set

universe u v

namespace TopComb

open BurnsideRing PointedGSpace GTopPair

variable {G : Type u} [Group G] [TopologicalSpace G]

/-! ### Diagonal maps -/

namespace GTopPair

variable (P : GTopPair G) {P' : GTopPair G}

/-- **The diagonal** `(X, A) → X × (X, A)`. -/
def diagPair : P ⟶ pairProd (ofSpace P.carrier) P where
  toMap := ⟨⟨fun x ↦ (x, x), continuous_id.prodMk continuous_id⟩, fun _ _ ↦ rfl⟩
  mapsTo _ hx := .inr hx

/-- The map `X/A → X₊ ∧ X/A`, `x ↦ x ∧ x`. -/
def diagQuot : P.quotSpace ⟶ (ofSpace P.carrier : GTopPair G).quotSpace.smash P.quotSpace :=
  quotSpaceMap (diagPair P) ≫ prodQuot (ofSpace P.carrier) P

variable {P}

theorem diagQuot_naturality (f : P ⟶ P') : quotSpaceMap f ≫ diagQuot P' =
    diagQuot P ≫ smashHom (quotSpaceMap (ofMap f.toMap)) (quotSpaceMap f) :=
  quotSpace_hom_ext fun _ ↦ rfl

theorem diagQuot_assoc [LocallyCompactSpace (ofSpace P.carrier : GTopPair G).quotSpace] :
    (diagQuot P ≫ smashHom (𝟙 _) (diagQuot P)) ≫ assocHom _ _ P.quotSpace =
      diagQuot P ≫ smashHom (diagQuot (ofSpace P.carrier : GTopPair G)) (𝟙 _) :=
  quotSpace_hom_ext fun _ ↦ rfl

theorem diagQuot_swap (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    diagQuot (ofSpace X : GTopPair G) ≫ swapHom _ _ = diagQuot (ofSpace X : GTopPair G) :=
  quotSpace_hom_ext fun _ ↦ rfl

end GTopPair

/-! ### Products along a coaction -/

section Coaction

omit [TopologicalSpace G]

omit [Group G] in
/-- The coordinate `0` in the sum `ℝ⁰ ⊕ ℝⁿ = ℝⁿ`. -/
theorem sphereAdd_zero_left {n : ℕ} (s : OnePoint (TrivialRep G n)) :
    sphereAdd (joinCoord G (zero_add n)) (((0 : TrivialRep G 0) : OnePoint (TrivialRep G 0)), s) =
      s := by
  cases s with
  | infty => rfl
  | coe s =>
    refine congrArg OnePoint.some (funext fun i ↦ ?_)
    refine (joinCoord_apply _ _ _ _).trans ((dite_eq_right (Nat.not_lt_zero _)).trans ?_)
    exact congrArg s (Fin.ext (Nat.sub_zero _))

variable {X Y Q : PointedGSpace.{u} G}

/-- The composite of `Sⁿ ∧ u` and `Sⁿ ∧ (X ∧ Y) ≅ (S⁰ ∧ X) ∧ (Sⁿ ∧ Y)` on points. -/
theorem suspension_comp_shuffleHom_zero {n : ℕ} (d : Q ⟶ X.smash Y) (s : OnePoint (TrivialRep G n))
    {q : Q} {x : X} {y : Y} (hd : (map d).1 q = smk x y) :
    (map ((suspension (TrivialRep G n)).map d ≫ shuffleHom (zero_add n) X Y)).1 (Smash.mk s q) =
      smk (A := (suspension (TrivialRep G 0)).obj X) (B := (suspension (TrivialRep G n)).obj Y)
        (Smash.mk ((0 : TrivialRep G 0) : OnePoint (TrivialRep G 0)) x) (Smash.mk s y) := by
  have h2 := shuffleHom_mk (zero_add n) X Y ((0 : TrivialRep G 0) : OnePoint (TrivialRep G 0)) s
    x y
  rw [sphereAdd_zero_left] at h2
  exact comp_eq_of_eq _ _ (suspension_map_mk (A := TrivialRep G n) d s hd) h2

variable [Finite G] (hX : IsCompactT2 X) (hY : IsCompactT2 Y) (hQ : IsCompactT2 Q)

/-- The product `x · y` of the periodic sums, followed by the pullback along a map
`d : Q → X ∧ Y`. -/
def periodicAct (d : Q ⟶ X.smash Y) :
    PeriodicK X →ₗ[repRing ℂ G] PeriodicK Y →ₗ[repRing ℂ G] PeriodicK Q :=
  (periodicMul hX hY).compr₂ (periodicKMap d)

theorem periodicAct_apply (d : Q ⟶ X.smash Y) (x) (y) :
    periodicAct hX hY d x y = periodicKMap d (periodicMul hX hY x y) := rfl

omit [Finite G] in
theorem periodicKMap_id (Y : PointedGSpace.{u} G) (z : PeriodicK Y) : periodicKMap (𝟙 Y) z = z :=
  Prod.ext (suspensionKMap_id_apply 0 Y z.1) (suspensionKMap_id_apply 1 Y z.2)

theorem periodicIncl_act {m n k : ℤ} (h : m + n = k) (d : Q ⟶ X.smash Y)
    (x : suspensionK m.natAbs X) (y : suspensionK n.natAbs Y) :
    periodicIncl hQ k.natAbs (suspensionKMap k.natAbs d (integralMul h hX hY x y)) =
      periodicAct hX hY d (periodicIncl hX m.natAbs x) (periodicIncl hY n.natAbs y) := by
  rw [← periodicKMap_periodicIncl hQ (hX.smash hY), periodicIncl_integralMul, periodicAct_apply]

/-- Products along coassociative maps are associative. -/
theorem periodicAct_assoc [LocallyCompactSpace X] (d : Q ⟶ X.smash Q) (d' : X ⟶ X.smash X)
    (h : (d ≫ smashHom (𝟙 X) d) ≫ assocHom X X Q = d ≫ smashHom d' (𝟙 Q)) (x y : PeriodicK X)
    (z : PeriodicK Q) :
    periodicAct hX hQ d (periodicAct hX hX d' x y) z =
      periodicAct hX hQ d x (periodicAct hX hQ d y z) := by
  have e1 := (periodicKMap_periodicMul hX hQ (hX.smash hX) hQ d' (𝟙 Q) (periodicMul hX hX x y)
    z).trans (congrArg (periodicMul hX hQ (periodicKMap d' (periodicMul hX hX x y)))
      (periodicKMap_id Q z))
  have e2 := (periodicKMap_periodicMul hX hQ hX (hX.smash hQ) (𝟙 X) d x
    (periodicMul hX hQ y z)).trans (congrArg (fun w ↦ periodicMul hX hQ w
      (periodicKMap d (periodicMul hX hQ y z))) (periodicKMap_id X x))
  have e3 : periodicKMap (d ≫ smashHom d' (𝟙 Q)) (periodicMul (hX.smash hX) hQ
      (periodicMul hX hX x y) z) = periodicKMap (d ≫ smashHom (𝟙 X) d)
        (periodicMul hX (hX.smash hQ) x (periodicMul hX hQ y z)) := by
    rw [← h, periodicKMap_comp, periodicMul_assoc hX hX hQ]
  refine (congrArg (periodicKMap d) e1.symm).trans (Eq.trans ?_ (congrArg (periodicKMap d) e2))
  exact (periodicKMap_comp d _ _).symm.trans (e3.trans (periodicKMap_comp d _ _))

/-- Products along a map are natural. -/
theorem periodicKMap_periodicAct {X' Q' : PointedGSpace.{u} G} (hX' : IsCompactT2 X')
    (hQ' : IsCompactT2 Q') (d : Q ⟶ X.smash Q) (d' : Q' ⟶ X'.smash Q') (f : X ⟶ X') (g : Q ⟶ Q')
    (h : g ≫ d' = d ≫ smashHom f g) (x : PeriodicK X') (y : PeriodicK Q') :
    periodicKMap g (periodicAct hX' hQ' d' x y) =
      periodicAct hX hQ d (periodicKMap f x) (periodicKMap g y) := by
  rw [periodicAct_apply, periodicAct_apply, ← periodicKMap_comp, h, periodicKMap_comp,
    periodicKMap_periodicMul hX hQ]

/-- A class whose restriction to a fixed point `e ∈ E` is `1` acts as the identity: the pullback of
`1 · y` along `Y → E ∧ Y`, `y ↦ e ∧ y`, is `y`. -/
theorem suspensionKMap_degreeMul_one {E : PointedGSpace.{u} G} (hE : IsCompactT2 E) {e : E}
    (one : suspensionK 0 E) (n : ℕ) (d : Y ⟶ E.smash Y) (hd : ∀ y, (map d).1 y = smk e y)
    (c : (suspension (TrivialRep G n)).obj Y →[G] (suspension (TrivialRep G 0)).obj E)
    (hc : Continuous c)
    (hce : ∀ z, c z = Smash.mk ((0 : TrivialRep G 0) : OnePoint (TrivialRep G 0)) e)
    (h1 : pullContinuousK c hc one.1 = 1) (y : suspensionK n Y) :
    suspensionKMap n d (degreeMul (zero_add n) hE hY one y) = y := by
  let k := (suspension (TrivialRep G n)).map d ≫ shuffleHom (zero_add n) E Y
  have hk (z : (suspension (TrivialRep G n)).obj Y) : underlyingHom k z =
      smk (A := (suspension (TrivialRep G 0)).obj E) (c z) (MulActionHom.id G z) := by
    rw [hce]
    induction z using Smash.mk_induction with
    | h s y => exact suspension_comp_shuffleHom_zero d s (hd y)
  have h2 := pull_smashK_diag (hE.suspension 0) (hY.suspension n) (k := underlyingHom k)
    (hk := continuous_underlyingHom k) hc (g := MulActionHom.id G) continuous_id hk one y
  have h3 := h2.trans ((congrArg (· * _) h1).trans ((one_mul _).trans (pullContinuousK_id y.1)))
  refine (congrArg (suspensionKMap n d) (degreeMul_apply (zero_add n) hE hY one y)).trans ?_
  exact (reducedKMap_comp_apply ((suspension (TrivialRep G n)).map d)
    (shuffleHom (zero_add n) E Y) _).trans (Subtype.ext h3)

/-- The product in degree zero, restricted along compatible maps `W → S⁰ ∧ Q`, `W → S⁰ ∧ X` and
`W → S⁰ ∧ Y`, is the product of the restrictions. -/
theorem pull_suspensionKMap_degreeMul_zero {W : Type u} [TopologicalSpace W] [MulAction G W]
    (d : Q ⟶ X.smash Y) {q : W → Q} {a : W → X} {b : W → Y}
    (hd : ∀ w, (map d).1 (q w) = smk (a w) (b w))
    (i : W →[G] (suspension (TrivialRep G 0)).obj Q) (hi : Continuous i)
    (f : W →[G] (suspension (TrivialRep G 0)).obj X) (hf : Continuous f)
    (g : W →[G] (suspension (TrivialRep G 0)).obj Y) (hg : Continuous g)
    (hiq : ∀ w, i w = Smash.mk ((0 : TrivialRep G 0) : OnePoint (TrivialRep G 0)) (q w))
    (hfa : ∀ w, f w = Smash.mk ((0 : TrivialRep G 0) : OnePoint (TrivialRep G 0)) (a w))
    (hgb : ∀ w, g w = Smash.mk ((0 : TrivialRep G 0) : OnePoint (TrivialRep G 0)) (b w))
    (x : suspensionK 0 X) (y : suspensionK 0 Y) :
    pullContinuousK i hi (suspensionKMap 0 d (degreeMul (zero_add 0) hX hY x y)).1 =
      pullContinuousK f hf x.1 * pullContinuousK g hg y.1 := by
  let k := (suspension (TrivialRep G 0)).map d ≫ shuffleHom (zero_add 0) X Y
  have hk (w : W) : (underlyingHom k).comp i w =
      smk (A := (suspension (TrivialRep G 0)).obj X) (f w) (g w) := by
    rw [hfa, hgb]
    refine (congrArg (underlyingHom k) (hiq w)).trans ?_
    exact suspension_comp_shuffleHom_zero d _ (hd w)
  have h1 := pull_smashK_diag (hX.suspension 0) (hY.suspension 0) (k := (underlyingHom k).comp i)
    (hk := (continuous_underlyingHom k).comp hi) hf hg hk x y
  have h2 : suspensionKMap 0 d (degreeMul (zero_add 0) hX hY x y) =
      reducedKMap k (smashK (hX.suspension 0) (hY.suspension 0) x y) :=
    (congrArg (suspensionKMap 0 d) (degreeMul_apply (zero_add 0) hX hY x y)).trans
      (reducedKMap_comp_apply ((suspension (TrivialRep G 0)).map d) (shuffleHom (zero_add 0) X Y) _)
  rw [h2, coe_reducedKMap]
  exact (pullContinuousK_comp i hi _ (continuous_underlyingHom k) _).symm.trans h1

end Coaction

variable [Finite G]

/-! ### The unit -/

section Unit

variable (G) in
/-- The class of the trivial line bundle in `K_G^0(pt)`. -/
def pointOne : suspensionK 0 (ofSpace PUnit.{u + 1} : GTopPair G).quotSpace :=
  (degreeZeroEquiv PUnit).symm 1

/-- The map `Y → pt₊ ∧ Y`. -/
def pointInsert (Y : PointedGSpace.{u} G) :
    Y ⟶ (ofSpace PUnit.{u + 1} : GTopPair G).quotSpace.smash Y :=
  ⟨⟨⟨fun y ↦ smk (A := (ofSpace PUnit.{u + 1} : GTopPair G).quotSpace) (Collapse.mk _ PUnit.unit) y,
    Collapse.continuous_mk.comp (continuous_const.prodMk continuous_id)⟩, fun _ _ ↦ rfl⟩,
      Smash.mk_right _⟩

omit [Finite G] in
theorem pull_const_pointOne {Z : Type*} [TopologicalSpace Z] [MulAction G Z]
    (f : Z →[G] suspendedPair 0 (ofSpace PUnit.{u + 1} : GTopPair G)) (hf : Continuous f)
    (h : ∀ z, f z = zeroIncl PUnit.{u + 1} PUnit.unit) :
    pullContinuousK f hf (pointOne G).1 = 1 := by
  let c : Z →[G] PUnit.{u + 1} := ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩
  have h1 : pullContinuousK (zeroIncl PUnit.{u + 1}) (continuous_zeroIncl _) (pointOne G).1 = 1 :=
    (degreeZeroEquiv_apply _ _).symm.trans ((degreeZeroEquiv PUnit).apply_symm_apply 1)
  have h2 : f = (zeroIncl PUnit.{u + 1}).comp c := MulActionHom.ext h
  subst h2
  rw [pullContinuousK_comp c continuous_const _ (continuous_zeroIncl _), h1, map_one]

/-- **The class of the trivial line bundle over the point is a unit** for the external products of
the reduced groups. -/
theorem pointInsert_degreeMul (n : ℕ) {Y : PointedGSpace.{u} G} (hY : IsCompactT2 Y)
    (y : suspensionK n Y) : suspensionKMap n (pointInsert Y)
      (degreeMul (zero_add n) (isCompactT2_quotSpace_ofSpace _) hY (pointOne G) y) = y := by
  let c : (suspension (TrivialRep G n)).obj Y →[G]
      suspendedPair 0 (ofSpace PUnit.{u + 1} : GTopPair G) :=
    ⟨fun _ ↦ zeroIncl PUnit.{u + 1} PUnit.unit, fun g _ ↦ (zeroIncl PUnit.{u + 1}).map_smul g _⟩
  exact suspensionKMap_degreeMul_one hY (isCompactT2_quotSpace_ofSpace _) (pointOne G) n
    (pointInsert Y) (fun _ ↦ rfl) c continuous_const (fun _ ↦ rfl)
    (pull_const_pointOne c continuous_const fun _ ↦ rfl) y

variable (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The map from a `G`-space to the point. -/
def toPointMap : EquivariantMap G X PUnit.{u + 1} := ⟨⟨fun _ ↦ PUnit.unit, continuous_const⟩,
  fun _ _ ↦ rfl⟩

variable (G) in
/-- **The unit** `1 ∈ K_G^0(X)`, the class of the trivial line bundle. -/
def integralKOne : integralK 0 (ofSpace X : GTopPair G) := (degreeZeroEquiv X).symm 1

omit [Finite G] in
theorem degreeZeroEquiv_integralKOne : degreeZeroEquiv X (integralKOne G X) = 1 :=
  (degreeZeroEquiv X).apply_symm_apply 1

omit [Finite G] in
/-- The unit of `K_G^0(X')` is mapped to the unit of `K_G^0(X)`. -/
theorem integralKMap_integralKOne {X : Type u} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] {X' : Type u} [TopologicalSpace X'] [MulAction G X']
    [ContinuousSMul G X'] (f : EquivariantMap G X X') :
    integralKMap 0 (ofMap f) (integralKOne G X') = integralKOne G X := by
  refine (degreeZeroEquiv X).injective ?_
  refine (degreeZeroEquiv_natural f _).trans ?_
  rw [degreeZeroEquiv_integralKOne, map_one, degreeZeroEquiv_integralKOne]

omit [Finite G] in
theorem integralKOne_eq : integralKOne G X =
    suspensionKMap 0 (quotSpaceMap (ofMap (toPointMap X))) (pointOne G) :=
  (integralKMap_integralKOne (toPointMap X)).symm

end Unit

/-! ### Internal products of the periodic sums -/

section Periodic

variable {P : GTopPair G} [CompactSpace P.carrier] [T2Space P.carrier]
  (hP : IsClosed (P.sub : Set P.carrier))

/-- The internal product of the periodic sums. -/
def periodicCup : PeriodicK (ofSpace P.carrier : GTopPair G).quotSpace →ₗ[repRing ℂ G]
    PeriodicK P.quotSpace →ₗ[repRing ℂ G] PeriodicK P.quotSpace :=
  periodicAct (isCompactT2_quotSpace_ofSpace P.carrier) (isCompactT2_quotSpace P hP) (diagQuot P)

/-- The internal products of the periodic sums are associative. -/
theorem periodicCup_assoc (x y : PeriodicK (ofSpace P.carrier : GTopPair G).quotSpace)
    (z : PeriodicK P.quotSpace) :
    periodicCup hP (periodicCup (P := ofSpace P.carrier) isClosed_empty x y) z =
      periodicCup hP x (periodicCup hP y z) :=
  have hX := isCompactT2_quotSpace_ofSpace (G := G) P.carrier
  have := hX.compactSpace
  have := hX.t2Space
  periodicAct_assoc hX (isCompactT2_quotSpace P hP) (diagQuot P) (diagQuot (ofSpace P.carrier))
    diagQuot_assoc x y z

/-- The internal products of the periodic sums are natural. -/
theorem periodicKMap_periodicCup {P' : GTopPair G} [CompactSpace P'.carrier] [T2Space P'.carrier]
    (hP' : IsClosed (P'.sub : Set P'.carrier)) (f : P ⟶ P') (x) (y) :
    periodicKMap (quotSpaceMap f) (periodicCup hP' x y) =
      periodicCup hP (periodicKMap (quotSpaceMap (ofMap f.toMap)) x)
        (periodicKMap (quotSpaceMap f) y) :=
  periodicKMap_periodicAct _ _ _ _ _ _ _ _ (diagQuot_naturality f) x y

/-- The unit of the periodic sum. -/
theorem periodicCup_one (z : PeriodicK P.quotSpace) :
    periodicCup hP (periodicIncl (isCompactT2_quotSpace_ofSpace P.carrier) 0
      (integralKOne G P.carrier)) z = z := by
  have hX := isCompactT2_quotSpace_ofSpace (G := G) P.carrier
  have hp := isCompactT2_quotSpace_ofSpace (G := G) PUnit.{u + 1}
  have hQ := isCompactT2_quotSpace P hP
  have key (n : ℕ) (y : suspensionK n P.quotSpace) :
      periodicCup hP (periodicIncl hX 0 (integralKOne G P.carrier)) (periodicIncl hQ n y) =
        periodicIncl hQ n y := by
    let f := quotSpaceMap (ofMap (toPointMap P.carrier) : _ ⟶ (ofSpace PUnit.{u + 1} : GTopPair G))
    have h0 : periodicKMap f (periodicIncl hp 0 (pointOne G)) =
        periodicIncl hX 0 (integralKOne G P.carrier) :=
      (periodicKMap_periodicIncl hX hp f 0 _).trans
        (congrArg (periodicIncl hX 0) (integralKOne_eq P.carrier).symm)
    have e1 : periodicKMap (smashHom f (𝟙 _)) (periodicMul hp hQ (periodicIncl hp 0 (pointOne G))
        (periodicIncl hQ n y)) = periodicMul hX hQ (periodicIncl hX 0 (integralKOne G P.carrier))
          (periodicIncl hQ n y) :=
      (periodicKMap_periodicMul hX hQ hp hQ f (𝟙 _) _ _).trans
        (congrArg₂ (fun a b ↦ periodicMul hX hQ a b) h0 (periodicKMap_id _ _))
    have e2 : diagQuot P ≫ smashHom f (𝟙 P.quotSpace) = pointInsert P.quotSpace :=
      quotSpace_hom_ext fun _ ↦ rfl
    refine (congrArg (periodicKMap (diagQuot P)) e1.symm).trans ?_
    refine (periodicKMap_comp (diagQuot P) (smashHom f (𝟙 _)) _).symm.trans ?_
    refine (congrArg₂ (fun a b ↦ periodicKMap a b) e2
      (periodicMul_periodicIncl hp hQ (zero_add n) _ _)).trans ?_
    refine (periodicKMap_periodicIncl hQ (hp.smash hQ) (pointInsert P.quotSpace) n _).trans ?_
    exact congrArg (periodicIncl hQ n) (pointInsert_degreeMul n hQ y)
  rw [eq_periodicIncl_add hQ z]
  simp only [map_add, key]

end Periodic

/-! ### Internal products -/

section Cup

variable {m n k : ℤ} (h : m + n = k) {P : GTopPair G} [CompactSpace P.carrier]
  [T2Space P.carrier] (hP : IsClosed (P.sub : Set P.carrier))

/-- **The internal product** `K_G^m(X) × K_G^n(X, A) → K_G^{m+n}(X, A)`, the pullback of the
external product along the diagonal. -/
def integralKCup : integralK m (ofSpace P.carrier : GTopPair G) →ₗ[repRing ℂ G]
    integralK n P →ₗ[repRing ℂ G] integralK k P :=
  (integralKMul h isClosed_empty hP).compr₂ (integralKMap k (diagPair P))

theorem integralKCup_apply (x : integralK m (ofSpace P.carrier : GTopPair G)) (y : integralK n P) :
    integralKCup h hP x y = integralKMap k (diagPair P) (integralKMul h isClosed_empty hP x y) :=
  rfl

/-- The internal product is characterized by `ι(x · y) = ι(x) · ι(y)`. -/
theorem periodicIncl_integralKCup (x : integralK m (ofSpace P.carrier : GTopPair G))
    (y : integralK n P) : periodicIncl (isCompactT2_quotSpace P hP) k.natAbs
      (integralKCup h hP x y) = periodicCup hP (periodicIncl
        (isCompactT2_quotSpace_ofSpace P.carrier) m.natAbs x)
          (periodicIncl (isCompactT2_quotSpace P hP) n.natAbs y) := by
  have hX := isCompactT2_quotSpace_ofSpace (G := G) P.carrier
  have hQ := isCompactT2_quotSpace P hP
  have e1 : integralKCup h hP x y = suspensionKMap k.natAbs (diagQuot P)
      (integralMul h hX hQ x y) := suspensionKMap_comp_apply k.natAbs _ _ _
  exact (congrArg _ e1).trans (periodicIncl_act hX hQ hQ h (diagQuot P) x y)

/-- **The internal products are associative**: `(x · y) · z = x · (y · z)` for `x ∈ K_G^m(X)`,
`y ∈ K_G^n(X)`, `z ∈ K_G^p(X, A)`. -/
theorem integralKCup_assoc {p a b q : ℤ} (h₁ : m + n = a) (h₂ : a + p = q) (h₃ : n + p = b)
    (h₄ : m + b = q) (x : integralK m (ofSpace P.carrier : GTopPair G))
    (y : integralK n (ofSpace P.carrier : GTopPair G)) (z : integralK p P) :
    integralKCup h₂ hP (integralKCup (P := ofSpace P.carrier) h₁ isClosed_empty x y) z =
      integralKCup h₄ hP x (integralKCup h₃ hP y z) := by
  refine periodicIncl_injective (isCompactT2_quotSpace P hP) _ ?_
  refine (periodicIncl_integralKCup h₂ hP _ z).trans ?_
  refine (congrArg (fun w ↦ periodicCup hP w _)
    (periodicIncl_integralKCup (P := ofSpace P.carrier) h₁ isClosed_empty x y)).trans ?_
  refine (periodicCup_assoc hP _ _ _).trans ?_
  refine Eq.trans ?_ (periodicIncl_integralKCup h₄ hP x _).symm
  exact congrArg (periodicCup hP _) (periodicIncl_integralKCup h₃ hP y z).symm

/-- **The unit law** `1 · y = y`. -/
theorem integralKOne_cup (h : 0 + n = n) (y : integralK n P) :
    integralKCup h hP (integralKOne G P.carrier) y = y := by
  refine periodicIncl_injective (isCompactT2_quotSpace P hP) _ ?_
  rw [periodicIncl_integralKCup]
  exact periodicCup_one hP _

/-- **The internal products are natural**: `f^*(x · y) = f^*x · f^*y`. -/
theorem integralKMap_integralKCup {P' : GTopPair G} [CompactSpace P'.carrier] [T2Space P'.carrier]
    (hP' : IsClosed (P'.sub : Set P'.carrier)) (f : P ⟶ P')
    (x : integralK m (ofSpace P'.carrier : GTopPair G)) (y : integralK n P') :
    integralKMap k f (integralKCup h hP' x y) =
      integralKCup h hP (integralKMap m (ofMap f.toMap) x) (integralKMap n f y) := by
  refine periodicIncl_injective (isCompactT2_quotSpace P hP) _ ?_
  rw [integralKMap_eq_suspensionKMap, ← periodicKMap_periodicIncl _ (isCompactT2_quotSpace P' hP'),
    periodicIncl_integralKCup, periodicKMap_periodicCup hP, periodicIncl_integralKCup,
    periodicKMap_periodicIncl (isCompactT2_quotSpace_ofSpace P.carrier),
    periodicKMap_periodicIncl (isCompactT2_quotSpace P hP)]
  rfl

/-- **Periodicity in the first factor**: `β(x) · y = β(x · y)`. -/
theorem integralKBott_cup_left (h' : m + 2 + n = k + 2)
    (x : integralK (m + 2) (ofSpace P.carrier : GTopPair G)) (y : integralK n P) :
    integralKCup h hP (integralKBott (ofSpace P.carrier) isClosed_empty m x) y =
      integralKBott P hP k (integralKCup h' hP x y) := by
  rw [integralKCup_apply, integralKBott_integralKMul_left h _ _ h', integralKCup_apply,
    integralKBott_natural hP]

/-- **Periodicity in the second factor**: `x · β(y) = β(x · y)`. -/
theorem integralKBott_cup_right (h' : m + (n + 2) = k + 2)
    (x : integralK m (ofSpace P.carrier : GTopPair G)) (y : integralK (n + 2) P) :
    integralKCup h hP x (integralKBott P hP n y) =
      integralKBott P hP k (integralKCup h' hP x y) := by
  rw [integralKCup_apply, integralKBott_integralKMul_right h _ _ h', integralKCup_apply,
    integralKBott_natural hP]

/-- **The connecting homomorphism is linear over `K_G^*(X)`**: `δ(x|_A · a) = x · δ(a)` for
`x ∈ K_G^m(X)` and `a ∈ K_G^n(A)`. -/
theorem integralKBoundary_cup [CompactSpace P.sub] (h' : m + (n + 1) = k + 1)
    (x : integralK m (ofSpace P.carrier : GTopPair G))
    (a : integralK n (ofSpace P.sub : GTopPair G)) :
    integralKBoundary P hP k (integralKCup (P := ofSpace P.sub) h isClosed_empty
        (integralKMap m P.fromSub x) a) =
      integralKCup h' hP x (integralKBoundary P hP n a) := by
  have hpr := isClosed_pairProd (P := (ofSpace P.carrier : GTopPair G)) isClosed_empty hP
  have e1 := (integralKMap_integralKMul h (P := (ofSpace P.sub : GTopPair G)) (Q := ofSpace P.sub)
    isClosed_empty isClosed_empty isClosed_empty isClosed_empty P.fromSub (𝟙 _) x a).trans
      (congrArg (integralKMul h isClosed_empty isClosed_empty (integralKMap m P.fromSub x))
        (LinearMap.congr_fun (integralKMap_id n _) a))
  have e2 : integralKCup (P := ofSpace P.sub) h isClosed_empty (integralKMap m P.fromSub x) a =
      integralKMap k (ofMap (subMap (diagPair P))) (integralKMap k (subProdRight P P.carrier)
        (integralKMul h isClosed_empty isClosed_empty x a)) := by
    refine (congrArg (integralKMap k (diagPair (ofSpace P.sub))) e1.symm).trans ?_
    refine (LinearMap.congr_fun (integralKMap_comp k _ _) _).symm.trans ?_
    exact LinearMap.congr_fun (integralKMap_comp k (ofMap (subMap (diagPair P)))
      (subProdRight P P.carrier)) _
  refine (congrArg (integralKBoundary P hP k) e2).trans ?_
  refine (integralKBoundary_natural hP hpr (diagPair P) k _).trans ?_
  exact congrArg (integralKMap (k + 1) (diagPair P))
    (integralKBoundary_integralKMul_right h P hP P.carrier h' x a)

variable {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [CompactSpace X]
  [T2Space X]

/-- **Graded commutativity**: `y · x = (-1)^{mn} x · y` for `x ∈ K_G^m(X)`, `y ∈ K_G^n(X)`. -/
theorem integralKCup_comm (h' : n + m = k) (x : integralK m (ofSpace X : GTopPair G))
    (y : integralK n (ofSpace X : GTopPair G)) :
    integralKCup (P := ofSpace X) h' isClosed_empty y x =
      ((m * n).negOnePow : ℤ) • integralKCup (P := ofSpace X) h isClosed_empty x y := by
  have hs : diagPair (ofSpace X : GTopPair G) ≫ pairProdSwap _ _ =
      diagPair (ofSpace X : GTopPair G) := GTopPair.hom_ext fun _ ↦ rfl
  have e1 := integralKMul_comm h (P := (ofSpace X : GTopPair G)) (Q := ofSpace X) isClosed_empty
    isClosed_empty h' x y
  rw [integralKCup_apply, integralKCup_apply, ← map_zsmul, ← e1]
  refine Eq.trans ?_ (LinearMap.congr_fun (integralKMap_comp k _ _) _)
  rw [hs]

/-- The unit law `x · 1 = x`. -/
theorem integralKCup_one (h : m + 0 = m) (x : integralK m (ofSpace X : GTopPair G)) :
    integralKCup (P := ofSpace X) h isClosed_empty x (integralKOne G X) = x := by
  rw [integralKCup_comm (zero_add m), zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
  exact integralKOne_cup (P := ofSpace X) isClosed_empty (zero_add m) x

/-- **In degree zero** the product is the product of the ring `K_G(X)`: the isomorphism
`K_G^0(X) ≅ K_G(X)` is multiplicative. -/
theorem degreeZeroEquiv_cup (h : (0 : ℤ) + 0 = 0) (x y : integralK 0 (ofSpace X : GTopPair G)) :
    degreeZeroEquiv X (integralKCup (P := ofSpace X) h isClosed_empty x y) =
      degreeZeroEquiv X x * degreeZeroEquiv X y := by
  have hX := isCompactT2_quotSpace_ofSpace (G := G) X
  have e0 : integralMul h hX hX = degreeMul (zero_add 0) hX hX := by
    refine LinearMap.ext₂ fun x y ↦ periodicIncl_injective (hX.smash hX) _ ?_
    exact (periodicIncl_integralMul h hX hX x y).trans
      (periodicMul_periodicIncl hX hX (zero_add 0) x y)
  have e2 : integralKCup (P := ofSpace X) h isClosed_empty x y =
      suspensionKMap 0 (diagQuot (ofSpace X : GTopPair G)) (degreeMul (zero_add 0) hX hX x y) := by
    rw [← e0]
    exact suspensionKMap_comp_apply 0 (quotSpaceMap (diagPair (ofSpace X : GTopPair G)))
      (prodQuot (ofSpace X) (ofSpace X)) (integralMul h hX hX x y)
  rw [e2, degreeZeroEquiv_apply, degreeZeroEquiv_apply, degreeZeroEquiv_apply]
  exact pull_suspensionKMap_degreeMul_zero hX hX (diagQuot (ofSpace X : GTopPair G))
    (q := inclQuot X) (a := inclQuot X) (b := inclQuot X) (fun _ ↦ rfl) (zeroIncl X)
    (continuous_zeroIncl X) (zeroIncl X) (continuous_zeroIncl X) (zeroIncl X)
    (continuous_zeroIncl X) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) x y

end Cup

end TopComb
