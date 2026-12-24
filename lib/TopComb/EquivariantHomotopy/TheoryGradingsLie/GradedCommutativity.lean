module

public import TopComb.EquivariantHomotopy.TheoryGradingsLie.IdentityElement

/-!
# The graded commutativity of the ring of stable maps of spheres over a class of representations

Let `𝒜` be a class of complex representations of a group `G`, for example the class of the
continuous representations of a compact Lie group, `R` its Grothendieck group and `ω` the graded
ring of the stable maps `S^U → S^V` over `𝒜`, with the degrees `U - V ∈ R × ℤ`. The action of `ω` on
the values of a half exact functor with suspension isomorphisms commutes with the maps which are
induced by stable maps, up to a sign which depends on the integral parts of the degrees. Hence
`x y = (-1)^{m n} y x` for the elements `x` and `y` of degrees `(a, m)` and `(b, n)`. In particular
the elements with even integral part of the degree are central (T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, II §6, p. 145 and III §3, p. 193–194).

* `SuspensionFunctorOver.pointedAction`: the action of the ring on `F(X)`.
* `SuspensionFunctorOver.stableMap_pointedAction`: stable maps and the action.
* `CohomotopyRingOver.ofPair_mul_comm`: the graded commutativity.
* `CohomotopyRingOver.commute_of_sign_eq`: the even elements are central.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

universe u v w

namespace TopComb

open PointedGSpace DegreePairOver StableClassesOver AdmissibleReps

variable {G : Type u} [Group G] {𝒜 : AdmissibleReps G}

/-- The homomorphism of the map `S⁰ → S⁰ ∧ S⁰`, `y ↦ 1 ∧ y`, is the identity. -/
theorem ClassSumOver.capSum_pointMap_self (y : CohomotopyRingOver 𝒜) :
    ClassSumOver.capSum (pointMap (pointedZeroSphere G)) y = y := by
  induction y using CohomotopyRingOver.induction_on with
  | of P z =>
    refine (ClassSumOver.capSum_degreeClass _ _ _).trans
      (congrArg (ClassSumOver.degreeClass P) ?_)
    have h1 := StableClassesOver.mapHom_counit_cap (hk₀ := (pointedZeroSphere G).smul_pt)
      (θ := pointMap (pointedZeroSphere G)) (ε := .id G _) (fun k ↦ ?_) z
    · refine Eq.trans (Eq.symm ?_) h1
      exact DFunLike.congr_fun ((congrArg (fun k ↦ StableClassesOver.mapHom (.id G Smash.base) k)
        repSmashMap_id).trans StableClassesOver.mapHom_id) _
    · rcases k with k | k
      exacts [.inr ⟨rfl, rfl⟩, .inl rfl]
  | add x y h h' => exact (map_add _ _ _).trans (congrArg₂ (· + ·) h h')

namespace CohomotopyRingOver

/-- The involution `sign` has the square `1`. -/
theorem sign_sign (r : CohomotopyRingOver 𝒜) : sign (sign r) = r := ClassSumOver.sign_sign _

/-- The powers of `sign` have the square `1`. -/
theorem sign_iterate_iterate (n : ℕ) (r : CohomotopyRingOver 𝒜) : sign^[n] (sign^[n] r) = r := by
  have h : Function.Involutive (sign (𝒜 := 𝒜)) := sign_sign
  rw [← Function.iterate_add_apply, ← two_mul, h.iterate_two_mul, _root_.id]

/-- The powers of `sign` on the classes of a pair. -/
theorem sign_iterate_ofPair (n : ℕ) (P : DegreePairOver 𝒜) (z : Maps P) :
    sign^[n] (ofPair P z) = (P.sign ^ n) • ofPair P z := by
  induction n with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zsmul, sign_ofPair, smul_smul, pow_succ]

end CohomotopyRingOver

namespace SuspensionFunctorOver

variable {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]
  {hC : IsGradedActionStable 𝒜 C} {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟]
  {F : C.FullSubcategory ⥤ 𝒟} (S : SuspensionFunctorOver hC F) (hF : IsHalfExact F)
  {X Y : C.FullSubcategory}

/-- The action of an element of the ring of the stable maps of spheres on `F(X)`. -/
def pointedAction (X : C.FullSubcategory) (r : CohomotopyRingOver 𝒜) : F.obj X ⟶ F.obj X :=
  S.along hF (Y := X) (Y' := X) (pointMap X.obj) r

/-- The action of a product is the composite of the actions. -/
theorem pointedAction_mul (X : C.FullSubcategory) (r s : CohomotopyRingOver 𝒜) :
    S.pointedAction hF X (r * s) = S.pointedAction hF X s ≫ S.pointedAction hF X r :=
  S.along_pointMap_mul hF (Y := X) r s

/-- The action is natural. -/
theorem map_pointedAction (β : X ⟶ Y) (r : CohomotopyRingOver 𝒜) :
    F.map β ≫ S.pointedAction hF Y r = S.pointedAction hF X r ≫ F.map β :=
  S.map_along_pointMap hF β r

/-- The action commutes with the suspension isomorphisms of the complex representations. -/
theorem rep_pointedAction {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory)
    (r : CohomotopyRingOver 𝒜) :
    S.rep V hV X ≫ S.pointedAction hF (hC.suspension.repObj hV X) r =
      S.pointedAction hF X r ≫ S.rep V hV X := by
  have h := S.rep_along hF hV (Y := X) (Y' := X) (pointMap X.obj) r
  rw [suspendSmash_pointMap] at h
  exact h

/-- The action and the suspension isomorphism of the line. -/
theorem line_pointedAction (X : C.FullSubcategory) (r : CohomotopyRingOver 𝒜) :
    S.line X ≫ S.pointedAction hF (hC.lineObj X) r =
      S.pointedAction hF X (CohomotopyRingOver.sign r) ≫ S.line X := by
  have h := S.line_along hF (Y := X) (Y' := X) (pointMap X.obj) r
  rw [suspendSmash_pointMap] at h
  exact h

/-- The action and the suspension isomorphism of `V ⊕ ℝⁿ`. -/
theorem sph_pointedAction {V : ComplexRep G} (hV : V ∈ 𝒜) (n : ℕ) (X : C.FullSubcategory)
    (r : CohomotopyRingOver 𝒜) :
    S.sph ⟨⟨V, n⟩, hV⟩ X ≫ S.pointedAction hF (hC.sph ⟨⟨V, n⟩, hV⟩ X) r =
      S.pointedAction hF X (CohomotopyRingOver.sign^[n] r) ≫ S.sph ⟨⟨V, n⟩, hV⟩ X := by
  induction n generalizing X with
  | zero =>
    rw [sph_zero, Category.assoc, S.map_pointedAction hF,
      reassoc_of% S.rep_pointedAction hF hV X r]
    rfl
  | succ n ih =>
    rw [sph_succ, Category.assoc, Category.assoc, S.map_pointedAction hF,
      reassoc_of% ih (hC.lineObj X), reassoc_of% S.line_pointedAction hF X,
      Function.iterate_succ_apply']

/-- The action of the ring is natural for stable maps. -/
theorem onStable_pointedAction (z : StableClassesOver 𝒜 X.obj.smul_pt Y.obj.smul_pt)
    (r : CohomotopyRingOver 𝒜) :
    S.extension.onStable X Y z ≫ S.pointedAction hF Y r =
      S.pointedAction hF X r ≫ S.extension.onStable X Y z := by
  induction z using stableClassOver_induction with | _ M hM c
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  let k : hC.suspension.repObj hM X ⟶ hC.suspension.repObj hM Y := ObjectProperty.homMk f
  have h1 : S.extension.onStable X Y (stableClassOver hM (.mk f)) =
      S.extension.act M hM k.hom := S.extension.onStable_mk hM k.hom
  refine (congrArg (· ≫ S.pointedAction hF Y r) h1).trans
    (Eq.trans ?_ (congrArg (S.pointedAction hF X r ≫ ·) h1).symm)
  rw [← cancel_mono (S.rep M hM Y), Category.assoc, Category.assoc,
    ← S.rep_pointedAction hF hM, reassoc_of% S.act_comp_rep hM k, S.act_comp_rep hM k,
    S.map_pointedAction hF, reassoc_of% S.rep_pointedAction hF hM X r]

/-- **The action of the ring and stable maps** `S^U ∧ X → S^V ∧ Y` with `U = U₀ ⊕ ℝᵐ` and
`V = V₀ ⊕ ℝⁿ`: they commute up to the sign `(-1)^{(m - n) k}` on the elements of the degree
`(b, k)`. -/
theorem stableMap_pointedAction {P : DegreePairOver 𝒜} (w : P.Classes X.obj Y.obj)
    (r : CohomotopyRingOver 𝒜) :
    S.stableMap w ≫ S.pointedAction hF Y r =
      S.pointedAction hF X (CohomotopyRingOver.sign^[P.1.n + P.2.n] r) ≫ S.stableMap w := by
  have h1 : ∀ r₀ : CohomotopyRingOver 𝒜,
      S.stableMap w ≫ S.pointedAction hF Y (CohomotopyRingOver.sign^[P.2.n] r₀) =
      S.pointedAction hF X (CohomotopyRingOver.sign^[P.1.n] r₀) ≫ S.stableMap w := fun r₀ ↦ by
    rw [← cancel_mono (S.sph P.2 Y), Category.assoc, Category.assoc,
      ← S.sph_pointedAction hF P.2.mem P.2.n Y r₀, S.stableMap_comp_sph w,
      reassoc_of% S.stableMap_comp_sph w]
    have h2 := S.onStable_pointedAction hF (X := hC.sph P.1 X) (Y := hC.sph P.2 Y) w r₀
    refine (congrArg (S.sph P.1 X ≫ ·) h2).trans ?_
    rw [reassoc_of% S.sph_pointedAction hF P.1.mem P.1.n X r₀]
  have h2 := h1 (CohomotopyRingOver.sign^[P.2.n] r)
  rwa [CohomotopyRingOver.sign_iterate_iterate, ← Function.iterate_add_apply] at h2

/-- The element of a stable map `z : S^U → S^V` acts by the map of the stable map `z ∧ X`. -/
theorem pointedAction_ofPair (P : DegreePairOver 𝒜) (z : CohomotopyRingOver.Maps P)
    (X : C.FullSubcategory) : S.pointedAction hF X (CohomotopyRingOver.ofPair P z) =
      S.stableMap (P.cap (pointMap X.obj) z) :=
  S.along_degreeClass hF (Y := X) (Y' := X) (pointMap X.obj) P z

end SuspensionFunctorOver

namespace CohomotopyRingOver

open scoped Classical in
/-- **The action of the ring on the class of the identity of `S⁰`**: an element `r` sends it to
`r`. -/
theorem pointedAction_id (hC : IsGradedActionStable 𝒜 (⊤ : ObjectProperty (PointedGSpace.{u} G)))
    (r : CohomotopyRingOver 𝒜) :
    (((stableHomotopyTheoryOver 𝒜 ⊤ (pointedZeroSphere G)).totalSuspension hC).pointedAction
      ((stableHomotopyTheoryOver 𝒜 ⊤ (pointedZeroSphere G)).totalFunctor_isHalfExact hC.point)
        ⟨pointedZeroSphere G, trivial⟩ r).hom (ClassSumOver.id (pointedZeroSphere G)) = r := by
  have h1 := ClassSumOver.total_id hC (X := ⟨pointedZeroSphere G, trivial⟩) trivial r
  exact (congrArg (fun y ↦ (((stableHomotopyTheoryOver 𝒜 ⊤ (pointedZeroSphere G)).totalSuspension
    hC).total ((stableHomotopyTheoryOver 𝒜 ⊤ (pointedZeroSphere G)).totalFunctor_isHalfExact
      hC.point) (X := ⟨pointedZeroSphere G, trivial⟩) (Y := ⟨pointedZeroSphere G, trivial⟩) y).hom
        (ClassSumOver.id (pointedZeroSphere G))) (ClassSumOver.capSum_pointMap_self r)).trans h1

open scoped Classical in
/-- **The action of the ring is faithful** on stable homotopy. -/
theorem pointedAction_injective
    (hC : IsGradedActionStable 𝒜 (⊤ : ObjectProperty (PointedGSpace.{u} G))) :
    Function.Injective
      (((stableHomotopyTheoryOver 𝒜 ⊤ (pointedZeroSphere G)).totalSuspension hC).pointedAction
      ((stableHomotopyTheoryOver 𝒜 ⊤ (pointedZeroSphere G)).totalFunctor_isHalfExact hC.point)
        ⟨pointedZeroSphere G, trivial⟩) := fun r s h ↦
  (pointedAction_id hC r).symm.trans
    ((congrArg (fun k ↦ k.hom (ClassSumOver.id (pointedZeroSphere G))) h).trans
      (pointedAction_id hC s))

/-- **Commutation with a homogeneous element**: moving `r` past an element of the pair
`(V ⊕ ℝᵐ, W ⊕ ℝⁿ)` applies `sign` to `r` as often as `m + n` indicates. -/
theorem mul_ofPair (r : CohomotopyRingOver 𝒜) (P : DegreePairOver 𝒜) (z : Maps P) :
    r * ofPair P z = ofPair P z * sign^[P.1.n + P.2.n] r := by
  classical
  refine pointedAction_injective isGradedActionStable_top ?_
  rw [SuspensionFunctorOver.pointedAction_mul, SuspensionFunctorOver.pointedAction_mul,
    SuspensionFunctorOver.pointedAction_ofPair]
  exact SuspensionFunctorOver.stableMap_pointedAction _ _ _ r

/-- **The graded commutativity**: `x y = (-1)^{m n} y x` for the elements `x` and `y` of the degrees
`(a, m)` and `(b, n)` in `R(G) × ℤ`. -/
theorem ofPair_mul_comm (P Q : DegreePairOver 𝒜) (x : Maps P) (y : Maps Q) :
    ofPair P x * ofPair Q y =
      ((-1 : ℤ) ^ ((P.1.n + P.2.n) * (Q.1.n + Q.2.n))) • (ofPair Q y * ofPair P x) := by
  rw [mul_ofPair, sign_iterate_ofPair, P.sign_eq, ← pow_mul, mul_smul_comm]

/-- **The graded commutativity in terms of the groups `ω_a`**: `x y = (-1)^{m n} y x` for
`x ∈ ω_{(a, m)}` and `y ∈ ω_{(b, n)}`. -/
theorem ofDegree_mul_comm (a b : 𝒜.RepGroup × ℤ) (x : Maps (StableOver.pairOf a))
    (y : Maps (StableOver.pairOf b)) :
    ofDegree a x * ofDegree b y =
      ((Int.negOnePow (a.2 * b.2) : ℤˣ) : ℤ) • (ofDegree b y * ofDegree a x) := by
  have h1 : ∀ c : 𝒜.RepGroup × ℤ, Even ((((StableOver.pairOf c).1.n +
      (StableOver.pairOf c).2.n : ℕ) : ℤ) - c.2) := fun c ↦ by
    refine ⟨(StableOver.pairOf c).2.n, ?_⟩
    have h : ((StableOver.pairOf c).1.n : ℤ) - (StableOver.pairOf c).2.n = c.2 :=
      congrArg Prod.snd (StableOver.degree_pairOf c)
    omega
  rw [← ofPair_pairOf, ← ofPair_pairOf, ofPair_mul_comm]
  refine congrArg (· • _) ?_
  have h2 := (Int.negOnePow_eq_iff ((((StableOver.pairOf a).1.n + (StableOver.pairOf a).2.n) *
    ((StableOver.pairOf b).1.n + (StableOver.pairOf b).2.n) : ℕ) : ℤ) (a.2 * b.2)).2 (by
      rw [Nat.cast_mul, show ∀ p q x y : ℤ, p * q - x * y = (p - x) * q + x * (q - y) from
        fun _ _ _ _ ↦ by ring]
      exact ((h1 a).mul_right _).add ((h1 b).mul_left _))
  rw [← h2, Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

/-- **The elements with even integral part of the degree are central.** -/
theorem commute_of_sign_eq {r : CohomotopyRingOver 𝒜} (h : sign r = r) (s : CohomotopyRingOver 𝒜) :
    Commute r s := by
  induction s using CohomotopyRingOver.induction_on with
  | of P z =>
    refine (mul_ofPair r P z).trans ?_
    rw [Function.iterate_fixed h]
  | add x y hx hy => exact hx.add_right hy

end CohomotopyRingOver

end TopComb
