module

public import TopComb.EquivariantHomotopy.CohomotopyProducts.SignedProducts

/-!
# The graded commutativity of the stable cohomotopy ring of a point

Let `ω` be the graded ring of the stable equivariant cohomotopy of a point, with the degrees in
`R(G) × ℤ`. Its action on the values of a half exact functor with suspension isomorphisms commutes
with the maps which are induced by stable maps, up to a sign which depends on the integral parts of
the degrees. Hence `x y = (-1)^{m n} y x` for the elements `x` and `y` of degrees `(a, m)` and
`(b, n)`. In particular the elements with even integral part of the degree are central
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III §3, p. 193–194).

* `SuspensionFunctor.stableMap_action`: stable maps and the action of the ring.
* `CohomotopyRing.ofPair_mul_comm`: the graded commutativity.
* `CohomotopyRing.commute_of_sign_eq`: the even elements are central.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

universe u v w

namespace TopComb

open PointedGSpace DegreePair

variable {G : Type u} [Group G] [Finite G]

theorem CohomotopyRing.sign_sign (r : CohomotopyRing G) : sign (sign r) = r := ClassSum.sign_sign _

theorem CohomotopyRing.sign_iterate_iterate (n : ℕ) (r : CohomotopyRing G) :
    sign^[n] (sign^[n] r) = r := by
  have h : Function.Involutive (sign (G := G)) := sign_sign
  rw [← Function.iterate_add_apply, ← two_mul, h.iterate_two_mul, id]

theorem CohomotopyRing.sign_iterate_ofPair (n : ℕ) (P : DegreePair G) (z : Maps P) :
    sign^[n] (ofPair P z) = (P.sign ^ n) • ofPair P z := by
  induction n with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zsmul, sign_ofPair, smul_smul, pow_succ]

namespace SuspensionFunctor

variable [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]
  {hC : IsTransferStable C} {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟]
  {F : C.FullSubcategory ⥤ 𝒟} (S : SuspensionFunctor hC F) (hF : IsHalfExact F)
  {X Y : C.FullSubcategory}

/-- The action of the ring and the suspension isomorphism of `V ⊕ ℝⁿ`. -/
theorem sph_action (V : ComplexRep G) (n : ℕ) (X : C.FullSubcategory) (r : CohomotopyRing G) :
    S.sph ⟨V, n⟩ X ≫ S.action hF (hC.sph ⟨V, n⟩ X) r =
      S.action hF X (CohomotopyRing.sign^[n] r) ≫ S.sph ⟨V, n⟩ X := by
  induction n generalizing X with
  | zero =>
    rw [sph_zero, Category.assoc, ← S.action_naturality hF, reassoc_of% S.action_rep hF V X r]
    rfl
  | succ n ih =>
    rw [sph_succ, Category.assoc, Category.assoc, ← S.action_naturality hF,
      reassoc_of% ih (hC.lineObj X), reassoc_of% S.line_action hF X,
      Function.iterate_succ_apply']

/-- The action of the ring is natural for stable maps. -/
theorem onStable_action (z : StableClasses X.obj.smul_pt Y.obj.smul_pt) (r : CohomotopyRing G) :
    S.extension.onStable X Y z ≫ S.action hF Y r =
      S.action hF X r ≫ S.extension.onStable X Y z := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  let k : hC.suspension.obj M.rep X ⟶ hC.suspension.obj M.rep Y := ObjectProperty.homMk f
  have h1 : S.extension.onStable X Y (stableClass (.mk f)) = S.extension.act M.rep k :=
    S.extension.onStable_mk M.rep k
  refine (congrArg (· ≫ S.action hF Y r) h1).trans
    (Eq.trans ?_ (congrArg (S.action hF X r ≫ ·) h1).symm)
  rw [← cancel_mono (S.rep M.rep Y), Category.assoc, Category.assoc, ← S.action_rep hF,
    S.act_comp_rep, reassoc_of% S.act_comp_rep M.rep k, ← S.action_naturality hF,
    reassoc_of% S.action_rep hF M.rep X r]

/-- **The action of the ring and stable maps** `S^U ∧ X → S^V ∧ Y` with `U = U₀ ⊕ ℝᵐ` and
`V = V₀ ⊕ ℝⁿ`: they commute up to the sign `(-1)^{(m - n) k}` on the elements of the degree
`(b, k)`. -/
theorem stableMap_action {P : DegreePair G} (w : P.Classes X.obj Y.obj) (r : CohomotopyRing G) :
    S.stableMap w ≫ S.action hF Y r =
      S.action hF X (CohomotopyRing.sign^[P.1.n + P.2.n] r) ≫ S.stableMap w := by
  have h1 : ∀ r₀ : CohomotopyRing G,
      S.stableMap w ≫ S.action hF Y (CohomotopyRing.sign^[P.2.n] r₀) =
      S.action hF X (CohomotopyRing.sign^[P.1.n] r₀) ≫ S.stableMap w := fun r₀ ↦ by
    rw [← cancel_mono (S.sph P.2 Y), Category.assoc, Category.assoc,
      ← S.sph_action hF P.2.rep P.2.n Y r₀, S.stableMap_comp_sph w,
      reassoc_of% S.stableMap_comp_sph w]
    have h2 := S.onStable_action hF (X := hC.sph P.1 X) (Y := hC.sph P.2 Y) w r₀
    refine (congrArg (S.sph P.1 X ≫ ·) h2).trans ?_
    rw [reassoc_of% S.sph_action hF P.1.rep P.1.n X r₀]
  have h2 := h1 (CohomotopyRing.sign^[P.2.n] r)
  rwa [CohomotopyRing.sign_iterate_iterate, ← Function.iterate_add_apply] at h2

end SuspensionFunctor

namespace CohomotopyRing

theorem mul_ofPair (r : CohomotopyRing G) (P : DegreePair G) (z : Maps P) :
    r * ofPair P z = ofPair P z * sign^[P.1.n + P.2.n] r := by
  classical
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let T := stableHomotopyTheory (⊤ : ObjectProperty (PointedGSpace.{u} G)) (pointedZeroSphere G)
  let S := T.totalSuspension isTransferStable_top
  have hF := T.totalFunctor_isHalfExact isTransferStable_top.point
  let X : (⊤ : ObjectProperty (PointedGSpace.{u} G)).FullSubcategory :=
    ⟨pointedZeroSphere G, trivial⟩
  refine selfAction_injective (congrArg AddCommGrpCat.Hom.hom ?_ :
    (S.action hF X _).hom = (S.action hF X _).hom)
  rw [S.action_mul, S.action_mul, S.action_ofPair]
  exact S.stableMap_action hF (P.smashWith X.obj z) r

/-- **The graded commutativity**: `x y = (-1)^{m n} y x` for the elements `x` and `y` of the degrees
`(a, m)` and `(b, n)` in `R(G) × ℤ`. -/
theorem ofPair_mul_comm (P Q : DegreePair G) (x : Maps P) (y : Maps Q) :
    ofPair P x * ofPair Q y =
      ((-1 : ℤ) ^ ((P.1.n + P.2.n) * (Q.1.n + Q.2.n))) • (ofPair Q y * ofPair P x) := by
  rw [mul_ofPair, sign_iterate_ofPair, P.sign_eq, ← pow_mul, mul_smul_comm]

/-- **The elements with even integral part of the degree are central.** -/
theorem commute_of_sign_eq {r : CohomotopyRing G} (h : sign r = r) (s : CohomotopyRing G) :
    Commute r s := by
  induction s using CohomotopyRing.induction_on with
  | of P z =>
    refine (mul_ofPair r P z).trans ?_
    rw [Function.iterate_fixed h]
  | add x y hx hy => exact hx.add_right hy

end CohomotopyRing

end TopComb
