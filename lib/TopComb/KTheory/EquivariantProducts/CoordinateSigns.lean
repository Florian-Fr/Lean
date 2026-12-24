module

public import TopComb.EquivariantHomotopy.CohomotopyModules.TotalFunctors
public import TopComb.EquivariantHomotopy.CohomotopyProducts.LineExchange
public import TopComb.KTheory.EquivariantDegrees.DegreeZero
public import TopComb.KTheory.EquivariantStable.CompactSpaces

/-!
# The action of the coordinate permutations of the sphere on equivariant K-theory

A permutation `σ` of the coordinates of `ℝⁿ` induces a homeomorphism of `Sⁿ ∧ Y`. On the group
`K̃_G^{-n}(Y) = K̃_G(Sⁿ ∧ Y)` it acts as the multiplication by the sign of `σ`
(`TopComb.reducedKMap_permSphere`). This is the source of the signs in the products of the groups
`K̃_G^{-n}`.

The exchange of the two circles in `S¹ ∧ S¹ ∧ Y` acts as the multiplication by `-1`
(`TopComb.reducedKMap_twist_line`), because equivariant K-theory is a stable theory. This is the
case of the transposition of the first two coordinates. All transpositions are conjugate, and the
permutations act by homomorphisms.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II §6, p. 144, and IV.10, p. 291.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set OnePoint

universe u v

namespace TopComb

open BurnsideRing PointedGSpace EquivariantStable

variable {G : Type u} [Group G]

/-- The pullback along an isomorphism of pointed `G`-spaces is injective. -/
theorem reducedKMap_injective_of_isIso {X Y : PointedGSpace.{v} G} (f : X ⟶ Y) [IsIso f] :
    Function.Injective (reducedKMap f) := fun z z' h ↦ by
  have h1 := congrArg (reducedKMap (inv f)) h
  rwa [reducedKMap_comp_apply, reducedKMap_comp_apply, IsIso.inv_hom_id, reducedKMap_id] at h1

/-! ### The exchange of two lines -/

section Line

variable [Finite G] {X : PointedGSpace.{u} G}

open scoped Classical in
/-- **The exchange of the two circles** in `S¹ ∧ S¹ ∧ X` acts on `K̃_G(S¹ ∧ S¹ ∧ X)` as the
multiplication by `-1`. -/
theorem reducedKMap_twist_line (hX : IsCompactT2 X) (z : reducedContinuousK
    ((suspension (TrivialRep G 1)).obj ((suspension (TrivialRep G 1)).obj X))) :
    reducedKMap (twist (TrivialRep G 1) (TrivialRep G 1) X) z = -z := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let hC := isTransferStable_compactT2 (G := G)
  let T := compactK.{u, u} G
  let X' : (compactT2.{u, u} G).FullSubcategory := ⟨X, hX⟩
  let t := twist (TrivialRep G 1) (TrivialRep G 1) X
  let Z := (suspension (TrivialRep G 1)).obj ((suspension (TrivialRep G 1)).obj X)
  have h := (T.totalSuspension hC).map_twist_line
    (T.totalFunctor_isHalfExact containsPoints_compactT2) X'
  have h1 (w : reducedContinuousK ((suspension (TrivialRep G 0)).obj Z)) :
      reducedKMap ((suspension (TrivialRep G 0)).map t) w = -w := by
    have h2 := congrArg (fun k ↦ k.unop.hom (DirectSum.of (fun a ↦ (T.h a).obj
      (.op (hC.lineObj (hC.lineObj X')))) (0, 0) w)) h
    have h3 : T.res (lineTwistHom hC X') (DirectSum.of (fun a ↦ (T.h a).obj
      (.op (hC.lineObj (hC.lineObj X')))) (0, 0) w) = -DirectSum.of (fun a ↦ (T.h a).obj
        (.op (hC.lineObj (hC.lineObj X')))) (0, 0) w := h2
    exact DirectSum.of_injective (β := fun a ↦ (T.h a).obj (.op (hC.lineObj (hC.lineObj X'))))
      (0, 0) (((T.res_of (lineTwistHom hC X') (0, 0) w).symm.trans h3).trans (map_neg _ _).symm)
  let i : Z ⟶ (suspension (TrivialRep G 0)).obj Z := insertZeroSphere Z.smul_pt
  let d : (suspension (TrivialRep G 0)).obj Z ⟶ Z := deleteZeroSphere Z.smul_pt
  have h4 : i ≫ d = 𝟙 Z := deleteZeroSphere_insertZeroSphere _
  have h5 : i ≫ (suspension (TrivialRep G 0)).map t = t ≫ i := rfl
  have h6 : reducedKMap i (reducedKMap d z) = z := by
    rw [reducedKMap_comp_apply, h4, reducedKMap_id]
    rfl
  have h7 := congrArg (reducedKMap i) (h1 (reducedKMap d z))
  rw [reducedKMap_comp_apply, h5, ← reducedKMap_comp_apply, map_neg, h6] at h7
  exact h7

end Line

/-! ### Permutations of the coordinates -/

section Permutations

variable {n : ℕ} (Y : PointedGSpace.{v} G)

variable (G) in
/-- The linear isomorphism `x ↦ x ∘ σ` of `ℝⁿ`. -/
def permLin (σ : Equiv.Perm (Fin n)) : TrivialRep G n ≃ₗ[ℝ] TrivialRep G n :=
  LinearEquiv.funCongrLeft ℝ ℝ σ

/-- The homeomorphism of `Sⁿ ∧ Y` given by a permutation of the coordinates of `ℝⁿ`. -/
def permSphere (σ : Equiv.Perm (Fin n)) : (suspension (TrivialRep G n)).obj Y ⟶
    (suspension (TrivialRep G n)).obj Y := relabel (permLin G σ) (fun _ _ ↦ rfl) Y

theorem permSphere_one : permSphere (n := n) Y 1 = 𝟙 _ := smash_ext fun a y ↦ by
  refine congrArg (Smash.mk · y) ?_
  cases a <;> rfl

theorem permSphere_mul (σ τ : Equiv.Perm (Fin n)) :
    permSphere Y (σ * τ) = permSphere Y σ ≫ permSphere Y τ := smash_ext fun a y ↦ by
  refine congrArg (Smash.mk · y) ?_
  cases a <;> rfl

/-- The action of the coordinate permutations on `K̃_G(Sⁿ ∧ Y)`. -/
def permAction : Equiv.Perm (Fin n) →* Module.End (repRing ℂ G)
    (reducedContinuousK ((suspension (TrivialRep G n)).obj Y)) where
  toFun σ := reducedKMap (permSphere Y σ)
  map_one' := by rw [permSphere_one, reducedKMap_id]; rfl
  map_mul' σ τ := by rw [permSphere_mul, reducedKMap_comp]; rfl

theorem permAction_apply (σ : Equiv.Perm (Fin n)) (z) :
    permAction Y σ z = reducedKMap (permSphere Y σ) z := rfl

theorem permAction_mul_apply (σ τ : Equiv.Perm (Fin n)) (z) :
    permAction Y (σ * τ) z = permAction Y σ (permAction Y τ z) := by
  rw [map_mul]
  rfl

end Permutations

section Signs

variable {n : ℕ} {Y : PointedGSpace.{u} G}

omit [Group G] in
theorem joinCoord_swap {k m N : ℕ} (h : 1 + k = m) (h' : 1 + m = N) (h0 : 0 < N) (h1 : 1 < N)
    (a b : TrivialRep G 1) (c : TrivialRep G k) :
    permLin G (Equiv.swap ⟨0, h0⟩ ⟨1, h1⟩) (joinCoord G h' (a, joinCoord G h (b, c))) =
      joinCoord G h' (b, joinCoord G h (a, c)) := by
  funext i
  change joinCoord G h' (a, joinCoord G h (b, c)) (Equiv.swap ⟨0, h0⟩ ⟨1, h1⟩ i) = _
  rcases i with ⟨i, hi⟩
  rcases i with _ | _ | i
  · rw [Equiv.swap_apply_left, joinCoord_apply, joinCoord_apply]
    simp [joinCoord_apply]
  · rw [Equiv.swap_apply_right, joinCoord_apply, joinCoord_apply]
    simp [joinCoord_apply]
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    simp [joinCoord_apply]

variable [Finite G] (hY : IsCompactT2 Y)
include hY

theorem permAction_swap_zero_one {k m N : ℕ} (h : 1 + k = m) (h' : 1 + m = N) (h0 : 0 < N)
    (h1 : 1 < N) (z) : permAction Y (Equiv.swap ⟨0, h0⟩ ⟨1, h1⟩) z = -z := by
  let L := TrivialRep G 1
  let Z := (suspension (TrivialRep G k)).obj Y
  let P : (suspension L).obj ((suspension L).obj Z) ⟶ (suspension (TrivialRep G N)).obj Y :=
    (suspension L).map (push (joinCoord G h) (fun _ _ ↦ rfl) Y) ≫
      push (joinCoord G h') (fun _ _ ↦ rfl) Y
  have hP : IsIso P := inferInstance
  have hP2 (a b : OnePoint L) (c : OnePoint (TrivialRep G k)) (y : Y) :
      P.1 (Smash.mk a (Smash.mk b (Smash.mk c y))) =
        Smash.mk (sphereAdd (joinCoord G h') (a, sphereAdd (joinCoord G h) (b, c))) y :=
    comp_eq_of_eq _ _ (suspension_map_mk _ a (push_mk (joinCoord G h) (fun _ _ ↦ rfl) Y b c y))
      (push_mk (joinCoord G h') (fun _ _ ↦ rfl) Y _ _ _)
  have key : P ≫ permSphere Y (Equiv.swap ⟨0, h0⟩ ⟨1, h1⟩) = twist L L Z ≫ P := by
    refine smash₃_ext fun a b c y ↦ ?_
    refine (comp_eq_of_eq _ _ (hP2 a b c y) (relabel_mk _ _ Y _ y)).trans
      (Eq.trans ?_ (comp_eq_of_eq _ _ (twist_mk Z a b _) (hP2 b a c y)).symm)
    refine congrArg (Smash.mk · y) ?_
    cases a with
    | infty => cases b <;> rfl
    | coe a =>
      cases b with
      | infty => rfl
      | coe b =>
        cases c with
        | infty => rfl
        | coe c => exact congrArg OnePoint.some (joinCoord_swap h h' h0 h1 a b c)
  have h2 := reducedKMap_twist_line (hY.suspension k) (reducedKMap P z)
  rw [reducedKMap_comp_apply, ← key, ← reducedKMap_comp_apply, ← map_neg] at h2
  exact reducedKMap_injective_of_isIso P h2

/-- **A permutation `σ` of the coordinates of the sphere `Sⁿ`** acts on `K̃_G(Sⁿ ∧ Y)` as the
multiplication by the sign of `σ`. -/
theorem reducedKMap_permSphere (σ : Equiv.Perm (Fin n))
    (z : reducedContinuousK ((suspension (TrivialRep G n)).obj Y)) :
    reducedKMap (permSphere Y σ) z = (Equiv.Perm.sign σ : ℤ) • z := by
  have hs (i j : Fin n) (hij : i ≠ j) (z) : permAction Y (Equiv.swap i j) z = -z := by
    have h2 : 2 ≤ n := by
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      have : i ≠ j := fun h ↦ hij (Fin.ext h)
      omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h2
    obtain ⟨c, hc⟩ := isConj_iff.1 (Equiv.Perm.isConj_swap
      (show (⟨0, by omega⟩ : Fin (2 + k)) ≠ ⟨1, by omega⟩ from fun h ↦
        zero_ne_one (congrArg Fin.val h)) hij)
    rw [← hc, permAction_mul_apply, permAction_mul_apply,
      permAction_swap_zero_one hY (k := k) rfl (by omega), map_neg, ← permAction_mul_apply,
      mul_inv_cancel, map_one]
    rfl
  change permAction Y σ z = _
  induction σ using Equiv.Perm.swap_induction_on with
  | one => rw [map_one, map_one, Units.val_one, one_smul]; rfl
  | swap_mul f i j hij ih =>
    rw [permAction_mul_apply, hs i j hij, ih, map_mul, Equiv.Perm.sign_swap hij, Units.val_mul,
      Units.val_neg, Units.val_one, neg_one_mul, neg_smul]

end Signs

end TopComb
