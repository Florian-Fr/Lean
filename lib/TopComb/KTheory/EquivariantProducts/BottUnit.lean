module

public import TopComb.KTheory.EquivariantProducts.GradedRing

/-!
# The Bott class as a unit of the graded ring of equivariant K-theory

Let `G` be a finite group and `X` a compact Hausdorff `G`-space. The Bott class
`b ∈ K_G^{-2}(X)` is the image of `1 ∈ K_G^0(X)` under the periodicity isomorphism. It is a unit of
the graded ring `K_G^*(X)`, its inverse has degree `2` (`TopComb.gradedKBottUnit`), and the
multiplication by `b` is the periodicity isomorphism `K_G^{m+2}(X) ≅ K_G^m(X)`
(`TopComb.gradedK_of_mul_bott`). The Bott class is central (`TopComb.gradedKBott_commute`), and it
is preserved by pullbacks (`TopComb.gradedKMap_bott`). The multiplication by the power `b^k`,
`k ∈ ℤ`, is an isomorphism `K_G^m(X) ≅ K_G^{m-2k}(X)` (`TopComb.exists_mul_bott_zpow`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti DirectSum

universe u

namespace TopComb

open BurnsideRing PointedGSpace GTopPair

variable {G : Type u} [Group G] [TopologicalSpace G] [Finite G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [CompactSpace X]
  [T2Space X]

variable (G X) in
/-- **The Bott class** `b ∈ K_G^{-2}(X)`, the image of `1` under periodicity. -/
def integralKBottClass : integralK (-2) (ofSpace X : GTopPair G) :=
  integralKBott (ofSpace X) isClosed_empty (-2) (integralKOne G X)

variable (G X) in
/-- The class in `K_G^2(X)` which corresponds to `1` under periodicity. -/
def integralKBottInv : integralK 2 (ofSpace X : GTopPair G) :=
  (integralKBott (ofSpace X) isClosed_empty 0).symm (integralKOne G X)

/-- **The multiplication by the Bott class is the periodicity isomorphism.** -/
theorem integralKCup_bottClass (m : ℤ) (h : m + 2 + -2 = m)
    (x : integralK (m + 2) (ofSpace X : GTopPair G)) :
    integralKCup (P := ofSpace X) h isClosed_empty x (integralKBottClass G X) =
      integralKBott (ofSpace X) isClosed_empty m x :=
  (integralKBott_cup_right (P := ofSpace X) h isClosed_empty (n := -2) (add_zero (m + 2)) x
    (integralKOne G X)).trans (congrArg _ (integralKCup_one (add_zero (m + 2)) x))

variable (G X) in
/-- The Bott class as an element of the graded ring. -/
def gradedKBott : ⨁ m, GradedK (ofSpace X : GTopPair G) m := of _ (-2) (integralKBottClass G X)

/-- The product with the Bott class is given by the periodicity isomorphism. -/
theorem gradedK_of_mul_bott (m : ℤ) (x : integralK (m + 2) (ofSpace X : GTopPair G)) :
    of (GradedK (ofSpace X : GTopPair G)) (m + 2) x * gradedKBott G X =
      of _ m (integralKBott (ofSpace X) isClosed_empty m x) :=
  (gradedK_of_mul_of_eq (add_neg_cancel_right m 2) x _).trans
    (congrArg _ (integralKCup_bottClass m _ x))

/-- An element of even degree commutes with every element. -/
theorem gradedK_even_commute {m : ℤ} (hm : Even m) (x : GradedK (ofSpace X : GTopPair G) m)
    (y : ⨁ m, GradedK (ofSpace X : GTopPair G) m) : Commute (of _ m x) y := by
  induction y using DirectSum.induction_on with
  | zero => exact Commute.zero_right _
  | of n y =>
    refine (Eq.symm ?_ : of _ m x * of _ n y = of _ n y * of _ m x)
    refine (gradedK_comm x y).trans ?_
    rw [Int.negOnePow_even _ (hm.mul_right n), Units.val_one, one_smul]
  | add y y' h h' => exact h.add_right h'

/-- The Bott class is central. -/
theorem gradedKBott_commute (y : ⨁ m, GradedK (ofSpace X : GTopPair G) m) :
    Commute (gradedKBott G X) y := gradedK_even_commute (by decide) _ y

variable (G X) in
/-- **The Bott class is a unit** of the graded ring `K_G^*(X)`; its inverse has degree `2`. -/
def gradedKBottUnit : (⨁ m, GradedK (ofSpace X : GTopPair G) m)ˣ :=
  have h : of (GradedK (ofSpace X : GTopPair G)) 2 (integralKBottInv G X) * gradedKBott G X = 1 :=
    (gradedK_of_mul_bott 0 (integralKBottInv G X)).trans (congrArg (of _ 0)
      ((integralKBott (ofSpace X) isClosed_empty 0).apply_symm_apply (integralKOne G X)))
  { val := gradedKBott G X
    inv := of _ 2 (integralKBottInv G X)
    val_inv := (gradedKBott_commute _).eq.trans h
    inv_val := h }

theorem val_gradedKBottUnit : (gradedKBottUnit G X).val = gradedKBott G X := rfl

theorem inv_gradedKBottUnit : (gradedKBottUnit G X)⁻¹.val =
    of (GradedK (ofSpace X : GTopPair G)) 2 (integralKBottInv G X) := rfl

/-- Pullbacks preserve the Bott class. -/
theorem gradedKMap_bott {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [CompactSpace Y] [T2Space Y] (f : EquivariantMap G X Y) :
    gradedKMap f (gradedKBott G Y) = gradedKBott G X := by
  refine (gradedKMap_of f (-2) (integralKBottClass G Y)).trans (congrArg (of _ (-2)) ?_)
  let y : integralK (-2 + 2) (ofSpace Y : GTopPair G) := integralKOne G Y
  refine (integralKBott_natural (P := ofSpace X) isClosed_empty (Q := ofSpace Y) isClosed_empty
    (ofMap f) (-2) y).symm.trans ?_
  exact congrArg (integralKBott (ofSpace X) isClosed_empty (-2)) (integralKMap_integralKOne f)

/-- **The multiplication by `b^k`**, `k ∈ ℤ`, is an isomorphism `K_G^m(X) ≅ K_G^{m-2k}(X)`. -/
theorem exists_mul_bott_zpow (m k n : ℤ) (h : n + 2 * k = m) :
    ∃ e : integralK m (ofSpace X : GTopPair G) ≃ₗ[repRing ℂ G]
      integralK n (ofSpace X : GTopPair G), ∀ x,
        of (GradedK (ofSpace X : GTopPair G)) m x * (gradedKBottUnit G X ^ k).val =
          of _ n (e x) := by
  induction k generalizing n with
  | zero =>
    obtain rfl : n = m := by omega
    exact ⟨.refl _ _, fun x ↦ by rw [zpow_zero, Units.val_one, mul_one]; rfl⟩
  | succ k ih =>
    obtain ⟨e, he⟩ := ih (n + 2) (by omega)
    refine ⟨e.trans (integralKBott (ofSpace X) isClosed_empty n), fun x ↦ ?_⟩
    rw [zpow_add_one, Units.val_mul, ← mul_assoc, he]
    exact gradedK_of_mul_bott n (e x)
  | pred k ih =>
    obtain ⟨l, rfl⟩ : ∃ l, n = l + 2 := ⟨n - 2, by ring⟩
    obtain ⟨e, he⟩ := ih l (by omega)
    refine ⟨e.trans (integralKBott (ofSpace X) isClosed_empty l).symm, fun x ↦ ?_⟩
    rw [zpow_sub_one, Units.val_mul, ← mul_assoc, he, Units.mul_inv_eq_iff_eq_mul]
    refine Eq.symm ((gradedK_of_mul_bott l _).trans (congrArg (of _ l) ?_))
    exact LinearEquiv.apply_symm_apply _ _

end TopComb
