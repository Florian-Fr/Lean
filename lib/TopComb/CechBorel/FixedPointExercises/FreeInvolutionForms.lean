module

public import TopComb.Cech.FreeInvolutionSpheres
public import TopComb.Cech.OddSphereProducts
public import TopComb.CechBorel.ProjectiveReductionRing
public import TopComb.CechBorel.SquaresInvolution

/-!
# The form `⟨x, y⟩ = x · Ty` of a free involution

Let `T` be an involution on a space `M` and let `ε : Ȟ⁴ⁿ(M; ℤ) → ℤ` be additive, for example the
evaluation on the fundamental class of a closed oriented manifold `M` of dimension `4n`. Then
`⟨x, y⟩ = ε(x ∪ T^*y)` is a bilinear form on `Ȟ²ⁿ(M; ℤ)`.

* `CechBorel.involutionForm_comm`: if `ε(T^*z) = s ε(z)` for all `z`, then `⟨x, y⟩ = s ⟨y, x⟩`.
* `CechBorel.even_involutionForm_self`: if `T` has no fixed point, `ε(T^*z) = ε(z)` for all `z`, and
  the cohomology of `M` vanishes above the degree `4n`, then `⟨x, x⟩` is even for all `x`.

This is Exercise VII.16 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 430, in terms of the cup product.

**Proof.** The class `x ∪ T^*x` mod 2 is the restriction to the fibre of the class `Q(x)` of
Section VII.7. Since `T` is free, `Ȟ_G^*(M; ℤ₂)` vanishes above the degree `4n`, and by the Gysin
sequence `Q(x)` is a transfer. Hence `x ∪ T^*x = y + T^*y` mod 2 for some `y ∈ Ȟ⁴ⁿ(M; ℤ₂)`. Lifting
`y` to an integral class `v`, we get `x ∪ T^*x = v + T^*v + 2u`, and `ε` takes an even value on it.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u

variable {M : Type u} [TopologicalSpace M]

/-- Classes commute if the product of their degrees is even. -/
theorem ringCup_comm_of_even {R : Type} [CommRing R] {p q n : ℕ} (hpq : Even (p * q))
    (h : p + q = n) (h' : q + p = n) (x : Cech.CohomologyGroup R M p)
    (y : Cech.CohomologyGroup R M q) : Cech.ringCup h x y = Cech.ringCup h' y x := by
  rw [Cech.ringCup_comm h h', hpq.neg_one_pow, one_smul]

section Form

variable {m N : ℕ} (hN : m + m = N) {T : M → M} (hT : Continuous T)
  (ε : Cech.CohomologyGroup ℤ M N →+ ℤ)

/-- **The form of an involution**: `⟨x, y⟩ = ε(x ∪ T^*y)` on `Ȟᵐ(M; ℤ)`, for an additive map
`ε : Ȟ²ᵐ(M; ℤ) → ℤ`. -/
def involutionForm (x y : Cech.CohomologyGroup ℤ M m) : ℤ :=
  ε (Cech.ringCup hN x (groupMap hT m y))

theorem involutionForm_add_left (x x' y : Cech.CohomologyGroup ℤ M m) :
    involutionForm hN hT ε (x + x') y =
      involutionForm hN hT ε x y + involutionForm hN hT ε x' y := by
  rw [involutionForm, map_add, LinearMap.add_apply, map_add]
  rfl

theorem involutionForm_add_right (x y y' : Cech.CohomologyGroup ℤ M m) :
    involutionForm hN hT ε x (y + y') =
      involutionForm hN hT ε x y + involutionForm hN hT ε x y' := by
  rw [involutionForm, map_add, map_add, map_add]
  rfl

/-- The form of an involution in even degrees is symmetric if `T` preserves `ε`, and it is skew
symmetric if `T` reverses the sign of `ε`. -/
theorem involutionForm_comm (hm : Even m) (hTT : Function.Involutive T) {s : ℤ}
    (hε : ∀ z, ε (groupMap hT N z) = s * ε z) (x y : Cech.CohomologyGroup ℤ M m) :
    involutionForm hN hT ε x y = s * involutionForm hN hT ε y x := by
  have hinv : ∀ z : Cech.CohomologyGroup ℤ M m, groupMap hT m (groupMap hT m z) = z := fun z => by
    have key : ∀ (f : M → M) (hf : Continuous f), f = id → groupMap hf m z = z := by
      rintro f hf rfl
      exact groupMap_id hf z
    exact (Cech.groupMap_comp hT hT (hT.comp hT) z).symm.trans (key _ _ (funext hTT))
  rw [involutionForm, involutionForm, ← hε]
  refine congrArg ε ?_
  rw [Cech.groupMap_cup, hinv]
  exact ringCup_comm_of_even (hm.mul_right m) hN hN _ _

end Form

section Free

variable [T2Space M] [ParacompactSpace M] (hM : Finitistic M) {m N : ℕ} (hN : m + m = N)
  (h₂ : ∀ i > N, Subsingleton (Cech.CohomologyGroup (ZMod 2) M i))

include hM h₂ in
/-- **The product `x ∪ T^*x` for a free involution**: if the cohomology vanishes above the degree
`2m`, then `x ∪ T^*x = y + T^*y` for some `y ∈ Ȟ²ᵐ(M; ℤ₂)`. -/
theorem exists_cup_eq_add_of_free {G : Type} [Group G] [MulAction G M] [ContinuousConstSMul G M]
    (hG : Nat.card G = 2) {T : G} (hT : T ≠ 1) (hF : MulAction.fixedPoints G M = ∅)
    (x : Cech.CohomologyGroup (ZMod 2) M m) :
    ∃ y : Cech.CohomologyGroup (ZMod 2) M N,
      Cech.ringCup hN x (groupMap (continuous_const_smul T) m x) =
        y + groupMap (continuous_const_smul T) N y := by
  have hA' : ∀ g : G, g • (∅ : Set M) ⊆ ∅ := smul_empty_subset
  obtain ⟨g, hg, -⟩ := exists_generator_two.{u} hG
  have hinj := ((fixedRestriction_localization 2 hG (∅ : Set M) isClosed_empty hA' hM).1 N h₂
    (N + 1) (Nat.lt_succ_self N)).1
  have h1 : act Set.univ ∅ (trivialCoeff G (Fp.{u} 2)) (Nat.add_comm 1 N) (sOne 2 hG g hg)
      (steenrodClass ∅ hA' hG hT m N x) = 0 := by
    have h0 : (fixedRestriction (G := G) (∅ : Set M) (Fp.{u} 2) N).hom
        (steenrodClass ∅ hA' hG hT m N x) = 0 := by
      by_contra h
      exact (nonempty_fixedPoints_of_ne_zero
        (restrict_ne_zero_of_fixedRestriction_ne_zero hA' hG hT hN h)).ne_empty hF
    refine hinj ?_
    rw [map_zero]
    exact (toFixedSpace_act _ _ _ _ (Nat.add_comm 1 N) _ _).trans
      ((congrArg _ h0).trans (map_zero _))
  obtain ⟨b, hb⟩ := ((exact_gysin_two_transfer 2 hG g hg (∅ : Set M) rfl N hA').2 _).1 h1
  refine ⟨b, ?_⟩
  have h2 := toCech_steenrodClass hA' hG hT hN x
  rw [← hb, toCech_transfer_two hA' hG hT] at h2
  exact h2.symm

include hM h₂ in
/-- **The form of a free involution is even** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise VII.16, p. 430): let `T` be a free involution on `M` and let the cohomology of `M`
vanish above the degree `2m`. If `ε(T^*z) = ε(z)` for all `z`, then `⟨x, x⟩ = ε(x ∪ T^*x)` is
even. -/
theorem even_involutionForm_self
    (h₀ : Subsingleton (Cech.CohomologyGroup ℤ M (N + 1))) {T : M → M} (hT : Continuous T)
    (hTT : Function.Involutive T) (hfree : ∀ x, T x ≠ x) (ε : Cech.CohomologyGroup ℤ M N →+ ℤ)
    (hε : ∀ z, ε (groupMap hT N z) = ε z) (x : Cech.CohomologyGroup ℤ M m) :
    Even (involutionForm hN hT ε x x) := by
  let _ := involutionAction T hTT
  have := continuousConstSMul_involutionAction T hTT hT
  have hF : MulAction.fixedPoints ℤˣ M = ∅ := Set.eq_empty_of_forall_notMem fun y hy =>
    hfree y ((mem_fixedPoints_involutionAction T hTT).1 hy)
  have hf : (fun y : M => (-1 : ℤˣ) • y) = T := funext (involutionAction_neg_one_smul T hTT)
  obtain ⟨y, hy⟩ := exists_cup_eq_add_of_free hM hN h₂ (G := ℤˣ) nat_card_units_int
    (T := -1) (by decide) hF (reduceHom 2 ∅ m x)
  have key : ∀ (f : M → M) (hf : Continuous f), f = T →
      Cech.ringCup hN (reduceHom 2 ∅ m x) (groupMap hf m (reduceHom 2 ∅ m x)) =
        y + groupMap hf N y → Cech.ringCup hN (reduceHom 2 ∅ m x)
          (groupMap hT m (reduceHom 2 ∅ m x)) = y + groupMap hT N y := by
    rintro f hf rfl h
    exact h
  have hy := key _ _ hf hy
  obtain ⟨v, rfl⟩ := surjective_reduceHom 2 (X := M) (A := ∅) (n := N)
    (fun _ _ => Subsingleton.elim _ _) y
  rw [← reduceHom_groupMap, ← reduceHom_groupMap, ← reduceHom_cup, ← map_add] at hy
  obtain ⟨w, hw⟩ := (reduceHom_eq_zero_iff 2 _).1 ((map_sub _ _ _).trans (sub_eq_zero.2 hy))
  rw [involutionForm, eq_add_of_sub_eq hw.symm, map_add, map_nsmul, map_add, hε]
  exact ⟨ε w + ε v, by rw [two_nsmul]; ring⟩

end Free

end TopComb.CechBorel
