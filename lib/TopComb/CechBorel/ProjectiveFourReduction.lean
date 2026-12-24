/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.CechBorel.ProjectiveFourCocycle
public import TopComb.CechBorel.InvariantSubspace
public import TopComb.CechBorel.TrivialGroup

/-!
# Twice a class with coefficients `ℤ₄`

Let `z` be a cocycle of degree `n ≥ 2` with values in `ℤ₄` on the nerve of a covering of `X` and
let `c` be its reduction mod `2`. If `Ȟⁿ⁻¹(X; ℤ₂) = 0` and `2 [z] = 0` in `Ȟⁿ(X; ℤ₄)`, then
`[c] = 0` in `Ȟⁿ(X; ℤ₂)` (`CechBorel.toCohomologyIn_eq_zero_of_two_smul`). On cochains: `2 z = δb`
on a refinement, the reduction of `b` is a cocycle, hence `b = δe + 2f` on a further refinement,
and `c = δf`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech TopComb.Steenrod

universe u

namespace TopComb.CechBorel

attribute [-instance] PUnit.instSMul_mathlib
attribute [local instance 2000] Prod.mulAction Cech.GCovering.instMulActionVertex
attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra
  instMulActionIntOfSubtractionMonoid instSMulWithZeroInt AddGroup.intSMulWithZero

/-- The reduction `ℤ₄ → ℤ₂`. -/
def fourReduction : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) (ZMod 2)

/-- Half of an even element of `ℤ₄`. -/
def fourHalf (x : ZMod 4) : ZMod 2 := if x = 0 then 0 else 1

/-- An element of `ℤ₄` with reduction zero is twice its half. -/
theorem twoInclusion_fourHalf : ∀ x : ZMod 4, fourReduction x = 0 →
    twoInclusion (fourHalf x) = x := by decide

/-- The values `0`, `1` of `s` are lifts. -/
theorem fourReduction_twoSection : ∀ x : ZMod 2, fourReduction (twoSection x) = x := by decide

/-- The reduction followed by the injection `ℤ₂ → ℤ₄` is the multiplication by `2`. -/
theorem twoInclusion_fourReduction : ∀ x : ZMod 4, twoInclusion (fourReduction x) = 2 * x := by
  decide

/-- The reduction of `2 x` is zero. -/
theorem fourReduction_two_mul : ∀ x : ZMod 4, fourReduction (2 * x) = 0 := by decide

/-- The reduction of an alternating sum is the sum of the reductions. -/
theorem fourReduction_alternating_sum {N : ℕ} (f : Fin N → ZMod 4) :
    fourReduction (∑ j : Fin N, (-1) ^ (j : ℕ) * f j) = ∑ j, fourReduction (f j) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_neg, map_one, Steenrod.neg_mod_two, one_pow, one_mul]

section Trivial

variable {X : Type u} [TopologicalSpace X]

/-- A function on the tuples of a nerve is a cochain for the trivial group. -/
def freeCochain {R : Type} [CommRing R] {M : ModuleCat.{u} R} (𝒰 : GCovering PUnit.{1} X) {n : ℕ}
    (f : Tuple (borelNerve 𝒰 (Set.univ : Set X)) n → M) :
    cochains (borelNerve 𝒰 Set.univ) (borelNerve 𝒰 ∅) (trivialCoeff PUnit.{1} M) n :=
  ⟨f, fun _ x _ h => congrArg f (Subtype.ext (h.trans
    (funext fun i => one_smul PUnit.{1} (x.1 i)))),
    fun _ h => (not_spans_borelNerve_empty 𝒰 h).elim⟩

/-- **The reduction of a class `y` with `2 y = 0` vanishes** if `Ȟⁿ⁻¹(X; ℤ₂) = 0`, `n = k + 2`. -/
theorem toCohomologyIn_eq_zero_of_two_smul {k : ℕ}
    [hs : Subsingleton (cohomologyIn Set.univ (∅ : Set X) (twoCoeff.{u} PUnit.{1}) (k + 1))]
    {𝒰 : GCovering PUnit.{1} X}
    (c : cocycles (borelNerve 𝒰 Set.univ) (borelNerve 𝒰 ∅) (twoCoeff.{u} PUnit.{1}) (k + 2))
    (z : cocycles (borelNerve 𝒰 Set.univ) (borelNerve 𝒰 ∅)
      (trivialCoeff PUnit.{1} fourCoeff.{u}) (k + 2))
    (hcz : ∀ w, fourReduction (z.1.1 w : ULift.{u} (ZMod 4)).down = (c.1.1 w).down)
    (hz : (2 : ℤ) • (toCohomologyIn Set.univ ∅ (trivialCoeff PUnit.{1} fourCoeff.{u}) (k + 2) 𝒰).hom
      (cocycleClass _ _ _ (k + 2) z) = 0) :
    (toCohomologyIn Set.univ ∅ (twoCoeff.{u} PUnit.{1}) (k + 2) 𝒰).hom
      (cocycleClass _ _ _ (k + 2) c) = 0 := by
  rw [← map_smul, ← map_smul] at hz
  obtain ⟨𝒱, hr, h0⟩ := exists_refines_nerveMap_eq_zero _ hz
  have hp := isBorelProjection_projection hr
  have h1 := (tupleCohomologyMap_cocycleClass (MonoidHom.id PUnit.{1}) _ hp.map_borelVertex_smul
    (hp.carries (A := Set.univ) subset_rfl) (hp.carries (A := ∅) subset_rfl) LinearMap.id
      (fun _ _ => rfl) (k + 2) ((2 : ℤ) • z)).symm.trans h0
  obtain ⟨b, hb⟩ := (cocycleClass_succ_eq_zero_iff _).1 h1
  have hb' : ∀ w : Tuple (borelNerve 𝒱 Set.univ) (k + 2), ∑ j : Fin (k + 3), (-1) ^ (j : ℕ) *
      (b.1 (w.comp j.succAbove) : ULift.{u} (ZMod 4)).down = 2 * (z.1.1 ⟨_, (hp.carries
        (A := Set.univ) subset_rfl).spans w.2⟩ : ULift.{u} (ZMod 4)).down := fun w =>
    (down_coboundary_four b w).symm.trans ((congrArg (fun x : ULift.{u} (ZMod 4) => x.down)
      (congrFun (congrArg Subtype.val hb) w)).trans (zsmul_eq_mul _ _))
  -- the reduction of `b` is a cocycle
  let b₂ : cocycles (borelNerve 𝒱 Set.univ) (borelNerve 𝒱 ∅) (twoCoeff.{u} PUnit.{1}) (k + 1) :=
    ⟨freeCochain 𝒱 fun w => ULift.up (fourReduction (b.1 w : ULift.{u} (ZMod 4)).down),
      mem_cocycles.2 (Subtype.ext (funext fun w => ULift.ext (by
        refine (down_coboundary_two _ w).trans ?_
        refine (fourReduction_alternating_sum _).symm.trans ?_
        rw [hb' w]
        exact fourReduction_two_mul _)))⟩
  obtain ⟨𝒲, hr', h0'⟩ := exists_refines_nerveMap_eq_zero _ (hs.elim
    ((toCohomologyIn Set.univ ∅ (twoCoeff.{u} PUnit.{1}) (k + 1) 𝒱).hom
      (cocycleClass _ _ _ (k + 1) b₂)) 0)
  have hq := isBorelProjection_projection hr'
  have h2 := (tupleCohomologyMap_cocycleClass (MonoidHom.id PUnit.{1}) _ hq.map_borelVertex_smul
    (hq.carries (A := Set.univ) subset_rfl) (hq.carries (A := ∅) subset_rfl) LinearMap.id
      (fun _ _ => rfl) (k + 1) b₂).symm.trans h0'
  obtain ⟨e, he⟩ := (cocycleClass_succ_eq_zero_iff _).1 h2
  let q : ∀ {n : ℕ}, Tuple (borelNerve 𝒲 Set.univ) n → Tuple (borelNerve 𝒱 Set.univ) n :=
    fun w => ⟨_, (hq.carries (A := Set.univ) subset_rfl).spans w.2⟩
  have he' : ∀ w : Tuple (borelNerve 𝒲 Set.univ) (k + 1),
      ∑ j : Fin (k + 2), (e.1 (w.comp j.succAbove)).down =
        fourReduction (b.1 (q w) : ULift.{u} (ZMod 4)).down := fun w =>
    (down_coboundary_two e w).symm.trans
      (congrArg ULift.down (congrFun (congrArg Subtype.val he) w))
  -- `b - δe` is even
  let r : Tuple (borelNerve 𝒲 (Set.univ : Set X)) (k + 1) → ZMod 4 := fun w =>
    (b.1 (q w) : ULift.{u} (ZMod 4)).down -
      ∑ j : Fin (k + 2), (-1) ^ (j : ℕ) * twoSection (e.1 (w.comp j.succAbove)).down
  have hr0 : ∀ w, fourReduction (r w) = 0 := fun w => by
    rw [map_sub, fourReduction_alternating_sum, ← he' w, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => (fourReduction_twoSection _).symm
  let f := freeCochain (R := ZMod 2) (M := fieldCoeff.{0, u} (ZMod 2)) 𝒲
    fun w => ULift.up (fourHalf (r w))
  have hf : ∀ w : Tuple (borelNerve 𝒲 (Set.univ : Set X)) (k + 2),
      ((coboundary _ _ (twoCoeff.{u} PUnit.{1}) (k + 1) f).1 w).down =
        (c.1.1 ⟨_, (hp.carries (A := Set.univ) subset_rfl).spans (q w).2⟩).down := fun w => by
    refine twoInclusion_injective ?_
    rw [← hcz, twoInclusion_fourReduction, ← hb' (q w), down_coboundary_two, map_sum]
    have h3 := alternating_sum_alternating_sum (fun x : Tuple (borelNerve 𝒲 (Set.univ : Set X)) k =>
      twoSection (e.1 x).down) w
    refine Eq.trans ?_ (sub_zero _)
    rw [← h3, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_sub]
    refine (neg_one_pow_twoInclusion (j : ℕ) _).symm.trans (congrArg _ ?_)
    exact twoInclusion_fourHalf _ (hr0 _)
  have h4 := toCohomologyIn_nerveMap (ρ₂ := twoCoeff.{u} PUnit.{1}) hr hp (k + 2)
    (cocycleClass (borelNerve 𝒰 Set.univ) (borelNerve 𝒰 ∅) (twoCoeff.{u} PUnit.{1}) (k + 2) c)
  rw [← h4, ← toCohomologyIn_nerveMap hr' hq (k + 2)]
  refine (congrArg _ ?_).trans (map_zero _)
  refine (congrArg _ (tupleCohomologyMap_cocycleClass (MonoidHom.id PUnit.{1}) _
    hp.map_borelVertex_smul (hp.carries subset_rfl) (hp.carries subset_rfl) LinearMap.id
      (fun _ _ => rfl) (k + 2) c)).trans ?_
  refine (tupleCohomologyMap_cocycleClass (MonoidHom.id PUnit.{1}) _
    hq.map_borelVertex_smul (hq.carries subset_rfl) (hq.carries subset_rfl) LinearMap.id
      (fun _ _ => rfl) (k + 2) _).trans ?_
  exact (cocycleClass_succ_eq_zero_iff _).2 ⟨f, Subtype.ext (funext fun w => ULift.ext (hf w))⟩

end Trivial

end TopComb.CechBorel
