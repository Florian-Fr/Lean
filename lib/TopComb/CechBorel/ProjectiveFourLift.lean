/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.CechBorel.ProjectiveFourCocycle
public import TopComb.CechBorel.SquaresPowers

/-!
# Classes that lift to the coefficients `ℤ₄` with a sign

Let `G` have order two, let `t ∈ H¹(BG; ℤ₂)` be the generator and let `x ∈ Ȟⁿ_G(X; ℤ₂)`, `n ≥ 1`,
be a class with `Sq¹ x = e t x`, `e ∈ ℤ₂`. Then `x` is the reduction of a class with coefficients
`ℤ₄(χ)`, where `χ` is trivial for `e = 0` and the sign of `G` for `e = 1`
(`CechBorel.exists_fourCocycle`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech TopComb.Steenrod

universe u

namespace TopComb.CechBorel

attribute [local instance 2000] ModuleCat.instLinear

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  (hG : Nat.card G = 2)

include hG in
/-- **The equation `Sq¹ x = e t x` on cochains**: a class `x` of degree `n = m + 1` with this
equation is the class of a cocycle `c` on the nerve of a covering for which `c ∪ₙ₋₁ c + e sigma ∪ c`
is the coboundary of an invariant cochain. -/
theorem exists_cochain_relation {t : HBG.{u} 2 G 1} (ht : t ≠ 0) {m : ℕ} (h : 1 + (m + 1) = m + 2)
    {x : cohomologyIn Set.univ (∅ : Set X) (twoCoeff.{u} G) (m + 1)} {e : ZMod 2}
    (hx : (sq Set.univ ∅ 1 (m + 1) (m + 2) h).hom x =
      e • act Set.univ ∅ (twoCoeff.{u} G) h t x) :
    ∃ (𝒰 : GCovering G X)
      (c : cocycles (borelNerve 𝒰 Set.univ) (borelNerve 𝒰 ∅) (twoCoeff.{u} G) (m + 1))
      (v : cochains (borelNerve 𝒰 Set.univ) (borelNerve 𝒰 ∅) (twoCoeff.{u} G) (m + 1)),
      (toCohomologyIn Set.univ ∅ (twoCoeff.{u} G) (m + 1) 𝒰).hom
          (cocycleClass _ _ (twoCoeff.{u} G) (m + 1) c) = x ∧
        ∀ w : Tuple (borelNerve 𝒰 Set.univ) (m + 2),
          ((coboundary _ _ (twoCoeff.{u} G) (m + 1) v).1 w).down =
            cupWith ndiag m (fam c.1) (fam c.1) (m + 2) w +
              e * sigma Prod.snd (borelNerve 𝒰 Set.univ) 1 (w.comp ![0, 1]) *
                (c.1.1 (w.comp (Fin.succAbove 0))).down := by
  obtain ⟨𝒰, y, rfl⟩ := exists_toCohomologyIn_eq x
  obtain ⟨a, ha, rfl⟩ := exists_famClass y
  let b := sigmaCup (K := borelNerve 𝒰 Set.univ) (L := borelNerve 𝒰 ∅) (L₀ := borelNerve 𝒰 ∅)
    (θ := Prod.snd) (fun _ _ => rfl) hG (not_spans_borelNerve_empty 𝒰) a
  have e₁ : act Set.univ ∅ (twoCoeff.{u} G) h t
      ((toCohomologyIn Set.univ ∅ (twoCoeff.{u} G) (m + 1) 𝒰).hom (famClass (m + 1) a)) =
        (toCohomologyIn Set.univ ∅ (twoCoeff.{u} G) (m + 2) 𝒰).hom (famClass (m + 2) b) := by
    rw [act_apply, ← sigmaClass_eq hG ht, fromPoint_sigmaClass]
    refine (cup_toCohomologyIn _ _ _ 𝒰 _ _).trans (congrArg _ ?_)
    exact (famClass_cup _ h _ a (sigma_ne _)).symm
  rw [sq_toCohomologyIn, tupleSq_famClass h (Nat.le_add_left 1 m) ha, e₁, ← map_smul, ← map_smul,
    ← sub_eq_zero, ← map_sub, ← map_sub] at hx
  obtain ⟨𝒱, hr, h0⟩ := exists_refines_nerveMap_eq_zero _ hx
  have hp := isBorelProjection_projection hr
  let a' := famPull (MonoidHom.id G) (Prod.map hr.projection (MonoidHom.id G))
    hp.map_borelVertex_smul (hp.carries subset_rfl) (hp.carries subset_rfl) a
  have ha' : ∀ k ≠ m + 1, a'.1 k = 0 := fun k hk => funext fun σ => congrFun (ha k hk) _
  have h1 := (tupleCohomologyMap_famClass (MonoidHom.id G) (Prod.map hr.projection (MonoidHom.id G))
    hp.map_borelVertex_smul (hp.carries subset_rfl) (hp.carries subset_rfl) (fun _ _ => rfl)
      (m + 2) _).symm.trans h0
  obtain ⟨v, hv⟩ := (cocycleClass_succ_eq_zero_iff _).1 h1
  have hfam : fam (cocycleComponent (m + 1) a').1 = a'.1 := eq_fam ⟨a'.1, a'.2.1⟩ ha'
  refine ⟨𝒱, cocycleComponent (m + 1) a', v, ?_, fun w => ?_⟩
  · refine Eq.trans (congrArg _ ?_) (toCohomologyIn_nerveMap hr hp (m + 1) (famClass (m + 1) a))
    exact (tupleCohomologyMap_famClass (MonoidHom.id G) _ hp.map_borelVertex_smul
      (hp.carries subset_rfl) (hp.carries subset_rfl) (fun _ _ => rfl) (m + 1) a).symm
  · rw [hfam]
    refine (congrArg ULift.down (congrFun (congrArg Subtype.val hv) w)).trans ?_
    have h2 := congrFun (congrFun (Steenrod.cupWith_pull (tupleSetMap (Prod.map hr.projection
      (MonoidHom.id G)) (hp.carries (A := Set.univ) subset_rfl)) (x := ndiag) m a.1 a.1) (m + 2)) w
    have h3 := congrFun (congrFun (pullC_cup (tupleSetMap (Prod.map hr.projection
      (MonoidHom.id G)) (hp.carries (A := Set.univ) subset_rfl))
        (sigma Prod.snd (borelNerve 𝒰 Set.univ)) a.1) (m + 2)) w
    rw [pullC_sigma] at h3
    have h4 := h3.trans (cup_sigma_succ _ a'.1 (m + 1) w)
    rw [mul_assoc]
    refine Eq.trans ?_ (congrArg₂ (fun r s => r + e * s) h2.symm h4)
    exact sub_eq_add_neg _ _ |>.trans (congrArg _ (CharTwo.neg_eq (R := ZMod 2) _))

include hG in
/-- **Lifts to the coefficients `ℤ₄(χ)`**: let `χ : G → {1, -1}` be a homomorphism, trivial for
`e = 0` and not trivial for `e = 1`. A class `x` of degree `n ≥ 1` with `Sq¹ x = e t x` is the
class of a cocycle `c` that is the reduction of a cocycle with coefficients `ℤ₄(χ)`. -/
theorem exists_fourCocycle {t : HBG.{u} 2 G 1} (ht : t ≠ 0) {m : ℕ} (h : 1 + (m + 1) = m + 2)
    {x : cohomologyIn Set.univ (∅ : Set X) (twoCoeff.{u} G) (m + 1)} {e : ZMod 2}
    (hx : (sq Set.univ ∅ 1 (m + 1) (m + 2) h).hom x =
      e • act Set.univ ∅ (twoCoeff.{u} G) h t x)
    (χ : G →* ℤˣ) (hχ : ∀ g, g ≠ 1 → χ g = if e = 0 then 1 else -1) :
    ∃ (𝒰 : GCovering G X)
      (c : cocycles (borelNerve 𝒰 Set.univ) (borelNerve 𝒰 ∅) (twoCoeff.{u} G) (m + 1))
      (z : cocycles (borelNerve 𝒰 Set.univ) (borelNerve 𝒰 ∅) (signCoeff.{u} χ) (m + 1)),
      (toCohomologyIn Set.univ ∅ (twoCoeff.{u} G) (m + 1) 𝒰).hom
          (cocycleClass _ _ (twoCoeff.{u} G) (m + 1) c) = x ∧
        ∀ w, ((z.1.1 w : ULift.{u} (ZMod 4)).down.val : ZMod 2) = (c.1.1 w).down := by
  classical
  obtain ⟨𝒰, c, v, hc, hv⟩ := exists_cochain_relation hG ht h hx
  have hτ : ∀ g g' : G, (((χ g' : ℤˣ) : ℤ) : ZMod 4) = (((χ g : ℤˣ) : ℤ) : ZMod 4) *
      (1 + twoInclusion (e * if g = g' then 0 else 1)) := by
    intro g g'
    by_cases hgg : g = g'
    · rw [ite_eq_left hgg, mul_zero, map_zero, add_zero, mul_one, hgg]
    · rw [ite_eq_right hgg, mul_one]
      have h1 : χ g' = χ g * if e = 0 then 1 else -1 := by
        rw [← hχ (g⁻¹ * g') fun h => hgg (inv_mul_eq_one.1 h), ← map_mul, mul_inv_cancel_left]
      rw [h1]
      have k₁ : ∀ e : ZMod 2, (((1 * if e = 0 then 1 else -1 : ℤˣ) : ℤ) : ZMod 4) =
          (((1 : ℤˣ) : ℤ) : ZMod 4) * (1 + twoInclusion e) := by decide
      have k₂ : ∀ e : ZMod 2, (((-1 * if e = 0 then 1 else -1 : ℤˣ) : ℤ) : ZMod 4) =
          (((-1 : ℤˣ) : ℤ) : ZMod 4) * (1 + twoInclusion e) := by decide
      rcases Int.units_eq_one_or (χ g) with h2 | h2 <;> rw [h2]
      · exact k₁ e
      · exact k₂ e
  refine ⟨𝒰, c, ⟨fourCochain (θ := Prod.snd) (fun _ _ => rfl) χ c.1 v, mem_cocycles.2 ?_⟩, hc,
    fun w => ?_⟩
  · refine coboundary_fourCochain (θ := Prod.snd) (fun _ _ => rfl) χ c v
      (fun w => e * sigma Prod.snd (borelNerve 𝒰 Set.univ) 1 w) (fun w => ?_) hv
    rw [sigma_one]
    exact hτ _ _
  · have key : ∀ (u : ℤˣ) (a b : ZMod 2),
        (((((u : ℤ) : ZMod 4) * twoSection a + twoInclusion b).val : ℕ) : ZMod 2) = a := by
      intro u
      rcases Int.units_eq_one_or u with rfl | rfl <;> decide
    exact key _ _ _

end TopComb.CechBorel
