module

public import TopComb.TransformationGroups.TwistedBundles
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Complex
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Real principal bundles

The principal-bundle version of T. tom Dieck, *Transformation Groups* (1987), I(8.8), p. 57.
The generator of the cyclic group of order two acts on the unitary group by entrywise
complex conjugation. The twisting law of I(8.7) then says that the involution of the
total space is conjugate-equivariant for the unitary group action.
-/

@[expose] public section

noncomputable section

namespace TopComb.TwistedBundle

open Matrix

variable (n : ℕ)

/-- Entrywise conjugation of complex unitary matrices, as a group automorphism. -/
def unitaryConj : MulAut (unitaryGroup (Fin n) ℂ) where
  toFun := UnitaryGroup.map_star
  invFun := UnitaryGroup.map_star
  left_inv g := by ext i j; simp
  right_inv g := by ext i j; simp
  map_mul' g h := by
    ext i j
    simp [Matrix.mul_apply]

theorem unitaryConj_sq : unitaryConj n * unitaryConj n = 1 := by
  ext g i j
  simp [unitaryConj]

theorem continuous_unitaryConj : Continuous (unitaryConj n) :=
  Continuous.subtype_mk
    (continuous_matrix fun i j => (continuous_subtype_val.matrix_elem i j).star) _

/-- The action of the cyclic group of order two by conjugation on `U(n)`. -/
def conjAction : Multiplicative (ZMod 2) →* MulAut (unitaryGroup (Fin n) ℂ) where
  toFun a := if a = 1 then 1 else unitaryConj n
  map_one' := rfl
  map_mul' a b := by
    have h : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
    rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
      simp [show (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 by decide,
        show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide, unitaryConj_sq]

theorem conjAction_gen (g : unitaryGroup (Fin n) ℂ) :
    conjAction n (Multiplicative.ofAdd 1) g = UnitaryGroup.map_star g :=
  rfl

theorem continuous_conjAction :
    Continuous fun z : Multiplicative (ZMod 2) × unitaryGroup (Fin n) ℂ =>
      conjAction n z.1 z.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, g⟩
  apply continuousAt_prod_of_discrete_left.mpr
  have h : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
  rcases h a with rfl | rfl
  · exact continuous_id.continuousAt
  · exact (continuous_unitaryConj n).continuousAt

variable {n} {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
  [MulAction (unitaryGroup (Fin n) ℂ) X]
  [MulAction (Multiplicative (ZMod 2)) X] [MulAction (Multiplicative (ZMod 2)) B]
  [ContinuousSMul (Multiplicative (ZMod 2)) X] [ContinuousSMul (Multiplicative (ZMod 2)) B]
  {p : X → B}

/-- A principal unitary bundle over an involutive space with involution on the total
space is twisted for complex conjugation precisely when the involution covers the base
involution and satisfies `τ(g • x) = conj(g) • τ(x)`. -/
theorem isTwistedBundle_conj_iff (hp : HasEquivariantCharts (unitaryGroup (Fin n) ℂ) p) :
    let τ := Multiplicative.ofAdd (1 : ZMod 2)
    IsTwistedBundle (conjAction n) p ↔
      (∀ x, p (τ • x) = τ • p x) ∧
      (∀ (g : unitaryGroup (Fin n) ℂ) (x : X),
        τ • (g • x) = UnitaryGroup.map_star g • (τ • x)) := by
  let τ := Multiplicative.ofAdd (1 : ZMod 2)
  have h : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = τ := by decide
  constructor
  · exact fun h => ⟨h.proj_smul τ, h.twist τ⟩
  · rintro ⟨hproj, htwist⟩
    refine ⟨continuous_conjAction n, hp, hp.continuousSMul, inferInstance, inferInstance, ?_, ?_⟩
    · intro a x
      rcases h a with rfl | rfl
      · simp
      · exact hproj x
    · intro a g x
      rcases h a with rfl | rfl
      · simp
      · exact htwist g x

open TauCeti

/-- The standard action of `U(n)` on column vectors. -/
abbrev unitaryAction (n : ℕ) : MulAction (unitaryGroup (Fin n) ℂ) (Fin n → ℂ) where
  smul g v := (g : Matrix (Fin n) (Fin n) ℂ) *ᵥ v
  one_smul v := Matrix.one_mulVec v
  mul_smul g k v := (Matrix.mulVec_mulVec v (g : Matrix (Fin n) (Fin n) ℂ) k.val).symm

theorem continuousSMul_unitaryAction (n : ℕ) :
    letI := unitaryAction n
    ContinuousSMul (unitaryGroup (Fin n) ℂ) (Fin n → ℂ) := by
  let := unitaryAction n
  exact ⟨(continuous_subtype_val.comp continuous_fst).matrix_mulVec continuous_snd⟩

theorem star_unitary_smul (g : unitaryGroup (Fin n) ℂ) (v : Fin n → ℂ) :
    letI := unitaryAction n
    star (g • v) = UnitaryGroup.map_star g • star v := by
  change star (g.val *ᵥ v) = g.val.map star *ᵥ star v
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- The twisted compatibility law is equivalent to the existence of the Real structure on
the associated bundle with the given rule in each unitary frame. The map is continuous,
involutive, lies over the base involution and is conjugate-linear in frame coordinates. -/
theorem isTwistedBundle_iff_realAssociated (hp : HasEquivariantCharts (unitaryGroup (Fin n) ℂ) p) :
    letI := unitaryAction n
    let τ := Multiplicative.ofAdd (1 : ZMod 2)
    let A := BalancedProduct (unitaryGroup (Fin n) ℂ) (Fin n → ℂ) X
    let q := balancedProj (unitaryGroup (Fin n) ℂ) (Fin n → ℂ) p
    IsTwistedBundle (conjAction n) p ↔
      ∃ F : C(A, A), Function.Involutive F ∧ (∀ z, q (F z) = τ • q z) ∧
        ∀ (v : Fin n → ℂ) (x : X), F (BalancedProduct.mk (unitaryGroup (Fin n) ℂ) v x) =
          BalancedProduct.mk (unitaryGroup (Fin n) ℂ) (star v) (τ • x) := by
  let := unitaryAction n
  let τ := Multiplicative.ofAdd (1 : ZMod 2)
  let A := BalancedProduct (unitaryGroup (Fin n) ℂ) (Fin n → ℂ) X
  let q := balancedProj (unitaryGroup (Fin n) ℂ) (Fin n → ℂ) p
  let mk := BalancedProduct.mk (unitaryGroup (Fin n) ℂ) (E := Fin n → ℂ) (A := X)
  refine Iff.trans (isTwistedBundle_conj_iff hp) ?_
  constructor
  · rintro ⟨hproj, htwist⟩
    let F : C(A, A) := {
      toFun := Quotient.map' (Prod.map star (τ • ·)) (by
        rintro ⟨v, x⟩ ⟨w, y⟩ ⟨g, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨UnitaryGroup.map_star g, Prod.ext (star_unitary_smul g w).symm (htwist g y).symm⟩)
      continuous_toFun := (continuous_star.prodMap (continuous_const_smul τ)).quotient_map' _ }
    refine ⟨F, ?_, ?_, fun _ _ => rfl⟩
    · intro z
      induction z using Quotient.inductionOn with
      | h z =>
        change mk (star (star z.1)) (τ • τ • z.2) = mk z.1 z.2
        rw [star_star, ← mul_smul, show τ * τ = 1 by decide, one_smul]
    · intro z
      induction z using Quotient.inductionOn with
      | h z =>
        change q (mk (star z.1) (τ • z.2)) = τ • q (mk z.1 z.2)
        unfold q mk
        rw [balancedProj_mk hp.proj_smul, hproj, balancedProj_mk hp.proj_smul]
  · rintro ⟨F, -, hq, hF⟩
    have hproj (x : X) : p (τ • x) = τ • p x := by
      have e : q (F (mk 0 x)) = τ • q (mk 0 x) := hq _
      unfold q mk at e
      rwa [hF, balancedProj_mk hp.proj_smul, balancedProj_mk hp.proj_smul] at e
    refine ⟨hproj, fun g x => ?_⟩
    obtain ⟨k, hk⟩ := hp.exists_smul_eq (show p (τ • x) = p (τ • g • x) from by
      rw [hproj, hproj, hp.proj_smul])
    have hkg : k = UnitaryGroup.map_star g := by
      apply Subtype.ext
      apply Matrix.ext_iff_mulVec.mpr
      intro v
      have e := congrArg F (show mk (g • star v) (g • x) = mk (star v) x from
        BalancedProduct.mk_eq_mk_iff.mpr ⟨g, rfl, rfl⟩)
      unfold mk at e
      rw [hF, hF, star_unitary_smul, star_star, ← hk] at e
      obtain ⟨l, hl, hlk⟩ := BalancedProduct.mk_eq_mk_iff.mp e
      have hkl : k⁻¹ * l = 1 :=
        hp.eq_one_of_smul_eq (x := τ • x) (by rw [mul_smul, hlk, inv_smul_smul])
      rw [← inv_mul_eq_one.mp hkl] at hl
      exact hl
    exact hk.symm.trans (congrArg (· • (τ • x)) hkg)

end TopComb.TwistedBundle
