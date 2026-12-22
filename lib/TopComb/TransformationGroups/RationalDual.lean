module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.GroupTheory.OrderOfElement

/-!
# The circle-valued characters of the rationals

An infinite compact Lie group contains cyclic subgroups of every order. The example
below distinguishes this condition from compactness and failure of total disconnectedness.
The dual of the discrete group of rationals has a nonconstant path through the identity,
but its only finite subgroup is trivial.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb

/-- The circle-valued additive characters of the rationals with the topology
of pointwise convergence. -/
def rationalDual : Subgroup (ℚ → Circle) where
  carrier := {χ | ∀ a b, χ (a + b) = χ a * χ b}
  one_mem' := by simp
  mul_mem' := by
    intro f g hf hg a b
    simp only [Pi.mul_apply, hf a b, hg a b]
    ac_rfl
  inv_mem' := by
    intro f hf a b
    simp only [Pi.inv_apply, hf a b, mul_inv]

theorem isClosed_rationalDual : IsClosed (rationalDual : Set (ℚ → Circle)) := by
  change IsClosed {χ : ℚ → Circle | ∀ a b, χ (a + b) = χ a * χ b}
  simp only [ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_eq (continuous_apply (a + b)) ((continuous_apply a).mul (continuous_apply b))

instance : CompactSpace rationalDual :=
  isCompact_iff_compactSpace.mp isClosed_rationalDual.isCompact

/-- Restrict the exponential characters of the reals to the rationals. -/
def rationalCharacter (t : ℝ) : rationalDual :=
  ⟨fun q => Circle.exp (t * q), fun a b => by simp only [Rat.cast_add, mul_add, Circle.exp_add]⟩

theorem not_totallyDisconnectedSpace_rationalDual : ¬ TotallyDisconnectedSpace rationalDual := by
  intro h
  have hc : Continuous rationalCharacter :=
    Continuous.subtype_mk (continuous_pi fun q =>
      Circle.exp.continuous.comp (continuous_id.mul continuous_const)) _
  have he : rationalCharacter Real.pi = rationalCharacter 0 :=
    (isPreconnected_range hc).subsingleton (mem_range_self _) (mem_range_self _)
  have he' := congrFun (congrArg Subtype.val he) 1
  exact Circle.exp_pi_ne_one (by simpa [rationalCharacter] using he')

/-- A bounded exponent condition on a character forces it to be trivial by divisibility
of the additive rationals. -/
theorem rationalDual_eq_one_of_pow_eq_one {χ : rationalDual} {n : ℕ} (hn : n ≠ 0)
    (h : χ ^ n = 1) : χ = 1 := by
  have hmul (x : ℚ) (k : ℕ) : χ.val (k * x) = χ.val x ^ k := by
    induction k with
    | zero =>
      have h0 : χ.val 0 = 1 := by
        refine mul_right_cancel (b := χ.val 0) ?_
        simpa using (χ.property 0 0).symm
      simp [h0]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, χ.property, ih, pow_succ]
  apply Subtype.ext
  funext q
  have hq : χ.val (q / n) ^ n = 1 := by
    have := congrFun (congrArg Subtype.val h) (q / n)
    simpa using this
  rw [← hmul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)] at hq
  exact hq

/-- Every finite subgroup of the rational character group is trivial. -/
theorem rationalDual_finite_subgroup_eq_bot (H : Subgroup rationalDual) [Finite H] :
    H = ⊥ := by
  rw [eq_bot_iff]
  intro χ hχ
  apply Subgroup.mem_bot.mpr
  apply rationalDual_eq_one_of_pow_eq_one (Nat.card_pos (α := H)).ne'
  have h : (⟨χ, hχ⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
  exact congrArg Subtype.val h

/-- Compactness and failure of total disconnectedness together do not imply
unbounded orders of finite subgroups, even for a Hausdorff commutative group. -/
theorem exists_compact_not_totallyDisconnected_only_trivial_finite_subgroups :
    ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G), IsTopologicalGroup G ∧ T2Space G ∧
      CompactSpace G ∧ ¬ TotallyDisconnectedSpace G ∧ ∀ H : Subgroup G, Finite H → H = ⊥ := by
  exact ⟨rationalDual, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    not_totallyDisconnectedSpace_rationalDual, fun H _ => rationalDual_finite_subgroup_eq_bot H⟩

end TopComb
