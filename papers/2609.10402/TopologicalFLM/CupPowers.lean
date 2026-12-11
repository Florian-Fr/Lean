module

public import TopologicalFLM.CocycleCover
public import TopComb.Cohomology.ModTwo.CupPowers
public import TopologicalFLM.Compress
public import TopologicalFLM.Simplex

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Height
open TopComb.Height
open CategoryTheory Limits MonoidalCategory TauCeti
open scoped Simplicial

open TopologicalSpace
variable {X : Type} [TopologicalSpace X]

/-- Corollary 27. The nonzero cup power has degree h = n+1. -/
theorem cup_power_bound {V : Type} [Finite V] (K : AbstractSimplicialComplex V)
    (a : H K.Realization 1) (n : ℕ) (h : power a n ≠ 0) :
    ((n+1 : ℕ) : ℝ) ≤ 4*Real.log (2*(Nat.card V : ℝ))^2 ∧
    Real.exp (Real.sqrt (n+1 : ℕ)/2)/2 ≤ (Nat.card V : ℝ) := by
  classical
  let _ := Fintype.ofFinite V
  have : Nonempty V := by
    rcases isEmpty_or_nonempty V with e|he
    · have : IsEmpty K.Realization := ⟨fun x => isEmptyElim (Stars.covered K x).choose⟩
      have : Subsingleton (H K.Realization (n+1)) := ModuleCat.subsingleton_of_isZero
        (isZero_singularCohomology_of_isEmpty R F R (TopCat.of K.Realization) (n+1))
      exact (h (Subsingleton.elim _ _)).elim
    exact he
  obtain ⟨U,hc,hu⟩ := cover K a
  have hz := power_zero a (D V) U hc hu
  have hn : n+1 ≤ D V := by by_contra! he; exact h (persist a hz (by omega))
  have hb : ((n+1 : ℕ) : ℝ) ≤ 4*Real.log (2*(Nat.card V : ℝ))^2 := by
    refine (Nat.cast_le.mpr hn).trans ?_
    unfold D targetDim
    rw [Nat.card_eq_fintype_card,Nat.cast_mul,Nat.cast_ofNat,one_pow,div_one,mul_assoc,← pow_two]
    exact Nat.floor_le (by positivity)
  have hp : (1 : ℝ) ≤ Nat.card V := by exact_mod_cast (Nat.card_pos (α := V))
  exact ⟨hb,by simpa using exponential_bound (r := 1) hp zero_lt_one (x := (n+1 : ℕ)) (by simpa using hb)⟩

end Height

end TopologicalFLM
