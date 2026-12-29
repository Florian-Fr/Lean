module

public import TopComb.MixedHelly.Fractional
public import TopComb.AbstractConvexity.PQ

/-! # The (p,q) corollary

Averkov and Weismantel, arXiv:1002.0948.
-/

@[expose] public section
noncomputable section
namespace TopComb.MixedHelly

open Finset AbstractConvexity

open Piercing

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The (p,q) corollary following Theorem 1.3. -/
theorem piercing {f : X → E} (hh : helly f ≠ ⊤) {p q : ℕ}
    (hq : Module.finrank ℝ E + 1 ≤ q) (hp : q ≤ p) :
    ∃ k : ℕ, ∀ {ι : Type*} [Finite ι] {U : ι → Set X},
      (∀ i, U i ∈ (geom f).sets) → (∀ i, (U i).Nonempty) → HasPQProperty p q U →
      ∃ N : Finset X, #N ≤ k ∧ ∀ i, ∃ x ∈ N, x ∈ U i := by
  classical
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp hh
  have hr := radon_le (hellyNumber_le_iff.mp hn.ge)
  let m := Module.finrank ℝ E + 1
  have hm : 0 < m := Nat.succ_pos _
  have hmp : m ≤ p := hq.trans hp
  have hP : (0 : ℝ) < ((m-1)*(p-1)+1).choose m := by
    apply Nat.cast_pos.mpr
    apply Nat.choose_pos
    rcases Nat.eq_zero_or_pos (m-1) with h | h
    · omega
    · have : (m-1)*1 ≤ (m-1)*(p-1) := Nat.mul_le_mul_left _ (by omega)
      omega
  obtain ⟨β,hβ,hF⟩ := fractionalHellyNumber_le_iff.mp (fractional hh)
    (1 / (((m-1)*(p-1)+1).choose m : ℝ)) (by positivity)
  obtain ⟨a,ha,c,hc,hS⟩ := exists_hasSelection_of_radonNumber_le
    (Module.finrank ℝ E * (n-1) + 2)
  refine ⟨⌊((a : ℝ) / β)^a / c⌋₊,fun {_} _ {_} hU hne h => ?_⟩
  obtain ⟨N,hN,h'⟩ := hF.exists_piercing_of_hasPQProperty hβ (hS hr) ha hc hm hq hp hU hne h
  exact ⟨N,Nat.le_floor hN,h'⟩

end TopComb.MixedHelly
