import TopComb.Volovikov.FreeRepresentation

/-!
# Dold's theorem

Equivariant maps from a highly connected space to a representation in which the group acts freely
away from the origin have zeros.
-/

open Module TopComb

/-- Let `ℤ/3` act on a simply connected space `T`. A continuous map `T → ℂ` that turns the action of
the generator into multiplication by a primitive third root of unity has a zero. -/
example {T : Type} [TopologicalSpace T] [MulAction (Multiplicative (ZMod 3)) T]
    [ContinuousConstSMul (Multiplicative (ZMod 3)) T] (hT : TopologicalSpace.IsNConnected 1 T)
    (ρ : Representation ℝ (Multiplicative (ZMod 3)) ℂ)
    (hρ : ∀ g v, v ≠ 0 → ρ g v = v → g = 1) {Φ : T → ℂ} (hΦ : Continuous Φ)
    (hΦe : ∀ g t, Φ (g • t) = ρ g (Φ t)) : ∃ t, Φ t = 0 :=
  exists_eq_zero_of_freeRepresentation ρ hρ (by simp [Complex.finrank_real_complex])
    hT hΦ hΦe
