module

public import TopComb.HW.FKTLemma5Balls
public import TopComb.HW.FKTL6Base

@[expose] public section

/-!
# Step B of Weber's theorem: `∂N` as a PL sphere and the bottom of the ball `E` (W4)

* `TubeFrame.isPLSphere_level`: **Weber's `∂N = {G = 1}` is a PL `(r + n)`-sphere** for a frame
  of a simplex with `r + 1` vertices and `n + 1` transversal coordinates: it is the join
  `∂Δ_λ * S` of the PL `(r - 1)`-sphere `∂Δ_λ` and the link sphere `S` (`∂N = S` for `r = 0`),
  with unique join coordinates (`isJoinInj_base`).
* `TubeFrame.eventually_bottom_ball`: for a PL function `ψ ≥ 0` whose zeros on `∂N` form a
  collapsible `A` (Weber's `C₃ = C₄ ∩ ∂N`), the bottom `E ∩ ∂N = {y ∈ ∂N | ψ y ≤ ε}` of the ball
  `E` of `exists_weberE` is, for all small `ε`, a PL `(r + n)`-ball with boundary `{ψ = ε}`,
  containing `A` off its boundary, inside a given neighbourhood of `A`.

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, §6.
-/

noncomputable section

open Set Metric Filter Topology

namespace TopComb.HW

namespace TubeFrame

variable {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ}

/-- **`∂N` is a PL sphere** ([We67, §6], (a) of the proof of Prop. 7): for a frame of a simplex
with `r + 1` vertices and `n + 1` transversal coordinates, `{Φ.gauge λ δ = 1} = ∂Δ_λ * S` is a PL
`(r + n)`-sphere. -/
theorem isPLSphere_level {r n : ℕ} (Φ : TubeFrame a (n + 1)) (hr : Fintype.card ι = r + 1)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    IsPLSphere (r + n) {y | Φ.gauge lam δ y = 1} := by
  have heq : {y | Φ.gauge lam δ y = 1} = joinSet (Φ.base lam) (Φ.link δ) := by
    ext y; exact Φ.gauge_eq_one_iff hlam hδ y
  rw [heq]
  have hS := Φ.isPLSphere_link hδ
  rcases r with _ | k
  · rw [Φ.base_eq_empty hr lam, joinSet_empty_left, zero_add]
    exact hS
  · have hB := Φ.isPLSphere_base (k := k) (by rw [hr]) hlam
    have hJ := hB.join hS
    have hJm := hJ.isPLManifold
    rw [show k + 1 + n = k + n + 1 by omega]
    exact hJ.of_plEquiv (joinIntEquiv (IsPLSphere.nonempty hB) (IsPLSphere.nonempty hS) hJm.1
      (Φ.isJoinInj_base hδ subset_rfl))

/-- **The bottom of the ball `E`** ([We67, §6], (viii) of the proof of Lemma 5). Let `ψ ≥ 0` be
piecewise affine on a set containing `∂N = {G = 1}`, with zeros on `∂N` exactly a collapsible
`A`. Then for all small `ε > 0`, `{y ∈ ∂N | ψ y ≤ ε}` is a PL `(r + n)`-ball whose boundary is
the level set `{ψ = ε}`, containing `A` off its boundary, inside a given open `U ⊇ A`. -/
theorem eventually_bottom_ball {r n : ℕ} (Φ : TubeFrame a (n + 1)) (hr : Fintype.card ι = r + 1)
    (hrn : 0 < r + n) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) {P : Set (Fin d → ℝ)}
    {ψ : (Fin d → ℝ) → ℝ} (hψ : TauCeti.IsPiecewiseAffineOn ψ P)
    (hLP : {y | Φ.gauge lam δ y = 1} ⊆ P) (hψ0 : ∀ y, Φ.gauge lam δ y = 1 → 0 ≤ ψ y)
    {A : Set (Fin d → ℝ)} (hAL : A ⊆ {y | Φ.gauge lam δ y = 1})
    (hψA : ∀ y, Φ.gauge lam δ y = 1 → (ψ y = 0 ↔ y ∈ A)) (hcol : ∃ z, Collapses A {z})
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hAU : A ⊆ U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsPLBallE (r + n) {y | y ∈ {y | Φ.gauge lam δ y = 1} ∧ ψ y ≤ ε} ∧
      (∀ y ∈ {y | y ∈ {y | Φ.gauge lam δ y = 1} ∧ ψ y ≤ ε},
        y ∈ plBoundary (r + n) {y | y ∈ {y | Φ.gauge lam δ y = 1} ∧ ψ y ≤ ε} ↔ ψ y = ε) ∧
      A ⊆ {y | y ∈ {y | Φ.gauge lam δ y = 1} ∧ ψ y ≤ ε} \
        plBoundary (r + n) {y | y ∈ {y | Φ.gauge lam δ y = 1} ∧ ψ y ≤ ε} ∧
      {y | y ∈ {y | Φ.gauge lam δ y = 1} ∧ ψ y ≤ ε} ⊆ U := by
  have hS := Φ.isPLSphere_level hr hlam hδ
  have hM := hS.isPLManifold
  obtain ⟨z, hz⟩ := hcol
  have hcol' : ∃ x₀ ∈ A, Collapses A {x₀} := ⟨z, hz.subset (mem_singleton z), hz⟩
  have hnf : IsNbhdFn {y | Φ.gauge lam δ y = 1} A ψ :=
    ⟨(hψ.mono hLP).isPLOn, fun y hy => hψ0 y hy, fun y hy => hψA y hy⟩
  exact eventually_sublevel_ball hM hnf hcol' hAL
    (fun x hx => IsPLSphere.isPLInteriorPoint hrn hS (hAL hx)) hU hAU

end TubeFrame

end TopComb.HW
