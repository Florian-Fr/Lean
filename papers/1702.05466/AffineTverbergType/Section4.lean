module

public import AdmissiblePrescribable.Results.Final

@[expose] public section

/-!
# §4: Bourgin–Yang orbit collapsing, affine versus continuous

`[r]^{*(n+1)} ≅ (Δ_n)^{*r}_Δ` is the deleted join `J r n`: the point `∑ λ_v x_v` with
`x_v ∈ [r]` is recorded as `z i v = λ_v` if `x_v = i` and `0` otherwise. `ℤ/r` acts by the
`r`-cycle `finRotate r` through `tupAct`. An affine map `[r]^{*(n+1)} → ℝ^d` is `joinAff p` for
its vertex images `p i v`; `CollapsesOrbit f z` says that `f` is constant on the `ℤ/r`-orbit of
`z` (`AdmissiblePrescribable/Results/OrbitCollapse.lean`).

* Theorem 4.1 (Soberón): `theorem_4_1`.
* Theorem 4.2 (affine orbit collapsing): `theorem_4_2`.
* Theorem 4.4 (continuous orbit collapsing, `r` prime): `theorem_4_4`.
* Theorem 4.5 (orbit collapsing fails for composite `r`): `theorem_4_5`, stated for `d ≥ 3`, a
  corrected range: for `(r, d) = (4, 1), (4, 2), (9, 1)` the printed statement (`d ≥ 1`) does not
  hold, since the Euler class of `W_r^{⊕d}` does not vanish (see the README).

All four are the final forms of arXiv:2612.02152, §9.1 (`Final.theorem_9_4`, `9_5`, `9_7`,
`9_8`).
-/

noncomputable section

open Finset

namespace AffineTverbergType
open TopComb AdmissiblePrescribable

variable {r d : ℕ}

/-- **Theorem 4.1** (Soberón): for `n ≥ (r-1)d` and an affine map `f : [r]^{*(n+1)} → ℝ^d`
there are `x₁, …, x_r ∈ [r]^{*(n+1)}` with equal barycentric coordinates (equal weights
`∑ᵢ x_a i v` at every `v`), in pairwise disjoint faces (no vertex `(i, v)` used by two of
them), with `f(x₁) = ⋯ = f(x_r)`. -/
theorem theorem_4_1 {n : ℕ} (hr : 1 ≤ r) (hn : (r - 1) * d ≤ n)
    (p : Fin r → Fin (n + 1) → Fin d → ℝ) :
    ∃ x : Fin r → Fin r → Fin (n + 1) → ℝ, (∀ a, x a ∈ J r n) ∧
      (∀ a b v, ∑ i, x a i v = ∑ i, x b i v) ∧
      (∀ a b, a ≠ b → ∀ i v, x a i v = 0 ∨ x b i v = 0) ∧
      ∀ a b, joinAff p (x a) = joinAff p (x b) :=
  Final.theorem_9_4 hr hn p

/-- **Theorem 4.2** (affine orbit collapsing): for `n ≥ (r-1)d`, every affine map
`[r]^{*(n+1)} → ℝ^d` collapses some `ℤ/r`-orbit to one point. -/
theorem theorem_4_2 {n : ℕ} (hr : 1 ≤ r) (hn : (r - 1) * d ≤ n)
    (p : Fin r → Fin (n + 1) → Fin d → ℝ) : ∃ z ∈ J r n, CollapsesOrbit (joinAff p) z :=
  Final.theorem_9_5 hr hn p

/-- **Theorem 4.4** (continuous orbit collapsing): for `r` prime and `n ≥ (r-1)d`, every
continuous map `[r]^{*(n+1)} → ℝ^d` collapses some `ℤ/r`-orbit to one point. -/
theorem theorem_4_4 {n : ℕ} (hr : r.Prime) (hn : (r - 1) * d ≤ n)
    {f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (J r n)) :
    ∃ z ∈ J r n, CollapsesOrbit f z :=
  Final.theorem_9_7 hr hn hf

/-- **Theorem 4.5**, corrected range (`d ≥ 3`; confirmed by the author): for a
composite `r ≥ 4`, `d ≥ 3` and `n = (r-1)d` there is a continuous map `[r]^{*(n+1)} → ℝ^d` that
collapses no `ℤ/r`-orbit to one point. For `(r, d) = (4, 1), (4, 2), (9, 1)` the printed range
`d ≥ 1` does not hold. -/
theorem theorem_4_5 (hr : 4 ≤ r) (hnp : ¬ r.Prime) (hd : 3 ≤ d) :
    ∃ f : (Fin r → Fin ((r - 1) * d + 1) → ℝ) → Fin d → ℝ,
      ContinuousOn f (J r ((r - 1) * d)) ∧ ∀ z ∈ J r ((r - 1) * d), ¬ CollapsesOrbit f z :=
  Final.theorem_9_8 hr hnp hd le_rfl

/-- **Theorem 4.5** (corrected, `d ≥ 3`) for every `n ≤ (r-1)d`. -/
theorem theorem_4_5_le {n : ℕ} (hr : 4 ≤ r) (hnp : ¬ r.Prime) (hd : 3 ≤ d)
    (hn : n ≤ (r - 1) * d) :
    ∃ f : (Fin r → Fin (n + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (J r n) ∧
      ∀ z ∈ J r n, ¬ CollapsesOrbit f z :=
  Final.theorem_9_8 hr hnp hd hn

end AffineTverbergType

end
