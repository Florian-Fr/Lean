module

public import TopComb.MassPartition.MomentCurve.ReferenceKBasic
public import TopComb.Index.Hyperoctahedral.TargetSigns

@[expose] public section

/-!
# arXiv:1509.02959, Lemma 3.13 and Remark 4.3: the cell `θ` and the action on the target

An arrangement of `k + 1` oriented linear hyperplanes in `ℝ^{d+1}` is a tuple
`x : Fin (k + 1) → S^d` of unit normal vectors in the paper's coordinates `(c₀, …, c_d)`;
`binSph` is the change to the library's encoding `(u, a)` of affine hyperplanes
`⟪u, y⟫ = a` in `ℝ^d`, and `hypValue (binSph (x r)) (γ.point t)` is the value `⟨x_r, γ(t)⟩` of
the hyperplane at the point `γ(t) = (1, t, C(t, 2), …, C(t, d))` of the binomial moment curve
(`binomialCurve d`). The hyperplanes are numbered from `0`, so `H₁` of the paper is `x 0`. The
cell `θ = D^{+,…,+}_{ℓ+1,1,…,1}(1, 2, …, k + 1)` is
`TopComb.Hyperoctahedral.thetaK ℓ = {x₀,₀ = ⋯ = x₀,ℓ₋₁ = 0, x₀,ℓ > 0, x₀,₀ < x₁,₀ < ⋯ < x_k,₀}`.

* `lemma_3_13`: `x ∈ θ` exactly when `γ(0), …, γ(ℓ − 1)` lie on `H₁`, `γ(ℓ)` lies on the
  positive side of `H₁`, `γ(0)` lies on the positive side of the other hyperplanes, and the values
  `⟨x_r, γ(0)⟩` increase with `r`; this is the lemma with the orientations and the order fixed.
* `remark_4_3`: the group `W_k = (ℤ/2)^k ⋊ 𝔖_k` acts on `W_k ⊕ U_k^{⊕j}` (`jtActSub`); the action
  on `π_{N₂}(S(W_k ⊕ U_k^{⊕j})) ≅ ℤ` is multiplication by the sign of the determinant. Each
  `ε_i` acts with determinant `1` for `k ≥ 2`, each transposition `τ_{i,t}` with determinant `−1`
  for `k ≥ 3` and `(−1)^{j+1}` for `k = 2`.
-/

namespace HyperplaneEOT

open TopComb.MassPartition TopComb.Hyperoctahedral

/-- Lemma 3.13 of arXiv:1509.02959: for the binomial moment curve `γ`, an arrangement `x` of
`k + 1` oriented hyperplanes lies in the cell `θ` exactly when `γ(0), …, γ(ℓ − 1)` lie on the
first hyperplane, `γ(ℓ)` lies on its positive side, `γ(0)` lies on the positive side of the other
hyperplanes, and the values `⟨x_r, γ(0)⟩` increase with `r`. -/
theorem lemma_3_13 {d k : ℕ} {ℓ : Fin d} (x : Fin (k + 1) → TopComb.Examples.Sphere d) :
    x ∈ thetaK ℓ ↔
      (∀ n : ℕ, n < ℓ → hypValue (binSph (x 0) : EuclideanSpace ℝ (Fin (d + 1)))
        ((binomialCurve d).point n) = 0) ∧
      0 < hypValue (binSph (x 0) : EuclideanSpace ℝ (Fin (d + 1)))
        ((binomialCurve d).point (ℓ : ℕ)) ∧
      (∀ r : Fin (k + 1), r ≠ 0 → 0 < hypValue (binSph (x r) : EuclideanSpace ℝ (Fin (d + 1)))
        ((binomialCurve d).point 0)) ∧
      ∀ r : Fin k, hypValue (binSph (x r.castSucc) : EuclideanSpace ℝ (Fin (d + 1)))
          ((binomialCurve d).point 0) <
        hypValue (binSph (x r.succ) : EuclideanSpace ℝ (Fin (d + 1)))
          ((binomialCurve d).point 0) :=
  mem_thetaK_iff x

/-- Remark 4.3 of arXiv:1509.02959: on `W_k ⊕ U_k^{⊕j}`, every `ε_i` acts with determinant `1`
for `k ≥ 2`; every transposition `τ_{i,t}` acts with determinant `−1` for `k ≥ 3`, and with
determinant `(−1)^{j+1}` for `k = 2`. -/
theorem remark_4_3 {j k : ℕ} :
    (2 ≤ k → ∀ i : Fin k, (jtActSub (j := j) (Wk.flip i)).det = 1) ∧
    (3 ≤ k → ∀ i t : Fin k, i ≠ t →
      (jtActSub (j := j) (Wk.perm (Equiv.swap i t))).det = -1) ∧
    (∀ i t : Fin 2, i ≠ t →
      (jtActSub (j := j) (Wk.perm (Equiv.swap i t))).det = (-1) ^ (j + 1)) :=
  ⟨fun hk i => det_jtActSub_flip hk i, fun hk _ _ hit => det_jtActSub_swap hk hit,
    fun _ _ hit => det_jtActSub_swap_two hit⟩

end HyperplaneEOT
