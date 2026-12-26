module

public import TopComb.FixedSetClosing.Main
public import TopComb.GenusIntegrality.Main

/-!
# The order of the involutions on the Brieskorn spheres `W_3^{4n+1}`

Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.8.3 (p. 340). Let `T` change the
signs of `2(n - k) + 1` coordinates with the exponent `2` of the Brieskorn sphere with the exponents
`3, 2, …, 2` of dimension `4n + 1`, `1 ≤ k ≤ n`. If `m` times the class of `T` in `Θ_{4k-1}^{4n+1}`
is zero, `m ≥ 1`, there is a closed manifold `C` of dimension `4k` with the index `2m` or `-2m`
(`TopComb.FixedSetClosing.exists_closing`). Its index is an integral multiple of
`2^{2k+1} (2^{2k-1} - 1)`, and an even multiple if `k` is odd
(`TopComb.GenusIntegrality`). So `2^{2k} (2^{2k-1} - 1) a_k` divides `m`, with `a_k = 1` for even
`k` and `a_k = 2` for odd `k`.

* `TopComb.FixedSetClosing.IsClosing.dvd`: the divisibility of `m`;
* `TopComb.FixedSetClosing.dvd_addOrderOf_signsInvolution`: the order of the class of `T` is
  infinite or divisible by `2^{2k} (2^{2k-1} - 1) a_k`.
-/

@[expose] public section

open Manifold Module TauCeti TopologicalSpace

open TopComb.FramedManifolds TopComb.HomotopySphereInvolution TopComb.Brieskorn

open scoped ContDiff

namespace TopComb.FixedSetClosing

/-- **The divisibility of `m`**: if `C` is a closed manifold of dimension `4k`, `k ≥ 1`, with a
framed open subset as in `TopComb.FixedSetClosing.IsClosing` and with the index `2m` or `-2m`, then
`2^{2k} (2^{2k-1} - 1) a_k` divides `m`, with `a_k = 1` for even `k` and `a_k = 2` for odd `k`. -/
theorem IsClosing.dvd {k : ℕ} (hk : 1 ≤ k) {m : ℕ} {C : Type} [TopologicalSpace C]
    [ChartedSpace (Euc (4 * k)) C] [IsManifold (𝓡 (4 * k)) ∞ C] [T2Space C] [CompactSpace C]
    {P : Opens C}
    {o : HomologicalOrientation C (Euc (4 * k)) (4 * k)} (h : IsClosing k m C P o) :
    2 ^ (2 * k) * (2 ^ (2 * k - 1) - 1) * (if Even k then 1 else 2) ∣ m := by
  have := h.connected
  obtain ⟨a, ha, h2⟩ := exists_cupIndex_eq hk (o := o) h.framing (h.subsingleton_mod 1 (by omega))
    (h.subsingleton_mod 2 (by omega)) fun i _ hi ↦ h.injective_real hi
  have hp : (1 : ℕ) ≤ 2 ^ (2 * k - 1) := Nat.one_le_two_pow
  have key : (m : ℤ) = 2 ^ (2 * k) * (2 ^ (2 * k - 1) - 1) * a ∨
      (m : ℤ) = -(2 ^ (2 * k) * (2 ^ (2 * k - 1) - 1) * a) := by
    rcases h.index with h | h <;> rw [ha, pow_succ] at h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  zify [hp]
  have h3 : ((if Even k then 1 else 2 : ℕ) : ℤ) ∣ a := by
    split_ifs with hk'
    · simp
    · exact_mod_cast (h2 (Nat.not_even_iff_odd.1 hk')).two_dvd
  have h4 := mul_dvd_mul_left ((2 : ℤ) ^ (2 * k) * (2 ^ (2 * k - 1) - 1)) h3
  push_cast at h4 ⊢
  rcases key with h | h <;> rw [h]
  · exact h4
  · exact (dvd_neg).2 h4

/-- **The order of the involutions on `W_3^{4n+1}`** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem VI.8.3 (p. 340)). Let `T` change the signs of `2(n - k) + 1`
coordinates with the exponent `2` of the Brieskorn sphere of dimension `4n + 1` with the exponents
`3, 2, …, 2`, `1 ≤ k ≤ n`. The order of the class of `T` in `Θ_{4k-1}^{4n+1}` is infinite, which is
`addOrderOf x = 0`, or divisible by `2^{2k} (2^{2k-1} - 1) a_k`, with `a_k = 1` for even `k` and
`a_k = 2` for odd `k`. -/
theorem dvd_addOrderOf_signsInvolution {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ}
    [ha : ∀ i, NeZero (a i)] {n k : ℕ} [Fact (2 * Fintype.card ι = 4 * n + 1 + 3)]
    (hk : 1 ≤ k) (hkn : k ≤ n) {u : ι} (hu : a u = 3) (h₂ : ∀ j, j ≠ u → a j = 2) {s : Finset ι}
    (hs : ∀ i ∈ s, a i = 2) (hcard : s.card = 2 * (n - k) + 1)
    (hS : Nonempty (Brieskorn a ≃ₜ USph (4 * n + 1))) (hF : ∃ z : Brieskorn a, signsChange hs z = z)
    (o : FixedOrientation (𝓡 (4 * n + 1)) (id : Brieskorn a → Brieskorn a) (4 * n + 1))
    (oF : FixedOrientation (𝓡 (4 * n + 1)) (signsChange hs) (4 * k - 1))
    [AddCommGroup (Theta (4 * n + 1) (4 * k - 1))]
    (hadd : ∀ A B C : HomotopySphereInvolution (4 * n + 1) (4 * k - 1), A.IsConnectedSum B C →
      Theta.mk C = Theta.mk A + Theta.mk B) :
    2 ^ (2 * k) * (2 ^ (2 * k - 1) - 1) * (if Even k then 1 else 2) ∣
      addOrderOf (Theta.mk (signsInvolution hs hS hF o oF)) := by
  rcases Nat.eq_zero_or_pos (addOrderOf (Theta.mk (signsInvolution hs hS hF o oF))) with h | h
  · rw [h]
    exact dvd_zero _
  obtain ⟨C, _, _, _, _, _, P, o', hC⟩ := exists_closing hk hkn h hu h₂ hs hcard hS hF o oF hadd
    (addOrderOf_nsmul_eq_zero _)
  exact IsClosing.dvd hk hC

end TopComb.FixedSetClosing
