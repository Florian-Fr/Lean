module

public import TopComb.Index.Dihedral.Theta0
public import TopComb.MassPartition.MomentCurve.Reference
public import TopComb.Index.Dihedral.Theta1
public import TopComb.MassPartition.MomentCurve.SliceReference

@[expose] public section

/-!
# Zeros of shielded `D₄`-maps

For `m = 2^s`, `c = 3·2^{s−1}` (`s ≥ 1`) and every `e`, every shielded `D₄`-map
`(S^{c+e})² → U₂^{⊕m} ⊕ (ℝ^e)²` has a zero (`exists_zero_two_pow`): the reference map of interval
measures on the moment curve (`TopComb.MassPartition.exists_ref_region₀_odd`) has an odd number of
regular zeros over the cell `θ₀` and no zeros on its walls, so the contradiction on the cell `θ₀`
(`exists_zero_of_isReference₀`) applies. This is the case `m = 2^s` of the topological core of
Theorem 1.5(ii) of arXiv:1509.02959 (Theorem 5.1 of arXiv:1502.02975, Theorem 5.1 of
arXiv:2210.15423).

For `m = 2^s + 1`, `c = 3·2^{s−1} + 2` (`s ≥ 2`) the reference map of the graph chart of `region₁`
(`TopComb.MassPartition.exists_isReference₁`) has degree `2 mod 4` there, and the contradiction on
the cell `θ₁` (`exists_zero_of_isReference₁`) applies (`exists_zero_two_pow_add_one`;
Theorem 1.5(iii) of arXiv:1509.02959, Theorem 5.1 of arXiv:1502.02975). Together:
`exists_zero`, for all `Admissible m c`.
-/

noncomputable section

namespace TopComb.Dihedral

/-- **The `D₄` theorem for `m = 2^s`**: for `m = 2^s`, `c = 3·2^{s−1}` with `s ≥ 1` and every `e`,
every shielded `D₄`-map `(F, G)` on `(S^{c+e})²` has a common zero. -/
theorem exists_zero_two_pow {s m c e : ℕ} (hs : 1 ≤ s) (hm : m = 2 ^ s)
    (hc : c = 3 * 2 ^ (s - 1))
    (F : (Fin 2 → Examples.Sphere (c + e)) → Fin m → (Fin 2 → ZMod 2) → ℝ)
    (G : (Fin 2 → Examples.Sphere (c + e)) → Fin 2 → Fin e → ℝ)
    (hF : Continuous F) (hG : Continuous G)
    (hsum : ∀ x l, ∑ β, F x l β = 0)
    (hFeq : ∀ x i l β, F (Function.update x i (-x i)) l β = F x l (β + Pi.single i 1))
    (hGeq : ∀ x i i' k,
      G (Function.update x i (-x i)) i' k = (if i' = i then -1 else 1) * G x i' k)
    (hFsw : ∀ x l β, F (x ∘ Equiv.swap 0 1) l β = F x l (β ∘ Equiv.swap 0 1))
    (hGsw : ∀ x i k, G (x ∘ Equiv.swap 0 1) i k = G x (Equiv.swap 0 1 i) k)
    (hshield : ∀ x, x 1 = x 0 → ∀ l, 0 ≤ walsh11 (F x l)) :
    ∃ x, F x = 0 ∧ G x = 0 := by
  have hs' : s = s - 1 + 1 := by omega
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6, h7⟩ :=
    MassPartition.exists_ref_region₀_odd (m := m) (c := c) e (s - 1) (hs' ▸ hm) hc
  have hdim : 2 * (c + e) = 3 * m + 2 * e := by
    rw [hm, hc, hs', pow_succ, Nat.add_sub_cancel]; ring
  have hm0 : 0 < m := by rw [hm]; positivity
  exact exists_zero_of_isReference₀ hdim hm0 ⟨h1, h2, h3, h4, h5, h6, h7⟩
    ⟨hF, hG, hsum, hFeq, hGeq, hFsw, hGsw⟩ hshield

/-- **The `D₄` theorem for `m = 2^s + 1`**: for `m = 2^s + 1`, `c = 3·2^{s−1} + 2` with `s ≥ 2` and
every `e`, every shielded `D₄`-map on `(S^N)²`, `N = c + e`, has a zero. -/
theorem exists_zero_two_pow_add_one {s N e : ℕ} (hs : 2 ≤ s) (hN : N = 3 * 2 ^ (s - 1) + 2 + e)
    {F : Pt N → Fin (2 ^ s + 1) → (Fin 2 → ZMod 2) → ℝ} {G : Pt N → Fin 2 → Fin e → ℝ}
    (hFG : IsD4Map F G) (hF : IsShielded F) : ∃ x, x ∈ zeroSet F G := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hpow : 2 ^ (s - 1) = 2 * 2 ^ (s - 2) := by
    rw [← pow_succ']; congr 1; omega
  have hpow' : 2 ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hdim : 2 * (n + 1) = 3 * (2 ^ s + 1) + 2 * e + 1 := by omega
  have hodd : Odd (n + e) := ⟨3 * 2 ^ (s - 2) + e, by omega⟩
  obtain ⟨φ, ψ, href⟩ := MassPartition.exists_isReference₁ hs hdim
  exact exists_zero_of_isReference₁ hdim hodd href hFG hF

/-- **The `D₄` theorem** (topological core of Theorem 1.5(ii)–(iii) of arXiv:1509.02959,
Theorem 5.1 of arXiv:1502.02975, Theorems 5.1 and 6.1 of arXiv:2210.15423): for `m = 2^s`,
`c = 3·2^{s−1}` (`s ≥ 1`) or `m = 2^s + 1`, `c = 3·2^{s−1} + 2` (`s ≥ 2`), and every `e`, every
shielded `D₄`-map `(S^{c+e})² → U₂^{⊕m} ⊕ (ℝ^e)²` has a zero. -/
theorem exists_zero {m c e : ℕ} (h : Admissible m c)
    (F : (Fin 2 → Examples.Sphere (c + e)) → Fin m → (Fin 2 → ZMod 2) → ℝ)
    (G : (Fin 2 → Examples.Sphere (c + e)) → Fin 2 → Fin e → ℝ)
    (hF : Continuous F) (hG : Continuous G)
    (hsum : ∀ x l, ∑ β, F x l β = 0)
    (hFeq : ∀ x i l β, F (Function.update x i (-x i)) l β = F x l (β + Pi.single i 1))
    (hGeq : ∀ x i i' k,
      G (Function.update x i (-x i)) i' k = (if i' = i then -1 else 1) * G x i' k)
    (hFsw : ∀ x l β, F (x ∘ Equiv.swap 0 1) l β = F x l (β ∘ Equiv.swap 0 1))
    (hGsw : ∀ x i k, G (x ∘ Equiv.swap 0 1) i k = G x (Equiv.swap 0 1 i) k)
    (hshield : ∀ x, x 1 = x 0 → ∀ l, 0 ≤ walsh11 (F x l)) :
    ∃ x, F x = 0 ∧ G x = 0 := by
  obtain ⟨s, ⟨hs, hm, hc⟩ | ⟨hs, hm, hc⟩⟩ := h
  · exact exists_zero_two_pow hs hm hc F G hF hG hsum hFeq hGeq hFsw hGsw hshield
  · subst hm
    exact exists_zero_two_pow_add_one hs (by omega)
      (⟨hF, hG, hsum, hFeq, hGeq, hFsw, hGsw⟩ : IsD4Map F G) hshield

end TopComb.Dihedral
