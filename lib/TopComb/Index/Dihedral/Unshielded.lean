module

public import TopComb.Index.Dihedral.ExistsZero
public import TopComb.Index.Dihedral.UnshieldedHomotopy

@[expose] public section

/-!
# Zeros of dihedral maps without a sign shield

For `Admissible m c` with `c ≤ 2m − 2`, every `D₄`-map
`(S^{c+e})² → U₂^{⊕m} ⊕ (ℝ^e)²` has a zero (`exists_zero_unshielded`). This is the `D₄` zero
theorem of the proofs of Theorems 5.1 and 6.1 of arXiv:2210.15423 for every `D₄`-map, in that
dimension range. In particular it covers `m = 2^s` and `m = 2^s + 1` for `s ≥ 2`.

The swap-fixed target has dimension `2m + e`. The inequality `c + e + 1 < 2m + e` permits
an equivariant homotopy between the diagonal restrictions of the reference and test maps.
`exists_joinHomotopy_unshielded` extends it to the join, avoiding zero on its non-free part.
The degree arguments on `θ₀` and `θ₁` then give a zero of the test map.
-/

noncomputable section

namespace TopComb.Dihedral

variable {n m e : ℕ}

/-- The degree argument on `θ₀` with the join homotopy `exists_joinHomotopy_unshielded`
(Proposition 6.2(b) of arXiv:2210.15423, Remark 6.3 for `e = 0`), in the range
`n + 1 < 2m + e`. -/
theorem exists_zero_of_isReference₀_unshielded (hdim : 2 * n = 3 * m + 2 * e)
    (hm : 0 < m) (hconn : n + 1 < 2 * m + e)
    {φ : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ} {ψ : Pt n → Fin 2 → Fin e → ℝ}
    (href : IsReference₀ φ ψ) {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (hFG : IsD4Map F G) :
    ∃ x, x ∈ zeroSet F G := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨H, hH⟩ := exists_joinHomotopy_unshielded href.isD4Map hFG hconn
    href.notMem_diag (fun x _ => hno x)
  obtain ⟨x, hx⟩ := exists_zero_of_isReference₀_of_homotopy hdim hm href hFG hH
  exact hno x hx

/-- The degree argument on `θ₁` with the join homotopy `exists_joinHomotopy_unshielded`
(Proposition 6.2(b) of arXiv:2210.15423, Remark 6.3 for `e = 0`), in the range
`n + 2 < 2m + e`. -/
theorem exists_zero_of_isReference₁_unshielded (hdim : 2 * (n + 1) = 3 * m + 2 * e + 1)
    (hc : Odd (n + e)) (hconn : n + 2 < 2 * m + e)
    {φ : Pt (n + 1) → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {ψ : Pt (n + 1) → Fin 2 → Fin e → ℝ} (href : IsReference₁ hdim φ ψ)
    {F : Pt (n + 1) → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt (n + 1) → Fin 2 → Fin e → ℝ} (hFG : IsD4Map F G) :
    ∃ x, x ∈ zeroSet F G := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨H, hH⟩ := exists_joinHomotopy_unshielded href.isD4Map hFG hconn
    href.notMem_diag (fun x _ => hno x)
  obtain ⟨x, hx⟩ := exists_zero_of_isReference₁_of_homotopy hdim hc href hFG hH
  exact hno x hx

/-- The dihedral zero theorem without a sign shield for `m = 2^s`, `s ≥ 2`: the `D₄` zero
theorem of the proof of Theorem 6.1 of arXiv:2210.15423, with the reference map of
arXiv:1509.02959, Section 4. -/
theorem exists_zero_two_pow_unshielded {s m c e : ℕ} (hs : 2 ≤ s) (hm : m = 2 ^ s)
    (hc : c = 3 * 2 ^ (s - 1))
    {F : Pt (c + e) → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt (c + e) → Fin 2 → Fin e → ℝ} (hFG : IsD4Map F G) :
    ∃ x, x ∈ zeroSet F G := by
  have hs' : s = s - 1 + 1 := by omega
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6, h7⟩ :=
    MassPartition.exists_ref_region₀_odd (m := m) (c := c) e (s - 1) (hs' ▸ hm) hc
  have hdim : 2 * (c + e) = 3 * m + 2 * e := by
    rw [hm, hc, hs', pow_succ, Nat.add_sub_cancel]
    ring
  have hm0 : 0 < m := by rw [hm]; positivity
  have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']
    congr 1
  have hp : 2 ≤ 2 ^ (s - 1) := by
    simpa using pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) (show 1 ≤ s - 1 by omega)
  exact exists_zero_of_isReference₀_unshielded hdim hm0 (by omega)
    ⟨h1, h2, h3, h4, h5, h6, h7⟩ hFG

/-- The dihedral zero theorem without a sign shield for `m = 2^s + 1`, `s ≥ 2`: the `D₄` zero
theorem of the proof of Theorem 5.1 of arXiv:2210.15423, with the signed reference count of
arXiv:1509.02959, Section 4. -/
theorem exists_zero_two_pow_add_one_unshielded {s N e : ℕ} (hs : 2 ≤ s)
    (hN : N = 3 * 2 ^ (s - 1) + 2 + e)
    {F : Pt N → Fin (2 ^ s + 1) → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt N → Fin 2 → Fin e → ℝ} (hFG : IsD4Map F G) :
    ∃ x, x ∈ zeroSet F G := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hpow : 2 ^ (s - 1) = 2 * 2 ^ (s - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpow' : 2 ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hp : 2 ≤ 2 ^ (s - 1) := by
    simpa using pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) (show 1 ≤ s - 1 by omega)
  have hdim : 2 * (n + 1) = 3 * (2 ^ s + 1) + 2 * e + 1 := by omega
  have hodd : Odd (n + e) := ⟨3 * 2 ^ (s - 2) + e, by omega⟩
  obtain ⟨φ, ψ, href⟩ := MassPartition.exists_isReference₁ hs hdim
  exact exists_zero_of_isReference₁_unshielded hdim hodd (by omega) href hFG

/-- The `D₄` zero theorem of the proofs of Theorems 5.1 and 6.1 of arXiv:2210.15423, without a
sign condition, for `Admissible m c` and `c ≤ 2m − 2`. -/
theorem exists_zero_unshielded {m c e : ℕ} (h : Admissible m c) (hbound : c ≤ 2 * m - 2)
    (F : (Fin 2 → Examples.Sphere (c + e)) → Fin m → (Fin 2 → ZMod 2) → ℝ)
    (G : (Fin 2 → Examples.Sphere (c + e)) → Fin 2 → Fin e → ℝ)
    (hF : Continuous F) (hG : Continuous G)
    (hsum : ∀ x l, ∑ β, F x l β = 0)
    (hFeq : ∀ x i l β, F (Function.update x i (-x i)) l β = F x l (β + Pi.single i 1))
    (hGeq : ∀ x i i' k,
      G (Function.update x i (-x i)) i' k = (if i' = i then -1 else 1) * G x i' k)
    (hFsw : ∀ x l β, F (x ∘ Equiv.swap 0 1) l β = F x l (β ∘ Equiv.swap 0 1))
    (hGsw : ∀ x i k, G (x ∘ Equiv.swap 0 1) i k = G x (Equiv.swap 0 1 i) k) :
    ∃ x, F x = 0 ∧ G x = 0 := by
  obtain ⟨s, ⟨hs, hm, hc⟩ | ⟨hs, hm, hc⟩⟩ := h
  · have hs2 : 2 ≤ s := by
      by_contra hlow
      have hs1 : s = 1 := by omega
      subst s
      norm_num at hm hc
      omega
    exact exists_zero_two_pow_unshielded hs2 hm hc ⟨hF, hG, hsum, hFeq, hGeq, hFsw, hGsw⟩
  · subst hm
    exact exists_zero_two_pow_add_one_unshielded hs (by omega)
      (⟨hF, hG, hsum, hFeq, hGeq, hFsw, hGsw⟩ : IsD4Map F G)

end TopComb.Dihedral
