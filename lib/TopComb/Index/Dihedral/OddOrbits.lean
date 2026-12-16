module

public import TopComb.Index.Dihedral.Theta0
public import TopComb.Index.Dihedral.JoinCount
public import TopComb.Index.Dihedral.UnshieldedHomotopy
public import TopComb.MassPartition.MomentCurve.Reference

@[expose] public section

/-!
# An odd number of free orbits of zeros

For `m = 2^s`, `c = 3·2^{s−1}` and every `e`, let `(F, G)` be a `D₄`-map
`(S^{c+e})² → U₂^{⊕m} ⊕ (ℝ^e)²` whose joined map `J(F, G)` has no zeros on the union
`joinSkeleton` of the cells of dimension at most `2(c + e)` of the `D₄`-CW structure on the join,
finitely many zeros, and is a local homeomorphism on the join at each of them. Then the number of
zeros of `J(F, G)` on the join is an odd multiple of `8`: the zeros form an odd number of free
`D₄`-orbits (Proposition 6.5 of arXiv:2210.15423 and the sentence after Proposition 6.6 there).

The joined reference map of interval measures on the moment curve
(`TopComb.MassPartition.exists_ref_region₀_odd`) is joined to `J(F, G)` by a join homotopy with
no zeros on the non-free part: for `s ≥ 2` without further hypotheses
(`exists_joinHomotopy_unshielded`, `exists_odd_ncard_joinZeros`), for `s ≥ 1` when `F` satisfies
the sign condition `IsShielded` (`isJoinHomotopy_shielded`,
`exists_odd_ncard_joinZeros_of_isShielded`). The relative degree argument on `θ₀`
(`odd_degree_cell₀_of_isJoinHomotopy`) and the count over the eight top cells
(`ncard_joinZeros_eq`, `odd_ncard_cell₀`) give the conclusion.
-/

noncomputable section

open Set Module

namespace TopComb.Dihedral

variable {n m e : ℕ}

/-- The walls of `θ₀` lie in `joinSkeleton n`. -/
theorem mem_joinSkeleton_of_walls₀ {z : Amb n} (hz : jn z = 1) (hw : z ∈ walls₀ n) :
    z ∈ joinSkeleton n :=
  ⟨hz, by rcases hw with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> ring⟩

/-- If the joined map has no zeros on `joinSkeleton n`, the map has no zeros on the diagonal
`x₁ = x₀`: the point `(x, x)/√2` of the join lies in `joinSkeleton n`. -/
theorem notMem_zeroSet_of_joinSkeleton {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (hsum : ∀ x l, ∑ β, F x l β = 0)
    (hskel : ∀ z ∈ joinSkeleton n, joinMap F G z ≠ 0) (x : Pt n) (hx : x 1 = x 0) :
    x ∉ zeroSet F G := by
  intro hxz
  set s : ℝ := (√2)⁻¹
  have hs : 0 < s := by positivity
  have hs2 : s ^ 2 = 1 / 2 := by simp [s, inv_pow]
  let z : Amb n := fun i => s • (x i : EuclideanSpace ℝ (Fin (n + 1)))
  have hnp (i : Fin 2) : ‖(x i : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simp
  have hnz (i : Fin 2) : ‖z i‖ = s := by
    simp only [z, norm_smul, Real.norm_of_nonneg hs.le, hnp, mul_one]
  have hz : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 = 1 := by rw [hnz, hnz, hs2]; norm_num
  have hpt : ptOf z = x := by
    ext1 i
    simp only [ptOf, z]
    rw [normalize_smul hs, normalize_of_norm_eq_one]
  have hz0 : joinMap F G z = 0 :=
    (joinMap_eq_zero_iff hsum hz).2 ⟨by rw [hnz, hnz], by rw [hpt]; exact hxz⟩
  refine hskel z ⟨hz, ?_⟩ hz0
  have h10 : z 1 = z 0 := by simp only [z, hx]
  rw [h10]
  ring

/-- **Odd number of free orbits from a join homotopy.** If `2n = 3m + 2e`, `m > 0`, a reference
`(φ, ψ)` satisfies the hypotheses on the cell `θ₀`, and `H` is a join homotopy from its joined map
to the joined map of a `D₄`-map `(F, G)` that has no zeros on `joinSkeleton n`, finitely many
zeros on the join, and is a local homeomorphism on the join at each of them, then the number of
zeros of the joined map of `(F, G)` on the join is an odd multiple of `8`. -/
theorem exists_odd_ncard_joinZeros_of_isJoinHomotopy (hdim : 2 * n = 3 * m + 2 * e)
    (hm : 0 < m) {φ : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ} {ψ : Pt n → Fin 2 → Fin e → ℝ}
    (href : IsReference₀ φ ψ) {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (hFG : IsD4Map F G)
    (hskel : ∀ z ∈ joinSkeleton n, joinMap F G z ≠ 0) (hfin : (joinZeros F G).Finite)
    (hloc : IsLocalHomeomorphOn (fun z : {z : Amb n // jn z = 1} => joinMap F G z)
      {z | joinMap F G z = 0})
    {H : ℝ × Amb n → Tgt m e} (hH : IsJoinHomotopy φ F ψ G H) :
    ∃ k, Odd k ∧ (joinZeros F G).ncard = 8 * k := by
  have hfr : finrank ℝ (Tgt m e) = finrank ℝ (Dom n) := by
    rw [finrank_tgt, finrank_dom]; omega
  let ι : Tgt m e ≃L[ℝ] Dom n := ContinuousLinearEquiv.ofFinrankEq hfr
  have hdeg := odd_degree_cell₀_of_isJoinHomotopy hdim hm href
    (fun z hz hw => hskel z (mem_joinSkeleton_of_walls₀ hz hw)) hH ι
  exact ⟨_, odd_ncard_cell₀ hFG ι hfin hloc hdeg, ncard_joinZeros_eq hFG hfin hskel⟩

/-- **An odd number of free `D₄`-orbits of zeros**, for `s ≥ 2` and every `e`
(Proposition 6.5 of arXiv:2210.15423 for `e = 0`; the sentence after Proposition 6.6 there).
For `m = 2^s`, `c = 3·2^{s−1}` with `s ≥ 2`, let `(F, G)` be a `D₄`-map on `(S^{c+e})²` whose
joined map has no zeros on `joinSkeleton (c + e)`, finitely many zeros on the join, and is a local
homeomorphism on the join at each of them. Then the number of zeros of the joined map on the
join is an odd multiple of `8`. -/
theorem exists_odd_ncard_joinZeros {s m c e : ℕ} (hs : 2 ≤ s) (hm : m = 2 ^ s)
    (hc : c = 3 * 2 ^ (s - 1)) {F : Pt (c + e) → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt (c + e) → Fin 2 → Fin e → ℝ} (hFG : IsD4Map F G)
    (hskel : ∀ z ∈ joinSkeleton (c + e), joinMap F G z ≠ 0) (hfin : (joinZeros F G).Finite)
    (hloc : IsLocalHomeomorphOn (fun z : {z : Amb (c + e) // jn z = 1} => joinMap F G z)
      {z | joinMap F G z = 0}) :
    ∃ k, Odd k ∧ (joinZeros F G).ncard = 8 * k := by
  have hs' : s = s - 1 + 1 := by omega
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6, h7⟩ :=
    MassPartition.exists_ref_region₀_odd (m := m) (c := c) e (s - 1) (hs' ▸ hm) hc
  have hdim : 2 * (c + e) = 3 * m + 2 * e := by
    rw [hm, hc, hs', pow_succ, Nat.add_sub_cancel]; ring
  have hm0 : 0 < m := by rw [hm]; positivity
  have hdim' : c + e + 1 < 2 * m + e := by
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
    have e1 : 2 ^ (k + 2 - 1) = 2 * 2 ^ k := by
      rw [show k + 2 - 1 = k + 1 by omega, pow_succ]; ring
    have e2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
    have e3 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [hm, hc, e1, e2]; omega
  obtain ⟨H, hH⟩ := exists_joinHomotopy_unshielded h1 hFG hdim' h3
    (notMem_zeroSet_of_joinSkeleton hFG.sum_eq_zero hskel)
  exact exists_odd_ncard_joinZeros_of_isJoinHomotopy hdim hm0 ⟨h1, h2, h3, h4, h5, h6, h7⟩ hFG
    hskel hfin hloc hH

/-- **An odd number of free `D₄`-orbits of zeros for shielded maps**, for `s ≥ 1` and every `e`:
the conclusion of `exists_odd_ncard_joinZeros` for `m = 2^s`, `c = 3·2^{s−1}` with `s ≥ 1`, when
`F` satisfies the sign condition `IsShielded` on the diagonal. -/
theorem exists_odd_ncard_joinZeros_of_isShielded {s m c e : ℕ} (hs : 1 ≤ s) (hm : m = 2 ^ s)
    (hc : c = 3 * 2 ^ (s - 1)) {F : Pt (c + e) → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt (c + e) → Fin 2 → Fin e → ℝ} (hFG : IsD4Map F G) (hF : IsShielded F)
    (hskel : ∀ z ∈ joinSkeleton (c + e), joinMap F G z ≠ 0) (hfin : (joinZeros F G).Finite)
    (hloc : IsLocalHomeomorphOn (fun z : {z : Amb (c + e) // jn z = 1} => joinMap F G z)
      {z | joinMap F G z = 0}) :
    ∃ k, Odd k ∧ (joinZeros F G).ncard = 8 * k := by
  have hs' : s = s - 1 + 1 := by omega
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6, h7⟩ :=
    MassPartition.exists_ref_region₀_odd (m := m) (c := c) e (s - 1) (hs' ▸ hm) hc
  have hdim : 2 * (c + e) = 3 * m + 2 * e := by
    rw [hm, hc, hs', pow_succ, Nat.add_sub_cancel]; ring
  have hm0 : 0 < m := by rw [hm]; positivity
  exact exists_odd_ncard_joinZeros_of_isJoinHomotopy hdim hm0 ⟨h1, h2, h3, h4, h5, h6, h7⟩ hFG
    hskel hfin hloc (isJoinHomotopy_shielded hm0 h1 hFG h2 hF h3
      (notMem_zeroSet_of_joinSkeleton hFG.sum_eq_zero hskel))

end TopComb.Dihedral
