module

public import TopComb.Index.Dihedral.OddOrbits

/-!
# Proposition 6.5: an odd number of free orbits of zeros

Proposition 6.5 of arXiv:2210.15423 for `m = 2^s`, `c = 3m/2` with `s ≥ 2`
(`proposition_6_5`), and for `s ≥ 1` under the sign condition `TopComb.Dihedral.IsShielded`
(`proposition_6_5_shielded`). A `D₄`-map `(S^c)² → U₂^{⊕m}` is a pair `(f, g)` with
`TopComb.Dihedral.IsD4Map f g` and `g` with values in `(ℝ^0)²`; its join `J(f)` is
`TopComb.Dihedral.joinMap f g` on the join `(S^c)^{*2}`, the unit sphere `jn z = 1` of
`ℝ^{c+1} × ℝ^{c+1}`. The union of the cells of dimension at most `2c` of the `D₄`-CW structure of
Theorem 6.4 is the set `TopComb.Dihedral.joinSkeleton c` of points with `x₀ y₀ (x₀² − y₀²) = 0`.
The proofs are the library's `TopComb.Dihedral.exists_odd_ncard_joinZeros` and
`TopComb.Dihedral.exists_odd_ncard_joinZeros_of_isShielded` for `e = 0`.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Dihedral

namespace TransversalEquipartitions

/-- **Proposition 6.5** of arXiv:2210.15423, for `s ≥ 2`: let `m = 2^s` and `c = 3m/2`, and let
`(f, g)` be a `D₄`-map `(S^c)² → U₂^{⊕m}` whose join `J(f) : (S^c)^{*2} → U₂^{⊕m} ⊕ W₂` is
nonvanishing on the `2c`-skeleton `{x₀ y₀ (x₀² − y₀²) = 0}` (`joinSkeleton c`), has finitely
many zeros (`joinZeros f g`), and is a local homeomorphism at each of its zeros. Then the number
of zeros of `J(f)` is an odd multiple of `8`. -/
theorem proposition_6_5 {s m c : ℕ} (hs : 2 ≤ s) (hm : m = 2 ^ s) (hc : c = 3 * 2 ^ (s - 1))
    {f : Pt c → Fin m → (Fin 2 → ZMod 2) → ℝ} {g : Pt c → Fin 2 → Fin 0 → ℝ}
    (h : IsD4Map f g) (hskel : ∀ z ∈ joinSkeleton c, joinMap f g z ≠ 0)
    (hfin : (joinZeros f g).Finite)
    (hloc : IsLocalHomeomorphOn (fun z : {z : Amb c // jn z = 1} => joinMap f g z)
      {z | joinMap f g z = 0}) :
    ∃ k, Odd k ∧ (joinZeros f g).ncard = 8 * k :=
  exists_odd_ncard_joinZeros (c := c) (e := 0) hs hm hc h hskel hfin hloc

/-- **Proposition 6.5** of arXiv:2210.15423 for shielded maps, for `s ≥ 1`: the conclusion of
`proposition_6_5` when `f` satisfies the sign condition `IsShielded f`: for every `x` and every
`U₂`-component `r` of `f(x, x)`, `r_{(0,0)} + r_{(1,1)} − r_{(0,1)} − r_{(1,0)} ≥ 0`
(`0 ≤ walsh11 r`). -/
theorem proposition_6_5_shielded {s m c : ℕ} (hs : 1 ≤ s) (hm : m = 2 ^ s)
    (hc : c = 3 * 2 ^ (s - 1)) {f : Pt c → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {g : Pt c → Fin 2 → Fin 0 → ℝ} (h : IsD4Map f g) (hf : IsShielded f)
    (hskel : ∀ z ∈ joinSkeleton c, joinMap f g z ≠ 0) (hfin : (joinZeros f g).Finite)
    (hloc : IsLocalHomeomorphOn (fun z : {z : Amb c // jn z = 1} => joinMap f g z)
      {z | joinMap f g z = 0}) :
    ∃ k, Odd k ∧ (joinZeros f g).ncard = 8 * k :=
  exists_odd_ncard_joinZeros_of_isShielded (c := c) (e := 0) hs hm hc h hf hskel hfin hloc

end TransversalEquipartitions
