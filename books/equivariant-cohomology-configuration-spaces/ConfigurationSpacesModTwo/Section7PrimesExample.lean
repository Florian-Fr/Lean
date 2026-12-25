module

public import TopComb.WreathPower.SylowExample

/-!
# Section 7.4: Theorem 7.20 (2) for `m ≥ 3` and every prime number

Theorem 7.20 (2) for a prime number `p` and `m ≤ 2` is `theorem_7_20_2_prime` in
`Section7Primes.lean`. For `m ≥ 3` this file has a nonzero class of degree `2p + 2` that restricts
to zero on both subgroups of the theorem. For `p = 2` see also `theorem_7_20_2_example` in
`Section7Detection.lean`, with a class of degree 3.

The group `𝔖_{p^m}` is the group of permutations of the set `(ℤ/p)^m`. Its Sylow `p`-subgroup
`𝒮_{p^m}` is the group `triangularPerms p m` of the triangular permutations, which change the `k`-th
coordinate by an amount that depends only on the earlier coordinates. It contains the group `E_m` of
the translations and, as the permutations that fix the first coordinate, the product of `p` copies
of `𝒮_{p^{m-1}}`.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.WreathPower TauCeti Equiv
open TopComb.Postnikov (H)
open TopComb.GroupRestriction (coeffRes)
open TopComb.InvariantTheory (translations triangularPerms triangularSylow
  translations_le_triangularPerms)

namespace ConfigurationSpacesModTwo

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

/-- **The case `m ≥ 3` of Theorem 7.20 (2)** for every prime number `p`; the number `m` is written
as `m + 1`. There is a class `x ≠ 0` in `H^{2p+2}(𝒮_{p^m}; 𝔽_p)` that restricts to zero on `E_m` and
on the product of `p` copies of `𝒮_{p^{m-1}}`. The cohomology of `𝒮_{p^m}` is detected by its
elementary abelian `p`-subgroups for all `m`, see `theorem_7_20_2_elementary_prime`. -/
theorem theorem_7_20_2_example_prime (hm : 2 ≤ m) :
    ∃ x : H (classifyingSpace (triangularPerms p (m + 1))) (ModuleCat.of (ZMod p) (ZMod p))
        (2 * p + 2),
      x ≠ 0 ∧ coeffRes _ (Subgroup.inclusion
        (translations_le_triangularPerms (n := p) (m := m + 1))) _ x = 0 ∧
          coeffRes _ (triangularBlockHom p m) _ x = 0 :=
  exists_ne_zero_triangularPerms hm

/-- The group `𝒮_{p^m}` of the triangular permutations is a Sylow `p`-subgroup of `𝔖_{p^m}`. -/
theorem triangularPerms_sylow (p m : ℕ) [Fact p.Prime] :
    ∃ P : Sylow p (Perm (Fin m → ZMod p)), P.toSubgroup = triangularPerms p m :=
  ⟨triangularSylow p m, rfl⟩

omit [Fact p.Prime] in
/-- The inclusion of the product of `p` copies of `𝒮_{p^m}` in `𝒮_{p^{m+1}}`: the permutation `σ_i`
acts on the points with first coordinate `i`. -/
theorem triangularBlockHom_apply (σ : ZMod p → triangularPerms p m) (x : Fin (m + 1) → ZMod p) :
    (triangularBlockHom p m σ : Perm (Fin (m + 1) → ZMod p)) x =
      Fin.cons (x 0) ((σ (x 0) : Perm (Fin m → ZMod p)) (Fin.tail x)) := rfl

end ConfigurationSpacesModTwo
