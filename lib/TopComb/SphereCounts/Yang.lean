module

public import TopComb.NSWSpheres.Counting
public import TopComb.ShellableCount.Encoding
public import TopComb.SphereCounts.Exponents
public import TopComb.SphereCounts.Facets
public import TopComb.SphereCounts.Topological

/-!
# Asymptotics of the number of shellable spheres

Corollary 1.2 of Y. Yang, arXiv:2305.03186. Both bounds count orbits on a
fixed vertex set. The exponent `⌈D/2⌉` is written `(D+1)/2` with natural division.
-/

@[expose] public section

open TopComb.ShellableCount Filter

namespace TopComb.SphereCounts

/-- Number of combinatorial types of shellable `D`-spheres on `N` vertices. -/
noncomputable def sshell (D N : ℕ) := types N (spheres D N)

/-- The facet encoding and the upper bound theorem give a uniform power bound
for the exponent in the number of vertices. -/
theorem upper (D : ℕ) (hd : 3 ≤ D) :
    ∃ B : ℕ, 0 < B ∧ ∀ N : ℕ, D + 1 ≤ N → sshell D N ≤ 2 ^ (B * N ^ ((D+1)/2)) := by
  obtain ⟨C,hc,h⟩ := encodings D hd
  refine ⟨C * (D+2), by positivity, fun N hn => ?_⟩
  obtain ⟨f,hf⟩ := h ((D+2) * N ^ ((D+1)/2)) N
  rw [mul_assoc]
  exact types_le_of_code f fun K hk L hl => hf K hk (facets hk hn) L hl (facets hl hn)

/-- The independent choices in the modified joins of paths yield this many
types even after allowing all vertex permutations. -/
theorem lower (D : ℕ) (hd : 3 ≤ D) :
    ∃ A : ℕ, 0 < A ∧ ∀ᶠ N : ℕ in atTop, 2 ^ (N ^ ((D+1)/2) / A) ≤ sshell D N := by
  obtain ⟨C,hc,h⟩ := NSWSpheres.count_lower D hd
  refine ⟨2*C, by omega, ?_⟩
  filter_upwards [h, eventually_ge_atTop ((8*C+2)*(2*C))] with N hN hn
  exact types_lower hc (by omega) hn (spheres_finite D N) hN

/-- **Corollary 1.2.** For every fixed `D ≥ 3`, the number of combinatorially
distinct shellable `D`-spheres with `N` vertices is `2^Θ(N^⌈D/2⌉)`. -/
theorem yang (D : ℕ) (hd : 3 ≤ D) :
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ ∀ᶠ N : ℕ in atTop,
      2 ^ (N ^ ((D+1)/2) / A) ≤ sshell D N ∧ sshell D N ≤ 2 ^ (B * N ^ ((D+1)/2)) := by
  obtain ⟨A,ha,hl⟩ := lower D hd
  obtain ⟨B,hb,hu⟩ := upper D hd
  refine ⟨A,B,ha,hb,?_⟩
  filter_upwards [hl, eventually_ge_atTop (D+1)] with N hN hn
  exact ⟨hN,hu N hn⟩

end TopComb.SphereCounts
