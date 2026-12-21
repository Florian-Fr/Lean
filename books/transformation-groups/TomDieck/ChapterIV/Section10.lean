module

public import TopComb.BurnsideRing.Localization

/-!
# Chapter IV, Section 10: the Burnside ring and localization (finite groups)

T. tom Dieck, *Transformation Groups*, IV §10, p. 288, for a finite group `G` and a prime `p`.
`ℤ(L)` is `TopComb.BurnsideRing.MarkModule L` (`ℤ` as an `A(G)`-module through `φ_L`), `A(H)` as
an `A(G)`-module through the restriction (2.12) is `TopComb.BurnsideRing.ResBurnside H`, and the
localization of a module `M` at a prime ideal `q` is `LocalizedModule q.primeCompl M`.
-/

@[expose] public section

open MulAction TopComb TopComb.BurnsideRing

namespace TomDieck

variable {G : Type*} [Group G] [Finite G]

/-- **IV(10.8)(i)** for finite `G`: `ℤ(L)_{q(K, p)} ≠ 0` if and only if `q(L, p) = q(K, p)`. -/
theorem proposition_IV_10_8_i {p : ℕ} [Fact p.Prime] (K L : Subgroup G) :
    Nontrivial (LocalizedModule (primeIdeal K p).primeCompl (MarkModule L)) ↔
      primeIdeal L p = primeIdeal K p :=
  nontrivial_localizedModule_markModule_iff K L

/-- **IV(10.8)(ii)** for finite `G`: `A(H)_{q(K, p)} ≠ 0` if and only if there is a subgroup
`L ≤ H` with `q(L, p) = q(K, p)`. -/
theorem proposition_IV_10_8_ii {p : ℕ} [Fact p.Prime] (H K : Subgroup G) :
    Nontrivial (LocalizedModule (primeIdeal K p).primeCompl (ResBurnside H)) ↔
      ∃ L : Subgroup G, L ≤ H ∧ primeIdeal L p = primeIdeal K p :=
  nontrivial_localizedModule_resBurnside_iff H K

end TomDieck
