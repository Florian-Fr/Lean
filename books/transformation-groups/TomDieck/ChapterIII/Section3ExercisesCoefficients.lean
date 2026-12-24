module

public import TopComb.LocalizationFamilies.GeneratorModules

/-!
# Chapter III, Section 3: Exercise (3.15), 4, for further coefficient modules

T. tom Dieck, *Transformation Groups*, III.(3.15), Exercise 4, p. 197, for discrete groups,
`k*_G = H*_G(-; k)` with a commutative ring `k`, and `h*_G = H*_G(-; M)`. The family of the
subgroups `H` such that multiplication by some `s ∈ S` annihilates `h*_G(G/H) = H*(BH; M)` is the
family `𝔉(S)` of (3.2) if `k` is generated as an ideal by the values of the linear forms on `M`, in
particular for every nonzero free module `M`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb

namespace TomDieck

variable {G k : Type} [Group G] [CommRing k]

/-- **Exercise (3.15), 4** (p. 197), `k*_G = H*_G(-; k)` and `h*_G = H*_G(-; M)` for a `k`-module
`M` such that the values `f x` of the linear forms `f : M → k` generate the ideal `k`: the family
defined by `h*_G` is the family `𝔉(S)` of (3.2). -/
theorem exercise_III_3_15_4_generator (M : ModuleCat.{0} k)
    (hM : Ideal.span {a : k | ∃ (f : M →ₗ[k] k) (x : M), f x = a} = ⊤) (S : Set (BorelClass G k)) :
    annihilatorFamily M S = borelFamily k S :=
  annihilatorFamily_eq_borelFamily_of_trace_eq_top M hM S

/-- **Exercise (3.15), 4** (p. 197), `h*_G = H*_G(-; M)` for a nonzero free `k`-module `M` over an
arbitrary commutative ring `k`. -/
theorem exercise_III_3_15_4_free (M : ModuleCat.{0} k) [Module.Free k M] [Nontrivial M]
    (S : Set (BorelClass G k)) : annihilatorFamily M S = borelFamily k S :=
  annihilatorFamily_eq_borelFamily_of_free M S

end TomDieck
