module

public import TopComb.Algebra.CategoryModules.EIAdmissibleOver

/-!
# Chapter I, Section 11.C. Admissibility over one coefficient ring

T. tom Dieck, *Transformation Groups*, (11.38) and (11.39)(i), pp. 89–90.
Finite generation of the linearized irreducible arrows gives finitely many
orbits at each source. To pass from an arbitrary free module basis to a free
action on the arrows, the proof compares orbit counts with weighted traces
of equivariant matrices. The trace argument works in every characteristic.
-/

@[expose] public section

open TopComb CategoryTheory

universe u

namespace TomDieck

variable (R : Type u) [CommRing R] [Nontrivial R]
  {Γ Λ : Type u} [SmallCategory Γ] [SmallCategory Λ] [IsEICategory Γ] (F : Γ ⥤ Λ)

/-- **Definition I.(11.38)** (pp. 89–90). The formulation using finite support,
finite free irreducible modules and factorization up to isomorphism agrees with
the formulation using finite orbit sets and free actions on the arrows. -/
theorem definition_I_11_38_fixed : KAdmissibleOver R F ↔ KAdmissible F :=
  kAdmissibleOver_iff

/-- **Proposition I.(11.39)(i)** (p. 90). Over one nonzero commutative ring,
preservation of finitely generated free modules detects admissibility, even
for arbitrary linear bases and infinite source automorphism groups. -/
theorem proposition_I_11_39_i_fixed :
    KAdmissible F ↔ PreservesFiniteFreeRestriction R F :=
  kAdmissible_iff_fixed_ring R

/-- **Proposition I.(11.39)(i)** (p. 90), with the same ring in both the
definition of admissibility and the restriction test. -/
theorem proposition_I_11_39_i_module :
    KAdmissibleOver R F ↔ PreservesFiniteFreeRestriction R F :=
  kAdmissibleOver_iff_restriction

end TomDieck
