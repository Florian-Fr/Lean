module

public import TopComb.Smith.SingularFree

/-!
# Chapter III, Section 8: groups acting freely on homology spheres

Beyond the numbered results: Theorems III.8.1 and III.8.2 and the remark on p. 148 for
finite-dimensional simplicial `G`-complexes `K` (`K.dimension < ⊤`), in simplicial homology for
regular complexes and in the singular homology of the realization `|K|` for simplicial actions.
The book states III.8.1 and III.8.2 for finitistic spaces and Čech cohomology; those forms are not
formalized.

`G` acts on `|K|` by the realized action (`AbstractSimplicialComplex.realizationMulAction`), and
"`G` acts freely" means that `g • x = x` for a point `x` of `|K|` only if `g = 1`. For a regular
complex this is equivalent to `G` acting freely on the vertices
(`TopComb.Smith.free_realization_iff`). `ℤ_p ⊕ ℤ_p` is `Multiplicative (ZMod p × ZMod p)`.
The simplicial statements compute homology with the canonical orbit-compatible vertex order
(`TopComb.Smith.orbitLinearOrder`); mod `p` homology spheres are
`TopComb.Smith.IsModHomologySphere`, integral homology spheres are
`TopComb.Smith.IsIntHomologySphere` (`H_i(K; ℤ)` free of rank `1` for `i = 0` and `i = n`, zero
otherwise) and, for spaces, `TopComb.Smith.IsSingularModHomologySphere` and
`TopComb.Smith.IsSingularIntHomologySphere`. The singular forms reduce to regular complexes
through the second barycentric subdivision (p. 117), as in Sections 4 and 5. An abelian subgroup
`H` of `G` is a subgroup whose elements commute.

The proof of III.8.1 differs from the book's: it uses the Smith sequences of Section III.3 for
`A ≅ ℤ_p` and for a complementary `B ≅ ℤ_p` acting on `K/A`, their naturality under `K → K/A`,
and Floyd's theorems III.4.1 and III.4.3 (see `TopComb.Smith.FreeActions`). The remark on p. 148
is proved by Euler characteristics (III.4.3) instead of the Lefschetz fixed point theorem, for
finite groups and integral homology spheres.

* Theorem III.8.1 for regular complexes: `theorem_III_8_1_complex`.
* Theorem III.8.2 for regular complexes: `theorem_III_8_2_complex`.
* Theorem III.8.1 in singular homology: `theorem_III_8_1_singular`.
* Theorem III.8.2 in singular homology: `theorem_III_8_2_singular`.
* The remark on p. 148 (even `n`): `remark_III_8_even`.
-/

@[expose] public section

noncomputable section

open TauCeti AbstractSimplicialComplex TopComb TopComb.Smith

namespace CompactTransformationGroups

universe u

section Complexes

variable {V : Type u} (K : AbstractSimplicialComplex V)

/-- **Theorem III.8.1 for regular complexes** (p. 148). The group `ℤ_p ⊕ ℤ_p` cannot act freely
on a finite-dimensional regular complex which is a mod `p` homology `n`-sphere. -/
theorem theorem_III_8_1_complex {p : ℕ} [Fact p.Prime]
    [MulAction (Multiplicative (ZMod p × ZMod p)) V]
    [IsRegularAction K (Multiplicative (ZMod p × ZMod p))] (hK : K.dimension < ⊤) {n : ℕ}
    (hS : letI := orbitLinearOrder (Multiplicative (ZMod p × ZMod p)) V;
      IsModHomologySphere p K n) :
    ¬ (letI := realizationMulAction K (Multiplicative (ZMod p × ZMod p));
      ∀ (g : Multiplicative (ZMod p × ZMod p)) (x : K.Realization), g • x = x → g = 1) := by
  let _ := orbitLinearOrder (Multiplicative (ZMod p × ZMod p)) V
  exact not_free_realization_of_card_eq_prime_sq card_zmod_prod not_isCyclic_zmod_prod K
    (AbstractSimplicialComplex.dimension_lt_top_iff.mp hK) hS

/-- **Theorem III.8.2 for regular complexes** (p. 149). If `G` is a finite group which can act
freely on a finite-dimensional regular complex which is an integral homology `n`-sphere, then
every abelian subgroup of `G` is cyclic. -/
theorem theorem_III_8_2_complex (G : Type*) [Group G] [Finite G] [MulAction G V]
    [IsRegularAction K G] (hK : K.dimension < ⊤) {n : ℕ}
    (hS : letI := orbitLinearOrder G V; IsIntHomologySphere K n)
    (hfree : letI := realizationMulAction K G;
      ∀ (g : G) (x : K.Realization), g • x = x → g = 1)
    (H : Subgroup G) (hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) : IsCyclic H := by
  let _ := orbitLinearOrder G V
  exact isCyclic_of_free_realization_of_isIntHomologySphere K
    (AbstractSimplicialComplex.dimension_lt_top_iff.mp hK) hS hfree H hH

end Complexes

section Singular

variable {V : Type} (K : AbstractSimplicialComplex V)

/-- **Theorem III.8.1 in singular homology** (p. 148). The group `ℤ_p ⊕ ℤ_p`, acting
simplicially on a finite-dimensional complex `K` whose realization is a mod `p` homology
`n`-sphere, cannot act freely on `|K|`. -/
theorem theorem_III_8_1_singular {p : ℕ} [Fact p.Prime]
    [MulAction (Multiplicative (ZMod p × ZMod p)) V]
    [K.IsSimplicialAction (Multiplicative (ZMod p × ZMod p))] (hK : K.dimension < ⊤) {n : ℕ}
    (hS : IsSingularModHomologySphere p K.Realization n) :
    ¬ (letI := realizationMulAction K (Multiplicative (ZMod p × ZMod p));
      ∀ (g : Multiplicative (ZMod p × ZMod p)) (x : K.Realization), g • x = x → g = 1) :=
  singular_not_free_of_card_eq_prime_sq K card_zmod_prod not_isCyclic_zmod_prod
    (AbstractSimplicialComplex.dimension_lt_top_iff.mp hK) hS

/-- **Theorem III.8.2 in singular homology** (p. 149). If a finite group `G` acts simplicially
on a finite-dimensional complex `K` whose realization is an integral homology `n`-sphere, and
`G` acts freely on `|K|`, then every abelian subgroup of `G` is cyclic. -/
theorem theorem_III_8_2_singular (G : Type*) [Group G] [Finite G] [MulAction G V]
    [K.IsSimplicialAction G] (hK : K.dimension < ⊤) {n : ℕ}
    (hS : IsSingularIntHomologySphere K.Realization n)
    (hfree : letI := realizationMulAction K G;
      ∀ (g : G) (x : K.Realization), g • x = x → g = 1)
    (H : Subgroup G) (hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) : IsCyclic H :=
  singular_isCyclic_of_free K (AbstractSimplicialComplex.dimension_lt_top_iff.mp hK) hS hfree H
    hH

/-- **The remark on p. 148 for even `n`** (p. 148). If a finite group `G` acts simplicially on a
finite-dimensional complex `K` whose realization is an integral homology `n`-sphere with `n`
even, and `G` acts freely on `|K|`, then `G` is trivial or of order `2`. -/
theorem remark_III_8_even (G : Type*) [Group G] [Finite G] [MulAction G V]
    [K.IsSimplicialAction G] (hK : K.dimension < ⊤) {n : ℕ} (hn : Even n)
    (hS : IsSingularIntHomologySphere K.Realization n)
    (hfree : letI := realizationMulAction K G;
      ∀ (g : G) (x : K.Realization), g • x = x → g = 1) :
    Nat.card G ≤ 2 :=
  singular_card_le_two_of_free_of_even K (AbstractSimplicialComplex.dimension_lt_top_iff.mp hK)
    hn hS hfree

end Singular

end CompactTransformationGroups
