module

public import TopComb.Smith.FreeActions
public import TopComb.Smith.Singular

@[expose] public section

/-!
# Free actions on homology spheres in singular homology

The results of `TopComb.Smith.FreeActions` for a simplicial action of a group `G` on a
finite-dimensional complex `K` (not necessarily regular), with the realized action on `|K|` and
singular homology (Bredon, *Introduction to Compact Transformation Groups*, Section III.8,
pp. 148–149). They pass to a regular model `K'` with a `G`-homeomorphism `|K'| ≅ |K|`
(`Smith.exists_regularModel`): a free action on `|K|` is free on `|K'|`, and the homology of `K'`
is the singular homology of `|K|`.

* `Smith.singular_not_free_of_card_eq_prime_sq` (Theorem III.8.1): a noncyclic group of order
  `p²` cannot act freely on `|K|` if `|K|` is a mod `p` homology `n`-sphere.
* `Smith.singular_isCyclic_of_free` (Theorem III.8.2): if a finite group acts freely on `|K|` and
  `|K|` is an integral homology `n`-sphere (`Smith.IsSingularIntHomologySphere`), then every
  abelian subgroup of `G` is cyclic.
* `Smith.singular_card_le_two_of_free_of_even` (remark on p. 148): for even `n` such a group has
  order at most `2`.
-/

noncomputable section

open CategoryTheory TauCeti AbstractSimplicialComplex

namespace TopComb.Smith

section Definitions

/-- A space is an **integral homology `n`-sphere** in singular homology: `H_i(X; ℤ)` is free of
rank `1` for `i = 0` and `i = n` (of rank `2` in degree `0` if `n = 0`) and vanishes otherwise. -/
def IsSingularIntHomologySphere (X : Type) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ i, Nonempty (singularHomologyModule ℤ X i ≃ₗ[ℤ]
    (Fin ((if i = 0 then 1 else 0) + (if i = n then 1 else 0)) → ℤ))

/-- A complex is an integral homology sphere iff its realization is one in singular homology
(through degreewise isomorphisms). -/
theorem isIntHomologySphere_iff_of_equiv {ι : Type} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {Y : Type} [TopologicalSpace Y]
    (E : ∀ j, (relChainComplex K ⊥ ℤ).homology j ≃ₗ[ℤ] singularHomologyModule ℤ Y j) {n : ℕ} :
    IsIntHomologySphere K n ↔ IsSingularIntHomologySphere Y n :=
  forall_congr' fun i => ⟨fun ⟨f⟩ => ⟨(E i).symm.trans f⟩, fun ⟨f⟩ => ⟨(E i).trans f⟩⟩

end Definitions

section Forms

variable {V : Type} (K : AbstractSimplicialComplex V) {G : Type*} [Group G] [MulAction G V]
  [K.IsSimplicialAction G]

/-- A free action on `|K|` is free on the realization of a regular model. -/
theorem free_of_model {W : Type} [MulAction G W] {K' : AbstractSimplicialComplex W}
    [K'.IsSimplicialAction G] (e : K'.Realization ≃ₜ K.Realization)
    (he : letI := realizationMulAction K G; letI := realizationMulAction K' G;
      ∀ (g : G) x, e (g • x) = g • e x)
    (hfree : letI := realizationMulAction K G;
      ∀ (g : G) (x : K.Realization), g • x = x → g = 1) :
    letI := realizationMulAction K' G; ∀ (g : G) (x : K'.Realization), g • x = x → g = 1 := by
  let _ := realizationMulAction K G
  let _ := realizationMulAction K' G
  intro g x hx
  exact hfree g (e x) ((he g x).symm.trans (congrArg e hx))

/-- **Theorem III.8.1 in singular homology** (Bredon, p. 148): a noncyclic group of order `p²`
(that is, `ℤ_p ⊕ ℤ_p`) acting simplicially on a finite-dimensional complex `K` whose realization
is a mod `p` homology `n`-sphere cannot act freely on `|K|`. -/
theorem singular_not_free_of_card_eq_prime_sq {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p ^ 2)
    (hcyc : ¬ IsCyclic G) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ}
    (hS : IsSingularModHomologySphere p K.Realization n) :
    ¬ (letI := realizationMulAction K G; ∀ (g : G) (x : K.Realization), g • x = x → g = 1) := by
  intro hfree
  obtain ⟨W, _, K', _, e, he, hK'⟩ := exists_regularModel K G
  let _ := orbitLinearOrder G W
  have hS' := (isModHomologySphere_iff_of_equiv K' (homologyEquivOfModel (ZMod p) e)).mpr hS
  exact not_free_realization_of_card_eq_prime_sq hG hcyc K' (hK' hK) hS'
    (free_of_model K e he hfree)

/-- **Theorem III.8.2 in singular homology** (Bredon, p. 149): if a finite group `G` acts
simplicially on a finite-dimensional complex `K` whose realization is an integral homology
`n`-sphere, and freely on `|K|`, then every abelian subgroup of `G` is cyclic. -/
theorem singular_isCyclic_of_free [Finite G] (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ}
    (hS : IsSingularIntHomologySphere K.Realization n)
    (hfree : letI := realizationMulAction K G;
      ∀ (g : G) (x : K.Realization), g • x = x → g = 1)
    (H : Subgroup G) (hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) : IsCyclic H := by
  obtain ⟨W, _, K', _, e, he, hK'⟩ := exists_regularModel K G
  let _ := orbitLinearOrder G W
  have hS' := (isIntHomologySphere_iff_of_equiv K' (homologyEquivOfModel ℤ e)).mpr hS
  exact isCyclic_of_free_realization_of_isIntHomologySphere K' (hK' hK) hS'
    (free_of_model K e he hfree) H hH

/-- **Remark on p. 148 in singular homology** (Bredon, p. 148): a finite group acting
simplicially on a finite-dimensional complex `K` whose realization is an integral homology
`n`-sphere with `n` even, and freely on `|K|`, has order at most `2`. -/
theorem singular_card_le_two_of_free_of_even [Finite G] (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    {n : ℕ} (hn : Even n) (hS : IsSingularIntHomologySphere K.Realization n)
    (hfree : letI := realizationMulAction K G;
      ∀ (g : G) (x : K.Realization), g • x = x → g = 1) : Nat.card G ≤ 2 := by
  obtain ⟨W, _, K', _, e, he, hK'⟩ := exists_regularModel K G
  let _ := orbitLinearOrder G W
  have hS' := (isIntHomologySphere_iff_of_equiv K' (homologyEquivOfModel ℤ e)).mpr hS
  exact card_le_two_of_free_of_isIntHomologySphere K' (hK' hK) hn hS'
    ((free_realization_iff IsRegularAction.conditionA').mp (free_of_model K e he hfree))

end Forms

end TopComb.Smith
