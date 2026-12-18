module

public import TopComb.Cech.SmithGysinRational

/-!
# Chapter III, Section 10: Lemma III.10.4 and the Smith–Gysin sequences (10.5), (10.6)

Bredon, *Introduction to Compact Transformation Groups*, pp. 160–162, in Čech cohomology. The
circle `T` (`Circle`) acts continuously on a paracompact Hausdorff space `X`; `X* =
MulAction.orbitRel.Quotient Circle X` is the orbit space with the orbit map `π`, and `X^T` is
regarded as the subspace `π(X^T)` of `X*`. `Ȟⁿ(Y, B; M)` is the Čech cohomology
`TopComb.Cech.cohomology PUnit.{1} Y B M n` with coefficients in a module `M` over a commutative
ring `R`; `Ȟⁿ(X^T, A^T; M)` is that of the subspace `X^T` relative to `A ∩ X^T`. The orbit space
`X*` is assumed finitistic (`TopComb.Cech.Finitistic`), so that the Thom isomorphism of the free
part of the action applies.

`M_π = TopComb.Cech.OrbitCyl Circle X` is the mapping cylinder of `π`, `F ⊆ M_π` the mapping
cylinder of `π` restricted to `X^T` (`TopComb.Cech.orbitCylFixed`), `X' = X ∪ F`
(`TopComb.Cech.orbitCylAug`), and `M_A` the part of `M_π` over a closed invariant `A ⊆ X`
(`TopComb.Cech.orbitCylOver`). The action is semifree when `T` acts freely on `X ∖ X^T`.

The maps of the Smith–Gysin sequence are those of the braid of the triple `(M_π, X' ∪ M_A,
F ∪ M_A)` relative to `M_A` (Figure III-3) after the replacements of p. 161 and an isomorphism `ψ`
of Lemma III.10.4 (Figure III-4): `π^*` (`TopComb.Cech.smithGysinPullback`), the restriction to
`X^T` (`TopComb.Cech.smithGysinRestrict`), the connecting map of `(M_π, X' ∪ M_A, M_A)` followed
by `ψ` (`TopComb.Cech.smithGysinBoundary`), `μ^*` (`TopComb.Cech.smithGysinEuler`) and the
connecting map `δ` of `(M_π, F ∪ M_A, M_A)` (`TopComb.Cech.smithGysinFixedConnecting`);
`TopComb.Cech.smithGysinMap₂` and `TopComb.Cech.smithGysinMap₃` are `(∂, restriction)` and
`(a, h) ↦ μ^* a − δ h`. In the semifree case `ψ` is `TopComb.Cech.semifreeThomIso`, the direct
limit over the closed neighbourhoods `N*` of `X^T` of the Thom isomorphisms of the free parts
`π⁻¹(X* ∖ int N*)`; with rational coefficients it is `TopComb.Cech.rationalThomIso`. The absolute
sequence (10.5) is the case `A = ∅`.

* Lemma III.10.4: `lemma_III_10_4` (semifree, any coefficients, relative to `A`) and
  `lemma_III_10_4_rational` (finitely many orbit types, rational coefficients).
* (10.5): `equation_III_10_5` (semifree) and `equation_III_10_5_rational`.
* (10.6): `equation_III_10_6`.
* The remark on p. 162 that `μ^*` is the cup product with the Euler class: `remark_III_10_5`.
-/

@[expose] public section

noncomputable section

open Set MulAction TopComb TopComb.Cech
open scoped Pointwise

namespace CompactTransformationGroups

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X]

/-- **Lemma III.10.4** (p. 160), semifree case. If `T` acts semifreely, then
`Ȟⁱ(M_π, X') ≈ Ȟⁱ⁻²(X*, X^T)` for arbitrary coefficients; here relative to a closed invariant
`A ⊆ X`: `Ȟⁱ⁺²(M_π, X' ∪ M_A; M) ≅ Ȟⁱ(X*, A* ∪ X^T; M)` and `Ȟᵏ(M_π, X' ∪ M_A; M) = 0` for
`k < 2`. -/
theorem lemma_III_10_4
    (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
    (hB : Finitistic (orbitRel.Quotient Circle X)) {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A)
    (hAc : IsClosed A) {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) :
    (∀ i : ℕ, Nonempty (cohomology PUnit.{1} (OrbitCyl Circle X)
        (orbitCylAug Circle X ∪ orbitCylOver Circle X A) M (i + 2) ≅
      cohomology PUnit.{1} (orbitRel.Quotient Circle X)
        (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M i)) ∧
    ∀ k < 2, Subsingleton (cohomology PUnit.{1} (OrbitCyl Circle X)
      (orbitCylAug Circle X ∪ orbitCylOver Circle X A) M k) := by
  have := t2Space_orbitRel_quotient (G := Circle) (X := X)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := X)
  exact ⟨fun i => ⟨semifreeThomIso M hfree hB hA hAc i⟩, fun _ hk =>
    subsingleton_cohomology_orbitCylAug_union M hfree hB hA hAc hk⟩

/-- **Lemma III.10.4** (p. 160), rational case. For a general `T` action with finitely many
orbit types, `Ȟⁱ(M_π, X') ≈ Ȟⁱ⁻²(X*, X^T)` with rational coefficients: for a commutative
`ℚ`-algebra `R` and an `R`-module `M`, `Ȟⁱ⁺²(M_π, X'; M) ≅ Ȟⁱ(X*, X^T; M)` and
`Ȟᵏ(M_π, X'; M) = 0` for `k < 2`. Finitely many orbit types: finitely many isotropy groups. -/
theorem lemma_III_10_4_rational (hfin : (range fun x : X => stabilizer Circle x).Finite)
    (hB : Finitistic (orbitRel.Quotient Circle X)) {R : Type v} [CommRing R] [Algebra ℚ R]
    (M : ModuleCat.{max u v} R) :
    (∀ i : ℕ, Nonempty (cohomology PUnit.{1} (OrbitCyl Circle X) (orbitCylAug Circle X) M (i + 2) ≅
      cohomology PUnit.{1} (orbitRel.Quotient Circle X)
        (orbitMk Circle X '' fixedPoints Circle X) M i)) ∧
    ∀ k < 2,
      Subsingleton (cohomology PUnit.{1} (OrbitCyl Circle X) (orbitCylAug Circle X) M k) := by
  have := t2Space_orbitRel_quotient (G := Circle) (X := X)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := X)
  obtain ⟨N, hN, hH⟩ := exists_stabilizer_le_circleRoots hfin
  have : NeZero N := ⟨hN.ne'⟩
  have h₁ : orbitCylAug Circle X ∪ orbitCylOver Circle X ∅ = orbitCylAug Circle X :=
    orbitCylAug_union_empty.symm
  have h₂ : orbitMk Circle X '' ∅ ∪ orbitMk Circle X '' fixedPoints Circle X =
      orbitMk Circle X '' fixedPoints Circle X := by
    rw [image_empty, empty_union]
  refine ⟨fun i => ?_, fun k hk => ?_⟩
  · rw [← h₁, ← h₂]
    exact ⟨rationalThomIso M N hH hB i⟩
  · rw [← h₁]
    exact subsingleton_cohomology_orbitCylAug_rational M N hH hB hk

/-- **(10.6)** (p. 162), semifree case. For `T` acting semifreely and `A ⊆ X` closed and
invariant, the Smith–Gysin sequence
`0 → Ȟ⁰(X*, A* ∪ X^T) → Ȟ⁰(X, A) → Ȟ⁰(X^T, A^T) → Ȟ¹(X*, A* ∪ X^T) → Ȟ¹(X, A) → ⋯ →
Ȟⁱ(X*, A* ∪ X^T) → Ȟⁱ(X, A) → Ȟⁱ⁻¹(X*, A* ∪ X^T) ⊕ Ȟⁱ(X^T, A^T) → Ȟⁱ⁺¹(X*, A* ∪ X^T) → ⋯`
is exact, with the maps `π^*`, `(∂, restriction)` and `(a, h) ↦ μ^* a − δ h` described above and
`ψ` the isomorphism of Lemma III.10.4. -/
theorem equation_III_10_6
    (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
    (hB : Finitistic (orbitRel.Quotient Circle X)) {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A)
    (hAc : IsClosed A) {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) :
    haveI := t2Space_orbitRel_quotient (G := Circle) (X := X)
    haveI := paracompactSpace_orbitRel_quotient (G := Circle) (X := X)
    Function.Injective (smithGysinPullback M (A := A) 0) ∧
      Function.Exact (smithGysinPullback M (A := A) 0) (smithGysinRestrict M (A := A) 0) ∧
      Function.Exact (smithGysinRestrict M (A := A) 0) (smithGysinFixedConnecting M hA hAc 0) ∧
      Function.Exact (smithGysinFixedConnecting M hA hAc 0) (smithGysinPullback M (A := A) 1) ∧
      ∀ i : ℕ,
        Function.Exact (smithGysinPullback M (A := A) (i + 1))
          (smithGysinMap₂ M hA hAc (semifreeThomIso M hfree hB hA hAc) i) ∧
        Function.Exact (smithGysinMap₂ M hA hAc (semifreeThomIso M hfree hB hA hAc) i)
          (smithGysinMap₃ M hA hAc (semifreeThomIso M hfree hB hA hAc) i) ∧
        Function.Exact (smithGysinMap₃ M hA hAc (semifreeThomIso M hfree hB hA hAc) i)
          (smithGysinPullback M (A := A) (i + 2)) := by
  have := t2Space_orbitRel_quotient (G := Circle) (X := X)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := X)
  have hS₀ := subsingleton_cohomology_orbitCylAug_union M hfree hB hA hAc (k := 0) (by norm_num)
  have hS₁ := subsingleton_cohomology_orbitCylAug_union M hfree hB hA hAc (k := 1) (by norm_num)
  exact ⟨injective_smithGysinPullback_zero M hA hAc hS₀,
    exact_smithGysinPullback_restrict_zero M hA hAc hS₁,
    exact_smithGysinRestrict_fixedConnecting_zero M hA hAc hS₁,
    exact_smithGysinFixedConnecting_pullback_zero M hA hAc hS₁, fun i =>
      ⟨exact_smithGysin₁ M hA hAc _ i, exact_smithGysin₂ M hA hAc _ i,
        exact_smithGysin₃ M hA hAc _ i⟩⟩

/-- **(10.5)** (p. 161), semifree case. For `T` acting semifreely, the Smith–Gysin sequence
`0 → Ȟ⁰(X*, X^T) → Ȟ⁰(X) → Ȟ⁰(X^T) → Ȟ¹(X*, X^T) → Ȟ¹(X) → ⋯ → Ȟⁱ(X*, X^T) → Ȟⁱ(X) →
Ȟⁱ⁻¹(X*, X^T) ⊕ Ȟⁱ(X^T) → Ȟⁱ⁺¹(X*, X^T) → ⋯` is exact for arbitrary coefficients (the case
`A = ∅` of (10.6)). -/
theorem equation_III_10_5
    (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
    (hB : Finitistic (orbitRel.Quotient Circle X)) {R : Type v} [CommRing R]
    (M : ModuleCat.{max u v} R) :
    haveI := t2Space_orbitRel_quotient (G := Circle) (X := X)
    haveI := paracompactSpace_orbitRel_quotient (G := Circle) (X := X)
    Function.Injective (smithGysinPullback M (A := (∅ : Set X)) 0) ∧
      Function.Exact (smithGysinPullback M (A := (∅ : Set X)) 0)
        (smithGysinRestrict M (A := (∅ : Set X)) 0) ∧
      Function.Exact (smithGysinRestrict M (A := (∅ : Set X)) 0)
        (smithGysinFixedConnecting M (A := (∅ : Set X)) smul_empty_subset isClosed_empty 0) ∧
      Function.Exact
        (smithGysinFixedConnecting M (A := (∅ : Set X)) smul_empty_subset isClosed_empty 0)
        (smithGysinPullback M (A := (∅ : Set X)) 1) ∧
      ∀ i : ℕ,
        Function.Exact (smithGysinPullback M (A := (∅ : Set X)) (i + 1))
          (smithGysinMap₂ M smul_empty_subset isClosed_empty
            (semifreeThomIso M hfree hB smul_empty_subset isClosed_empty) i) ∧
        Function.Exact (smithGysinMap₂ M smul_empty_subset isClosed_empty
            (semifreeThomIso M hfree hB smul_empty_subset isClosed_empty) i)
          (smithGysinMap₃ M smul_empty_subset isClosed_empty
            (semifreeThomIso M hfree hB smul_empty_subset isClosed_empty) i) ∧
        Function.Exact (smithGysinMap₃ M smul_empty_subset isClosed_empty
            (semifreeThomIso M hfree hB smul_empty_subset isClosed_empty) i)
          (smithGysinPullback M (A := (∅ : Set X)) (i + 2)) :=
  equation_III_10_6 hfree hB smul_empty_subset isClosed_empty M

/-- **(10.5)** (p. 161), rational case. For finitely many orbit types and coefficients in a
`ℚ`-algebra, the Smith–Gysin sequence
`0 → Ȟ⁰(X*, X^T) → Ȟ⁰(X) → Ȟ⁰(X^T) → Ȟ¹(X*, X^T) → Ȟ¹(X) → ⋯ → Ȟⁱ(X*, X^T) → Ȟⁱ(X) →
Ȟⁱ⁻¹(X*, X^T) ⊕ Ȟⁱ(X^T) → Ȟⁱ⁺¹(X*, X^T) → ⋯` is exact, with `ψ` the rational isomorphism of
Lemma III.10.4 for a cyclic group `μ_N` containing the isotropy groups other than `T`. -/
theorem equation_III_10_5_rational (hfin : (range fun x : X => stabilizer Circle x).Finite)
    (hB : Finitistic (orbitRel.Quotient Circle X)) {R : Type v} [CommRing R] [Algebra ℚ R]
    (M : ModuleCat.{max u v} R) :
    haveI := t2Space_orbitRel_quotient (G := Circle) (X := X)
    haveI := paracompactSpace_orbitRel_quotient (G := Circle) (X := X)
    ∃ (N : ℕ) (_ : NeZero N)
      (hH : ∀ x : X, stabilizer Circle x ≠ ⊤ → stabilizer Circle x ≤ circleRoots N),
      Function.Injective (smithGysinPullback M (A := (∅ : Set X)) 0) ∧
      Function.Exact (smithGysinPullback M (A := (∅ : Set X)) 0)
        (smithGysinRestrict M (A := (∅ : Set X)) 0) ∧
      Function.Exact (smithGysinRestrict M (A := (∅ : Set X)) 0)
        (smithGysinFixedConnecting M (A := (∅ : Set X)) smul_empty_subset isClosed_empty 0) ∧
      Function.Exact
        (smithGysinFixedConnecting M (A := (∅ : Set X)) smul_empty_subset isClosed_empty 0)
        (smithGysinPullback M (A := (∅ : Set X)) 1) ∧
      ∀ i : ℕ,
        Function.Exact (smithGysinPullback M (A := (∅ : Set X)) (i + 1))
          (smithGysinMap₂ M smul_empty_subset isClosed_empty
            (rationalThomIso M N hH hB) i) ∧
        Function.Exact (smithGysinMap₂ M smul_empty_subset isClosed_empty
            (rationalThomIso M N hH hB) i)
          (smithGysinMap₃ M smul_empty_subset isClosed_empty
            (rationalThomIso M N hH hB) i) ∧
        Function.Exact (smithGysinMap₃ M smul_empty_subset isClosed_empty
            (rationalThomIso M N hH hB) i)
          (smithGysinPullback M (A := (∅ : Set X)) (i + 2)) := by
  have := t2Space_orbitRel_quotient (G := Circle) (X := X)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := X)
  obtain ⟨N, hN, hH⟩ := exists_stabilizer_le_circleRoots hfin
  have : NeZero N := ⟨hN.ne'⟩
  have hA : ∀ g : Circle, g • (∅ : Set X) ⊆ ∅ := smul_empty_subset
  have hS₀ := subsingleton_cohomology_orbitCylAug_rational M N hH hB (k := 0) (by norm_num)
  have hS₁ := subsingleton_cohomology_orbitCylAug_rational M N hH hB (k := 1) (by norm_num)
  exact ⟨N, inferInstance, hH, injective_smithGysinPullback_zero M hA isClosed_empty hS₀,
    exact_smithGysinPullback_restrict_zero M hA isClosed_empty hS₁,
    exact_smithGysinRestrict_fixedConnecting_zero M hA isClosed_empty hS₁,
    exact_smithGysinFixedConnecting_pullback_zero M hA isClosed_empty hS₁, fun i =>
      ⟨exact_smithGysin₁ M hA isClosed_empty _ i, exact_smithGysin₂ M hA isClosed_empty _ i,
        exact_smithGysin₃ M hA isClosed_empty _ i⟩⟩

/-- **The remark after (10.5)** (p. 162): the homomorphism `μ^*` is the cup product with an
element, the Euler class, of `Ȟ²(X* ∖ X^T)`. Precisely, in the semifree case: let `N*` be a closed
neighbourhood of `X^T` in `X*`, `B_N = X* ∖ int N*` (the orbit space of the free part
`π⁻¹(B_N)`, `TopComb.Cech.outsideBase N` its inclusion into `X*`), and `e ∈ Ȟ²(B_N; R)` the Euler
class of the free circle space `π⁻¹(B_N)`. If `x ∈ Ȟⁱ(X*, A* ∪ N*; M)` and
`y ∈ Ȟⁱ⁺²(X*, A* ∪ N*; M)` restrict to `B_N` as `x|` and `e ∪ x|`, then `μ^*` sends the
restriction of `x` to `Ȟⁱ(X*, A* ∪ X^T; M)` to the restriction of `y`. Restriction to `B_N` is
bijective on `Ȟ(X*, A* ∪ N*)` (excision), and every class of `Ȟⁱ(X*, A* ∪ X^T)` is a
restriction of a class of some `Ȟⁱ(X*, A* ∪ N*)` (tautness). -/
theorem remark_III_10_5
    (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
    (hB : Finitistic (orbitRel.Quotient Circle X)) {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A)
    (hAc : IsClosed A) {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)
    {N : Set (orbitRel.Quotient Circle X)} (hN : IsClosed N)
    (hFN : orbitMk Circle X '' fixedPoints Circle X ⊆ interior N) (i : ℕ)
    (x : cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' A ∪ N) M i)
    (y : cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' A ∪ N) M (i + 2))
    (hy : (cohomologyMap .rel M (i + 2) (outsideBase N).continuous (punit_equivariant _)
        (subset_rfl : outsideBase N ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆ _)).hom y =
      gysinCup (eulerClass (thomClass R (outsidePart_free hfree hFN)
        (finitistic_outsidePart hB N))) M _ i
        ((cohomologyMap .rel M i (outsideBase N).continuous (punit_equivariant _)
          (subset_rfl : outsideBase N ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆ _)).hom x)) :
    haveI := t2Space_orbitRel_quotient (G := Circle) (X := X)
    haveI := paracompactSpace_orbitRel_quotient (G := Circle) (X := X)
    smithGysinEuler M hA (semifreeThomIso M hfree hB hA hAc) i
        ((restrictMap M i (union_subset_union_right _ (hFN.trans interior_subset))).hom x) =
      (restrictMap M (i + 2) (union_subset_union_right _ (hFN.trans interior_subset))).hom y := by
  have := t2Space_orbitRel_quotient (G := Circle) (X := X)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := X)
  exact smithGysinEuler_restrictMap M hfree hB hA hAc hN hFN i x y hy

end CompactTransformationGroups
