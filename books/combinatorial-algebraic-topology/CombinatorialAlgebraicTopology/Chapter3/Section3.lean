module

public import TopComb.Algebra.PrimaryInvariants
public import TopComb.Trisp.CyclesBoundaries

/-!
# Chapter 3, Section 3: Invariants connected to homology groups

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 3.3, pp. 44–45: Theorem 3.17,
Definition 3.18 and Theorem 3.19.

The `n`-th Betti number of a trisp `S` is `Module.finrank ℤ (S.homologyModule ℤ n)`, the rank of the
homology group. The Euler characteristic of a trisp is `trispEulerChar S.toSSet`.
-/

@[expose] public section

open TopComb TopComb.GluingData Module

open scoped DirectSum

universe u

namespace CombinatorialAlgebraicTopology

/-- **Theorem 3.17** (p. 44), the basis theorem for abelian groups: every finitely generated abelian
group is the direct product of finitely many infinite cyclic groups and finitely many nontrivial
cyclic groups of prime power order. In two such presentations the numbers of the infinite cyclic
groups are equal, and there is a bijection between the finite cyclic groups that preserves the
primes and the exponents. -/
theorem theorem_3_17 (G : Type u) [AddCommGroup G] [AddGroup.FG G] :
    (∃ (n : ℕ) (ι : Type) (_ : Fintype ι) (p e : ι → ℕ), (∀ i, (p i).Prime) ∧ (∀ i, e i ≠ 0) ∧
      Nonempty (G ≃+ (Fin n →₀ ℤ) × ⨁ i, ZMod (p i ^ e i))) ∧
    ∀ (n m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (p e : ι → ℕ) (q f : κ → ℕ),
      (∀ i, (p i).Prime) → (∀ j, (q j).Prime) → (∀ i, e i ≠ 0) → (∀ j, f j ≠ 0) →
      Nonempty (G ≃+ (Fin n →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) →
      Nonempty (G ≃+ (Fin m →₀ ℤ) × ⨁ j, ZMod (q j ^ f j)) →
        n = m ∧ ∃ σ : ι ≃ κ, ∀ i, p i = q (σ i) ∧ e i = f (σ i) :=
  ⟨exists_primary_decomposition G, fun _ _ _ _ _ _ _ _ _ _ hp hq he hf ⟨φ⟩ ⟨ψ⟩ =>
    exists_equiv_of_primary_decompositions hp hq he hf φ ψ⟩

/-- **Betti numbers and torsion coefficients** (p. 44): if a trisp has only finitely many
`n`-simplices, then its integral homology in degree `n` is finitely generated. In every presentation
of this group by Theorem 3.17 the number of the infinite cyclic groups is the rank of the group,
which is the `n`-th Betti number. -/
theorem section_3_3_betti (S : GluingData.{0}) (n : ℕ) [Finite (S.Simplex n)] :
    AddGroup.FG (S.homologyModule ℤ n) ∧
    ∀ (r : ℕ) (ι : Type) [Fintype ι] (p e : ι → ℕ), (∀ i, (p i).Prime) →
      Nonempty (S.homologyModule ℤ n ≃+ (Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) →
        r = finrank ℤ (S.homologyModule ℤ n) := by
  have h : AddCommGroup.toIntModule (S.homologyModule ℤ n) = (S.homologyModule ℤ n).isModule :=
    Subsingleton.elim _ _
  refine ⟨?_, fun r ι _ p e hp ⟨φ⟩ => ?_⟩
  · rw [← Module.Finite.iff_addGroup_fg, h]
    exact Module.Finite.of_surjective _ (S.chainClass_surjective ℤ n)
  · rw [← h]
    exact (finrank_eq_of_primary_decomposition hp φ).symm

private theorem exists_dim_bound (S : GluingData.{u}) [Finite (Σ n, S.Simplex n)] :
    (∀ n, Finite (S.Simplex n)) ∧ ∃ N, ∀ n, N ≤ n → IsEmpty (S.Simplex n) := by
  refine ⟨fun n => Finite.of_injective (fun s => (⟨n, s⟩ : Σ n, S.Simplex n)) fun s t h => by
    simpa using h, ?_⟩
  obtain ⟨N, hN⟩ := (Set.finite_range fun p : Σ n, S.Simplex n => p.1).bddAbove
  exact ⟨N + 1, fun n hn => ⟨fun s => by
    have : n ≤ N := hN ⟨⟨n, s⟩, rfl⟩
    omega⟩⟩

private theorem finsum_eq_sum_range {f : ℕ → ℤ} {N : ℕ} (h : ∀ n, N ≤ n → f n = 0) :
    ∑ᶠ n, f n = ∑ n ∈ Finset.range N, f n :=
  finsum_eq_sum_of_support_subset _ fun n hn => by
    by_contra h'
    exact hn (h n (by simpa using h'))

/-- **Definition 3.18** (p. 45): the Euler characteristic of a trisp with finitely many simplices is
the sum of the signs `(-1) ^ dim σ` over all simplices, which is the alternating sum of the numbers
of the `n`-simplices. The sum over all `n` has only finitely many nonzero terms. -/
theorem definition_3_18 (S : GluingData.{u}) [Finite (Σ n, S.Simplex n)] :
    trispEulerChar S.toSSet = ∑ᶠ σ : Σ n, S.Simplex n, (-1 : ℤ) ^ σ.1 ∧
    trispEulerChar S.toSSet = ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * Nat.card (S.Simplex n) := by
  obtain ⟨hf, N, hN⟩ := exists_dim_bound S
  refine ⟨S.trispEulerChar_eq_finsum, ?_⟩
  rw [S.trispEulerChar_eq_sum hN]
  refine (finsum_eq_sum_range fun n hn => ?_).symm
  have := hN n hn
  rw [Nat.card_of_isEmpty, Nat.cast_zero, mul_zero]

/-- **Theorem 3.19** (p. 45), the Euler–Poincaré formula: the Euler characteristic of a trisp with
finitely many simplices is the alternating sum of its Betti numbers. -/
theorem theorem_3_19 (S : GluingData.{0}) [Finite (Σ n, S.Simplex n)] :
    trispEulerChar S.toSSet = ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * finrank ℤ (S.homologyModule ℤ n) := by
  obtain ⟨hf, N, hN⟩ := exists_dim_bound S
  rw [S.trispEulerChar_eq_sum hN, S.sum_card_simplex_eq_sum_finrank ℤ hN]
  refine (finsum_eq_sum_range fun n hn => ?_).symm
  have := hN n hn
  have := S.subsingleton_homologyModule_of_isEmpty ℤ (n := n)
  rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

/-- **Theorem 3.19** (p. 45), for the ranks of the homology with coefficients in a Noetherian
integral domain, for example in a field. -/
theorem theorem_3_19_ring (S : GluingData.{u}) [Finite (Σ n, S.Simplex n)] (k : Type u)
    [CommRing k] [IsDomain k] [IsNoetherianRing k] :
    trispEulerChar S.toSSet = ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * finrank k (S.homologyModule k n) := by
  obtain ⟨hf, N, hN⟩ := exists_dim_bound S
  rw [S.trispEulerChar_eq_sum hN, S.sum_card_simplex_eq_sum_finrank k hN]
  refine (finsum_eq_sum_range fun n hn => ?_).symm
  have := hN n hn
  have := S.subsingleton_homologyModule_of_isEmpty k (n := n)
  rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

end CombinatorialAlgebraicTopology
