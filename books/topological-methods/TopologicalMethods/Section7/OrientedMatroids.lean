module

public import TopComb.Evasive.Decomposable
public import TopComb.OrientedMatroid.OrderedBases
public import TopComb.OrientedMatroid.Sphere
public import TopComb.OrientedMatroid.SphereArrangement
import TopComb.Smith.Singular

/-!
# Section 7: oriented matroids

A. Björner, *Topological methods*, Section 7, pp. 1834–1839.

An oriented matroid `(E, *, 𝒞)` is an `InvolutionOrientedMatroid E`; its fields are the axioms
(OM1), (OM2), (OM3) of p. 1835. The pair `x̄ = {x, x*}` is `O.pair x`, an element of the type
`O.Pair`; the set `Ā` of the pairs of the elements of `A` is `O.pair '' A`. The underlying matroid
is `O.underlying`, a matroid on `O.Pair`, and the rank is `O.rank`. The assumption of the chapter
that oriented matroids are simple is not made here.

The theorem of Folkman and Lawrence (Theorem 7.1) is given here for a part of (ii).
-/

public section

open TopComb Set Metric

namespace TopologicalMethods

variable {E : Type*} [Finite E] (O : InvolutionOrientedMatroid E)

/-- **Section 7, the underlying matroid** (p. 1835): the sets `C̄`, for `C` a circuit of an oriented
matroid, are the circuits of exactly one matroid on the set of the pairs `{x, x*}`. -/
theorem section_7_underlying_matroid :
    ∃! M : Matroid O.Pair, M.E = univ ∧ ∀ S, M.IsCircuit S ↔ ∃ C ∈ O.circuits, O.pair '' C = S := by
  refine ⟨O.underlying, ⟨O.ground_underlying, fun _ => O.isCircuit_underlying_iff⟩, ?_⟩
  rintro M ⟨h1, h2⟩
  exact Matroid.ext_isCircuit (h1.trans O.ground_underlying.symm) fun S _ =>
    (h2 S).trans O.isCircuit_underlying_iff.symm

/-- **Theorem 7.1 (ii), a case** (p. 1836; J. Folkman and J. Lawrence, 1978): representation of an
oriented matroid of rank `d ≥ 1` by hemispheres. There are closed subsets `H x` of the sphere
`S^{d-1}`, for `x ∈ E`, such that the following holds, where `S_A` is the intersection of the sets
`H x ∩ H x*` for `x ∈ A`.

* `H x ∪ H x*` is the sphere `S^{d-1}`.
* `S_A` is homeomorphic to the unit sphere of `ℝ^{d - rk Ā}`. In particular `S_E` is empty: the
  arrangement is essential.
* Either `S_A ⊆ H x ∩ H x*`, or `S_A ∩ H x` and `S_A ∩ H x*` are homeomorphic to the unit ball of
  `ℝ^{d - rk Ā - 1}` and `S_A ∩ H x ∩ H x*` is homeomorphic to its boundary sphere.
* The circuits are the minimal sets `A ⊆ E` with `A ∩ A* = ∅` such that the sets `H x`, `x ∈ A`,
  cover the sphere `S^{d-1}`.

The arrangements of the chapter have one more property that is not part of this statement: the pair
of `S_A` and `S_A ∩ H x ∩ H x*` is homeomorphic to the pair of a sphere and an equator. -/
theorem theorem_7_1_ii_case {d : ℕ} (hd : d ≠ 0) (hO : O.rank = d) :
    ∃ H : E → Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      (∀ x, IsClosed (H x)) ∧ (∀ x, H x ∪ H (O.star x) = univ) ∧
      (∀ A : Set E, Nonempty ((⋂ x ∈ A, H x ∩ H (O.star x) : Set _) ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin (d - O.toOrientedMatroid.rk (O.pair '' A)))) 1)) ∧
      (⋂ x, H x ∩ H (O.star x)) = ∅ ∧
      (∀ (A : Set E) (x : E), (⋂ y ∈ A, H y ∩ H (O.star y)) ⊆ H x ∩ H (O.star x) ∨
        Nonempty (((⋂ y ∈ A, H y ∩ H (O.star y)) ∩ H x : Set _) ≃ₜ
          closedBall (0 : EuclideanSpace ℝ
            (Fin (d - O.toOrientedMatroid.rk (O.pair '' A) - 1))) 1) ∧
        Nonempty (((⋂ y ∈ A, H y ∩ H (O.star y)) ∩ H (O.star x) : Set _) ≃ₜ
          closedBall (0 : EuclideanSpace ℝ
            (Fin (d - O.toOrientedMatroid.rk (O.pair '' A) - 1))) 1) ∧
        Nonempty (((⋂ y ∈ A, H y ∩ H (O.star y)) ∩ (H x ∩ H (O.star x)) : Set _) ≃ₜ
          sphere (0 : EuclideanSpace ℝ
            (Fin (d - O.toOrientedMatroid.rk (O.pair '' A) - 1))) 1)) ∧
      ∀ C : Set E,
        C ∈ O.circuits ↔ Minimal (fun A => A ∩ O.star '' A = ∅ ∧ ⋃ x ∈ A, H x = univ) C := by
  subst hO
  obtain ⟨H, h1, h2, h3, h4, h5, h6⟩ := O.exists_hemispheres
  refine ⟨H, h1, h2, h3, ?_, fun A x => ?_, h6 hd⟩
  · obtain ⟨e⟩ := h3 univ
    have h7 : O.toOrientedMatroid.rk (O.pair '' univ) = O.rank := by
      rw [image_univ, O.pair_surjective.range_eq, OrientedMatroid.rk_univ]
      rfl
    rw [h7, Nat.sub_self] at e
    refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
    have h8 := (e ⟨p, by simpa using hp⟩).2
    rw [Subsingleton.elim (e _).1 0, mem_sphere, dist_self] at h8
    exact zero_ne_one h8
  · by_cases hx : O.pair x ∈ O.underlying.closure (O.pair '' A)
    · exact Or.inl (subset_inter ((h5 A x).2 hx) ((h5 A _).2 (by rwa [O.pair_star])))
    · refine Or.inr ⟨h4 A x hx, h4 A _ (by rwa [O.pair_star]), ?_⟩
      have h7 : O.toOrientedMatroid.rk (O.pair '' insert x A) =
          O.toOrientedMatroid.rk (O.pair '' A) + 1 := by
        have h9 := O.underlying.eRk_insert_eq_add_one ⟨mem_univ _, hx⟩
        rw [← image_insert_eq] at h9
        have h10 := O.toOrientedMatroid.coe_rk (O.pair '' insert x A)
        rw [show O.toOrientedMatroid.toMatroid = O.underlying from rfl, h9,
          show O.underlying = O.toOrientedMatroid.toMatroid from rfl,
          ← O.toOrientedMatroid.coe_rk] at h10
        exact_mod_cast h10
      have h8 := h3 (insert x A)
      rw [biInter_insert, inter_comm, h7, ← Nat.sub_sub] at h8
      exact h8

/-- **Section 7, the sphere of an oriented matroid** (p. 1837; J. Edmonds and A. Mandel, 1978;
J. Lawrence, 1984). Let the rank of the oriented matroid be `d + 1`. The order complex of the poset
of the cells, that is, of the nonzero covectors, is a sphere of dimension `d`. It is shellable, and
it is constructible. -/
theorem section_7_shellable {d : ℕ} (hO : O.rank = d + 1) :
    Nonempty ((TauCeti.AbstractSimplicialComplex.orderComplex
      O.toOrientedMatroid.Cell).Realization ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧
    (TauCeti.AbstractSimplicialComplex.orderComplex O.toOrientedMatroid.Cell).IsShellable d ∧
    IsConstructible (TauCeti.AbstractSimplicialComplex.orderComplex
      O.toOrientedMatroid.Cell).toPreAbstractSimplicialComplex (d + 1) := by
  classical
  obtain ⟨e⟩ := O.toOrientedMatroid.nonempty_homeomorph_sphere hO
  have h := O.toOrientedMatroid.isShellable_orderComplex_cell hO
  refine ⟨⟨e⟩, h, IsShellable.isConstructible
    ((AbstractSimplicialComplex.isShellable_def _ d).1 h) fun h0 => ?_⟩
  obtain ⟨p⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin (d + 1))))
    (r := 1)).2 zero_le_one |>.coe_sort
  obtain ⟨c⟩ : Nonempty O.toOrientedMatroid.Cell := by
    by_contra h1
    rw [not_nonempty_iff] at h1
    exact (TopComb.Smith.isEmpty_realization _).false (e.symm p)
  have h2 : ({c} : Finset O.toOrientedMatroid.Cell) ∈
      (TauCeti.AbstractSimplicialComplex.orderComplex
        O.toOrientedMatroid.Cell).toPreAbstractSimplicialComplex :=
    TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff.2 ⟨by simp, by simp⟩
  rw [h0] at h2
  exact h2

/-- **Section 7, the circuits of two ordered bases** (p. 1838, in 7.5′). Let `x₁ ⋯ x_{r-1} y` and
`x₁ ⋯ x_{r-1} z` be ordered bases of an oriented matroid with `ȳ ≠ z̄`. There is a circuit `C` with
`{ȳ, z̄} ⊆ C̄ ⊆ {x̄₁, …, x̄_{r-1}, ȳ, z̄}`, and `C` and `C*` are the only such circuits. Here the
bases are `β` and `β'`, and `y = β j` and `z = β' j`. -/
theorem section_7_exchange_circuits {r : ℕ} {β β' : Fin r → E} (hβ : O.IsOrderedBasis β)
    (hβ' : O.IsOrderedBasis β') {j : Fin r} (h : ∀ i, i ≠ j → β i = β' i)
    (hne : O.pair (β j) ≠ O.pair (β' j)) :
    ∃ C, ∀ D, (D ∈ O.circuits ∧ {O.pair (β j), O.pair (β' j)} ⊆ O.pair '' D ∧
      O.pair '' D ⊆ insert (O.pair (β' j)) (range (O.pair ∘ β))) ↔ D = C ∨ D = O.star '' C := by
  classical
  have hx := O.isOrderedBasis_iff.1 hβ
  have hx' := O.isOrderedBasis_iff.1 hβ'
  rw [← InvolutionOrientedMatroid.update_pair h] at hx'
  obtain ⟨X, hX, h1, h2, h3⟩ := hx.exists_circuit hx' hne.symm
  have h4 : O.toSet X ∈ O.circuits ∧ {O.pair (β j), O.pair (β' j)} ⊆ O.pair '' O.toSet X ∧
      O.pair '' O.toSet X ⊆ insert (O.pair (β' j)) (range (O.pair ∘ β)) := by
    refine ⟨O.mem_circuits_toOrientedMatroid.1 hX, ?_, ?_⟩
    · rw [O.pair_image_toSet]
      rintro _ (rfl | rfl)
      exacts [h2, h1]
    · rwa [O.pair_image_toSet]
  refine ⟨O.toSet X, fun D => ⟨?_, ?_⟩⟩
  · rintro ⟨hD, -, h5⟩
    obtain ⟨Y, hY, rfl⟩ := O.exists_signedCircuit hD
    rw [O.pair_image_toSet] at h5
    rcases hx.circuit_unique hX (O.mem_circuits_toOrientedMatroid.2 hY) h3 h5 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (O.toSet_neg _)
  · rintro (rfl | rfl)
    · exact h4
    · exact ⟨O.star_mem _ h4.1, by rw [O.pair_image_star]; exact h4.2⟩

open Classical in
/-- **Theorem 7.6** (p. 1838; M. Las Vergnas, 1978). Let `β₀` be an ordered basis of an oriented
matroid of rank `r`. There is exactly one function `δ` with the values `1` and `-1` on the ordered
bases with `δ β₀ = 1` that satisfies the following rules.

* (7.4) If `β'` is the permutation `β ∘ σ` of the elements of `β`, then `δ β = sgn σ · δ β'`.
* (7.5′) If `β = x₁ ⋯ x_{r-1} y` and `β' = x₁ ⋯ x_{r-1} z` with `y ≠ z`, then `δ β = η · δ β'`,
  where `η = 1` if there is a circuit `C` with `{ȳ, z̄} ⊆ C̄ ⊆ {x̄₁, …, x̄_{r-1}, ȳ, z̄}` such that
  one of the elements `y` and `z` is in `C` and the other one in `C*`, and `η = -1` otherwise. -/
theorem theorem_7_6 {r : ℕ} (β₀ : {β : Fin r → E // O.IsOrderedBasis β}) :
    ∃! δ : {β : Fin r → E // O.IsOrderedBasis β} → ℤˣ, δ β₀ = 1 ∧
      (∀ β β' (σ : Equiv.Perm (Fin r)), β'.1 = β.1 ∘ σ → δ β = Equiv.Perm.sign σ * δ β') ∧
      ∀ β β' (j : Fin r), (j : ℕ) + 1 = r → (∀ i, i ≠ j → β.1 i = β'.1 i) → β.1 j ≠ β'.1 j →
        δ β = (if ∃ C ∈ O.circuits, {O.pair (β.1 j), O.pair (β'.1 j)} ⊆ O.pair '' C ∧
          O.pair '' C ⊆ insert (O.pair (β'.1 j)) (range (O.pair ∘ β.1)) ∧
          (β.1 j ∈ C ∧ β'.1 j ∈ O.star '' C ∨ β.1 j ∈ O.star '' C ∧ β'.1 j ∈ C)
          then 1 else -1) * δ β' := by
  obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := O.existsUnique_basisSignature β₀
  exact ⟨δ, ⟨h1, h2.perm, h2.exchange⟩, fun δ' h => h3 δ' ⟨h.1, h.2.1, h.2.2⟩⟩

end TopologicalMethods
