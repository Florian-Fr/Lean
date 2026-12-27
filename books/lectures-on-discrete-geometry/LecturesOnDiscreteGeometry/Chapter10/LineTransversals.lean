module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.LineTransversals.DisjointSegments
public import TopComb.LineTransversals.PQTheorem

/-!
# Chapter 10: Line transversals in the plane

J. Matoušek, *Lectures on Discrete Geometry*, Section 10.6, pp. 259–261.

A line in the plane is an affine subspace whose direction has dimension one. A line meets a set if
they have a common point, and a line transversal of a family of sets is a line that meets all sets
of the family. -/

public section

open Finset Module TopComb TopComb.LineTransversals TopComb.Piercing

namespace LecturesOnDiscreteGeometry

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem finrank_plane : finrank ℝ ℝ² = 2 := finrank_euclideanSpace_fin

private theorem mem_transversals {ℓ : AffineSubspace ℝ ℝ²} {S : Set ℝ²} :
    ℓ ∈ hyperplaneTransversals S ↔ finrank ℝ ℓ.direction = 1 ∧ ((ℓ : Set ℝ²) ∩ S).Nonempty :=
  mem_hyperplaneTransversals_plane finrank_plane

/-- **Theorem 10.6.1** (p. 259), the `(p, q)`-theorem for hyperplane transversals, in the plane. For
every `p ≥ 3` there is a number `C` with the following property. Let `F` be a finite family of
nonempty convex sets in the plane such that among any `p` sets of `F` there are three sets with a
line transversal. Then there are at most `C` lines such that every set of `F` is met by one of
them. -/
theorem theorem_10_6_1_plane {p : ℕ} (hp : 3 ≤ p) : ∃ C : ℕ, ∀ (n : ℕ) (F : Fin n → Set ℝ²),
    (∀ i, Convex ℝ (F i)) → (∀ i, (F i).Nonempty) →
      (∀ s : Finset (Fin n), #s = p → ∃ t ⊆ s, #t = 3 ∧ ∃ ℓ : AffineSubspace ℝ ℝ²,
        finrank ℝ ℓ.direction = 1 ∧ ∀ i ∈ t, ((ℓ : Set ℝ²) ∩ F i).Nonempty) →
      ∃ N : Finset (AffineSubspace ℝ ℝ²), #N ≤ C ∧ (∀ ℓ ∈ N, finrank ℝ ℓ.direction = 1) ∧
        ∀ i, ∃ ℓ ∈ N, ((ℓ : Set ℝ²) ∩ F i).Nonempty := by
  obtain ⟨K, -, h⟩ := exists_lines_of_hasPQProperty
  refine ⟨⌊K * ((2 * p - 1).choose 3 : ℝ) ^ 2⌋₊, fun n F hF hne hpq => ?_⟩
  obtain ⟨N, hN, h1, h2⟩ := h finrank_plane le_rfl hp hF hne fun s hs => by
    obtain ⟨t, hts, ht, ℓ, hℓ, hℓt⟩ := hpq s hs
    exact ⟨t, hts, ht, ℓ, Set.mem_iInter₂.2 fun i hi => mem_transversals.2 ⟨hℓ, hℓt i hi⟩⟩
  exact ⟨N, Nat.le_floor hN, h1, h2⟩

/-- **Lemma 10.6.2** (p. 260), the fractional Helly theorem for line transversals. Let `n ≥ 3`
convex sets in the plane be given such that at least `α C(n, 3)` of the triples of these sets have a
line transversal, `α > 0`. Then at least `β n` of the sets have a common line transversal, where
`β = α / 12`. -/
theorem lemma_10_6_2 {α : ℝ} (hα : 0 < α) : ∃ β : ℝ, β = α / 12 ∧ 0 < β ∧
    ∀ (n : ℕ) (F : Fin n → Set ℝ²), 3 ≤ n → (∀ i, Convex ℝ (F i)) →
      α * n.choose 3 ≤ {s : Finset (Fin n) | #s = 3 ∧ ∃ ℓ : AffineSubspace ℝ ℝ²,
        finrank ℝ ℓ.direction = 1 ∧ ∀ i ∈ s, ((ℓ : Set ℝ²) ∩ F i).Nonempty}.ncard →
      ∃ ℓ : AffineSubspace ℝ ℝ², finrank ℝ ℓ.direction = 1 ∧
        β * n ≤ {i | ((ℓ : Set ℝ²) ∩ F i).Nonempty}.ncard := by
  refine ⟨_, rfl, by positivity, fun n F hn hF h => ?_⟩
  obtain ⟨ℓ, hℓ⟩ := exists_mul_card_le_ncard_transversals finrank_plane hF
    (by simpa using hn) hα <| by
    rw [Fintype.card_fin]
    refine h.trans (Nat.cast_le.2 (Set.ncard_le_ncard ?_ (Set.toFinite _)))
    rintro s ⟨hs, ℓ, hℓ, hℓs⟩
    exact ⟨hs, ℓ, Set.mem_iInter₂.2 fun i hi => mem_transversals.2 ⟨hℓ, hℓs i hi⟩⟩
  rw [Fintype.card_fin] at hℓ
  have hpos : (0 : ℝ) < {i | ℓ ∈ hyperplaneTransversals (F i)}.ncard :=
    lt_of_lt_of_le (mul_pos (by positivity) (Nat.cast_pos.2 (by omega))) hℓ
  obtain ⟨i, hi⟩ := (Set.ncard_pos (Set.toFinite _)).1 (Nat.cast_pos.1 hpos)
  refine ⟨ℓ, (mem_transversals.1 hi).1, hℓ.trans (Nat.cast_le.2 ?_)⟩
  exact Set.ncard_le_ncard (fun i hi => (mem_transversals.1 hi).2) (Set.toFinite _)

/-- **There is no Helly theorem for line transversals** (p. 261; Exercise 5.1.9(c), p. 82). For
every `n ≥ 3` there are `n` pairwise disjoint segments in the plane such that any `n - 1` of them
have a line transversal, but there is no line transversal of all of them. -/
theorem page_261_no_helly {n : ℕ} (hn : 3 ≤ n) : ∃ a b : Fin n → ℝ², (∀ i, a i ≠ b i) ∧
    (∀ i j, i ≠ j → Disjoint (segment ℝ (a i) (b i)) (segment ℝ (a j) (b j))) ∧
      (∀ s : Finset (Fin n), #s = n - 1 → ∃ ℓ : AffineSubspace ℝ ℝ²,
        finrank ℝ ℓ.direction = 1 ∧ ∀ i ∈ s, ((ℓ : Set ℝ²) ∩ segment ℝ (a i) (b i)).Nonempty) ∧
        ¬∃ ℓ : AffineSubspace ℝ ℝ²,
          finrank ℝ ℓ.direction = 1 ∧ ∀ i, ((ℓ : Set ℝ²) ∩ segment ℝ (a i) (b i)).Nonempty := by
  obtain ⟨a, b, h1, h2, h3, h4⟩ := exists_disjoint_segments finrank_plane hn
  refine ⟨a, b, h1, fun i j hij => h2 hij, fun s hs => ?_, fun ⟨ℓ, hℓ, h⟩ =>
    h4 ⟨ℓ, fun i => mem_transversals.2 ⟨hℓ, h i⟩⟩⟩
  obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
    by_contra! hall
    rw [eq_univ_of_forall hall, card_univ, Fintype.card_fin] at hs
    omega
  obtain ⟨j, hj⟩ : s.Nonempty := card_pos.1 (by omega)
  obtain ⟨ℓ, hℓ⟩ := h3 i
  have hne : ∀ k ∈ s, k ≠ i := fun k hk h => hi (h ▸ hk)
  exact ⟨ℓ, (mem_transversals.1 (hℓ j (hne j hj))).1,
    fun k hk => (mem_transversals.1 (hℓ k (hne k hk))).2⟩

/-- **Lemma 10.6.3** (p. 261), a weak epsilon net of lines. There is a constant `K` such that for
all lines `L 1, …, L n` in the plane, repetitions allowed, and for every `r ≥ 1` there is a set `N`
of at most `K r²` lines with the following property: every connected set that meets more than
`n / r` of the lines `L i` meets a line of `N`. -/
theorem lemma_10_6_3 : ∃ K : ℝ, ∀ (n : ℕ) (L : Fin n → AffineSubspace ℝ ℝ²),
    (∀ i, finrank ℝ (L i).direction = 1) → ∀ r : ℝ, 1 ≤ r →
      ∃ N : Finset (AffineSubspace ℝ ℝ²), (#N : ℝ) ≤ K * r ^ 2 ∧
        (∀ ℓ ∈ N, finrank ℝ ℓ.direction = 1) ∧
          ∀ S : Set ℝ², IsConnected S → (n / r : ℝ) < {i | ((L i : Set ℝ²) ∩ S).Nonempty}.ncard →
            ∃ ℓ ∈ N, ((ℓ : Set ℝ²) ∩ S).Nonempty := by
  classical
  obtain ⟨K, -, h⟩ := exists_hyperplaneNet 2
  refine ⟨K, fun n L hL r hr => ?_⟩
  have hne : ∀ i, (L i : Set ℝ²).Nonempty := fun i => by
    rw [AffineSubspace.nonempty_iff_ne_bot]
    intro h0
    have h1 := hL i
    rw [h0, AffineSubspace.direction_bot, finrank_bot] at h1
    exact zero_ne_one h1
  obtain ⟨N, hN, h1, h2⟩ := h finrank_plane L univ
    (fun i _ => ⟨hne i, by rw [hL i]⟩) r (by linarith)
  refine ⟨N, hN, fun ℓ hℓ => by have := h1 ℓ hℓ; omega, fun S hS hlt => ?_⟩
  obtain ⟨ℓ, hℓ, hℓS⟩ := h2 S hS.isPreconnected {i | ((L i : Set ℝ²) ∩ S).Nonempty}
    (subset_univ _) (fun i hi => mem_transversals.2 ⟨hL i, (mem_filter.1 hi).2⟩) (by
      rw [card_univ, Fintype.card_fin, ← Set.ncard_coe_finset]
      simpa using hlt)
  exact ⟨ℓ, hℓ, (mem_transversals.1 hℓS).2⟩

/-- **Transversal numbers for lines** (p. 261): `τ = O((τ*)²)`. There is a constant `K` such that
for every finite family of nonempty convex sets in the plane at most `K (τ*)²` lines are enough to
meet all sets. Here `τ*` is the fractional transversal number of the family of the sets
`{ℓ | ℓ a line that meets F i}`: the least total weight of nonnegative weights on finitely many
lines such that every `F i` is met by lines of total weight at least `1`. -/
theorem page_261_transversal_numbers : ∃ K : ℝ, ∀ (n : ℕ) (F : Fin n → Set ℝ²),
    (∀ i, Convex ℝ (F i)) → (∀ i, (F i).Nonempty) →
      ∃ N : Finset (AffineSubspace ℝ ℝ²),
        (#N : ℝ) ≤ K * fractionalTransversalNumber (fun i => {ℓ : AffineSubspace ℝ ℝ² |
          finrank ℝ ℓ.direction = 1 ∧ ((ℓ : Set ℝ²) ∩ F i).Nonempty}) ^ 2 ∧
        (∀ ℓ ∈ N, finrank ℝ ℓ.direction = 1) ∧ ∀ i, ∃ ℓ ∈ N, ((ℓ : Set ℝ²) ∩ F i).Nonempty := by
  obtain ⟨K, -, h⟩ := exists_hyperplanes_le_fractionalTransversalNumber two_pos
  refine ⟨K, fun n F hF hne => ?_⟩
  obtain ⟨N, hN, h1, h2⟩ := h finrank_plane fun i => (hF i).isConnected (hne i)
  have h3 : (fun i => {ℓ : AffineSubspace ℝ ℝ² |
      finrank ℝ ℓ.direction = 1 ∧ ((ℓ : Set ℝ²) ∩ F i).Nonempty}) =
        fun i => hyperplaneTransversals (F i) :=
    funext fun i => Set.ext fun ℓ => mem_transversals.symm
  rw [h3]
  exact ⟨N, hN, fun ℓ hℓ => by have := h1 ℓ hℓ; omega,
    fun i => (h2 i).imp fun ℓ hℓ => ⟨hℓ.1, hℓ.2.2⟩⟩

end LecturesOnDiscreteGeometry
