module

public import Mathlib.Analysis.Convex.Radon
public import TopComb.ColoredTverberg.BaranyLarman
public import TopComb.Index.Crosspolytope
public import TopComb.Tverberg.AffineColored
public import TopComb.Tverberg.Tverberg

/-!
# Section 5: theorems of Tverberg type

A. Björner, *Topological methods*, Section 5, p. 1829.

The space `ℝ^d` is `EuclideanSpace ℝ (Fin d)`, and the simplex `Δ^N` is the set `Simplex N` of the
points of `ℝ^{N+1}` with nonnegative coordinates of sum `1`; these are the barycentric coordinates.
A face of `Δ^N` is given by a set `σ` of vertices: it consists of the points `x` with `x.1 v = 0`
for all `v ∉ σ`.
-/

public section

open TopComb Finset Metric

namespace TopologicalMethods

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- **Section 5, the theorem of Radon** (p. 1829): any `d + 2` points in `ℝ^d` can be split into two
nonempty blocks whose convex hulls have a common point. The points are given as a family, so
that equal points are allowed. -/
theorem section_5_radon {d : ℕ} (x : Fin (d + 2) → E d) :
    ∃ I : Set (Fin (d + 2)), I.Nonempty ∧ Iᶜ.Nonempty ∧
      (convexHull ℝ (x '' I) ∩ convexHull ℝ (x '' Iᶜ)).Nonempty := by
  have h : ¬AffineIndependent ℝ x := fun h => by
    have := h.card_le_finrank_succ
    rw [Fintype.card_fin] at this
    have h2 := (vectorSpan ℝ (Set.range x)).finrank_le
    rw [finrank_euclideanSpace_fin] at h2
    omega
  obtain ⟨I, y, h1, h2⟩ := Convex.radon_partition h
  refine ⟨I, ?_, ?_, y, h1, h2⟩
  · by_contra h
    rw [Set.not_nonempty_iff_eq_empty.1 h, Set.image_empty, convexHull_empty] at h1
    exact h1
  · by_contra h
    rw [Set.not_nonempty_iff_eq_empty.1 h, Set.image_empty, convexHull_empty] at h2
    exact h2

/-- **Section 5, the theorem of Tverberg** (p. 1829; H. Tverberg): for `p ≥ 2`, any set of
`(p - 1)(d + 1) + 1` points in `ℝ^d` can be partitioned into `p` nonempty blocks whose convex hulls
have a common point. -/
theorem section_5_tverberg {p d : ℕ} (hp : 2 ≤ p) (X : Finset (E d))
    (hX : X.card = (p - 1) * (d + 1) + 1) :
    ∃ B : Fin p → Set (E d), (⋃ i, B i) = X ∧ (∀ i, (B i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ (⋂ i, convexHull ℝ (B i)).Nonempty := by
  obtain ⟨B, h1, h2, y, hy⟩ := exists_tverberg_partition_finset (by omega) X hX.ge
  exact ⟨B, h1, fun i => convexHull_nonempty_iff.1 ⟨y, Set.mem_iInter.1 hy i⟩, h2, y, hy⟩

/-- **Section 5, the map of Bajmóczy and Bárány** (p. 1829; E. G. Bajmóczy, I. Bárány): there is a
continuous map `g : S^d → Δ^{d+1}` such that `g(x)` and `g(-x)` have disjoint supports for all
`x`. -/
theorem section_5_bajmoczy_barany (d : ℕ) :
    ∃ g : C(sphere (0 : E (d + 1)) 1, Simplex (d + 1)),
      ∀ x v, (g x).1 v = 0 ∨ (g (-x)).1 v = 0 := by
  refine ⟨⟨fun x => ⟨(boundarySphereMap d x).1, ?_⟩, ?_⟩, fun x v => ?_⟩
  · exact ⟨(boundarySphereMap d x).2.1, (boundarySphereMap d x).2.2.1⟩
  · exact (continuous_subtype_val.comp (boundarySphereMap d).continuous).subtype_mk _
  · by_contra! h
    exact disjoint_left.1 (boundarySphereMap_disjoint d x) (mem_filter.2 ⟨mem_univ v, h.1⟩)
      (mem_filter.2 ⟨mem_univ v, h.2⟩)

/-- **Section 5, the topological Tverberg theorem for prime powers** (p. 1829): the theorem
`section_5_topological_tverberg` holds for every power `p` of a prime. The chapter states it for
primes; this case is due to M. Özaydin and A. Yu. Volovikov. -/
theorem section_5_topological_tverberg_prime_pow {p d N : ℕ} (hp : IsPrimePow p)
    (hN : N = (p - 1) * (d + 1)) (f : C(Simplex N, E d)) :
    ∃ σ : Fin p → Finset (Fin (N + 1)), (∀ i, (σ i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧
      (⋂ i, f '' {x | ∀ v ∉ σ i, x.1 v = 0}).Nonempty := by
  classical
  let F : (Fin (N + 1) → ℝ) → Fin d → ℝ := fun x =>
    if h : x ∈ Simplex N then (f ⟨x, h⟩).ofLp else 0
  have hF : ∀ x : Simplex N, F x.1 = (f x).ofLp := fun x => dite_eq_left x.2
  have hc : ContinuousOn F (Simplex N) := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have : Continuous fun x : Simplex N => (f x).ofLp :=
      (PiLp.continuous_ofLp 2 _).comp f.continuous
    exact this.congr fun x => (hF x).symm
  obtain ⟨σ, h1, h2, y, hy⟩ := topological_tverberg' hp hN F hc
  refine ⟨σ, h1, h2, WithLp.toLp 2 y, Set.mem_iInter.2 fun i => ?_⟩
  obtain ⟨x, hx, hxy⟩ := hy i
  refine ⟨⟨x, hx.1⟩, fun v hv => ?_, ?_⟩
  · by_contra h
    exact hv (hx.2 (mem_filter.2 ⟨mem_univ v, h⟩))
  · rw [hF ⟨x, hx.1⟩] at hxy
    exact (WithLp.toLp_ofLp 2 (f ⟨x, hx.1⟩)).symm.trans (congrArg (WithLp.toLp 2) hxy)

/-- **Section 5, the topological Tverberg theorem** (p. 1829; I. Bárány, S. B. Shlosman,
A. Szűcs): let `f : Δ^N → ℝ^d` be a continuous map, where `N = (p - 1)(d + 1)` and `p` is prime.
Then there are `p` pairwise disjoint faces `σ₁, …, σ_p` of `Δ^N` such that
`f(σ₁) ∩ ⋯ ∩ f(σ_p) ≠ ∅`. -/
theorem section_5_topological_tverberg {p d N : ℕ} (hp : p.Prime) (hN : N = (p - 1) * (d + 1))
    (f : C(Simplex N, E d)) :
    ∃ σ : Fin p → Finset (Fin (N + 1)), (∀ i, (σ i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧
      (⋂ i, f '' {x | ∀ v ∉ σ i, x.1 v = 0}).Nonempty :=
  section_5_topological_tverberg_prime_pow hp.isPrimePow hN f

/-- **Section 5, the topological theorem of Radon** (p. 1829): every continuous map
`f : Δ^{d+1} → ℝ^d` maps some two points with disjoint supports to the same point. -/
theorem section_5_topological_radon {d : ℕ} (f : C(Simplex (d + 1), E d)) :
    ∃ x y, (∀ v, x.1 v = 0 ∨ y.1 v = 0) ∧ f x = f y := by
  obtain ⟨σ, -, h, z, hz⟩ := section_5_topological_tverberg (d := d) Nat.prime_two (by omega) f
  obtain ⟨x, hx, hxz⟩ := Set.mem_iInter.1 hz 0
  obtain ⟨y, hy, hyz⟩ := Set.mem_iInter.1 hz 1
  refine ⟨x, y, fun v => ?_, hxz.trans hyz.symm⟩
  by_cases hv : v ∈ σ 0
  · exact Or.inr (hy v (disjoint_left.1 (h 0 1 (by decide)) hv))
  · exact Or.inl (hx v hv)

/-- **Theorem 5.3** (p. 1829; R. T. Živaljević, S. T. Vrećica): let `A₁, …, A_{d+1}` be pairwise
disjoint sets of points in `ℝ^d` with at least `4n - 1` points each. Then there are `n` pairwise
disjoint subsets `B₁, …, B_n` of the union, each with `d + 1` points, such that `|A_i ∩ B_j| = 1`
for all `i`, `j` and the convex hulls of `B₁, …, B_n` have a common point. -/
theorem theorem_5_3 {n d : ℕ} (A : Fin (d + 1) → Finset (E d))
    (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hcard : ∀ i, 4 * n - 1 ≤ (A i).card) :
    ∃ B : Fin n → Finset (E d), (∀ j, B j ⊆ univ.biUnion A) ∧ (∀ j, (B j).card = d + 1) ∧
      (∀ j j', j ≠ j' → Disjoint (B j) (B j')) ∧ (∀ i j, (A i ∩ B j).card = 1) ∧
      (⋂ j, convexHull ℝ (B j : Set (E d))).Nonempty := by
  classical
  -- the cardinality follows from the other properties
  suffices h : ∃ B : Fin n → Finset (E d), (∀ j, B j ⊆ univ.biUnion A) ∧
      (∀ j j', j ≠ j' → Disjoint (B j) (B j')) ∧ (∀ j i, (B j ∩ A i).card = 1) ∧
      (⋂ j, convexHull ℝ (B j : Set (E d))).Nonempty by
    obtain ⟨B, h1, h2, h3, h4⟩ := h
    refine ⟨B, h1, fun j => ?_, h2, fun i j => by rw [inter_comm, h3], h4⟩
    rw [← inter_eq_left.2 (h1 j), inter_biUnion, card_biUnion fun i _ i' _ hii =>
      (hA i i' hii).mono inter_subset_right inter_subset_right]
    simp [h3]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, 0, by simp⟩
    · -- a subfamily of the case of two sets
      obtain ⟨B, h1, -, h3, y, hy⟩ := colored_tverberg_affine (r := 2) le_rfl A hA
        fun j => by have := hcard j; omega
      exact ⟨fun _ => B 0, fun _ => h1 0, fun j j' h => (h (Subsingleton.elim _ _)).elim,
        fun _ => h3 0, y, Set.mem_iInter.2 fun _ => Set.mem_iInter.1 hy 0⟩
  · exact colored_tverberg_affine hn A hA fun j => by have := hcard j; omega

/-- **Section 5, the conjecture of Bárány and Larman for `n = 2`** (p. 1829; L. Lovász): in Theorem
5.3 for `n = 2` it is sufficient that each of the sets `A₁, …, A_{d+1}` has at least two points. -/
theorem section_5_barany_larman_two {d : ℕ} (A : Fin (d + 1) → Finset (E d))
    (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hcard : ∀ i, 2 ≤ (A i).card) :
    ∃ B : Fin 2 → Finset (E d), (∀ j, B j ⊆ univ.biUnion A) ∧
      (∀ j j', j ≠ j' → Disjoint (B j) (B j')) ∧ (∀ j i, (B j ∩ A i).card = 1) ∧
      (⋂ j, convexHull ℝ (B j : Set (E d))).Nonempty :=
  exists_rainbow_simplices_of_succ_prime_finset (r := 2) (by norm_num) A hA hcard

/-- **Section 5, the conjecture of Bárány and Larman for `n + 1` prime** (p. 1829): if `n + 1` is a
prime, then it is sufficient in Theorem 5.3 that each of the sets has at least `n` points. The
chapter states the conjecture for all `n` and mentions the cases `d = 2` and `n = 2`; this case is
due to P. V. M. Blagojević, B. Matschke and G. M. Ziegler. -/
theorem section_5_barany_larman_succ_prime {n d : ℕ} (hn : (n + 1).Prime)
    (A : Fin (d + 1) → Finset (E d)) (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hcard : ∀ i, n ≤ (A i).card) :
    ∃ B : Fin n → Finset (E d), (∀ j, B j ⊆ univ.biUnion A) ∧
      (∀ j j', j ≠ j' → Disjoint (B j) (B j')) ∧ (∀ j i, (B j ∩ A i).card = 1) ∧
      (⋂ j, convexHull ℝ (B j : Set (E d))).Nonempty :=
  exists_rainbow_simplices_of_succ_prime_finset hn A hA hcard

/-- **Section 5, the conjecture of Bárány and Larman for `d = 1`** (p. 1829): on the line it is
sufficient in Theorem 5.3 that each of the two sets has at least `n` points. -/
theorem section_5_barany_larman_line {n : ℕ} (A : Fin 2 → Finset (E 1))
    (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hcard : ∀ i, n ≤ (A i).card) :
    ∃ B : Fin n → Finset (E 1), (∀ j, B j ⊆ univ.biUnion A) ∧
      (∀ j j', j ≠ j' → Disjoint (B j) (B j')) ∧ (∀ j i, (B j ∩ A i).card = 1) ∧
      (⋂ j, convexHull ℝ (B j : Set (E 1))).Nonempty :=
  exists_rainbow_simplices_line_finset A hA hcard

end TopologicalMethods
