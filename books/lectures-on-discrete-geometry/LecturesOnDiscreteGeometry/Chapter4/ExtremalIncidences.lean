module

public import TopComb.Incidences.MaximumUnitDistances
public import TopComb.Incidences.RichLineIncidences
public import TopComb.OrdinaryPoints.ProjectivePlanes

/-!
# Chapter 4: The largest number of incidences and of unit distances

J. Matoušek, *Lectures on Discrete Geometry*, Sections 4.1, 4.4 and 4.5, pp. 41–44, 50, 60, 64.

Lines are affine subspaces of the plane with a direction of dimension one. The following numbers
are natural numbers:

* `maxIncidences m n` is `I(m, n)`, the largest number of incidences between `m` points and `n`
  lines;
* `maxUnitCircleIncidences m n` is `I₁circ(m, n)`, the largest number of incidences between `m`
  points and `n` unit circles;
* `maxUnitDistances n` is `U(n)`, the largest number of pairs of points at distance one among `n`
  points;
* `minDistances n` is `g(n)`, the least number of different distances between two of `n` points.
-/

public section

open Finset Module Configuration TopComb TopComb.Incidences

namespace LecturesOnDiscreteGeometry

/-! ### Points and lines -/

open scoped Classical in
/-- **The number `I(m, n)`** (p. 41): it is the largest number of pairs `(p, ℓ)` with `p ∈ P`,
`ℓ ∈ L` and `p ∈ ℓ` for a set `P` of `m` points and a set `L` of `n` lines in the plane. -/
theorem page_41_maximum_incidences (m n : ℕ) :
    IsGreatest {k | ∃ (P : Finset (EuclideanSpace ℝ (Fin 2)))
      (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))), #P = m ∧ #L = n ∧
      (∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) ∧ #{q ∈ P ×ˢ L | q.1 ∈ q.2} = k}
      (maxIncidences m n) := by
  refine ⟨exists_card_eq_maxIncidences m n, ?_⟩
  rintro _ ⟨P, L, hP, hL, h, rfl⟩
  exact card_le_maxIncidences hP.le hL.le h

/-- **More points and lines** (p. 41): `I(m, n)` is monotone in `m` and in `n`. -/
theorem page_41_monotone {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') :
    maxIncidences m n ≤ maxIncidences m' n' :=
  maxIncidences_mono hm hn

/-- **The trivial bound** (p. 41): `I(m, n) ≤ m n`, with equality if and only if `m ≤ 1` or
`n ≤ 1`. -/
theorem page_41_trivial_bound (m n : ℕ) : maxIncidences m n ≤ m * n ∧
    (maxIncidences m n = m * n ↔ m ≤ 1 ∨ n ≤ 1) :=
  ⟨maxIncidences_le_mul m n, maxIncidences_eq_mul_iff⟩

/-- **Three points and three lines** (p. 41): `I(3, 3) = 6`. -/
theorem page_41_three_points_three_lines : maxIncidences 3 3 = 6 := maxIncidences_three_three

/-- **Exchange of points and lines** (p. 64): `I(m, n) = I(n, m)`. -/
theorem page_64_symmetry (m n : ℕ) : maxIncidences m n = maxIncidences n m :=
  maxIncidences_comm m n

/-- **Lemma 4.5.1** (p. 64), with explicit constants: `I(m, n) ≤ n √m + m` and
`I(m, n) ≤ m √n + n`. -/
theorem lemma_4_5_1 (m n : ℕ) :
    (maxIncidences m n : ℝ) ≤ n * √m + m ∧ (maxIncidences m n : ℝ) ≤ m * √n + n :=
  ⟨maxIncidences_le_mul_sqrt_add' m n, maxIncidences_le_mul_sqrt_add m n⟩

/-- **Exercise 4.1.6** (p. 50), used on p. 60. Let `P` be a set of `m` points in the plane and let
`k ≥ 2`. There are only finitely many lines that contain at least `k` points of `P`; (a) their
number is at most `256 m² / k³ + 8 m / k`, and (b) they have altogether at most `256 m² / k² + 8 m`
incidences with `P`. -/
theorem exercise_4_1_6 (P : Finset (EuclideanSpace ℝ (Fin 2))) {k : ℕ} (hk : 2 ≤ k)
    {R : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    (hR : R = {ℓ | finrank ℝ ℓ.direction = 1 ∧ k ≤ {x | x ∈ P ∧ x ∈ ℓ}.ncard}) :
    R.Finite ∧ (R.ncard : ℝ) ≤ 256 * (#P : ℝ) ^ 2 / k ^ 3 + 8 * #P / k ∧
      ({q : EuclideanSpace ℝ (Fin 2) × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) |
        q.1 ∈ P ∧ q.2 ∈ R ∧ q.1 ∈ q.2}.ncard : ℝ) ≤ 256 * (#P : ℝ) ^ 2 / k ^ 2 + 8 * #P := by
  subst hR
  exact ⟨finite_richLines P hk, card_richLines_le P hk, ncard_incidences_richLines_le P hk⟩

/-! ### Unit distances and unit circles -/

/-- **The number `U(n)`** (p. 42): it is the largest number of unordered pairs of points at
distance one in a set of `n` points in the plane. -/
theorem page_42_maximum_unit_distances (n : ℕ) :
    IsGreatest {k | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), #P = n ∧
      {z : Sym2 (EuclideanSpace ℝ (Fin 2)) |
        ∃ x ∈ P, ∃ y ∈ P, dist x y = 1 ∧ z = s(x, y)}.ncard = k}
      (maxUnitDistances n) := by
  have h (P : Finset (EuclideanSpace ℝ (Fin 2))) :
      {z : Sym2 (EuclideanSpace ℝ (Fin 2)) | ∃ x ∈ P, ∃ y ∈ P, dist x y = 1 ∧ z = s(x, y)}.ncard =
        #(distPairs P 1) := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext z
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      exact mem_coe.2 (mk_mem_distPairs.2 ⟨hx, hy, hxy⟩)
    · intro hz
      induction z using Sym2.ind with | _ x y => ?_
      obtain ⟨hx, hy, hxy⟩ := mk_mem_distPairs.1 (mem_coe.1 hz)
      exact ⟨x, hx, y, hy, hxy, rfl⟩
  simp_rw [h]
  refine ⟨exists_card_distPairs_eq_maxUnitDistances n, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  exact card_distPairs_le_maxUnitDistances one_pos hP.le

/-- **Small sets** (p. 42): `U(n) = C(n, 2)` for `n ≤ 3`, and `U(4) = 5`. -/
theorem page_42_small_sets :
    (∀ n ≤ 3, maxUnitDistances n = n.choose 2) ∧ maxUnitDistances 4 = 5 :=
  ⟨fun _ hn => maxUnitDistances_eq_choose hn, maxUnitDistances_four⟩

open scoped Classical in
/-- **The number `I₁circ(m, n)`** (p. 42): it is the largest number of pairs `(p, S)` with `p ∈ P`,
`S ∈ 𝒞` and `p ∈ S` for a set `P` of `m` points and a set `𝒞` of `n` circles of radius one in the
plane. -/
theorem page_42_unit_circles (m n : ℕ) :
    IsGreatest {k | ∃ (P : Finset (EuclideanSpace ℝ (Fin 2)))
      (𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2)))), #P = m ∧ #𝒞 = n ∧
      (∀ S ∈ 𝒞, ∃ c, S = Metric.sphere c 1) ∧ #{q ∈ P ×ˢ 𝒞 | q.1 ∈ q.2} = k}
      (maxUnitCircleIncidences m n) := by
  rw [maxUnitCircleIncidences_eq]
  have hinf : {S : Set (EuclideanSpace ℝ (Fin 2)) | ∃ c, S = Metric.sphere c 1}.Infinite :=
    Set.infinite_of_injective_forall_mem injective_unitCircle fun c => ⟨c, rfl⟩
  refine ⟨exists_card_eq_maxIncidencesOf
    (fun (p : EuclideanSpace ℝ (Fin 2)) (S : Set (EuclideanSpace ℝ (Fin 2))) => p ∈ S) m n hinf, ?_⟩
  rintro _ ⟨P, 𝒞, hP, hC, h, rfl⟩
  exact card_le_maxIncidencesOf_of_card_eq
    (fun (p : EuclideanSpace ℝ (Fin 2)) (S : Set (EuclideanSpace ℝ (Fin 2))) => p ∈ S) hP hC h

/-- **Unit distances as incidences** (p. 42): `U(n) ≤ I₁circ(n, n) / 2`. -/
theorem page_42_unit_distances_as_incidences (n : ℕ) :
    (maxUnitDistances n : ℝ) ≤ 1 / 2 * maxUnitCircleIncidences n n := by
  have h : (2 * maxUnitDistances n : ℝ) ≤ maxUnitCircleIncidences n n := by
    exact_mod_cast two_mul_maxUnitDistances_le n
  linarith

/-- **The number `g(n)`** (p. 42): it is the least number of different distances between two
different points of a set of `n` points in the plane. -/
theorem page_42_least_number_of_distances (n : ℕ) :
    IsLeast {k | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), #P = n ∧
      {d : ℝ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ d = dist x y}.ncard = k} (minDistances n) := by
  have h (P : Finset (EuclideanSpace ℝ (Fin 2))) :
      {d : ℝ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ d = dist x y}.ncard = #(distances P) := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext d
    rw [mem_coe, distances, mem_image]
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      exact ⟨(x, y), mem_offDiag.2 ⟨hx, hy, hxy⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, hq, rfl⟩
      obtain ⟨hx, hy, hxy⟩ := mem_offDiag.1 hq
      exact ⟨x, hx, y, hy, hxy, rfl⟩
  simp_rw [h]
  refine ⟨exists_card_distances_eq_minDistances n, ?_⟩
  rintro _ ⟨P, rfl, rfl⟩
  exact minDistances_le P

/-- **Unit distances and different distances** (p. 42): `g(n) ≥ C(n, 2) / U(n)`. -/
theorem page_42_distances_and_unit_distances (n : ℕ) :
    (n.choose 2 : ℝ) / maxUnitDistances n ≤ minDistances n :=
  div_le_of_le_mul₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast choose_two_le_minDistances_mul n)

/-! ### Finite projective planes in the Euclidean plane -/

/-- **Finite projective planes in the plane** (p. 44). If the points of a finite projective plane
are represented by different points of `ℝ²`, and the points of each line of the projective plane lie
on a common straight line, then all points lie on one straight line. In particular the points and
lines of the projective plane cannot be represented by different points and different straight lines
of `ℝ²` such that the incidences are preserved. -/
theorem page_44_projective_planes {𝓟 𝓛 : Type*} [Membership 𝓟 𝓛] [ProjectivePlane 𝓟 𝓛] [Finite 𝓟]
    [Finite 𝓛] {f : 𝓟 → EuclideanSpace ℝ (Fin 2)} (hf : f.Injective) :
    ((∀ l : 𝓛, Collinear ℝ (f '' {p | p ∈ l})) → Collinear ℝ (Set.range f)) ∧
      ¬ ∃ g : 𝓛 → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), g.Injective ∧
        (∀ l, finrank ℝ (g l).direction = 1) ∧ ∀ p l, p ∈ l → f p ∈ g l := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  have hc : Coplanar ℝ (Set.range f) := coplanar_of_fact_finrank_eq_two _
  refine ⟨collinear_range_of_projectivePlane hf hc, ?_⟩
  rintro ⟨g, hg, h1, h2⟩
  exact not_injective_of_projectivePlane hf hc h1 h2 hg

end LecturesOnDiscreteGeometry
