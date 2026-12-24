module

public import TopComb.BurnsideRingLie.PrimeIdeals

/-!
# Elements of the Burnside ring which separate the prime ideals over `p`

Let `G` be a compact Lie group, `p` a prime number or `0`, and `y ∈ A(G)`. The marks `φ_K(y)`,
`K` a closed subgroup, take only finitely many values. By interpolation there are elements
`e, w ∈ A(G)` and integers `n`, `m` which are not divisible by `p`, such that
(`LieBurnsideRing.exists_separating`)

* `φ_K(e) = n` if `p` does not divide `φ_K(y)`, and `φ_K(e) = 0` if `p` divides `φ_K(y)`;
* `e² = n e` and `y w e = m e`.

So `e / n` is an idempotent of `A(G)_(p)`, and `y` is invertible on its image. The elements `e` and
`w` are polynomials in `y` with integral coefficients. For finite groups compare the idempotents of
T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), IV.(10.14).
-/

@[expose] public section

noncomputable section

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- In a commutative ring `y` divides the difference of `∏ a` and `∏ (a - y)`, formed over a finite
set of integers. -/
theorem dvd_prod_sub_prod_sub {R : Type*} [CommRing R] (s : Finset ℤ) (y : R) :
    y ∣ (((∏ a ∈ s, a : ℤ) : R) - ∏ a ∈ s, ((a : R) - y)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    obtain ⟨c, hc⟩ := ih
    refine ⟨a * c + ∏ a ∈ s, ((a : R) - y), ?_⟩
    push_cast at hc ⊢
    linear_combination (a : R) * hc

/-- A product of integers which are not divisible by `p` is not divisible by `p`, if `p` is a prime
number or `0`. -/
theorem not_dvd_prod_int {p : ℕ} (hp : p.Prime ∨ p = 0) {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (h : ∀ i ∈ s, ¬ (p : ℤ) ∣ f i) : ¬ (p : ℤ) ∣ ∏ i ∈ s, f i := by
  rcases hp with hp | rfl
  · rw [Prime.dvd_finsetProd_iff (Nat.prime_iff_prime_int.1 hp)]
    exact fun ⟨i, hi, hd⟩ => h i hi hd
  · simp only [Nat.cast_zero, zero_dvd_iff] at h ⊢
    exact Finset.prod_ne_zero_iff.2 h

namespace LieBurnsideRing

/-- The marks of an element of `A(G)` take only finitely many values. -/
theorem finite_range_mark (y : LieBurnsideRing G) :
    (Set.range fun K : SubgroupSpace G => mark K y).Finite :=
  (LocallyConstant.range_finite y.1).subset (by
    rintro _ ⟨K, rfl⟩
    exact ⟨.mk K, rfl⟩)

/-- **Separation of the prime ideals over `p`.** For `y ∈ A(G)` and `p` a prime number or `0` there
are `e, w ∈ A(G)` and integers `n`, `m`, not divisible by `p`, such that `φ_K(e) = n` if `p` does
not divide `φ_K(y)` and `φ_K(e) = 0` otherwise, `e² = n e`, and `y w e = m e`. -/
theorem exists_separating {p : ℕ} (hp : p.Prime ∨ p = 0) (y : LieBurnsideRing G) :
    ∃ (e w : LieBurnsideRing G) (n m : ℤ), ¬ (p : ℤ) ∣ n ∧ ¬ (p : ℤ) ∣ m ∧
      (∀ K, ¬ (p : ℤ) ∣ mark K y → mark K e = n) ∧ (∀ K, (p : ℤ) ∣ mark K y → mark K e = 0) ∧
        e * e = n * e ∧ y * w * e = m * e := by
  classical
  let s := (finite_range_mark y).toFinset
  let A := s.filter fun v => ¬ (p : ℤ) ∣ v
  let B := s.filter fun v => (p : ℤ) ∣ v
  have hs : ∀ K, mark K y ∈ s := fun K => (finite_range_mark y).mem_toFinset.2 ⟨K, rfl⟩
  let r : ℤ → ℤ := fun v => ∏ b ∈ B, (v - b)
  let z : LieBurnsideRing G := ∏ b ∈ B, (y - (b : LieBurnsideRing G))
  have hz : ∀ K, mark K z = r (mark K y) := fun K => by simp [z, r, map_prod]
  have hr : ∀ v ∈ A, ¬ (p : ℤ) ∣ r v := fun v hv => not_dvd_prod_int hp _ _ fun b hb hd =>
    (Finset.mem_filter.1 hv).2 ((dvd_sub_left (Finset.mem_filter.1 hb).2).1 hd)
  let n : ℤ := ∏ a ∈ A, r a
  let e : LieBurnsideRing G := n - ∏ a ∈ A, ((r a : LieBurnsideRing G) - z)
  have he : ∀ K, mark K e = n - ∏ a ∈ A, (r a - r (mark K y)) := fun K => by
    simp [e, map_prod, hz]
  have h1 : ∀ K, ¬ (p : ℤ) ∣ mark K y → mark K e = n := fun K hK => by
    have h2 : ∏ a ∈ A, (r a - r (mark K y)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_filter.2 ⟨hs K, hK⟩) (sub_self _)
    rw [he, h2, sub_zero]
  have h0 : ∀ K, (p : ℤ) ∣ mark K y → mark K e = 0 := fun K hK => by
    have h2 : r (mark K y) = 0 :=
      Finset.prod_eq_zero (Finset.mem_filter.2 ⟨hs K, hK⟩) (sub_self _)
    simp [he, h2, n]
  obtain ⟨w, hw⟩ := dvd_prod_sub_prod_sub A y
  refine ⟨e, w, n, ∏ a ∈ A, a, not_dvd_prod_int hp _ _ hr,
    not_dvd_prod_int hp _ _ fun a ha => (Finset.mem_filter.1 ha).2, h1, h0, ?_, ?_⟩
  · refine ext_mark fun K => ?_
    by_cases hK : (p : ℤ) ∣ mark K y
    · simp [h0 K hK]
    · simp [h1 K hK]
  · rw [← hw]
    refine ext_mark fun K => ?_
    by_cases hK : (p : ℤ) ∣ mark K y
    · simp [h0 K hK]
    · have h2 : ∏ a ∈ A, (a - mark K y) = 0 :=
        Finset.prod_eq_zero (Finset.mem_filter.2 ⟨hs K, hK⟩) (sub_self _)
      simp [map_prod, h2]

end LieBurnsideRing

end TopComb
