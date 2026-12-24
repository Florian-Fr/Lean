module

public import TopComb.Cech.OddSphereProductsSpheres
public import TopComb.Cech.RationalCoefficients

/-!
# Products of odd-dimensional spheres over the rational numbers

The product of round spheres of odd dimensions `n₁, …, n_k` satisfies the property
`Cech.IsOddSphereProduct ℚ` by which `X ∼_ℚ S^{n₁} × ⋯ × S^{n_k}` is expressed
(Bredon, *Introduction to Compact Transformation Groups*, Theorem VII.10.1, p. 422).

* `Cech.hasSphereBasis_of_rank`: over a field `K`, a nonempty space whose cohomology has rank `1` in
  the degrees `0` and `n ≥ 1` and rank `0` otherwise has the basis `1, s` of the cohomology ring;
* `Cech.IsOddSphereProduct.sphere_prod_rat`: the product of `S^m`, `m` odd, with a rational
  cohomology product of odd-dimensional spheres.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Metric Module TensorProduct DirectSum

namespace TopComb.Cech

/-- **The cohomology ring of a cohomology sphere over a field**: if `Ȟ^*(Z; K)` has rank `1` in the
degrees `0` and `n ≥ 1` and is zero in the other degrees, then `1` and a class `s ∈ Ȟⁿ(Z; K)` form a
basis, and `s² = 0`. -/
theorem hasSphereBasis_of_rank {K : Type} [Field K] {Z : Type} [TopologicalSpace Z] [Nonempty Z]
    {n : ℕ} (hn : n ≠ 0) (h0 : Module.rank K (CohomologyGroup K Z 0) = 1)
    (h1 : Module.rank K (CohomologyGroup K Z n) = 1)
    (hz : ∀ i, i ≠ 0 → i ≠ n → Subsingleton (CohomologyGroup K Z i)) : HasSphereBasis K Z n := by
  have hfin : ∀ i, FiniteDimensional K (CohomologyGroup K Z i) := fun i => by
    by_cases hi0 : i = 0
    · subst hi0
      exact Module.finite_of_rank_eq_one h0
    by_cases hin : i = n
    · subst hin
      exact Module.finite_of_rank_eq_one h1
    have := hz i hi0 hin
    infer_instance
  have hr : ∀ i, finrank K (CohomologyGroup K Z i) =
      (if i = 0 then 1 else 0) + if i = n then 1 else 0 := fun i => by
    by_cases hi0 : i = 0
    · subst hi0
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hn)]
      exact finrank_eq_of_rank_eq (by exact_mod_cast h0)
    by_cases hin : i = n
    · subst hin
      rw [ite_eq_left rfl, ite_eq_right hn]
      exact finrank_eq_of_rank_eq (by exact_mod_cast h1)
    have := hz i hi0 hin
    rw [ite_eq_right hi0, ite_eq_right hin]
    exact finrank_zero_of_subsingleton
  obtain ⟨s, hs, -⟩ := finrank_eq_one_iff'.1 (rank_eq_one_iff_finrank_eq_one.1 h1)
  refine ⟨s, bijective_of_homogeneous (k := K) (N := n) (fun i hi => hz i (by omega)
    (by omega)) ?_ fun c hc => ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun i _ => hr i, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp
  · rw [Fin.sum_univ_two] at hc
    have e₀ : c 0 • one PUnit.{1} Z K +
        c 1 • (DirectSum.of (CohomologyGroup K Z) n s) 0 = 0 :=
      congrArg (fun x : CohomologyRing K Z => x 0) hc
    have e₁ : c 0 • (1 : CohomologyRing K Z) n +
        c 1 • (DirectSum.of (CohomologyGroup K Z) n s) n = 0 :=
      congrArg (fun x : CohomologyRing K Z => x n) hc
    rw [show (DirectSum.of (CohomologyGroup K Z) n s) 0 = 0 from
      DirectSum.of_eq_of_ne _ _ _ (Ne.symm hn), smul_zero, add_zero] at e₀
    rw [show (1 : CohomologyRing K Z) n = 0 from DirectSum.of_eq_of_ne _ _ _ hn, smul_zero,
      zero_add, DirectSum.of_eq_same] at e₁
    funext j
    fin_cases j
    · exact (smul_eq_zero.1 e₀).resolve_right one_ne_zero_of_nonempty
    · exact (smul_eq_zero.1 e₁).resolve_right hs
  · have := hz (n + n) (by omega) (by omega)
    rw [ite_eq_right hn, of_mul_of_eq rfl, Subsingleton.elim (ringCup _ s s) 0, map_zero]

/-- The rational cohomology ring of a round sphere of positive dimension. -/
theorem hasSphereBasis_rat_sphere {m : ℕ} (hm : m ≠ 0) :
    HasSphereBasis ℚ (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) m := by
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have h := isIntCohomologySphere_sphere (E := EuclideanSpace ℝ (Fin (m + 1))) hm (by simp)
  have hr : ∀ i, Module.rank ℚ
      (CohomologyGroup ℚ (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) i) =
        (((if i = 0 then 1 else 0) + if i = m then 1 else 0 : ℕ) : Cardinal) := fun i => by
    refine (rank_rat_eq_rank_int _ ∅ i).trans ((h i).some.rank_eq.trans ?_)
    rw [rank_fin_fun]
  refine hasSphereBasis_of_rank hm ?_ ?_ fun i h0 hi => ?_
  · rw [hr, ite_eq_left rfl, ite_eq_right (Ne.symm hm), Nat.add_zero, Nat.cast_one]
  · rw [hr, ite_eq_left rfl, ite_eq_right hm, Nat.zero_add, Nat.cast_one]
  · refine (rank_zero_iff (R := ℚ)).1 ?_
    rw [hr, ite_eq_right h0, ite_eq_right hi, Nat.add_zero, Nat.cast_zero]

/-- **The product of an odd-dimensional round sphere with a rational cohomology product of
odd-dimensional spheres.** -/
theorem IsOddSphereProduct.sphere_prod_rat {X : Type} [TopologicalSpace X] [ParacompactSpace X]
    [T2Space X] {m : ℕ} (hm : Odd m) {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, Odd (n i))
    (hX : IsOddSphereProduct ℚ X n) :
    IsOddSphereProduct ℚ (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × X)
      (Fin.cons m n : Fin (k + 1) → ℕ) :=
  hX.prod_of_hasSphereBasis hm (hasSphereBasis_rat_sphere (by rintro rfl; simp at hm))
    (bijective_crossMap_sphere ℚ (m + 1) isClosed_empty) hn

end TopComb.Cech
