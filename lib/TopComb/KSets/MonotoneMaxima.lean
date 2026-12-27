module

public import TopComb.KSets.Maxima
import Mathlib.Algebra.Module.Submodule.Union
import TopComb.KSets.Interleaving

/-!
# Monotonicity of the largest number of halving facets

Let finitely many points of `ℝ^d` be in general position. In a direction that is parallel to no
hyperplane through `d` of the points, one point is added far above all these hyperplanes and one
point far below them. Then every halving facet of the given points is a halving facet of all points.
So the largest number of halving facets of `n` points does not decrease if `n` is replaced by
`n + 2`. There are halving facets only if `n - d` is even, so among the numbers `n` of this parity
the maximum is a nondecreasing function.

## Main results

* `TopComb.KSets.exists_halvingFacets_subset`: two further points that preserve all halving facets.
* `TopComb.KSets.maxHalvingFacets_le_add_two`: the step from `n` to `n + 2`.
* `TopComb.KSets.maxHalvingFacets_mono`: **the largest number of halving facets is nondecreasing**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.2.
-/

public section

open Module Finset EuclideanSpace

namespace TopComb.KSets

variable {ι : Type*} {d : ℕ}

/-- The regions above and below finitely many hyperplanes that are not parallel to `u` are not
empty: the form `s b • f T` is positive at a suitable multiple of `s b • u`. -/
private theorem exists_forall_mul_pos {κ : Type*} [Finite κ]
    (f : κ → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) {u : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ T, 0 < (f T).linear u) {s : ℝ} (hs : s * s = 1) :
    ∃ x, ∀ T, 0 < s * f T x := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun T => |f T 0| / (f T).linear u).bddAbove
  refine ⟨(s * (M + 1)) • u, fun T => ?_⟩
  have h1 := (div_lt_iff₀ (hu T)).1 ((hM ⟨T, rfl⟩).trans_lt (lt_add_one M))
  have h2 := (f T).linear_apply_vsub ((s * (M + 1)) • u) 0
  simp only [vsub_eq_sub, sub_zero, map_smul, smul_eq_mul] at h2
  have h3 : |s * f T 0| = |f T 0| := by
    rw [abs_mul, show |s| = 1 by rw [← sq_eq_sq₀ (abs_nonneg s) zero_le_one, sq_abs]; linarith,
      one_mul]
  have h4 : s * f T ((s * (M + 1)) • u) = (M + 1) * (f T).linear u + s * f T 0 := by
    linear_combination (-s) * h2 + (M + 1) * (f T).linear u * hs
  rw [h4]
  linarith [neg_abs_le (s * f T 0)]

/-- **Two further points that preserve the halving facets**: finitely many points in general
position can be extended by two points `q true` and `q false` to points in general position, such
that every halving facet of the given points is a halving facet of all points. -/
theorem exists_halvingFacets_subset [Finite ι] {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : InGeneralPosition p) : ∃ q : Bool → EuclideanSpace ℝ (Fin d),
      InGeneralPosition (Sum.elim p q) ∧
        ∀ T ∈ halvingFacets p, T.map Function.Embedding.inl ∈ halvingFacets (Sum.elim p q) := by
  have := Fintype.ofFinite ι
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨q, -, hq⟩ := exists_extension hp (κ := Bool) (U := fun _ => Set.univ)
      (fun _ => isOpen_univ) fun _ => Set.univ_nonempty
    refine ⟨q, hq, fun T ⟨_, f, hf, _⟩ => absurd (LinearMap.ext fun v => ?_) hf⟩
    rw [Subsingleton.elim v 0, map_zero, map_zero]
  let K := {T : Finset ι // #T = d}
  choose g hg using fun T : K => exists_sideForm hd hp T.2
  obtain ⟨u, hu⟩ : ∃ u, ∀ T : K, (g T).linear u ≠ 0 :=
    Module.Dual.exists_forall_ne_zero_of_forall_exists (fun T : K => (g T).linear) fun T => by
      by_contra! h1
      exact (hg T).1 (LinearMap.ext h1)
  -- the forms are chosen to be increasing in the direction `u`
  let f : K → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ := fun T => (g T).linear u • g T
  have hf : ∀ T, 0 < (f T).linear u := fun T => mul_self_pos.2 (hu T)
  have hf0 : ∀ T : K, ∀ i ∈ T.1, f T (p i) = 0 := fun T i hi => by
    change _ * g T (p i) = 0
    rw [(hg T).2 i hi, mul_zero]
  let s : Bool → ℝ := fun b => if b then 1 else -1
  have hs : ∀ b, s b * s b = 1 := fun b => by cases b <;> simp [s]
  obtain ⟨q, hq, hr⟩ := exists_extension hp (κ := Bool) (U := fun b => ⋂ T, {x | 0 < s b * f T x})
    (fun b => isOpen_iInter_of_finite fun T => isOpen_Ioi.preimage
      (continuous_const.mul (f T).continuous_of_finiteDimensional)) fun b => by
        obtain ⟨x, hx⟩ := exists_forall_mul_pos f hf (hs b)
        exact ⟨x, Set.mem_iInter.2 hx⟩
  refine ⟨q, hr, fun T hT => ?_⟩
  have hTd : #T = d := hT.1.trans finrank_euclideanSpace_fin
  have h0 : (f ⟨T, hTd⟩).linear ≠ 0 := fun h => by
    have := hf ⟨T, hTd⟩
    rw [h, LinearMap.zero_apply] at this
    exact lt_irrefl _ this
  have h1 : 0 < f ⟨T, hTd⟩ (q true) := by simpa [s] using Set.mem_iInter.1 (hq true) ⟨T, hTd⟩
  have h2 : f ⟨T, hTd⟩ (q false) < 0 := by simpa [s] using Set.mem_iInter.1 (hq false) ⟨T, hTd⟩
  have h3 := (mem_halvingFacets_iff_of_form hp hTd h0 (hf0 ⟨T, hTd⟩)).1 hT
  refine ⟨(card_map _).trans hT.1, f ⟨T, hTd⟩, h0, fun i hi => ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
    exact hf0 ⟨T, hTd⟩ j hj
  have h4 : {i | 0 < f ⟨T, hTd⟩ (Sum.elim p q i)} =
      insert (Sum.inr true) (Sum.inl '' {i | 0 < f ⟨T, hTd⟩ (p i)}) := by
    ext i
    rcases i with i | _ | _
    · simp
    · simp [h2.le]
    · simp [h1]
  have h5 : {i | f ⟨T, hTd⟩ (Sum.elim p q i) < 0} =
      insert (Sum.inr false) (Sum.inl '' {i | f ⟨T, hTd⟩ (p i) < 0}) := by
    ext i
    rcases i with i | _ | _
    · simp
    · simp [h2]
    · simp [h1.le]
  rw [h4, h5, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
    Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inl_injective, h3]

/-- The largest number of halving facets does not decrease from `n` points to `n + 2` points. -/
theorem maxHalvingFacets_le_add_two (d n : ℕ) :
    maxHalvingFacets d n ≤ maxHalvingFacets d (n + 2) := by
  refine maxHalvingFacets_le fun p hp => ?_
  obtain ⟨q, hq, h⟩ := exists_halvingFacets_subset hp
  have h1 := ncard_halvingFacets_le_maxHalvingFacets hq
  rw [Nat.card_sum, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool] at h1
  exact (Set.ncard_le_ncard_of_injOn (fun T => T.map Function.Embedding.inl) h
    (fun S _ T _ h => map_injective _ h) (Set.toFinite _)).trans h1

/-- **The largest number of halving facets is nondecreasing**: for `m ≤ n` it is for `n` points at
least as large as for `m` points, if `n - d` is even. For other `n` there are no halving facets. -/
theorem maxHalvingFacets_mono {m n : ℕ} (hmn : m ≤ n) (hn : Even (n + d)) :
    maxHalvingFacets d m ≤ maxHalvingFacets d n := by
  by_cases hm : Even (m + d)
  · obtain ⟨k, rfl⟩ : ∃ k, n = m + 2 * k := by
      obtain ⟨a, ha⟩ := hn
      obtain ⟨b, hb⟩ := hm
      exact ⟨a - b, by omega⟩
    clear hmn hn
    induction k with
    | zero => rfl
    | succ k ih => exact ih.trans (maxHalvingFacets_le_add_two d _)
  · rw [maxHalvingFacets_eq_zero fun k hk => hm ⟨k + d, by omega⟩]
    exact Nat.zero_le _

end TopComb.KSets
