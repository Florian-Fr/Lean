module

public import Mathlib.Algebra.Module.Submodule.Union
public import TopComb.Arrangement.Levels.Basic

/-!
# The number of vertices of a cell of a simple arrangement

Let `f i` be `n` affine forms in general position on a space of dimension `d`. A closed cell of the
arrangement, bounded or not, has at most `2 C(n, ⌊d/2⌋)` vertices. This is the asymptotic upper
bound theorem for simple polyhedra. For the proof, a generic linear form `l` is considered. At a
vertex `v` of the cell, `l` increases on some of the `d` edges of the cell at `v` and decreases on
the others. So `v` is the unique lowest or the unique highest point on the intersection of the
closed cell with `⌊d/2⌋` of the hyperplanes through `v`.

The vertices of level zero of a nonvertical arrangement are the vertices of the lowest cell.

## Main results

* `AffineArrangement.exists_isGenericHeight`: every arrangement has a generic height.
* `AffineArrangement.IsGeneralPosition.ncard_vertices_closedFace_le`: **a cell has at most
  `2 C(n, ⌊d/2⌋)` vertices**.
* `AffineArrangement.IsGeneralPosition.ncard_vertices_level_zero_le`: the same bound for the
  vertices of level zero.
* `AffineArrangement.IsGeneralPosition.ncard_vertices_level_zero_le_card`: in the plane there are at
  most `n` vertices of level zero.

## References

* R. Seidel, *The upper bound theorem for polytopes: an easy proof of its asymptotic version*,
  Comput. Geom. 5 (1995), 115–116.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 5.5.2 and Section 6.3.
-/

@[expose] public section

open Module

namespace TopComb.AffineArrangement

variable {ι K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [Fintype ι] {f : ι → V →ᵃ[K] K} {l : V →ₗ[K] K} {u : V}
  {σ : ι → SignType} {v : V}

/-! ### Generic heights -/

/-- Every arrangement has a generic height: a linear form that is not constant on the intersection
of any `k < d` of the hyperplanes. -/
theorem exists_isGenericHeight [FiniteDimensional K V] (f : ι → V →ᵃ[K] K) :
    ∃ l : V →ₗ[K] K, IsGenericHeight f l := by
  classical
  have h1 : ∀ t : {t : Finset ι // t.card < finrank K V}, ∃ v, (∀ i ∈ t.1, (f i).linear v = 0) ∧
      v ≠ 0 := by
    rintro ⟨t, ht⟩
    let e : V →ₗ[K] t → K := LinearMap.pi fun i => (f i).linear
    have h2 := e.finrank_range_add_finrank_ker
    have h3 := Submodule.finrank_le (LinearMap.range e)
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at h3
    have h4 : LinearMap.ker e ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at h2
      omega
    obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h4
    exact ⟨v, fun i hi => congrFun (LinearMap.mem_ker.1 hv) ⟨i, hi⟩, h0⟩
  choose w hw h0 using h1
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := K) w h0
  exact ⟨l, fun t ht => ⟨w ⟨t, ht⟩, hw ⟨t, ht⟩, hl ⟨t, ht⟩⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
/-- In the plane, a linear form that is constant in the direction `u` is a generic height for the
lines that are not parallel to `u`. -/
theorem IsNonvertical.isGenericHeight (hu : IsNonvertical f u) (hd : finrank K V = 2)
    (hl : l ≠ 0) (hlu : l u = 0) : IsGenericHeight f l := by
  intro t ht
  obtain ⟨w, hw⟩ : ∃ w, l w ≠ 0 := by
    by_contra! h
    exact hl (LinearMap.ext h)
  rcases t.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact ⟨w, by simp, hw⟩
  · have h1 : ∀ j ∈ t, j = i := fun j hj => Finset.card_le_one.1 (by omega) j hj i hi
    refine ⟨w - ((f i).linear w / (f i).linear u) • u, fun j hj => ?_, ?_⟩
    · rw [h1 j hj, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (hu i), sub_self]
    · rwa [map_sub, map_smul, hlu, smul_zero, sub_zero]

/-! ### Vertices as lowest points of faces -/

/-- Let `v` be a vertex of the closed cell `σ`, and let the height `l` be the combination
`l = ∑ a i • (f i).linear` of the linear parts of the forms through `v`. If the hyperplanes with
indices in `T` pass through `v` and `σ i * a i > 0` for the other hyperplanes through `v`, then `v`
is the unique lowest point of the closed cell on the intersection of the hyperplanes in `T`. -/
private theorem lt_of_coeff [FiniteDimensional K V] (hf : IsGeneralPosition f)
    (hv : (zeroIndices f v).card = finrank K V) {a : ι → K}
    (hla : ∀ w, l w = ∑ i ∈ zeroIndices f v, (f i).linear w * a i) {T : Finset ι}
    (hT : ∀ i ∈ zeroIndices f v, i ∉ T → 0 < ((σ i : SignType) : K) * a i) {y : V}
    (hy : y ∈ closedFace f σ) (hyT : ∀ i ∈ T, f i y = 0) (hyv : y ≠ v) : l v < l y := by
  have h1 : ∀ i ∈ zeroIndices f v, (f i).linear (y - v) = f i y := fun i hi => by
    rw [linear_sub, mem_zeroIndices.1 hi, sub_zero]
  have h2 : ∀ i ∈ zeroIndices f v, f i y ≠ 0 → 0 < f i y * a i := fun i hi h => by
    have h3 := hT i hi fun h4 => h (hyT i h4)
    rw [← mem_closedFace_iff.1 hy i h] at h3
    rcases lt_or_gt_of_ne h with h | h
    · rw [sign_neg h, SignType.coe_neg_one, neg_one_mul, neg_pos] at h3
      exact mul_pos_of_neg_of_neg h h3
    · rw [sign_pos h, SignType.coe_one, one_mul] at h3
      exact mul_pos h h3
  obtain ⟨j, hj, hj0⟩ : ∃ j ∈ zeroIndices f v, f j y ≠ 0 := by
    by_contra! h
    exact hyv (hf.eq_of_zeroIndices hv fun i hi => h i (mem_zeroIndices.2 hi)).symm
  rw [← sub_pos, ← map_sub, hla]
  refine Finset.sum_pos' (fun i hi => ?_) ⟨j, hj, ?_⟩
  · rw [h1 i hi]
    by_cases h : f i y = 0
    · rw [h, zero_mul]
    · exact (h2 i hi h).le
  · rw [h1 j hj]
    exact h2 j hj hj0

/-- Every vertex of a closed cell is the unique lowest or the unique highest point on the
intersection of the closed cell with `⌊d/2⌋` of the hyperplanes. -/
private theorem exists_extreme [FiniteDimensional K V] (hf : IsGeneralPosition f)
    (hl : IsGenericHeight f l) (hσ : ∀ i, σ i ≠ 0) (hv : (zeroIndices f v).card = finrank K V) :
    ∃ p : Bool × Finset ι, p.2.card = finrank K V / 2 ∧ (∀ i ∈ p.2, f i v = 0) ∧
      ∀ y ∈ closedFace f σ, (∀ i ∈ p.2, f i y = 0) → y ≠ v →
        bif p.1 then l v < l y else l y < l v := by
  classical
  obtain ⟨a, -, ha0, hla⟩ := hl.exists_dual_vectors hf hv
  set U := (zeroIndices f v).filter fun i => 0 < ((σ i : SignType) : K) * l (a i) with hU
  have hne : ∀ i ∈ zeroIndices f v, ((σ i : SignType) : K) * l (a i) ≠ 0 := fun i hi => by
    refine mul_ne_zero ?_ (ha0 i hi)
    have := hσ i
    generalize σ i = s at *
    cases s <;> simp at this ⊢
  have hUc : (zeroIndices f v \ U).card + U.card = finrank K V := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _), hv]
  rcases le_or_gt (zeroIndices f v \ U).card (finrank K V / 2) with h | h
  · obtain ⟨T, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq
      (Finset.sdiff_subset (s := zeroIndices f v) (t := U)) h (by omega)
    refine ⟨(true, T), h3, fun i hi => mem_zeroIndices.1 (h2 hi), fun y hy hyT hyv => ?_⟩
    refine lt_of_coeff hf hv hla (fun i hi hiT => ?_) hy hyT hyv
    by_contra h4
    exact hiT (h1 (Finset.mem_sdiff.2 ⟨hi, fun h5 => h4 (Finset.mem_filter.1 h5).2⟩))
  · obtain ⟨T, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq
      (Finset.filter_subset (fun i => 0 < ((σ i : SignType) : K) * l (a i)) (zeroIndices f v))
      (show U.card ≤ finrank K V / 2 by omega) (by omega)
    refine ⟨(false, T), h3, fun i hi => mem_zeroIndices.1 (h2 hi), fun y hy hyT hyv => ?_⟩
    have h4 := lt_of_coeff (l := -l) (a := fun i => -l (a i)) hf hv (fun w => by
      rw [LinearMap.neg_apply, hla]
      simp) (fun i hi hiT => ?_) hy hyT hyv
    · simpa using h4
    · rw [mul_neg, neg_pos]
      exact lt_of_le_of_ne (not_lt.1 fun h5 => hiT (h1 (Finset.mem_filter.2 ⟨hi, h5⟩))) (hne i hi)

omit [IsStrictOrderedRing K] in
/-- A simple arrangement has finitely many vertices. -/
theorem IsGeneralPosition.finite_vertices [FiniteDimensional K V] (hf : IsGeneralPosition f) :
    {v | (zeroIndices f v).card = finrank K V}.Finite :=
  Set.Finite.of_injOn (f := zeroIndices f) (t := Set.univ) (fun _ _ => Set.mem_univ _)
    (fun v hv w _ h => hf.eq_of_zeroIndices hv fun i hi => by
      rwa [← mem_zeroIndices, ← h, mem_zeroIndices]) Set.finite_univ

/-- **The number of vertices of a cell**: a closed cell of a simple arrangement of `n` hyperplanes
in dimension `d` has at most `2 C(n, ⌊d/2⌋)` vertices. The cell may be unbounded. -/
theorem IsGeneralPosition.ncard_vertices_closedFace_le [FiniteDimensional K V]
    (hf : IsGeneralPosition f) (hσ : ∀ i, σ i ≠ 0) :
    {v | (zeroIndices f v).card = finrank K V ∧ v ∈ closedFace f σ}.ncard ≤
      2 * (Fintype.card ι).choose (finrank K V / 2) := by
  classical
  obtain ⟨l, hl⟩ := exists_isGenericHeight f
  have key : ∀ v, (zeroIndices f v).card = finrank K V ∧ v ∈ closedFace f σ → _ := fun v hv =>
    exists_extreme (σ := σ) hf hl hσ hv.1
  choose! p hp1 hp2 hp3 using key
  have h1 : ((Finset.univ : Finset Bool) ×ˢ
      Finset.powersetCard (finrank K V / 2) (Finset.univ : Finset ι)).card =
        2 * (Fintype.card ι).choose (finrank K V / 2) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Finset.card_univ,
      Fintype.card_bool]
  rw [← h1, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn p (fun v hv => ?_) (fun v hv w hw h => ?_)
    (Finset.finite_toSet _)
  · simp [hp1 v hv]
  · by_contra hne
    have h2 := hp3 v hv w hw.2 (h ▸ hp2 w hw) (Ne.symm hne)
    have h3 := hp3 w hw v hv.2 (h ▸ hp2 v hv) hne
    rw [h] at h2
    cases hb : (p w).1 <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h2 h3 <;>
      exact lt_asymm h2 h3

/-! ### Vertices of level zero -/

/-- **Vertices of level zero**: in a simple arrangement of `n` nonvertical hyperplanes in dimension
`d` there are at most `2 C(n, ⌊d/2⌋)` vertices of level zero. -/
theorem IsGeneralPosition.ncard_vertices_level_zero_le [FiniteDimensional K V]
    (hf : IsGeneralPosition f) (hu : IsNonvertical f u) :
    {v | (zeroIndices f v).card = finrank K V ∧ level f u v = 0}.ncard ≤
      2 * (Fintype.card ι).choose (finrank K V / 2) := by
  simp only [hu.level_eq_zero_iff]
  refine hf.ncard_vertices_closedFace_le fun i h => hu i ?_
  rw [← sign_eq_zero_iff]
  generalize SignType.sign ((f i).linear u) = s at h
  revert s
  decide

/-- **Vertices of level zero in the plane**: a simple arrangement of `n` nonvertical lines has at
most `n` vertices of level zero. -/
theorem IsGeneralPosition.ncard_vertices_level_zero_le_card (hd : finrank K V = 2)
    (hf : IsGeneralPosition f) (hu : IsNonvertical f u) :
    {v | (zeroIndices f v).card = 2 ∧ level f u v = 0}.ncard ≤ Fintype.card ι := by
  classical
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  -- a horizontal coordinate
  obtain ⟨l, hl0, hlu⟩ : ∃ l : V →ₗ[K] K, l ≠ 0 ∧ l u = 0 := by
    have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (K ∙ u)
    have h2 := finrank_span_le_card (R := K) ({u} : Set V)
    have h3 : (K ∙ u).dualAnnihilator ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at h1
      simp at h2
      omega
    obtain ⟨l, hl, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
    exact ⟨l, h0, (Submodule.mem_dualAnnihilator l).1 hl u (Submodule.mem_span_singleton_self u)⟩
  have hl := hu.isGenericHeight hd hl0 hlu
  simp only [hu.level_eq_zero_iff]
  set σ : ι → SignType := fun i => -SignType.sign ((f i).linear u) with hσ
  have key : ∀ v, (zeroIndices f v).card = 2 ∧ v ∈ closedFace f σ → ∃ i, f i v = 0 ∧
      ∀ y ∈ closedFace f σ, f i y = 0 → y ≠ v → l v < l y := fun v hv => by
    have hv' := hv.1.trans hd.symm
    obtain ⟨a, -, ha0, hla⟩ := hl.exists_dual_vectors hf hv'
    obtain ⟨i, j, hij, hB⟩ := Finset.card_eq_two.1 hv.1
    have hi : i ∈ zeroIndices f v := by simp [hB]
    have hj : j ∈ zeroIndices f v := by simp [hB]
    have h1 := hla u
    rw [hlu, hB, Finset.sum_pair hij] at h1
    -- the two products have opposite signs
    have h2 : ∀ k, 0 < (f k).linear u * l (a k) → ((σ k : SignType) : K) * l (a k) < 0 :=
      fun k hk => by
        rcases lt_or_gt_of_ne (hu k) with h | h
        · simp only [hσ, sign_neg h, neg_neg, SignType.coe_one, one_mul]
          exact neg_of_mul_pos_right hk h.le
        · simp only [hσ, sign_pos h, SignType.coe_neg_one, neg_one_mul, neg_neg_iff_pos]
          exact pos_of_mul_pos_right hk h.le
    have h2' : ∀ k, (f k).linear u * l (a k) < 0 → 0 < ((σ k : SignType) : K) * l (a k) :=
      fun k hk => by
        rcases lt_or_gt_of_ne (hu k) with h | h
        · simp only [hσ, sign_neg h, neg_neg, SignType.coe_one, one_mul]
          exact pos_of_mul_neg_right hk h.le
        · simp only [hσ, sign_pos h, SignType.coe_neg_one, neg_one_mul, neg_pos]
          exact neg_of_mul_neg_right hk h.le
    rcases lt_or_gt_of_ne (mul_ne_zero (hu i) (ha0 i hi)) with h | h
    · refine ⟨j, mem_zeroIndices.1 hj, fun y hy hyj hyv => ?_⟩
      refine lt_of_coeff (T := {j}) hf hv' hla (fun k hk hkT => ?_) hy (by simpa using hyj) hyv
      have : k = i := by simpa [hB, Finset.mem_singleton.not.1 hkT] using hk
      exact this ▸ h2' i h
    · refine ⟨i, mem_zeroIndices.1 hi, fun y hy hyj hyv => ?_⟩
      refine lt_of_coeff (T := {i}) hf hv' hla (fun k hk hkT => ?_) hy (by simpa using hyj) hyv
      have : k = j := by simpa [hB, Finset.mem_singleton.not.1 hkT] using hk
      exact this ▸ h2' j (by linarith)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : ∀ v, (zeroIndices f v).card ≠ 2 := fun v h => by
      simp [Finset.eq_empty_of_isEmpty] at h
    simp [h]
  choose! p hp1 hp2 using key
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  refine Set.ncard_le_ncard_of_injOn p (fun _ _ => Set.mem_univ _) fun v hv w hw h => ?_
  by_contra hne
  exact lt_asymm (hp2 v hv w hw.2 (h ▸ hp1 w hw) (Ne.symm hne))
    (hp2 w hw v hv.2 (h ▸ hp1 v hv) hne)

end TopComb.AffineArrangement
