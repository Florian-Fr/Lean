module

public import TopComb.GeometryOfNumbers.AntiBlockingReduction
public import TopComb.GeometryOfNumbers.ShakingLatticeSimplices
public import TopComb.GeometryOfNumbers.StandardSimplices

/-!
# Lattice simplices and lattice bases

* `LatticeSimplex.ofCorner`, `LatticeSimplex.carrier_ofCorner`: the simplex
  `{x ≥ 0 | ∑ i, x i ≤ m}` as a multiple of a unimodular lattice simplex;
* `exists_latticeSimplex_of_shakeSeq`: if the shakings in all directions lead from `K` to this
  simplex and preserve the number of integer points, then `K` is a lattice simplex;
* `LatticeSimplex.exists_basis`: the differences of the vertices from one of them are `m` times the
  vectors of a basis of `ℤ^ι`;
* `eq_vadd_smul_convexHull`: **a body whose image in the coordinates of a lattice basis is a lattice
  simplex** has the form `t + m * conv {0, b_1, …, b_n}` for a point `t` and a basis `b` of the
  lattice;
* `image_equivFun_simplex`: the converse, the image of a body of this form;
* `ncard_integerPoints_vadd`, `halfDifference_vadd`: invariance under translations.

## References

* J. Wang, F. Xue, *Bounds for lattice points in terms of volume and successive minima*
  (arXiv:2610.41125), Section 6.2.
-/

@[expose] public section

open Finset Function Module
open scoped Pointwise

namespace TopComb.GeometryOfNumbers

namespace LatticeSimplex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The simplex with the vertices `0` and `m e_i`. -/
def ofCorner (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) : LatticeSimplex (Option ι) ι m where
  vertex q := q.elim 0 fun j => Pi.single j (m : ℤ)
  coef q := q.elim (fun _ => -1) fun j => Pi.single j 1
  const q := q.elim (m : ℤ) fun _ => 0
  sum_coef i := by simp [Fintype.sum_option, Pi.single_apply]
  sum_const := by simp [Fintype.sum_option]
  sum_coef_mul i k := by
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Pi.zero_apply, mul_zero,
      zero_add, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    simp only [eq_comm]
  sum_const_mul k := by simp [Fintype.sum_option]
  eval_vertex q p := by
    cases q <;> cases p <;> simp [Pi.single_apply]
    simp only [eq_comm]
  dvd_sub q p k := by
    cases q <;> cases p <;> simp only [Option.elim_none, Option.elim_some, Pi.zero_apply,
      Pi.single_apply, sub_zero, zero_sub, dvd_neg, dvd_zero] <;> split_ifs <;> simp

theorem carrier_ofCorner (m : ℕ) : (ofCorner ι m).carrier = cornerSimplex ι m := by
  have h1 (x : ι → ℝ) : (ofCorner ι m).height none x = m - ∑ i, x i := by
    simp [height, ofCorner]; ring
  have h2 (x : ι → ℝ) (j : ι) : (ofCorner ι m).height (some j) x = x j := by
    simp [height, ofCorner, Pi.single_apply]
  ext x
  constructor
  · intro h
    refine ⟨fun j => ?_, ?_⟩
    · have := h (some j)
      rwa [h2] at this
    · have := h none
      rw [h1] at this
      linarith
  · rintro ⟨h3, h4⟩ q
    cases q with
    | none => rw [h1]; linarith
    | some j => rw [h2]; exact h3 j

/-- **The edges at a vertex** of a multiple `m ≥ 1` of a unimodular lattice simplex are `m` times
the vectors of a basis of `ℤ^ι`. -/
theorem exists_basis {m : ℕ} (hm : 0 < m) (D : LatticeSimplex (Option ι) ι m) :
    ∃ u : Basis ι ℤ (ι → ℤ), ∀ j, D.vertex (some j) = D.vertex none + (m : ℤ) • u j := by
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  choose u hu using fun j k => D.dvd_sub (some j) none k
  have h1 (i j : ι) : ∑ k, D.coef (some i) k * u j k = if i = j then 1 else 0 := by
    refine mul_left_cancel₀ hm' ?_
    have h2 := D.eval_vertex (some i) (some j)
    have h3 := D.eval_vertex (some i) none
    rw [ite_eq_right (by simp)] at h3
    calc (m : ℤ) * ∑ k, D.coef (some i) k * u j k =
        ∑ k, D.coef (some i) k * (D.vertex (some j) k - D.vertex none k) := by
          rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [hu]; ring
      _ = if some i = some j then (m : ℤ) else 0 := by
          simp only [mul_sub, sum_sub_distrib]; linarith
      _ = _ := by simp
  have h2 (x : ι → ℤ) (l : ι) : ∑ j, (∑ k, D.coef (some j) k * x k) * u j l = x l := by
    refine mul_left_cancel₀ hm' ?_
    have h3 : ∑ q, (∑ k, D.coef q k * x k) * D.vertex q l = m * x l := by
      simp only [sum_mul]
      rw [sum_comm]
      have h4 (k : ι) : ∑ q, D.coef q k * x k * D.vertex q l =
          if k = l then (m : ℤ) * x k else 0 := by
        rw [← zero_mul (x k), ← ite_mul, ← D.sum_coef_mul, sum_mul]
        exact sum_congr rfl fun q _ => by ring
      rw [sum_congr rfl fun k _ => h4 k]; simp
    have h4 : ∑ q, ∑ k, D.coef q k * x k = 0 := by
      rw [sum_comm]
      exact sum_eq_zero fun k _ => by rw [← sum_mul, D.sum_coef, zero_mul]
    rw [Fintype.sum_option] at h3 h4
    calc (m : ℤ) * ∑ j, (∑ k, D.coef (some j) k * x k) * u j l =
        ∑ j, (∑ k, D.coef (some j) k * x k) * (D.vertex (some j) l - D.vertex none l) := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [hu]; ring
      _ = _ := by
          simp only [mul_sub, sum_sub_distrib, ← sum_mul]
          linear_combination h3 - h4 * D.vertex none l
  let f : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ) :=
    { toFun := fun x j => ∑ k, D.coef (some j) k * x k
      invFun := fun y l => ∑ j, y j * u j l
      map_add' := fun x y => by ext j; simp [mul_add, sum_add_distrib]
      map_smul' := fun c x => by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun k _ => by ring
      left_inv := fun x => funext fun l => h2 x l
      right_inv := fun y => funext fun i => by
        simp only [mul_sum]
        rw [sum_comm]
        have h3 (j : ι) : ∑ k, D.coef (some i) k * (y j * u j k) = if i = j then y j else 0 := by
          rw [← mul_one (y j), ← mul_zero (y j), ← mul_ite, ← h1, mul_sum, mul_one]
          exact sum_congr rfl fun k _ => by ring
        rw [sum_congr rfl fun j _ => h3 j]; simp }
  refine ⟨Basis.ofEquivFun f, fun j => funext fun k => ?_⟩
  have h3 : Basis.ofEquivFun f j = u j := by
    rw [Basis.coe_ofEquivFun]
    ext l
    change ∑ i, (Pi.single j 1 : ι → ℤ) i * u i l = u j l
    simp [Pi.single_apply]
  rw [h3]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [hu j k]

end LatticeSimplex

/-- If the shakings in all directions lead from `K` to the simplex `{x ≥ 0 | ∑ i, x i ≤ m}` and the
number of integer points is the same, then `K` is a multiple `m` of a unimodular lattice simplex. -/
theorem exists_latticeSimplex_of_shakeSeq {n m : ℕ} (hm : 0 < m) {K : Set (Fin n → ℝ)}
    (hc : IsCompact K) (hK : Convex ℝ K) (hS : shakeSeq K n = cornerSimplex (Fin n) m)
    (h : (integerPoints (shakeSeq K n)).ncard ≤ (integerPoints K).ncard) :
    ∃ D : LatticeSimplex (Option (Fin n)) (Fin n) m, K = D.carrier := by
  have key (k : ℕ) (hk : k ≤ n) :
      ∃ D : LatticeSimplex (Option (Fin n)) (Fin n) m, shakeSeq K (n - k) = D.carrier := by
    induction k with
    | zero => exact ⟨.ofCorner (Fin n) m, by rw [Nat.sub_zero, hS, LatticeSimplex.carrier_ofCorner]⟩
    | succ k ih =>
      obtain ⟨D, hD⟩ := ih (by omega)
      have h1 : n - k = n - (k + 1) + 1 := by omega
      have h2 : n - (k + 1) < n := by omega
      have h3 := isCompact_convex_shakeSeq hc hK (n - (k + 1))
      have h4 : shakeSeq K (n - k) = shake ⟨n - (k + 1), h2⟩ (shakeSeq K (n - (k + 1))) := by
        rw [h1, shakeSeq_succ h2]
      refine D.exists_of_shake (i := ⟨n - (k + 1), h2⟩) hm h3.1 h3.2 (h4.symm.trans hD)
        (le_antisymm (ncard_integerPoints_le_shake h3.1 h3.2) ?_)
      rw [← h4]
      exact ((ncard_integerPoints_shakeSeq_mono hc hK (Nat.sub_le n k)).trans h).trans
        (ncard_integerPoints_shakeSeq_mono hc hK (Nat.zero_le _))
  simpa using key n le_rfl

/-! ### Coordinates of a lattice basis -/

section Lattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

omit [DecidableEq ι] in
theorem equivFun_coe_equivFun_symm (b : Basis ι ℤ Λ) (z : ι → ℤ) :
    (b.ofZLatticeBasis ℝ Λ).equivFun ((b.equivFun.symm z : Λ) : E) = fun i => (z i : ℝ) := by
  ext i
  rw [Basis.equivFun_apply, Basis.ofZLatticeBasis_repr_apply, ← Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply]

/-- **A convex set whose image in the coordinates of a lattice basis is a multiple `m ≥ 1` of a
unimodular lattice simplex** has the form `t + m * conv {0, b_1, …, b_n}` for a lattice point `t`
and a basis `b` of the lattice. -/
theorem eq_vadd_smul_convexHull {K : Set E} (hK : Convex ℝ K) {m : ℕ} (hm : 0 < m)
    (b₀ : Basis ι ℤ Λ) (D : LatticeSimplex (Option ι) ι m)
    (h : (b₀.ofZLatticeBasis ℝ Λ).equivFun '' K = D.carrier) :
    ∃ t ∈ Λ, ∃ b : Basis ι ℤ Λ,
      K = t +ᵥ (m : ℝ) • convexHull ℝ (insert 0 (Set.range fun i => (b i : E))) := by
  set e := (b₀.ofZLatticeBasis ℝ Λ).equivFun
  obtain ⟨u, hu⟩ := D.exists_basis hm
  let t : Λ := b₀.equivFun.symm (D.vertex none)
  let b : Basis ι ℤ Λ := u.map b₀.equivFun.symm
  let w : Option ι → E := fun q => q.elim t fun j => t + (m : ℝ) • (b j : E)
  have hw (q : Option ι) : e (w q) = D.realVertex q := by
    cases q with
    | none => exact equivFun_coe_equivFun_symm b₀ _
    | some j =>
      have h1 : e (b j : E) = fun i => (u j i : ℝ) := equivFun_coe_equivFun_symm b₀ (u j)
      have h2 : e (t : E) = D.realVertex none := equivFun_coe_equivFun_symm b₀ _
      change e ((t : E) + (m : ℝ) • (b j : E)) = _
      rw [map_add, map_smul, h1, h2]
      ext i
      have h3 := congrArg (fun k : ℤ => (k : ℝ)) (congrFun (hu j) i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, LatticeSimplex.realVertex] at h3 ⊢
      rw [h3]; push_cast; ring
  have hwK (q : Option ι) : w q ∈ K := by
    have h1 : e (w q) ∈ e '' K := by rw [h, hw]; exact D.realVertex_mem q
    exact (e.injective.mem_set_image).1 h1
  refine ⟨t, t.2, b, subset_antisymm ?_ ?_⟩
  · have hconv : Convex ℝ ((t : E) +ᵥ (m : ℝ) •
        convexHull ℝ (insert 0 (Set.range fun i => (b i : E)))) :=
      ((convex_convexHull ℝ _).smul _).vadd _
    have h1 := D.carrier_subset hm (hconv.linear_image e.toLinearMap) fun q => by
      refine ⟨w q, ?_, hw q⟩
      cases q with
      | none =>
        exact ⟨0, ⟨0, subset_convexHull ℝ _ (Set.mem_insert _ _), smul_zero _⟩, add_zero _⟩
      | some j => exact ⟨_, ⟨_, subset_convexHull ℝ _ (.inr ⟨j, rfl⟩), rfl⟩, rfl⟩
    rw [← h] at h1
    exact (Set.image_subset_image_iff e.injective).1 h1
  · have hconv : Convex ℝ {x : E | (t : E) + (m : ℝ) • x ∈ K} := fun x hx y hy a c ha hc hac => by
      have h1 := hK hx hy ha hc hac
      change (t : E) + (m : ℝ) • (a • x + c • y) ∈ K
      convert h1 using 1
      have h2 : (t : E) = a • (t : E) + c • (t : E) := by rw [← add_smul, hac, one_smul]
      nth_rw 1 [h2]
      module
    have h1 := convexHull_min (s := insert 0 (Set.range fun i => (b i : E))) (t :=
      {x : E | (t : E) + (m : ℝ) • x ∈ K}) (by
        rintro _ (rfl | ⟨j, rfl⟩)
        · change (t : E) + (m : ℝ) • (0 : E) ∈ K
          rw [smul_zero, add_zero]; exact hwK none
        · exact hwK (some j)) hconv
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact h1 hx

/-- The image of `t + m * conv {0, b_1, …, b_n}` in the coordinates of the lattice basis `b` is a
translate of the simplex `{x ≥ 0 | ∑ i, x i ≤ m}`. -/
theorem image_equivFun_simplex (b : Basis ι ℤ Λ) (t : E) {m : ℝ} (hm : 0 < m) :
    (b.ofZLatticeBasis ℝ Λ).equivFun ''
        (t +ᵥ m • convexHull ℝ (insert 0 (Set.range fun i => (b i : E)))) =
      (b.ofZLatticeBasis ℝ Λ).equivFun t +ᵥ cornerSimplex ι m := by
  set e := (b.ofZLatticeBasis ℝ Λ).equivFun
  have h1 (i : ι) : e (b i : E) = Pi.single i 1 := by
    ext j
    have h := (b.ofZLatticeBasis ℝ Λ).equivFun_self i j
    rw [b.ofZLatticeBasis_apply ℝ Λ] at h
    rw [h]
    simp [Pi.single_apply, eq_comm]
  have h2 : e '' convexHull ℝ (insert 0 (Set.range fun i => (b i : E))) =
      convexHull ℝ (insert 0 (Set.range fun i : ι => Pi.single i 1)) := by
    have h3 := e.toLinearMap.image_convexHull (insert 0 (Set.range fun i => (b i : E)))
    refine h3.trans ?_
    congr 1
    rw [Set.image_insert_eq, map_zero, ← Set.range_comp]
    congr 2
    exact funext h1
  have h3 : e '' (t +ᵥ m • convexHull ℝ (insert 0 (Set.range fun i => (b i : E)))) =
      e t +ᵥ m • e '' convexHull ℝ (insert 0 (Set.range fun i => (b i : E))) := by
    ext x
    constructor
    · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      exact ⟨m • e y, ⟨e y, ⟨y, hy, rfl⟩, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      exact ⟨t +ᵥ m • y, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, by simp⟩
  rw [h3, h2, ← convexHull_smul, ← convexHull_eq_cornerSimplex hm]
  congr 2
  rw [Set.smul_set_insert, smul_zero, ← Set.range_smul]
  congr 2
  ext i j
  simp [Pi.single_apply]

end Lattice

/-! ### Translates -/

/-- The number of integer points does not change under translations by integer vectors. -/
theorem ncard_integerPoints_vadd {ι : Type*} (z : ι → ℤ) (S : Set (ι → ℝ)) :
    (integerPoints ((fun i => (z i : ℝ)) +ᵥ S)).ncard = (integerPoints S).ncard := by
  rw [← Set.ncard_image_of_injective (integerPoints S) (add_right_injective z)]
  congr 1
  ext w
  constructor
  · rintro ⟨x, hx, hxw⟩
    refine ⟨w - z, ?_, add_sub_cancel z w⟩
    have h1 : (fun i => ((w - z) i : ℝ)) = x := by
      ext i
      have h2 := congrFun hxw i
      simp only [vadd_eq_add, Pi.add_apply] at h2
      simp only [Pi.sub_apply, Int.cast_sub]
      linarith
    change (fun i => ((w - z) i : ℝ)) ∈ S
    rwa [h1]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, by ext i; simp⟩

theorem halfDifference_vadd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E)
    (S : Set E) : halfDifference (v +ᵥ S) = halfDifference S := by
  have h : (v +ᵥ S) - (v +ᵥ S) = S - S := by
    ext x
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a, ha, b, hb, by simp⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨v +ᵥ a, ⟨a, ha, rfl⟩, v +ᵥ b, ⟨b, hb, rfl⟩, by simp⟩
  rw [halfDifference, halfDifference, h]

end TopComb.GeometryOfNumbers
