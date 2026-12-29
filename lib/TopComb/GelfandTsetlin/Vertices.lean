module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TopComb.GelfandTsetlin.Basic

/-!
# Denominators of vertices of Gelfand–Tsetlin polytopes

For integers `lam 1, …, lam n` and `mu 1, …, mu n` the vertices of the Gelfand–Tsetlin polytope have
rational coordinates. The determinant of a nonsingular square submatrix of the tiling matrix is a
common denominator, and thus some common denominator is at most `(n - 1)!`. For `n ≤ 4` all
coordinates of the vertices are integers.

## Main results

* `TopComb.GelfandTsetlin.mem_extremePoints_iff_forall`: a pattern is a vertex if and only if no
  nonzero array is constant on the tiles, vanishes in the top row and in the bottom row, and has row
  sums zero.
* `TopComb.GelfandTsetlin.exists_det_mul_eq_intCast`: a determinant is a common denominator.
* `TopComb.GelfandTsetlin.exists_le_factorial_mul_eq_intCast`: some common denominator is at most
  `(n - 1)!`.
* `TopComb.GelfandTsetlin.exists_rat_den_lt`: for `n ≥ 3` the denominators are less than
  `(n - 1) ^ (n.succ.choose 2 - n - 1)`.
* `TopComb.GelfandTsetlin.exists_intCast_eq_of_le_four`: **for `n ≤ 4` the vertices are integral.**

## References

* J. A. De Loera, T. B. McAllister, *Vertices of Gelfand-Tsetlin polytopes*,
  arXiv:math/0309329.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.GelfandTsetlin

variable {n : ℕ}

/-! ### A criterion for vertices -/

/-- A pattern is a vertex if and only if every array that is constant on the tiles, vanishes in the
bottom row and in the top row, and has row sums zero, is zero. -/
theorem mem_extremePoints_iff_forall {lam mu : ℕ → ℝ} {x : positions n → ℝ}
    (hx : x ∈ gtPolytope n lam mu) :
    x ∈ (gtPolytope n lam mu).extremePoints ℝ ↔
      ∀ v : positions n → ℝ, (∀ p q, Adjacent p q → x p = x q → v p = v q) →
        (∀ p : positions n, p.1.2 = 1 ∨ p.1.2 = n → v p = 0) →
        (∀ j ∈ Icc 2 (n - 1), rowSum v j = 0) → v = 0 := by
  rw [mem_extremePoints_iff_ker_eq_bot hx]
  constructor
  · intro h v h1 h2 h3
    obtain ⟨e, rfl⟩ := exists_spread_eq h1 fun p hp => by
      simp only [IsFree, not_forall] at hp
      obtain ⟨q, hq, hq'⟩ := hp
      rw [← eq_of_tile_eq h1 hq]
      exact h2 q (by tauto)
    have he : e ∈ LinearMap.ker (tilingMap x) := LinearMap.mem_ker.2 <| funext fun j => by
      rw [← rowSum_spread, h3 j j.2, Pi.zero_apply]
    rw [(Submodule.eq_bot_iff _).1 h e he, map_zero]
  · refine fun h => (Submodule.eq_bot_iff _).2 fun e he => spread_injective x ?_
    rw [map_zero]
    refine h _ (fun p q hpq hx => spread_eq_of_tile_eq e (tile_eq_of_adjacent hpq hx))
      (fun p hp => spread_of_not_isFree (fun h => ?_) e) fun j hj => ?_
    · have := h p rfl
      tauto
    · exact (rowSum_spread e ⟨j, hj⟩).trans (congrFun (LinearMap.mem_ker.1 he) _)

/-! ### Denominators -/

section Denominators

variable {lam mu : ℕ → ℤ} {x : positions n → ℝ}

/-- The entries outside of the free tiles are integers. -/
theorem exists_intCast_eq_of_not_isFree
    (hx : x ∈ gtPolytope n (fun i => lam i) fun i => mu i) {p : positions n}
    (hp : ¬ IsFree (tile x p)) : ∃ m : ℤ, x p = m := by
  simp only [IsFree, not_forall] at hp
  obtain ⟨q, hq, hq'⟩ := hp
  rw [← apply_eq_of_tile_eq hq]
  have hqn := mem_positions.1 q.2
  by_cases hn : q.1.2 = n
  · exact ⟨_, hx.2.1 q hn⟩
  · have h1 : q.1.2 = 1 := by
      by_contra h
      exact hq' ⟨h, hn⟩
    refine ⟨mu 1, ?_⟩
    have h2 := rowSum_eq hx (show 1 ≤ n by omega)
    rw [rowSum, sum_eq_single q (fun r hr hrq => ?_) (fun h => absurd (by simp [h1]) h)] at h2
    · simpa using h2
    · have hr1 := mem_positions.1 r.2
      have hr2 := (mem_filter.1 hr).2
      exact absurd (Subtype.ext (Prod.ext (by omega) (by omega))) hrq

/-- The row sums are integers. -/
theorem exists_intCast_eq_rowSum (hx : x ∈ gtPolytope n (fun i => lam i) fun i => mu i) {j : ℕ}
    (hj : j ≤ n) : ∃ m : ℤ, rowSum x j = m :=
  ⟨∑ i ∈ Icc 1 j, mu i, by rw [rowSum_eq hx hj]; push_cast; rfl⟩

open Classical in
/-- The determinant of a square submatrix of the tiling matrix is a common denominator of the
entries of a pattern. -/
theorem exists_det_submatrix_mul_eq_intCast
    (hx : x ∈ gtPolytope n (fun i => lam i) fun i => mu i) (r : FreeTile x → Icc 2 (n - 1))
    (p : positions n) : ∃ m : ℤ, (((tilingMatrix x).submatrix r id).det : ℝ) * x p = m := by
  by_cases hp : IsFree (tile x p)
  swap
  · obtain ⟨m, hm⟩ := exists_intCast_eq_of_not_isFree hx hp
    exact ⟨((tilingMatrix x).submatrix r id).det * m, by rw [hm, Int.cast_mul]⟩
  let e : FreeTile x → ℝ := fun t => x (Function.surjInv (tile_surjective x) t.1)
  have he (q : positions n) (hq : IsFree (tile x q)) : spread x e q = x q := by
    rw [spread_of_isFree hq]
    exact apply_eq_of_tile_eq (Function.surjInv_eq (tile_surjective x) _)
  have hrow (j : Icc 2 (n - 1)) : ∃ m : ℤ, tilingMap x e j = m := by
    have hj := mem_Icc.1 j.2
    rw [← rowSum_spread]
    obtain ⟨m, hm⟩ := exists_intCast_eq_rowSum hx (j := j) (by omega)
    have h1 (q : positions n) : ∃ m : ℤ, x q - spread x e q = m := by
      by_cases hq : IsFree (tile x q)
      · exact ⟨0, by simp [he q hq]⟩
      · obtain ⟨m, hm⟩ := exists_intCast_eq_of_not_isFree hx hq
        exact ⟨m, by rw [spread_of_not_isFree hq, hm, sub_zero]⟩
    choose c hc using h1
    refine ⟨m - ∑ q with q.1.2 = j.1, c q, ?_⟩
    push_cast
    simp only [← hc, sum_sub_distrib, ← hm, rowSum]
    ring
  choose b hb using hrow
  set B : Matrix (FreeTile x) (FreeTile x) ℤ := (tilingMatrix x).submatrix r id with hB
  have h2 : (B.map (Int.cast : ℤ → ℝ)).mulVec e = fun t => (b (r t) : ℝ) :=
    funext fun t => hb (r t)
  have h3 : (B.map (Int.cast : ℤ → ℝ)).det • e =
      (B.map (Int.cast : ℤ → ℝ)).adjugate.mulVec fun t => (b (r t) : ℝ) := by
    rw [← h2, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h4 := congrFun h3 ⟨tile x p, hp⟩
  have h5 : (B.map (Int.cast : ℤ → ℝ)).adjugate = B.adjugate.map (Int.cast : ℤ → ℝ) :=
    ((Int.castRingHom ℝ).map_adjugate B).symm
  have h6 : (B.map (Int.cast : ℤ → ℝ)).det = (B.det : ℝ) := (Int.cast_det B).symm
  refine ⟨B.adjugate.mulVec (fun t => b (r t)) ⟨tile x p, hp⟩, ?_⟩
  rw [← he p hp, spread_of_isFree hp, ← h6, ← smul_eq_mul, ← Pi.smul_apply, h4, h5]
  simp [Matrix.mulVec, dotProduct]

open Classical in
/-- Every vertex for integers `lam i` and `mu i` has a nonzero determinant of a square submatrix of
its tiling matrix as a common denominator. -/
theorem exists_det_mul_eq_intCast
    (hx : x ∈ (gtPolytope n (fun i => lam i) fun i => mu i).extremePoints ℝ) :
    ∃ r : FreeTile x → Icc 2 (n - 1), ((tilingMatrix x).submatrix r id).det ≠ 0 ∧
      ∀ p, ∃ m : ℤ, (((tilingMatrix x).submatrix r id).det : ℝ) * x p = m := by
  obtain ⟨r, hr⟩ := (mem_extremePoints_iff_exists_det_ne_zero hx.1).1 hx
  exact ⟨r, hr, exists_det_submatrix_mul_eq_intCast hx.1 r⟩

/-- The absolute value of the determinant is at most the product of the sums of the absolute values
of the entries in the rows. -/
theorem abs_det_le_prod_sum {s : Type*} [Fintype s] [DecidableEq s] (B : Matrix s s ℤ) :
    |B.det| ≤ ∏ i, ∑ j, |B i j| := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  calc |∑ σ : Equiv.Perm s, Equiv.Perm.sign σ • ∏ i, B.transpose (σ i) i|
      ≤ ∑ σ : Equiv.Perm s, ∏ i, |B i (σ i)| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => le_of_eq ?_)
        rw [← abs_prod]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    _ = ∑ f ∈ univ.map ⟨fun σ : Equiv.Perm s => (σ : s → s), DFunLike.coe_injective⟩,
          ∏ i, |B i (f i)| := by simp
    _ ≤ ∑ f : s → s, ∏ i, |B i (f i)| :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun f _ _ =>
          prod_nonneg fun i _ => abs_nonneg _
    _ = ∏ i, ∑ j, |B i j| := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- The sum of the entries of the tiling matrix in the `j`-th row is at most `j`. -/
theorem sum_abs_tilingMatrix_le (x : positions n → ℝ) (j : Icc 2 (n - 1)) :
    ∑ t, |tilingMatrix x j t| ≤ (j : ℕ) := by
  classical
  simp only [tilingMatrix, Nat.abs_cast]
  norm_cast
  calc ∑ t : FreeTile x, #{p : positions n | p.1.2 = j.1 ∧ tile x p = t.1}
      = #(univ.biUnion fun t : FreeTile x =>
          ({p | p.1.2 = j.1 ∧ tile x p = t.1} : Finset (positions n))) := by
        refine (card_biUnion fun t _ u _ htu => disjoint_left.2 fun p hp hp' => htu ?_).symm
        exact Subtype.ext ((mem_filter.1 hp).2.2.symm.trans (mem_filter.1 hp').2.2)
    _ ≤ #(Icc 1 j.1) := by
        refine card_le_card_of_injOn (fun p => p.1.1) (fun p hp => ?_) fun p hp q hq hpq => ?_
        · simp only [coe_biUnion, Set.mem_iUnion, coe_filter, mem_univ, true_and,
            Set.mem_ofPred_eq, exists_prop] at hp
          obtain ⟨t, -, h, -⟩ := hp
          have := mem_positions.1 p.2
          exact mem_coe.2 (mem_Icc.2 ⟨this.1, h ▸ this.2.1⟩)
        · simp only [coe_biUnion, Set.mem_iUnion, coe_filter, mem_univ, true_and,
            Set.mem_ofPred_eq, exists_prop] at hp hq
          obtain ⟨t, -, h, -⟩ := hp
          obtain ⟨u, -, h', -⟩ := hq
          exact Subtype.ext (Prod.ext hpq (h.trans h'.symm))
    _ = j := by simp

/-- **A common denominator.** Let `lam i` and `mu i` be integers. For every vertex of the
Gelfand–Tsetlin polytope there is a positive integer `N ≤ (n - 1)!` such that the products of `N`
with the entries of the vertex are integers. -/
theorem exists_le_factorial_mul_eq_intCast
    (hx : x ∈ (gtPolytope n (fun i => lam i) fun i => mu i).extremePoints ℝ) :
    ∃ N : ℕ, 0 < N ∧ N ≤ (n - 1).factorial ∧ ∀ p, ∃ m : ℤ, (N : ℝ) * x p = m := by
  classical
  obtain ⟨r, hr, h⟩ := exists_det_mul_eq_intCast hx
  set D := ((tilingMatrix x).submatrix r id).det with hD
  have hinj : Function.Injective r := by
    intro s t hst
    by_contra hne
    exact hr (Matrix.det_zero_of_row_eq hne (by ext; simp [hst]))
  refine ⟨D.natAbs, Int.natAbs_pos.2 hr, ?_, fun p => ?_⟩
  · have h1 : |D| ≤ ∏ t, ((r t : ℕ) : ℤ) := (abs_det_le_prod_sum _).trans
      (prod_le_prod₀ (fun t _ => sum_nonneg fun _ _ => abs_nonneg _)
        fun t _ => sum_abs_tilingMatrix_le x (r t))
    have h2 : D.natAbs ≤ ∏ t, (r t : ℕ) := by
      rw [← Int.ofNat_le, Int.natCast_natAbs]
      exact_mod_cast h1
    refine h2.trans ?_
    calc ∏ t, (r t : ℕ) = ∏ j ∈ univ.image fun t => (r t : ℕ), j :=
          (prod_image (f := fun j => j) fun s _ t _ hst => hinj (Subtype.ext hst)).symm
      _ ≤ ∏ j ∈ Icc 1 (n - 1), j := by
          refine prod_le_prod_of_subset_of_one_le (fun j hj => ?_)
            fun j hj _ => (mem_Icc.1 hj).1
          obtain ⟨t, -, rfl⟩ := mem_image.1 hj
          have := mem_Icc.1 (r t).2
          exact mem_Icc.2 (by omega)
      _ = (n - 1).factorial := prod_Ico_id_eq_factorial _
  · obtain ⟨m, hm⟩ := h p
    rcases Int.natAbs_eq D with h1 | h1
    · refine ⟨m, ?_⟩
      rw [← hm, ← Int.cast_natCast, ← h1]
    · refine ⟨-m, ?_⟩
      have h2 : ((D.natAbs : ℕ) : ℤ) = -D := by omega
      rw [Int.cast_neg, ← hm, ← Int.cast_natCast, h2]
      push_cast
      ring

/-- The entries of a vertex are rational numbers with denominators at most `(n - 1)!`. -/
theorem exists_rat_den_le_factorial
    (hx : x ∈ (gtPolytope n (fun i => lam i) fun i => mu i).extremePoints ℝ) (p : positions n) :
    ∃ q : ℚ, x p = q ∧ q.den ≤ (n - 1).factorial := by
  obtain ⟨N, hN, hle, h⟩ := exists_le_factorial_mul_eq_intCast hx
  obtain ⟨m, hm⟩ := h p
  refine ⟨(m : ℚ) / (N : ℤ), ?_, le_trans (Nat.le_of_dvd hN ?_) hle⟩
  · have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    rw [eq_div_iff this, mul_comm, hm]
  · exact_mod_cast Rat.den_dvd m N

/-- **Denominators of vertices** (J. A. De Loera, T. B. McAllister, *Vertices of Gelfand-Tsetlin
polytopes*, arXiv:math/0309329, Proposition 2.5). Let `n ≥ 3` and let `lam i` and `mu i` be
integers. The denominators of the entries of the vertices of the Gelfand–Tsetlin polytope are less
than `(n - 1) ^ ((n + 1).choose 2 - n - 1)`. -/
theorem exists_rat_den_lt (hn : 3 ≤ n)
    (hx : x ∈ (gtPolytope n (fun i => lam i) fun i => mu i).extremePoints ℝ) (p : positions n) :
    ∃ q : ℚ, x p = q ∧ q.den < (n - 1) ^ ((n + 1).choose 2 - n - 1) := by
  obtain ⟨q, hq, hle⟩ := exists_rat_den_le_factorial hx p
  refine ⟨q, hq, hle.trans_lt ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 1 = m + 2 by omega]
  have h1 : (m + 2).factorial < (m + 2) ^ (m + 2) := by
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_lt_mul_of_pos_left ?_ (by omega)
    exact (Nat.factorial_le_pow (m + 1)).trans_lt (Nat.pow_lt_pow_left (by omega) (by omega))
  refine h1.trans_le (Nat.pow_le_pow_right (by omega) ?_)
  rw [Nat.choose_two_right, show m + 3 + 1 - 1 = m + 3 by omega]
  have h2 : 4 * m + 12 ≤ (m + 3 + 1) * (m + 3) := by nlinarith
  omega

end Denominators

/-! ### The case `n ≤ 4` -/

/-- For two finite sets of real numbers, not both empty and none of them with exactly one element,
there is a nonzero function on their union whose sums over both sets are zero. -/
theorem exists_sum_eq_zero_of_card_ne_one {A B : Finset ℝ} (hA : #A ≠ 1) (hB : #B ≠ 1)
    (hAB : (A ∪ B).Nonempty) :
    ∃ f : ℝ → ℝ, (∀ u ∉ A ∪ B, f u = 0) ∧ (∃ u ∈ A ∪ B, f u ≠ 0) ∧ ∑ u ∈ A, f u = 0 ∧
      ∑ u ∈ B, f u = 0 := by
  -- the functions with two or three nonzero values
  have key2 (a b : ℝ) (hab : a ≠ b) (ha : a ∈ A ∪ B) (hb : b ∈ A ∪ B) (h1 : a ∈ A ↔ b ∈ A)
      (h2 : a ∈ B ↔ b ∈ B) : ∃ f : ℝ → ℝ, (∀ u ∉ A ∪ B, f u = 0) ∧ (∃ u ∈ A ∪ B, f u ≠ 0) ∧
      ∑ u ∈ A, f u = 0 ∧ ∑ u ∈ B, f u = 0 := by
    refine ⟨fun u => (if u = a then 1 else 0) - if u = b then 1 else 0, fun u hu => ?_,
      ⟨a, ha, by simp [hab]⟩, ?_, ?_⟩
    · have h3 : u ≠ a := fun h => hu (h ▸ ha)
      have h4 : u ≠ b := fun h => hu (h ▸ hb)
      simp [h3, h4]
    · simp [sum_sub_distrib, h1]
    · simp [sum_sub_distrib, h2]
  have key3 (A B : Finset ℝ) (a b c : ℝ) (ha : a ∈ A ∧ a ∈ B) (hb : b ∈ A ∧ b ∉ B)
      (hc : c ∉ A ∧ c ∈ B) : ∃ f : ℝ → ℝ, (∀ u ∉ A ∪ B, f u = 0) ∧ (∃ u ∈ A ∪ B, f u ≠ 0) ∧
      ∑ u ∈ A, f u = 0 ∧ ∑ u ∈ B, f u = 0 := by
    have hab : a ≠ b := fun h => hb.2 (h ▸ ha.2)
    have hac : a ≠ c := fun h => hc.1 (h ▸ ha.1)
    refine ⟨fun u => ((if u = a then 1 else 0) - if u = b then 1 else 0) -
      if u = c then 1 else 0, fun u hu => ?_,
      ⟨a, mem_union_left _ ha.1, by simp [hab, hac]⟩, ?_, ?_⟩
    · have h3 : u ≠ a := fun h => hu (h ▸ mem_union_left _ ha.1)
      have h4 : u ≠ b := fun h => hu (h ▸ mem_union_left _ hb.1)
      have h5 : u ≠ c := fun h => hu (h ▸ mem_union_right _ hc.2)
      simp [h3, h4, h5]
    · simp [sum_sub_distrib, ha.1, hb.1, hc.1]
    · simp [sum_sub_distrib, ha.2, hb.2, hc.2]
  -- a second element of a set with at least one element
  have two {S : Finset ℝ} (hS : #S ≠ 1) {a : ℝ} (ha : a ∈ S) : ∃ b ∈ S, a ≠ b := by
    have h1 : 1 < #S := by
      have := card_pos.2 ⟨a, ha⟩
      omega
    obtain ⟨b, hb, hab⟩ := exists_mem_ne h1 a
    exact ⟨b, hb, hab.symm⟩
  by_cases hd : ∃ a, a ∈ A ∧ a ∈ B
  · obtain ⟨a, haA, haB⟩ := hd
    obtain ⟨b, hbA, hab⟩ := two hA haA
    obtain ⟨c, hcB, hac⟩ := two hB haB
    by_cases hbB : b ∈ B
    · exact key2 a b hab (mem_union_left _ haA) (mem_union_left _ hbA) (by simp [haA, hbA])
        (by simp [haB, hbB])
    by_cases hcA : c ∈ A
    · exact key2 a c hac (mem_union_left _ haA) (mem_union_left _ hcA) (by simp [haA, hcA])
        (by simp [haB, hcB])
    exact key3 A B a b c ⟨haA, haB⟩ ⟨hbA, hbB⟩ ⟨hcA, hcB⟩
  · push Not at hd
    obtain ⟨a, ha⟩ := hAB
    rcases mem_union.1 ha with h | h
    · obtain ⟨b, hb, hab⟩ := two hA h
      exact key2 a b hab ha (mem_union_left _ hb) (by simp [h, hb]) (by simp [hd a h, hd b hb])
    · obtain ⟨b, hb, hab⟩ := two hB h
      exact key2 a b hab ha (mem_union_right _ hb)
        (iff_of_false (fun h' => hd a h' h) fun h' => hd b h' hb) (iff_of_true h hb)

/-- **Integral vertices for `n ≤ 4`** (J. A. De Loera, T. B. McAllister, *Vertices of
Gelfand-Tsetlin polytopes*, arXiv:math/0309329, Proposition 2.3). Let `n ≤ 4` and let `lam i` and
`mu i` be integers. All entries of the vertices of the Gelfand–Tsetlin polytope are integers. -/
theorem exists_intCast_eq_of_le_four (hn : n ≤ 4) {lam mu : ℕ → ℤ} {x : positions n → ℝ}
    (hx : x ∈ (gtPolytope n (fun i => lam i) fun i => mu i).extremePoints ℝ) (p : positions n) :
    ∃ m : ℤ, x p = m := by
  classical
  by_contra hp
  -- the entries in the bottom row and in the top row are integers
  have hint (q : positions n) (hq : q.1.2 = 1 ∨ q.1.2 = n) : ∃ m : ℤ, x q = m :=
    exists_intCast_eq_of_not_isFree hx.1 fun h => by
      have := h q rfl
      tauto
  -- the entries of a row that are not integers are different
  let S (j : ℕ) : Finset (positions n) := {q | q.1.2 = j ∧ ¬ ∃ m : ℤ, x q = m}
  have hS {j : ℕ} {q : positions n} : q ∈ S j ↔ q.1.2 = j ∧ ¬ ∃ m : ℤ, x q = m := by simp [S]
  have hmid (q q' : positions n) (hq : ¬ ∃ m : ℤ, x q = m) (hj : q'.1.2 = q.1.2)
      (hlt : q.1.1 < q'.1.1) : x q ≠ x q' := by
    intro he
    have h1 := mem_positions.1 q.2
    have h2 := mem_positions.1 q'.2
    have h3 : q.1.2 ≠ 1 ∧ q.1.2 ≠ n := by
      constructor <;> exact fun h => hq (hint q (by tauto))
    by_cases h4 : q.1.2 = 2
    · let r : positions n := ⟨(1, 1), mem_positions.2 (by simp only; omega)⟩
      obtain ⟨m, hm⟩ := hint r (Or.inl rfl)
      have h5 := hx.1.1.le_left r q (by simp only [r]; omega) (by simp only [r]; omega)
      have h6 := hx.1.1.right_le r q' (by simp only [r]; omega) (by simp only [r]; omega)
      exact hq ⟨m, by linarith⟩
    · have h7 : q.1.2 = 3 ∧ n = 4 := by omega
      let r : positions n := ⟨(q.1.1 + 1, 4), mem_positions.2 (by simp only; omega)⟩
      obtain ⟨m, hm⟩ := hint r (Or.inr h7.2.symm)
      have h5 := hx.1.1.right_le q r (by simp only [r]; omega) rfl
      have h6 : x q' ≤ x r := by
        rcases (show q'.1.1 = q.1.1 + 1 ∨ q'.1.1 = q.1.1 + 2 by omega) with h | h
        · exact hx.1.1.le_left q' r (by simp only [r]; omega) (by simp only [r]; omega)
        · let s : positions n := ⟨(q.1.1 + 1, 3), mem_positions.2 (by simp only; omega)⟩
          let t : positions n := ⟨(q.1.1 + 2, 4), mem_positions.2 (by simp only; omega)⟩
          have h8 := hx.1.1.le_left s r rfl rfl
          have h9 := hx.1.1.right_le s t rfl rfl
          have h10 := hx.1.1.le_left q' t (by simp only [t]; omega) (by simp only [t]; omega)
          linarith
      exact hq ⟨m, by linarith⟩
  have hinj (j : ℕ) : Set.InjOn x (S j) := by
    intro q hq q' hq' he
    have h1 := hS.1 hq
    have h2 := hS.1 hq'
    rcases lt_trichotomy q.1.1 q'.1.1 with h | h | h
    · exact absurd he (hmid q q' h1.2 (h2.1.trans h1.1.symm) h)
    · exact Subtype.ext (Prod.ext h (h1.1.trans h2.1.symm))
    · exact absurd he.symm (hmid q' q h2.2 (h1.1.trans h2.1.symm) h)
  -- no row contains exactly one entry that is not an integer
  have hcard (j : ℕ) : #((S j).image x) ≠ 1 := by
    rw [card_image_of_injOn (hinj j)]
    intro h
    obtain ⟨q, hq⟩ := card_eq_one.1 h
    have hq' := hS.1 (hq ▸ mem_singleton_self q)
    obtain ⟨m, hm⟩ := exists_intCast_eq_rowSum hx.1 (mem_positions.1 q.2).2.2
    have h1 (r : positions n) :
        ∃ m : ℤ, r ∈ ({r | r.1.2 = q.1.2} : Finset _).erase q → x r = m := by
      by_cases h2 : ∃ m : ℤ, x r = m
      · exact ⟨h2.choose, fun _ => h2.choose_spec⟩
      · refine ⟨0, fun h3 => absurd ?_ (mem_erase.1 h3).1⟩
        rw [← mem_singleton, ← hq, hS]
        exact ⟨(mem_filter.1 (mem_erase.1 h3).2).2.trans hq'.1, h2⟩
    choose c hc using h1
    refine hq'.2 ⟨m - ∑ r ∈ ({r | r.1.2 = q.1.2} : Finset _).erase q, c r, ?_⟩
    push_cast
    rw [← sum_congr rfl hc, ← hm, rowSum,
      ← add_sum_erase _ x (show q ∈ ({r | r.1.2 = q.1.2} : Finset _) by simp)]
    ring
  -- a function of the values that moves the pattern
  have hrow (q : positions n) (hq : ¬ ∃ m : ℤ, x q = m) :
      x q ∈ (S 2).image x ∪ (S 3).image x := by
    have h1 := mem_positions.1 q.2
    have h2 : q.1.2 ≠ 1 ∧ q.1.2 ≠ n := by
      constructor <;> exact fun h => hq (hint q (by tauto))
    rcases (show q.1.2 = 2 ∨ q.1.2 = 3 by omega) with h | h
    · exact mem_union_left _ (mem_image_of_mem x (hS.2 ⟨h, hq⟩))
    · exact mem_union_right _ (mem_image_of_mem x (hS.2 ⟨h, hq⟩))
  obtain ⟨f, hf0, ⟨u, hu, hfu⟩, h2, h3⟩ :=
    exists_sum_eq_zero_of_card_ne_one (hcard 2) (hcard 3) ⟨x p, hrow p hp⟩
  have hfint (q : positions n) (hq : ∃ m : ℤ, x q = m) : f (x q) = 0 := by
    refine hf0 _ fun h => ?_
    rcases mem_union.1 h with h | h
    all_goals
      obtain ⟨r, hr, hrq⟩ := mem_image.1 h
      exact (hS.1 hr).2 (hrq ▸ hq)
  have hsum (j : ℕ) (hj : ∑ v ∈ (S j).image x, f v = 0) : rowSum (fun q => f (x q)) j = 0 := by
    rw [sum_image (hinj j)] at hj
    rw [rowSum, ← hj]
    refine (sum_subset (fun q hq => ?_) fun q hq hq' => ?_).symm
    · simp [(hS.1 hq).1]
    · refine hfint q ?_
      by_contra h
      exact hq' (hS.2 ⟨(mem_filter.1 hq).2, h⟩)
  have h0 := (mem_extremePoints_iff_forall hx.1).1 hx (fun q => f (x q))
    (fun q r _ h => by simp only [h]) (fun q hq => hfint q (hint q hq)) fun j hj => by
      have := mem_Icc.1 hj
      rcases (show j = 2 ∨ j = 3 by omega) with rfl | rfl
      · exact hsum 2 h2
      · exact hsum 3 h3
  have : ∃ q, x q = u := by
    rcases mem_union.1 hu with h | h
    all_goals
      obtain ⟨r, -, hr⟩ := mem_image.1 h
      exact ⟨r, hr⟩
  obtain ⟨q, rfl⟩ := this
  exact hfu (congrFun h0 q)

end TopComb.GelfandTsetlin
