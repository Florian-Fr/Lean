module

public import TopComb.ProductTverberg.ConfigurationSpace

/-!
# The map from the configuration space to the join of simplices on an array

A point `z` of the join of the spaces `configFactor p n i`, `i = 0, …, m`, has weights `t i ≥ 0`
with sum `1` and points `x i` in the factors. With `s i = t i / max_k t k` the map `productMap`
sends `z` to the `p`-tuple of functions

  `w j v = p⁻¹ ∏ i, ((1 - s i) / n + s i * x i j (v i))`

on the array `Fin (m + 1) → Fin n`.

* `productMap_nonneg`, `sum_productMap`: the functions `w j` are nonnegative and have total sum `1`,
  so `productMap z` is a point of the join of `p` copies of the simplex on the array.
* `continuous_productMap`, `productMap_smul`: the map is continuous and equivariant for the
  permutations of the `p` copies.
* `exists_productMap_ne_zero_imp`: for a direction `i` of maximal weight, `s i = 1`, so
  `w j v ≠ 0` implies `x i j (v i) ≠ 0`. As the supports of the vectors `x i j` are pairwise
  disjoint, the supports of the functions `w j` lie in disjoint sets of layers in direction `i`.

This map takes the place of the composite `T → N → K` in the proof of Theorem 1 of arXiv:2412.16055.
-/

@[expose] public section

noncomputable section

open Set Finset

namespace TopComb.ProductTverberg

variable {p n m : ℕ}

/-- The join of the spaces `configFactor p n i` for `i = 0, …, m`. -/
abbrev ConfigSpace (p n m : ℕ) : Type :=
  IteratedJoin fun i : Fin (m + 1) => configFactor p n i

/-- The largest weight of a point of the join. -/
def maxWeight (z : ConfigSpace p n m) : ℝ :=
  univ.sup' univ_nonempty z.weight

theorem weight_le_maxWeight (z : ConfigSpace p n m) (i : Fin (m + 1)) : z.weight i ≤ maxWeight z :=
  le_sup' z.weight (Finset.mem_univ i)

theorem exists_weight_eq_maxWeight (z : ConfigSpace p n m) : ∃ i, z.weight i = maxWeight z := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty z.weight
  exact ⟨i, hi.symm⟩

theorem maxWeight_pos (z : ConfigSpace p n m) : 0 < maxWeight z := by
  by_contra! h
  have := z.sum_weight
  rw [Finset.sum_eq_zero fun i _ =>
    le_antisymm ((weight_le_maxWeight z i).trans h) (z.weight_nonneg i)] at this
  exact zero_ne_one this

theorem continuous_maxWeight : Continuous (maxWeight (p := p) (n := n) (m := m)) :=
  Continuous.finset_sup'_apply _ fun i _ => IteratedJoin.continuous_weight i

theorem maxWeight_smul (π : Equiv.Perm (Fin p)) (z : ConfigSpace p n m) :
    maxWeight (π • z) = maxWeight z := by
  unfold maxWeight
  congr 1
  exact funext fun i => IteratedJoin.weight_smul π z i

/-- The factor `(1 - s) / n + s * x j w` of the map for the direction `i`, where `s` is the weight
of the direction divided by the largest weight. -/
def directionFactor (z : ConfigSpace p n m) (i : Fin (m + 1)) (j : Fin p) (w : Fin n) : ℝ :=
  (1 - (maxWeight z)⁻¹ * z.weight i) / n + (maxWeight z)⁻¹ * (z.weight i * (z.coord i).1 j w)

theorem continuous_directionFactor (i : Fin (m + 1)) (j : Fin p) (w : Fin n) :
    Continuous fun z : ConfigSpace p n m => directionFactor z i j w := by
  have hM : Continuous fun z : ConfigSpace p n m => (maxWeight z)⁻¹ :=
    continuous_maxWeight.inv₀ fun z => (maxWeight_pos z).ne'
  have h1 := IteratedJoin.continuous_weight (X := fun i : Fin (m + 1) => configFactor p n i) i
  have h2 := IteratedJoin.continuous_weight_smul (X := fun i : Fin (m + 1) => configFactor p n i) i
    (g := fun x => x.1 j w)
    ((continuous_apply w).comp ((continuous_apply j).comp continuous_subtype_val))
  exact ((continuous_const.sub (hM.mul h1)).div_const _).add (hM.mul h2)

theorem directionFactor_nonneg (z : ConfigSpace p n m) (i : Fin (m + 1)) (j : Fin p) (w : Fin n) :
    0 ≤ directionFactor z i j w := by
  have hM := maxWeight_pos z
  have h : (maxWeight z)⁻¹ * z.weight i ≤ 1 := by
    rw [inv_mul_le_iff₀ hM, mul_one]
    exact weight_le_maxWeight z i
  exact add_nonneg (div_nonneg (sub_nonneg.2 h) (Nat.cast_nonneg _))
    (mul_nonneg (inv_nonneg.2 hM.le) (mul_nonneg (z.weight_nonneg i) ((z.coord i).2.1 j w)))

theorem directionFactor_smul (π : Equiv.Perm (Fin p)) (z : ConfigSpace p n m) (i : Fin (m + 1))
    (j : Fin p) (w : Fin n) :
    directionFactor (π • z) i j w = directionFactor z i (π.symm j) w := by
  have h := IteratedJoin.weight_smul_coord_smul π z i fun x => x.1 j w
  simp only [smul_eq_mul] at h
  rw [directionFactor, h, maxWeight_smul, IteratedJoin.weight_smul]
  rfl

theorem sum_directionFactor (hn : n ≠ 0) (z : ConfigSpace p n m) (i : Fin (m + 1)) (j : Fin p) :
    ∑ w, directionFactor z i j w = 1 - (maxWeight z)⁻¹ * z.weight i +
      (maxWeight z)⁻¹ * z.weight i * ∑ w, (z.coord i).1 j w := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [directionFactor, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum, mul_div_cancel₀ _ hn', mul_assoc]

/-- The map from the configuration space to the `p`-tuples of functions on the array:
`w j v = p⁻¹ ∏ i, ((1 - s i) / n + s i * x i j (v i))`. -/
def productMap (z : ConfigSpace p n m) (j : Fin p) (v : Fin (m + 1) → Fin n) : ℝ :=
  (p : ℝ)⁻¹ * ∏ i, directionFactor z i j (v i)

theorem continuous_productMap : Continuous (productMap (p := p) (n := n) (m := m)) :=
  continuous_pi fun j => continuous_pi fun v =>
    continuous_const.mul (continuous_finsetProd _ fun i _ => continuous_directionFactor i j (v i))

theorem productMap_nonneg (z : ConfigSpace p n m) (j : Fin p) (v : Fin (m + 1) → Fin n) :
    0 ≤ productMap z j v :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.prod_nonneg fun i _ => directionFactor_nonneg z i j (v i))

theorem productMap_smul (π : Equiv.Perm (Fin p)) (z : ConfigSpace p n m) :
    productMap (π • z) = tupAct π (productMap z) := by
  funext j v
  simp only [productMap, directionFactor_smul, tupAct_apply]

theorem sum_productMap (hp : p ≠ 0) (hn : n ≠ 0) (z : ConfigSpace p n m) :
    ∑ j, ∑ v, productMap z j v = 1 := by
  have h (j : Fin p) : ∑ v, productMap z j v =
      (p : ℝ)⁻¹ * (1 - (maxWeight z)⁻¹ * z.weight 0 +
        (maxWeight z)⁻¹ * z.weight 0 * ∑ w, (z.coord 0).1 j w) := by
    simp only [productMap]
    rw [← Finset.mul_sum, ← Fintype.prod_sum, Fin.prod_univ_succ, Finset.prod_eq_one, mul_one,
      sum_directionFactor hn]
    intro i _
    rw [sum_directionFactor hn, (z.coord i.succ).2.2.2.2 (Fin.succ_ne_zero i) j]
    ring
  rw [Finset.sum_congr rfl fun j _ => h j, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, (z.coord 0).2.2.2.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  field_simp
  ring

/-- For a direction `i` of maximal weight, `productMap z j v ≠ 0` only if the `j`-th vector of the
point of the factor `i` is nonzero at `v i`. -/
theorem exists_productMap_ne_zero_imp (z : ConfigSpace p n m) :
    ∃ i, ∀ j v, productMap z j v ≠ 0 → (z.coord i).1 j (v i) ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_weight_eq_maxWeight z
  refine ⟨i, fun j v h h0 => h ?_⟩
  have h1 : directionFactor z i j (v i) = 0 := by
    rw [directionFactor, h0, hi, inv_mul_cancel₀ (maxWeight_pos z).ne']
    simp
  rw [productMap, Finset.prod_eq_zero (Finset.mem_univ i) h1, mul_zero]

end TopComb.ProductTverberg
