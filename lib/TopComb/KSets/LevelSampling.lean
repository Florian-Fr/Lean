module

public import TopComb.KSets.GenericWalls
public import TopComb.KSets.LowestCellScheme
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Vertices of a level from vertices in small subarrangements

Consider `n` hyperplanes in general position in a space of dimension `d`, none of them vertical, and
their vertices of level `k`. Suppose that every subarrangement of `s` hyperplanes has at most
`N (s / (k + 1) + 1) ^ d` vertices of level `k`. Then the whole arrangement has at most
`C N (n / (k + 1)) ^ ⌊d/2⌋` vertices of level `k`, where `C` depends only on `d`.

For the proof let `S` be a random sample of the hyperplanes with probability `1 / (k + 1)`. A vertex
of level `k` lies in the bottommost cell of the arrangement of `S` with probability at least
`1 / 3`. The cell is divided into `O(|S| ^ ⌊d/2⌋ + 1)` simplices. The vertices of level `k` in a
simplex are vertices of level `k` in the arrangement of the hyperplanes that do not lie strictly
above the simplex, and in the average over the sample there are `O(k + 1)` of these.

## Main result

* `TopComb.KSets.ncard_vertices_level_eq_le_of_forall_subset`: the bound above, with the constant
  `TopComb.KSets.levelSamplingConstant d`.

## References

* P. K. Agarwal, B. Aronov, T. M. Chan, M. Sharir, *On levels in arrangements of lines, segments,
  planes, and triangles*, Discrete Comput. Geom. 19 (1998).
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 11.1.1.
-/

noncomputable section

open Module Real TopComb.AffineArrangement TopComb.Cuttings TopComb.FiniteSample
open scoped Nat

namespace TopComb.KSets

/-- The constant in `ncard_vertices_level_eq_le_of_forall_subset`. Here `m = d (d + 3) / 2` is the
number of the hyperplanes that define a simplex, and the last factors bound the expected number of
the simplices of one cell. -/
def levelSamplingConstant (d : ℕ) : ℝ :=
  3 * (80 * (d * (d + 3) / 2)! * 4 ^ (d * (d + 3) / 2) *
    (((d * (d + 3) / 2 : ℕ) + 1 : ℝ) ^ d * (2 ^ (d + 1) * d !)) *
    ((d : ℝ) ^ d * (2 * ((d + 1 : ℕ) + 1 : ℝ) ^ (d / 2)) * (((d / 2 : ℕ) + 1 : ℝ) ^ (d / 2) + 1)))

theorem levelSamplingConstant_pos (d : ℕ) : 0 < levelSamplingConstant d := by
  have : (0 : ℝ) < (d : ℝ) ^ d := by
    rcases d.eq_zero_or_pos with rfl | hd
    · simp
    · exact pow_pos (Nat.cast_pos.2 hd) _
  unfold levelSamplingConstant
  positivity

/-- `(1 - 1 / (k + 1)) ^ k ≥ 1 / 3`. -/
private theorem one_le_three_mul_pow (k : ℕ) : 1 ≤ 3 * (1 - 1 / (k + 1 : ℝ)) ^ k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · norm_num
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h1 : (1 + 1 / (k : ℝ)) ^ k ≤ 3 := by
    calc (1 + 1 / (k : ℝ)) ^ k ≤ exp (1 / k) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (1 / (k : ℝ))]) k
      _ = exp 1 := by rw [← exp_nat_mul, mul_one_div_cancel hk'.ne']
      _ ≤ 3 := exp_one_lt_three.le
  have h2 : (1 + 1 / (k : ℝ)) ^ k * (1 - 1 / (k + 1 : ℝ)) ^ k = 1 := by
    rw [← mul_pow]
    have : (1 + 1 / (k : ℝ)) * (1 - 1 / (k + 1 : ℝ)) = 1 := by
      field_simp
      ring
    rw [this, one_pow]
  have h3 : (0 : ℝ) ≤ (1 - 1 / (k + 1 : ℝ)) ^ k := by
    refine pow_nonneg (sub_nonneg.2 ((div_le_one (by positivity)).2 (by linarith))) k
  calc (1 : ℝ) = _ := h2.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 h3

/-- `(1 + x) ^ d ≤ 2 ^ (d + 1) d! exp (x / 2)`. -/
private theorem add_one_pow_le (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (x + 1) ^ d ≤ 2 ^ (d + 1) * d ! * exp (x / 2) := by
  have h1 := (le_max_right _ _).trans
    (RegionScheme.max_one_pow_le (by linarith : 0 ≤ x + 1) d)
  have h2 : exp ((x + 1) / 2) ≤ 2 * exp (x / 2) := by
    rw [add_div, exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    have h3 := exp_one_lt_d9
    have h4 : exp (1 / 2) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
    by_contra! h5
    nlinarith
  calc (x + 1) ^ d ≤ 2 ^ d * d ! * exp ((x + 1) / 2) := h1
    _ ≤ 2 ^ d * d ! * (2 * exp (x / 2)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] {f : ι → E →ᵃ[ℝ] ℝ} {u : E} {k : ℕ}

omit [FiniteDimensional ℝ E] in
/-- If all hyperplanes through `x` and all hyperplanes strictly below `x` belong to `H`, then a
vertex `x` of level `k` is a vertex of level `k` in the arrangement of `H`. -/
theorem vertex_level_of_subset {x : E} {H : Finset ι} (h1 : zeroIndices f x ⊆ H)
    (h2 : below f u x ⊆ H) :
    (zeroIndices (fun i : H => f i) x).card = (zeroIndices f x).card ∧
      level (fun i : H => f i) u x = level f u x := by
  classical
  constructor
  · rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext i
    simp only [Finset.mem_map, mem_zeroIndices, Function.Embedding.subtype_apply, Subtype.exists,
      exists_and_left, exists_prop]
    exact ⟨fun ⟨j, hj, _, hji⟩ => hji ▸ hj, fun hi => ⟨i, hi, h1 (mem_zeroIndices.2 hi), rfl⟩⟩
  · rw [level_comp_val, Finset.inter_eq_left.2 h2, level]

/-- **Vertices of level `k` from subarrangements.** Let `n ≥ 1` hyperplanes in a space of dimension
`d ≥ 1` be in general position, none of them vertical, and let `k ≥ 1`. If for every `s` any `s` of
the hyperplanes have at most `N (s / (k + 1) + 1) ^ d` vertices of level `k`, then all of them have
at most `C N (n / (k + 1)) ^ ⌊d/2⌋` vertices of level `k`, where `C` depends only on `d`. -/
theorem ncard_vertices_level_eq_le_of_forall_subset (hd : 0 < finrank ℝ E)
    (hf : IsGeneralPosition f) (hu : IsNonvertical f u) (hk : 0 < k) {N : ℝ} (hN0 : 0 ≤ N)
    (hN : ∀ H : Finset ι, ({v | (zeroIndices (fun i : H => f i) v).card = finrank ℝ E ∧
      level (fun i : H => f i) u v = k}.ncard : ℝ) ≤
        N * (H.card / (k + 1 : ℝ) + 1) ^ finrank ℝ E) :
    ({v | (zeroIndices f v).card = finrank ℝ E ∧ level f u v = k}.ncard : ℝ) ≤
      levelSamplingConstant (finrank ℝ E) * N *
        (Fintype.card ι / (k + 1 : ℝ)) ^ (finrank ℝ E / 2) := by
  classical
  set d := finrank ℝ E with hdef
  set m := d * (d + 3) / 2 with hm
  set n := Fintype.card ι
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hfin : {v | (zeroIndices f v).card = d ∧ level f u v = k}.Finite :=
    hf.finite_vertices.subset fun v hv => hv.1
  rcases Set.eq_empty_or_nonempty {v | (zeroIndices f v).card = d ∧ level f u v = k} with h0 | h0
  · rw [h0, Set.ncard_empty, Nat.cast_zero]
    have := levelSamplingConstant_pos d
    positivity
  -- there are more than `k` hyperplanes
  have hr : (1 : ℝ) ≤ n / (k + 1 : ℝ) := by
    obtain ⟨v, h1, h2⟩ := h0
    have h3 : level f u v + (zeroIndices f v).card ≤ n := level_add_card_le
    rw [one_le_div hk1]
    exact_mod_cast (show k + 1 ≤ n by omega)
  -- the forms that are positive below the hyperplanes
  let h : ι → E →ᵃ[ℝ] ℝ := fun i => (-(f i).linear u) • f i
  have hval : ∀ i x, h i x = -(f i x * (f i).linear u) := fun i x => by
    change -(f i).linear u * f i x = _
    ring
  have hh : IsGeneralPosition h :=
    (isGeneralPosition_smul_iff fun i => neg_ne_zero.2 (hu i)).2 hf
  obtain ⟨W, hW, hWb, hWY⟩ := exists_walls_of_isGeneralPosition hh hfin
  obtain ⟨ℓ, hl⟩ := exists_isGenericHeight (Sum.elim h W)
  let 𝒯 := lowestCellScheme h W hW hl
  set I := hfin.toFinset with hI
  have hmem : ∀ v, v ∈ I ↔ (zeroIndices f v).card = d ∧ level f u v = k := fun v =>
    hfin.mem_toFinset
  have hIc : {v | (zeroIndices f v).card = d ∧ level f u v = k}.ncard = I.card :=
    Set.ncard_eq_toFinset_card _ hfin
  let p : ℝ := 1 / (k + 1)
  have hp : 0 ≤ p := by positivity
  have hp2 : p ≤ 1 / 2 := by
    refine one_div_le_one_div_of_le two_pos ?_
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  -- the vertices in one simplex
  have key : ∀ S, ∀ Δ ∈ 𝒯.regions S, ((I.filter fun v => v ∈ convexHull ℝ (Set.range Δ)).card : ℝ) ≤
      N * ((m + 1 : ℝ) ^ d * (𝒯.excess p Finset.univ Δ + 1) ^ d) := by
    intro S Δ hS
    let H := 𝒯.conflict Δ ∪ 𝒯.defining Δ
    have h1 : ((I.filter fun v => v ∈ convexHull ℝ (Set.range Δ)).card : ℝ) ≤
        {v | (zeroIndices (fun i : H => f i) v).card = d ∧
          level (fun i : H => f i) u v = k}.ncard := by
      rw [← Set.ncard_coe_finset]
      refine Nat.cast_le.2 (Set.ncard_le_ncard (fun x hx => ?_)
        ((hf.restrict_val H).finite_vertices.subset fun v hv => hv.1))
      obtain ⟨hxI, hxΔ⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      obtain ⟨h1, h2⟩ := (hmem x).1 hxI
      have h3 : zeroIndices f x ⊆ H := fun i hi => by
        by_contra hiH
        obtain ⟨h5, h6⟩ := not_or.1 (mt Finset.mem_union.2 hiH)
        have h7 := pos_of_notMem_conflict hxΔ h5 h6
        rw [hval, mem_zeroIndices.1 hi, zero_mul, neg_zero] at h7
        exact lt_irrefl _ h7
      have h4 : below f u x ⊆ H := fun i hi => by
        by_contra hiH
        obtain ⟨h5, -⟩ := not_or.1 (mt Finset.mem_union.2 hiH)
        have h7 := nonneg_of_notMem_conflict hxΔ h5
        rw [hval] at h7
        linarith [mem_below.1 hi]
      obtain ⟨h5, h6⟩ := vertex_level_of_subset h3 h4
      exact ⟨h5.trans h1, h6.trans h2⟩
    refine h1.trans ((hN H).trans (mul_le_mul_of_nonneg_left ?_ hN0))
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have h2 : (H.card : ℝ) ≤ (𝒯.conflict Δ).card + m := by
      have h3 : (𝒯.defining Δ).card ≤ m := definedByAtMost_lowestCellScheme hW hl S Δ hS
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left h3 _)
    have h3 : 𝒯.excess p Finset.univ Δ = (𝒯.conflict Δ).card / (k + 1 : ℝ) := by
      rw [RegionScheme.excess, Finset.inter_univ, one_div_mul_eq_div]
    have h4 : (H.card : ℝ) / (k + 1) ≤ 𝒯.excess p Finset.univ Δ + m := by
      rw [h3, div_add' _ _ _ hk1.ne']
      refine div_le_div_of_nonneg_right (h2.trans ?_) hk1.le
      have : (0 : ℝ) ≤ m * k := by positivity
      nlinarith
    have h5 : 0 ≤ (m : ℝ) * 𝒯.excess p Finset.univ Δ :=
      mul_nonneg (Nat.cast_nonneg _) (𝒯.excess_nonneg hp Δ)
    nlinarith
  -- the vertices in the cell of the sample
  have h1 : ∀ S ⊆ (Finset.univ : Finset ι),
      ((I.filter fun v => Disjoint (below f u v) S).card : ℝ) ≤
        ∑ Δ ∈ 𝒯.regions S, N * ((m + 1 : ℝ) ^ d * (𝒯.excess p Finset.univ Δ + 1) ^ d) := by
    intro S _
    have h2 : (I.filter fun v => Disjoint (below f u v) S) ⊆ (𝒯.regions S).biUnion fun Δ =>
        I.filter fun v => v ∈ convexHull ℝ (Set.range Δ) := by
      intro x hx
      obtain ⟨hxI, hxS⟩ := Finset.mem_filter.1 hx
      obtain ⟨Δ, hΔ, hxΔ⟩ := exists_mem_lowestCellScheme (S := S) (x := x) hW hl hWb
        (fun b => (hWY x ((hmem x).1 hxI) b).le) fun a ha => by
          rw [hval, neg_nonneg]
          exact not_lt.1 fun h3 => Finset.disjoint_left.1 hxS (mem_below.2 h3) ha
      exact Finset.mem_biUnion.2 ⟨Δ, hΔ, Finset.mem_filter.2 ⟨hxI, hxΔ⟩⟩
    calc _ ≤ (((𝒯.regions S).biUnion fun Δ =>
          I.filter fun v => v ∈ convexHull ℝ (Set.range Δ)).card : ℝ) :=
          Nat.cast_le.2 (Finset.card_le_card h2)
      _ ≤ ∑ Δ ∈ 𝒯.regions S, ((I.filter fun v => v ∈ convexHull ℝ (Set.range Δ)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun Δ hΔ => key S Δ hΔ
  -- averages
  have h2 : (I.card : ℝ) * (1 - p) ^ k =
      bernoulliMean p Finset.univ fun S =>
        ((I.filter fun v => Disjoint (below f u v) S).card : ℝ) := by
    rw [bernoulliMean_card_filter, Finset.sum_congr rfl fun v hv => by
      rw [bernoulliProb_disjoint (Finset.subset_univ _), show (below f u v).card = k from
        ((hmem v).1 hv).2], Finset.sum_const, nsmul_eq_mul]
  set κ := d / 2 with hκ
  set r : ℝ := n / (k + 1 : ℝ) with hrdef
  set A : ℝ := (d : ℝ) ^ d * (2 * ((d + 1 : ℕ) + 1 : ℝ) ^ κ) with hA
  have h3 : 𝒯.SizeAtMost A κ := by
    have := sizeAtMost_lowestCellScheme hW hl
    rwa [Fintype.card_fin] at this
  have h4 : ∀ q, 0 ≤ q → q ≤ p → bernoulliMean q Finset.univ
      (fun S => ((𝒯.regions S).card : ℝ)) ≤ A * ((κ + 1) ^ κ + 1) * r ^ κ := fun q hq hqp =>
    RegionScheme.bernoulliMean_card_regions_le h3 hq (hqp.trans (hp2.trans (by norm_num))) hr (by
      rw [Finset.card_univ]
      calc q * (n : ℝ) ≤ p * n := mul_le_mul_of_nonneg_right hqp (Nat.cast_nonneg _)
        _ = r := one_div_mul_eq_div _ _)
  have h5 := RegionScheme.bernoulliMean_sum_excess_le (V := Finset.univ)
    (f := fun x => N * ((m + 1 : ℝ) ^ d * (x + 1) ^ d))
    (K := N * ((m + 1 : ℝ) ^ d * (2 ^ (d + 1) * d !)))
    (definedByAtMost_lowestCellScheme hW hl) hp hp2 h4 (by positivity) fun x hx => by
      have := add_one_pow_le d hx
      calc N * ((m + 1 : ℝ) ^ d * (x + 1) ^ d) ≤
          N * ((m + 1 : ℝ) ^ d * (2 ^ (d + 1) * d ! * exp (x / 2))) := by gcongr
        _ = _ := by ring
  have h6 : (I.card : ℝ) * (1 - p) ^ k ≤ _ :=
    h2.trans_le ((bernoulliMean_mono hp (hp2.trans (by norm_num)) h1).trans h5)
  rw [hIc]
  calc (I.card : ℝ) ≤ I.card * (3 * (1 - p) ^ k) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_three_mul_pow k)
    _ = 3 * (I.card * (1 - p) ^ k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by norm_num)
    _ = _ := by
      rw [levelSamplingConstant, ← hm, ← hκ, ← hA]
      ring

end TopComb.KSets
