module

public import TopComb.Combinatorics.RootProductSigns
public import TopComb.KSets.Duality
public import TopComb.KSets.Maxima
public import TopComb.Polytope.Cyclic

/-!
# Levels and k-facets of points on the moment curve

The points `(s, s², …, s^d, -s^(d+1))` form a moment curve of `ℝ^D`, `D = d + 1`, with the last
coordinate reflected. The hyperplane through the points with the parameters `s ∈ T`, `|T| = D`, has
the equation `∏_{t ∈ T} (s - t) = 0` along the curve, and the point with the parameter `s` lies
above the hyperplane if and only if this product is negative. So the numbers of the vertices of a
given level of the dual arrangement, and the numbers of the `k`-facets, are known from
`TopComb.card_filter_neg_prod_sub`. They show that the bound of Clarkson for the vertices of level
at most `k` has the right order of magnitude for all `k ≤ n - D`, and they give a lower bound for
the largest number of `k`-facets.

J. Matoušek, *Lectures on Discrete Geometry*, replaces each hyperplane of an arrangement with many
vertices of level zero by close parallel hyperplanes. Here a single arrangement serves for all `k`.

## Main definitions and results

* `TopComb.KSets.reflectedMomentPt`: the points of the curve.
* `TopComb.KSets.ncard_vertices_level_reflectedMomentPt`: **the number of the vertices of level
  `k`** of the dual arrangement of `n` points is
  `multichoose ⌈D/2⌉ k * multichoose (⌊D/2⌋ + 1) (n - D - k)`.
* `TopComb.KSets.ncard_kFacets_reflectedMomentPt`: **the number of the `k`-facets**.
* `TopComb.KSets.pow_mul_pow_le_ncard_vertices_level_le`: at least `c n ^ ⌊D/2⌋ (k + 1) ^ ⌈D/2⌉`
  vertices have level at most `k`.
* `TopComb.Vertical.exists_pow_mul_pow_le_ncard_vertices_level_le`: the same for a set of `n`
  nonvertical hyperplanes, for all `k ≤ n - D` at the same time.
* `TopComb.KSets.pow_mul_pow_le_mul_maxKFacets`: **the largest number of `k`-facets** of `n` points
  in `ℝ^D` is at least `c n ^ ⌊D/2⌋ (k + 1) ^ (⌈D/2⌉ - 1)`, if `k ≤ n / 2` and `k + D ≤ n`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Sections 6.3 and 11.1.
-/

@[expose] public section

open Module Finset EuclideanSpace TopComb.AffineArrangement TopComb.Vertical Polynomial Nat
open TopComb.Polytope

namespace TopComb.KSets

noncomputable section

variable {ι : Type*} {d k : ℕ} {t : ι → ℝ}

/-! ### The points and the hyperplanes through them -/

/-- The point `(s, s², …, s^d, -s^(d+1))` of `ℝ^(d+1)`. -/
def reflectedMomentPt (d : ℕ) (s : ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  (splitLast d).symm (momentPt d s, -s ^ (d + 1))

@[simp] theorem splitLast_reflectedMomentPt (s : ℝ) :
    splitLast d (reflectedMomentPt d s) = (momentPt d s, -s ^ (d + 1)) :=
  (splitLast d).apply_symm_apply _

/-- The dual point of the hyperplane that is given by the polynomial `P` along the curve. -/
def polynomialDualPt (d : ℕ) (P : ℝ[X]) : EuclideanSpace ℝ (Fin (d + 1)) :=
  (splitLast d).symm (WithLp.toLp 2 fun i : Fin d => P.coeff (i + 1), -P.coeff 0)

/-- The form of the dual hyperplane along the curve. -/
theorem verticalForm_polynomialDualPt {P : ℝ[X]} (hP : P.Monic) (hd : P.natDegree = d + 1)
    (s : ℝ) : verticalForm (polynomialDualPt d P) (reflectedMomentPt d s) = -P.eval s := by
  have h1 : P.coeff (d + 1) = 1 := hd ▸ hP
  rw [verticalForm_apply, splitLast_reflectedMomentPt, polynomialDualPt,
    LinearEquiv.apply_symm_apply, heightOver, eval_eq_sum_range, hd, sum_range_succ,
    sum_range_succ', h1, PiLp.inner_apply,
    ← Fin.sum_univ_eq_sum_range (fun i => P.coeff (i + 1) * s ^ (i + 1)) d]
  simp [mul_comm]
  ring

/-- Points of the moment curve with different parameters are in general position. -/
theorem inGeneralPosition_momentPt (ht : Function.Injective t) (D : ℕ) :
    InGeneralPosition fun i => momentPt D (t i) := by
  classical
  intro S hS
  rw [affineIndependent_iff_of_fintype]
  intro w hw h i
  rw [univ.weightedVSub_eq_linear_combination hw] at h
  have h1 := eq_zero_of_moment_dependence (D := D) (s := fun i : S => t i)
    (ht.comp Subtype.val_injective) (σ := univ) (by simpa using hS) w (by simp) hw h
  rw [h1, Pi.zero_apply]

theorem inGeneralPosition_reflectedMomentPt (ht : Function.Injective t) (d : ℕ) :
    InGeneralPosition fun i => reflectedMomentPt d (t i) := by
  classical
  intro S hS
  rw [affineIndependent_iff_of_fintype]
  intro w hw h i
  rw [univ.weightedVSub_eq_linear_combination hw] at h
  have h1 := eq_zero_of_moment_dependence (D := d + 1) (s := fun i : S => t i)
    (ht.comp Subtype.val_injective) (σ := univ) (by simpa using hS) w (by simp) hw ?_
  · rw [h1, Pi.zero_apply]
  · have h2 := congrArg (splitLast d) h
    rw [map_sum, map_zero] at h2
    simp only [map_smul, splitLast_reflectedMomentPt, Prod.smul_mk] at h2
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    rw [Prod.fst_sum] at h3
    rw [Prod.snd_sum] at h4
    ext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [sum_neg_distrib] using h4
    · simpa using congrArg (fun x => x j) h3

theorem isGeneralPosition_dualForms_reflectedMomentPt (ht : Function.Injective t) (d : ℕ) :
    IsGeneralPosition (dualForms fun i => reflectedMomentPt d (t i)) :=
  isGeneralPosition_verticalForm (inGeneralPosition_reflectedMomentPt ht d)
    (by simpa using inGeneralPosition_momentPt ht d)

/-! ### The levels of the vertices -/

variable [Fintype ι]

/-- The dual point of the hyperplane through the points with the indices in `T`. -/
def rootsDualPt (d : ℕ) (t : ι → ℝ) (T : Finset ι) : EuclideanSpace ℝ (Fin (d + 1)) :=
  polynomialDualPt d (∏ j ∈ T, (Polynomial.X - C (t j)))

omit [Fintype ι] in
theorem verticalForm_rootsDualPt {T : Finset ι} (hT : #T = d + 1) (s : ℝ) :
    verticalForm (rootsDualPt d t T) (reflectedMomentPt d s) = -∏ j ∈ T, (s - t j) := by
  have h1 : ∀ j ∈ T, (Polynomial.X - C (t j)).Monic := fun j _ => monic_X_sub_C _
  rw [rootsDualPt, verticalForm_polynomialDualPt (monic_prod_of_monic _ _ h1)
    (by rw [natDegree_prod_of_monic _ _ h1]; simp [hT]), eval_prod]
  simp

theorem zeroIndices_rootsDualPt (ht : Function.Injective t) {T : Finset ι} (hT : #T = d + 1) :
    zeroIndices (dualForms fun i => reflectedMomentPt d (t i)) (rootsDualPt d t T) = T := by
  ext i
  rw [mem_zeroIndices, verticalForm_comm, verticalForm_rootsDualPt hT, neg_eq_zero,
    prod_eq_zero_iff]
  simp [sub_eq_zero, ht.eq_iff]

theorem level_rootsDualPt {T : Finset ι} (hT : #T = d + 1) :
    level (dualForms fun i => reflectedMomentPt d (t i)) (up d) (rootsDualPt d t T) =
      #{i | ∏ j ∈ T, (t i - t j) < 0} := by
  rw [level_dualForms, ← Set.ncard_coe_finset]
  simp [verticalForm_rootsDualPt hT]

/-- **The number of the vertices of level `k`** of the arrangement in `ℝ^D`, `D = d + 1`, that is
dual to `n = D + k + m` points `(s, …, s^d, -s^(d+1))`. The arrangement is simple, and its vertices
are the points on `D` hyperplanes. -/
theorem ncard_vertices_level_reflectedMomentPt (ht : Function.Injective t) (d k m : ℕ)
    (hι : Fintype.card ι = d + 1 + k + m) :
    {v | (zeroIndices (dualForms fun i => reflectedMomentPt d (t i)) v).card = d + 1 ∧
      level (dualForms fun i => reflectedMomentPt d (t i)) (up d) v = k}.ncard =
        multichoose ((d + 2) / 2) k * multichoose ((d + 1) / 2 + 1) m := by
  classical
  have hf := isGeneralPosition_dualForms_reflectedMomentPt ht d
  rw [← card_filter_neg_prod_sub_family ht (d + 1) k m hι, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun T _ => rootsDualPt d t T) (fun T hT => ?_) (fun T T' hT hT' h => ?_)
    fun v hv => ?_
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 hT)
    exact ⟨by rw [zeroIndices_rootsDualPt ht h1, h1], by rw [level_rootsDualPt h1, h2]⟩
  · rw [← zeroIndices_rootsDualPt ht (mem_filter.1 (mem_coe.1 hT)).2.1, h,
      zeroIndices_rootsDualPt ht (mem_filter.1 (mem_coe.1 hT')).2.1]
  · obtain ⟨h1, h2⟩ := hv
    have h3 : v = rootsDualPt d t
        (zeroIndices (dualForms fun i => reflectedMomentPt d (t i)) v) :=
      hf.eq_of_zeroIndices (by rw [h1, finrank_euclideanSpace_fin]) fun i hi => by
        rw [← mem_zeroIndices, zeroIndices_rootsDualPt ht h1, mem_zeroIndices, hi]
    refine ⟨_, mem_coe.2 (mem_filter.2 ⟨mem_univ _, h1, ?_⟩), h3.symm⟩
    rw [← level_rootsDualPt h1, ← h3, h2]

/-- **The number of the vertices with `k` hyperplanes above them.** -/
theorem ncard_vertices_level_neg_reflectedMomentPt (ht : Function.Injective t) (d k m : ℕ)
    (hι : Fintype.card ι = d + 1 + k + m) :
    {v | (zeroIndices (dualForms fun i => reflectedMomentPt d (t i)) v).card = d + 1 ∧
      level (dualForms fun i => reflectedMomentPt d (t i)) (-up d) v = k}.ncard =
        multichoose ((d + 2) / 2) m * multichoose ((d + 1) / 2 + 1) k := by
  have hu : AffineArrangement.IsNonvertical (dualForms fun i => reflectedMomentPt d (t i)) (up d) :=
    isNonvertical_verticalForm _
  rw [← ncard_vertices_level_reflectedMomentPt ht d m k (by omega)]
  congr 1
  ext v
  refine and_congr_right fun h1 => ?_
  have h2 := hu.level_add_card_add_level v
  omega

/-- **The number of the `k`-facets** of `n = D + k + m` points `(s, …, s^d, -s^(d+1))` in `ℝ^D`,
`D = d + 1`. For `D = 2` there are `n` of them. -/
theorem ncard_kFacets_reflectedMomentPt (ht : Function.Injective t) (d k m : ℕ)
    (hι : Fintype.card ι = d + 1 + k + m) :
    (kFacets (fun i => reflectedMomentPt d (t i)) k).ncard =
      multichoose ((d + 2) / 2) k * multichoose ((d + 1) / 2 + 1) m +
        multichoose ((d + 2) / 2) m * multichoose ((d + 1) / 2 + 1) k := by
  rw [ncard_kFacets_eq_ncard_vertices (inGeneralPosition_reflectedMomentPt ht d)
    (by simpa using inGeneralPosition_momentPt ht d),
    ncard_vertices_level_reflectedMomentPt ht d k m hι,
    ncard_vertices_level_neg_reflectedMomentPt ht d k m hι]

/-! ### Lower bounds -/

/-- **Many vertices of level at most `k`**: the arrangement in `ℝ^D`, `D = d + 1`, that is dual to
`n` points `(s, …, s^d, -s^(d+1))` has, for all `k ≤ n - D`, at least
`c n ^ ⌊D/2⌋ (k + 1) ^ ⌈D/2⌉` vertices of level at most `k`, where `c` depends only on `D`. -/
theorem pow_mul_pow_le_ncard_vertices_level_le (ht : Function.Injective t)
    (hk : k + (d + 1) ≤ Fintype.card ι) :
    Fintype.card ι ^ ((d + 1) / 2) * (k + 1) ^ ((d + 2) / 2) ≤
      (d + 2) ^ ((d + 1) / 2) * 2 ^ ((d + 2) / 2) * ((d + 1) / 2)! * ((d + 2) / 2)! *
        {v | (zeroIndices (dualForms fun i => reflectedMomentPt d (t i)) v).card = d + 1 ∧
          level (dualForms fun i => reflectedMomentPt d (t i)) (up d) v ≤ k}.ncard := by
  refine (pow_mul_pow_le_sum_multichoose (by omega) hk).trans (le_of_eq ?_)
  congr 1
  have hf := isGeneralPosition_dualForms_reflectedMomentPt ht d
  have hfin : {v | (zeroIndices (dualForms fun i => reflectedMomentPt d (t i)) v).card = d + 1 ∧
      level (dualForms fun i => reflectedMomentPt d (t i)) (up d) v ≤ k}.Finite := by
    have := hf.finite_vertices
    rw [finrank_euclideanSpace_fin] at this
    exact this.subset fun v hv => hv.1
  rw [Set.ncard_eq_toFinset_card _ hfin, card_eq_sum_card_fiberwise (t := range (k + 1))
    (f := level (dualForms fun i => reflectedMomentPt d (t i)) (up d))
    fun v hv => mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (hfin.mem_toFinset.1 hv).2))]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [← ncard_vertices_level_reflectedMomentPt ht d j (Fintype.card ι - (d + 1) - j) (by omega),
    ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, coe_filter, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨h1, rfl⟩
    exact ⟨⟨h1, by omega⟩, rfl⟩
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩

omit [Fintype ι] in
/-- **The largest number of `k`-facets**: for `D ≥ 1`, `k + D ≤ n` and `2 k ≤ n` there are `n`
points in general position in `ℝ^D` with at least `c n ^ ⌊D/2⌋ (k + 1) ^ (⌈D/2⌉ - 1)` `k`-facets,
where `c = 1 / ((2 D) ^ ⌊D/2⌋ ⌊D/2⌋! (⌈D/2⌉ - 1)!)`. -/
theorem pow_mul_pow_le_mul_maxKFacets {D n k : ℕ} (hD : 1 ≤ D) (hk : k + D ≤ n)
    (hkn : 2 * k ≤ n) :
    n ^ (D / 2) * (k + 1) ^ ((D + 1) / 2 - 1) ≤
      (2 * D) ^ (D / 2) * (D / 2)! * ((D + 1) / 2 - 1)! * maxKFacets D n k := by
  refine (pow_mul_pow_le_mul_multichoose hD hk hkn).trans (Nat.mul_le_mul_left _ ?_)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have ht : Function.Injective fun i : Fin n => (i : ℝ) := fun i j h =>
    Fin.ext (Nat.cast_injective (R := ℝ) h)
  have h1 := ncard_kFacets_le_maxKFacets (inGeneralPosition_reflectedMomentPt ht d) k
  rw [ncard_kFacets_reflectedMomentPt ht d k (n - (d + 1) - k)
    (by rw [Fintype.card_fin]; omega), Nat.card_fin] at h1
  exact (Nat.le_add_right _ _).trans h1

end

end TopComb.KSets

/-! ### Sets of hyperplanes -/

namespace TopComb.Vertical

open TopComb.KSets

/-- **Clarkson's bound for levels has the right order**: for `D = d + 1` and `n` there is a set `H`
of `n` nonvertical hyperplanes in `ℝ^D` such that for all `k ≤ n - D` at least
`c n ^ ⌊D/2⌋ (k + 1) ^ ⌈D/2⌉` vertices have level at most `k`, where
`c = 1 / ((D + 1) ^ ⌊D/2⌋ 2 ^ ⌈D/2⌉ ⌊D/2⌋! ⌈D/2⌉!)`. The set `H` is simple: any `D` of the
hyperplanes have exactly one common point, and any `D + 1` have none. -/
theorem exists_pow_mul_pow_le_ncard_vertices_level_le (d n : ℕ) :
    ∃ H : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1)))), #H = n ∧
      (∀ h ∈ H, IsNonvertical h) ∧
      (∀ T ⊆ H, #T = d + 1 →
        ∃ x, ⋂ h ∈ T, (h : Set (EuclideanSpace ℝ (Fin (d + 1)))) = {x}) ∧
      (∀ T ⊆ H, #T = d + 2 → ⋂ h ∈ T, (h : Set (EuclideanSpace ℝ (Fin (d + 1)))) = ∅) ∧
      ∀ k, k + (d + 1) ≤ n → n ^ ((d + 1) / 2) * (k + 1) ^ ((d + 2) / 2) ≤
        (d + 2) ^ ((d + 1) / 2) * 2 ^ ((d + 2) / 2) * ((d + 1) / 2)! * ((d + 2) / 2)! *
          {x | (∃ T ⊆ H, ⋂ h ∈ T, (h : Set (EuclideanSpace ℝ (Fin (d + 1)))) = {x}) ∧
            {h | h ∈ H ∧ IsAbove x h}.ncard ≤ k}.ncard := by
  classical
  let p : Fin n → EuclideanSpace ℝ (Fin (d + 1)) := fun i => reflectedMomentPt d (i : ℝ)
  have ht : Function.Injective fun i : Fin n => (i : ℝ) := fun i j h =>
    Fin.ext (Nat.cast_injective (R := ℝ) h)
  have hf : IsGeneralPosition (dualForms p) := isGeneralPosition_dualForms_reflectedMomentPt ht d
  have hp : Function.Injective p := fun i j h => by
    have h1 := congrArg (fun x => (splitLast d x).2) h
    simp only [p, splitLast_reflectedMomentPt, neg_inj] at h1
    exact ht ((pow_left_inj₀ (by positivity) (by positivity) d.succ_ne_zero).1 h1)
  let e : Fin n ↪ AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
    ⟨fun i => dual (p i), dual_injective.comp hp⟩
  have hinter : ∀ T : Finset (Fin n), ⋂ h ∈ T.map e, (h : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      {x | ∀ i ∈ T, dualForms p i x = 0} := fun T => by
    ext x
    simp only [Set.mem_iInter, mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      Set.mem_ofPred_eq, SetLike.mem_coe, ← hyperplane_verticalForm, mem_hyperplane, e,
      Function.Embedding.coeFn_mk]
  have hsub : ∀ T ⊆ univ.map e, ∃ S : Finset (Fin n), S.map e = T := fun T hT => by
    obtain ⟨S, -, hS⟩ := subset_map_iff.1 hT
    exact ⟨S, hS.symm⟩
  have hsingle : ∀ S : Finset (Fin n), #S = d + 1 → ∀ v ∈ {x | ∀ i ∈ S, dualForms p i x = 0},
      {x | ∀ i ∈ S, dualForms p i x = 0} = {v} := fun S hS v hv => by
    have h1 : S ⊆ zeroIndices (dualForms p) v := fun i hi => mem_zeroIndices.2 (hv i hi)
    have h2 := hf.card_le (mem_flat_zeroIndices (f := dualForms p) (x := v))
    rw [finrank_euclideanSpace_fin] at h2
    have h3 := eq_of_subset_of_card_le h1 (by omega)
    refine Set.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => ?_⟩
    exact (hf.eq_of_zeroIndices (by rw [← h3, hS, finrank_euclideanSpace_fin]) fun i hi =>
      hw i (h3 ▸ mem_zeroIndices.2 hi)).symm
  refine ⟨univ.map e, by simp, ?_, ?_, ?_, fun k hk => ?_⟩
  · intro h hh
    obtain ⟨i, -, rfl⟩ := mem_map.1 hh
    exact isNonvertical_dual _
  · intro T hT hT'
    obtain ⟨S, rfl⟩ := hsub T hT
    rw [card_map] at hT'
    obtain ⟨v, hv⟩ := ((hf S).1 (by rw [hT', finrank_euclideanSpace_fin])).1
    exact ⟨v, by rw [hinter, hsingle S hT' v (mem_flat.1 hv).2]⟩
  · intro T hT hT'
    obtain ⟨S, rfl⟩ := hsub T hT
    rw [card_map] at hT'
    rw [hinter, Set.eq_empty_iff_forall_notMem]
    exact fun v hv => (hf S).2 (by rw [hT', finrank_euclideanSpace_fin]; omega)
      ⟨v, mem_flat.2 ⟨AffineSubspace.mem_top _ _ v, hv⟩⟩
  · have h1 := pow_mul_pow_le_ncard_vertices_level_le (d := d) (k := k) ht
      (by rwa [Fintype.card_fin])
    rw [Fintype.card_fin] at h1
    refine h1.trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard ?_ ?_))
    · rintro v ⟨h2, h3⟩
      refine ⟨⟨(zeroIndices (dualForms p) v).map e, map_subset_map.2 (subset_univ _), ?_⟩, ?_⟩
      · rw [hinter, hsingle _ h2 v fun i hi => mem_zeroIndices.1 hi]
      · refine le_trans (le_of_eq ?_) h3
        rw [level_verticalForm_eq_card_points, ← Set.ncard_coe_finset,
          ← Set.ncard_image_of_injective _ e.injective]
        congr 1
        ext h
        simp only [Set.mem_ofPred_eq, mem_map, mem_univ, true_and, coe_filter, Set.mem_image]
        constructor
        · rintro ⟨⟨i, rfl⟩, h4⟩
          exact ⟨i, isAbove_dual_comm.1 h4, rfl⟩
        · rintro ⟨i, h4, rfl⟩
          exact ⟨⟨i, rfl⟩, isAbove_dual_comm.1 h4⟩
    · let F : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1)))) →
          Set (EuclideanSpace ℝ (Fin (d + 1))) := fun T => ⋂ h ∈ T, h
      refine (((univ.map e).powerset.finite_toSet.image F).preimage
        Set.singleton_injective.injOn).subset ?_
      rintro x ⟨⟨T, hT, hx⟩, -⟩
      exact ⟨T, mem_coe.2 (mem_powerset.2 hT), hx⟩

end TopComb.Vertical
