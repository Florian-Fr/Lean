module

public import TopComb.LayerBounds.Main

/-!
# Concentrating weights on a face

For the Zykov estimate in Corollary 6.2 of arXiv:2611.08071 the objective
is a weighted face count. Putting the combined weight of two nonadjacent
vertices on one of them preserves or increases the count for at least
one choice of vertex. Iteration leaves a clique.
-/

@[expose] public section

open Finset TopComb.FacetPaths TopComb.LayerBounds

namespace TopComb.CliqueWeights

variable {ι : Type*} [DecidableEq ι] {x y : ι} {w : ι → ℕ}
  {C : Finset (Finset ι)} {T U : Finset ι}

/-- Weighted face count. -/
def score (C : Finset (Finset ι)) (w : ι → ℕ) : ℕ := ∑ T ∈ C, ∏ v ∈ T, w v

/-- Move all the weight of `y` to `x`. -/
def pool (w : ι → ℕ) (x y v : ι) : ℕ :=
  if v = x then w x + w y else if v = y then 0 else w v

theorem pool_away (hx : x ∉ T) (hy : y ∉ T) :
    ∏ v ∈ T, pool w x y v = ∏ v ∈ T, w v := by
  refine prod_congr rfl fun v hv => ?_
  simp [pool, ne_of_mem_of_not_mem hv hx, ne_of_mem_of_not_mem hv hy]

theorem pool_on (hx : x ∈ T) (hy : y ∉ T) :
    ∏ v ∈ T, pool w x y v = (w x + w y) * ∏ v ∈ T.erase x, w v := by
  rw [← mul_prod_erase _ _ hx, pool_away (notMem_erase _ _) (mt (mem_of_mem_erase) hy)]
  simp [pool]

theorem pool_zero (hy : y ∈ T) (hx : x ∉ T) :
    ∏ v ∈ T, pool w x y v = 0 :=
  prod_eq_zero hy (by simp [pool, ne_of_mem_of_not_mem hy hx])

theorem average (w : ι → ℕ) (h : ∀ T ∈ C, x ∈ T → y ∉ T) :
    (w x + w y) * score C w = w x * score C (pool w x y) + w y * score C (pool w y x) := by
  unfold score
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun T ht => ?_
  by_cases hx : x ∈ T
  · have hy := h T ht hx
    rw [pool_on hx hy, pool_zero hx hy, ← mul_prod_erase _ w hx]
    ring
  by_cases hy : y ∈ T
  · rw [pool_on hy hx, pool_zero hy hx, ← mul_prod_erase _ w hy]
    ring
  rw [pool_away hx hy, pool_away hy hx, add_mul]

theorem choose_pool (hx : 0 < w x) (h : ∀ T ∈ C, x ∈ T → y ∉ T) :
    score C w ≤ score C (pool w x y) ∨ score C w ≤ score C (pool w y x) := by
  by_contra! hl
  have hlt := add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hl.1 hx)
    (Nat.mul_le_mul_left (w y) hl.2.le)
  rw [← average w h, ← add_mul] at hlt
  exact lt_irrefl _ hlt

theorem pool_sum (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y) :
    ∑ v ∈ U.erase y, pool w x y v = ∑ v ∈ U, w v := by
  have hx' := mem_erase.mpr ⟨hne, hx⟩
  rw [← sum_erase_add _ w hy, ← sum_erase_add _ w hx', ← sum_erase_add _ (pool w x y) hx']
  have he : ∑ v ∈ (U.erase y).erase x, pool w x y v = ∑ v ∈ (U.erase y).erase x, w v := by
    refine sum_congr rfl fun v hv => ?_
    simp [pool, (mem_erase.mp hv).1, (mem_erase.mp (mem_erase.mp hv).2).1]
  rw [he]
  simp [pool, add_assoc]

/-- Weights indexed by an exact support. -/
def Supported (U : Finset ι) (w : ι → ℕ) := ∀ v, 0 < w v ↔ v ∈ U

theorem Supported.move (hw : Supported U w) (hx : x ∈ U) (hne : x ≠ y) :
    Supported (U.erase y) (pool w x y) := by
  intro v
  by_cases he : v = x
  · subst v
    have hp := (hw x).mpr hx
    simp [pool, hne, hx, Nat.add_pos_left hp]
  by_cases he' : v = y
  · simp [pool, he', hne.symm]
  simp [pool, he, he', hw v]


variable {S : Set (Finset ι)} {W : Finset ι} {q d : ℕ}

/-- Concentration on a single facet for a flag complex. -/
theorem concentrate (hf : FlagDiameter.Flag (faces S))
    (hv : ∀ x ∈ U, {x} ∈ faces S) (hw : Supported U w)
    (C : Finset (Finset ι)) (hc : ∀ T ∈ C, T ∈ faces S) :
    ∃ A ∈ S, ∃ g : ι → ℕ, (∑ v ∈ A, g v) = (∑ v ∈ U, w v) ∧
      (∀ v ∉ A, g v = 0) ∧ score C w ≤ score C g := by
  induction U using Finset.strongInductionOn generalizing w with
  | _ U ih =>
    by_cases h : ∀ x ∈ U, ∀ y ∈ U, {x, y} ∈ faces S
    · obtain ⟨A, ha, hus⟩ := hf U h
      have hz : ∀ v ∉ U, w v = 0 := fun v hn =>
        Nat.eq_zero_of_not_pos (mt (hw v).mp hn)
      exact ⟨A, ha, w, (sum_subset hus (fun v _ hn => hz v hn)).symm,
        fun v hn => hz v (mt (@hus v) hn), le_rfl⟩
    push Not at h
    obtain ⟨x, hx, y, hy, he⟩ := h
    have hne : x ≠ y := by
      rintro rfl
      exact he (by simpa using hv x hx)
    have hd : ∀ T ∈ C, x ∈ T → y ∉ T := by
      intro T ht hxt hyt
      exact he (faces_down (hc T ht) (insert_subset hxt (singleton_subset_iff.mpr hyt)))
    have step (a b : ι) (ha : a ∈ U) (hb : b ∈ U) (hne : a ≠ b)
        (hm : score C w ≤ score C (pool w a b)) :
        ∃ A ∈ S, ∃ g : ι → ℕ, (∑ v ∈ A, g v) = (∑ v ∈ U, w v) ∧
          (∀ v ∉ A, g v = 0) ∧ score C w ≤ score C g := by
      obtain ⟨A, hmA, g, heq, hz, hl⟩ := ih (U.erase b) (erase_ssubset hb)
        (fun v h => hv v (mem_of_mem_erase h)) (hw.move ha hne)
      exact ⟨A, hmA, g, heq.trans (pool_sum ha hb hne), hz, hm.trans hl⟩
    exact (choose_pool ((hw x).mpr hx) hd).elim (step x y hx hy hne) (step y x hy hx hne.symm)

omit [DecidableEq ι] in
/-- Restrict the weighted objective to the subsets of its supporting facet. -/
theorem restrict_score {A : Finset ι} (h : Pure S d W) (ha : A ∈ S)
    (hz : ∀ v ∉ A, w v = 0) :
    score (level S W q) w = ∑ T ∈ A.powersetCard q, ∏ v ∈ T, w v := by
  symm
  refine sum_subset (fun T ht => h.mem_level ha (mem_powersetCard.mp ht).1
    (mem_powersetCard.mp ht).2) ?_
  intro T ht hT
  have hs : ¬ T ⊆ A := fun hs => hT (mem_powersetCard.mpr ⟨hs, (level_spec.mp ht).1.2⟩)
  obtain ⟨v, hv, hv'⟩ := not_subset.mp hs
  exact prod_eq_zero hv (hz v hv')

/-- Scale each initial weight by `d` to make the target mean an integer. -/
theorem scale (S : Set (Finset ι)) (W : Finset ι) (q d : ℕ) :
    score (level S W q) (fun v => if v ∈ W then d else 0) =
      (level S W q).card * d ^ q := by
  unfold score
  rw [← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun T ht => ?_
  obtain ⟨⟨hs, hq⟩, _⟩ := level_spec.mp ht
  rw [← hq, ← prod_const]
  exact prod_congr rfl fun v hv => ite_eq_left (hs hv)

end TopComb.CliqueWeights
