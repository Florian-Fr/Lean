module

public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Order.Lattice

/-!
# Numerable covers indexed by the number of largest coordinates

For a locally finite partition of unity `(t_b)` on a space `Z` and a finite set `S` of indices,
let `U(S)` be the set of points at which every `t_i`, `i ∈ S`, is larger than every `t_j`,
`j ∉ S`. Following T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), (6.12), the sets
`U_n = ⋃_{|S| = n} U(S)` form a numerable cover of `Z`:

* `rankSet t S`: the set `U(S)`; `eq_of_card_eq_of_rankSet`: `U(S)` and `U(T)` are disjoint for
  `S ≠ T` with `|S| = |T|`;
* `rankFun t S`: the continuous function `max(0, min_{i ∈ S} t_i - sup_{j ∉ S} t_j)`, positive
  exactly inside `U(S)` up to the boundary (`support_rankFun_subset`);
* `rankPartition t`: the partition of unity `(v_n)` by `v_n = q_n / Σ q_m`, `q_n = Σ_{|S| = n} q_S`,
  with `support v_n ⊆ U_n` (`support_rankPartition_subset`) and `v_0 = 0`;
* `rankPartition_apply_eq`, `rankFun_apply_eq`: all these functions at a point depend only on
  the values `t_b` there (so they are invariant when the `t_b` are).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function

namespace TopComb

variable {B Z : Type*} [TopologicalSpace Z] (t : PartitionOfUnity B Z)

/-- The set `U(S)` of tom Dieck, *Transformation Groups*, p. 48: `t_j(z) < t_i(z)` for `i ∈ S`
and `j ∉ S`. -/
def rankSet (S : Finset B) : Set Z :=
  {z | ∀ i ∈ S, ∀ j ∉ S, t j z < t i z}

/-- `U(S) ∩ U(T) ≠ ∅` and `|S| = |T|` imply `S = T`. -/
theorem eq_of_card_eq_of_rankSet {S T : Finset B} (hc : S.card = T.card)
    (h : (rankSet t S ∩ rankSet t T).Nonempty) : S = T := by
  obtain ⟨z, hS, hT⟩ := h
  by_contra hne
  obtain ⟨i, hiS, hiT⟩ : ∃ i ∈ S, i ∉ T := by
    by_contra h'
    push Not at h'
    exact hne (Finset.eq_of_subset_of_card_le h' hc.ge)
  obtain ⟨j, hjT, hjS⟩ : ∃ j ∈ T, j ∉ S := by
    by_contra h'
    push Not at h'
    exact hne (Finset.eq_of_subset_of_card_le h' hc.le).symm
  exact lt_asymm (hS i hiS j hjS) (hT j hjT i hiT)

/-- `sup_{j ∉ S} t_j(z)` (zero if every index lies in `S`). -/
def outMax (S : Finset B) (z : Z) : ℝ :=
  ⨆ j : {j // j ∉ S}, t j z

theorem bddAbove_outMax (S : Finset B) (z : Z) :
    BddAbove (range fun j : {j // j ∉ S} => t j z) :=
  ⟨1, by rintro _ ⟨j, rfl⟩; exact t.le_one _ _⟩

theorem outMax_nonneg (S : Finset B) (z : Z) : 0 ≤ outMax t S z :=
  Real.iSup_nonneg fun _ => t.nonneg _ _

theorem le_outMax {S : Finset B} {j : B} (hj : j ∉ S) (z : Z) : t j z ≤ outMax t S z :=
  le_ciSup (bddAbove_outMax t S z) ⟨j, hj⟩

/-- Near every point, only the members of a finite set of indices are nonzero. -/
theorem exists_finset_eq_zero (z₀ : Z) :
    ∃ W ∈ 𝓝 z₀, ∃ F : Finset B, ∀ z ∈ W, ∀ j ∉ F, t j z = 0 := by
  obtain ⟨W, hW, hfin⟩ := t.locallyFinite z₀
  refine ⟨W, hW, hfin.toFinset, fun z hz j hj => ?_⟩
  by_contra h
  exact hj (hfin.mem_toFinset.2 ⟨z, h, hz⟩)

theorem continuous_outMax (S : Finset B) : Continuous (outMax t S) := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨W, hW, F, hF⟩ := exists_finset_eq_zero t z₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hev : ∀ᶠ z in 𝓝 z₀, ∀ j ∈ F, dist (t j z) (t j z₀) < ε / 2 :=
    (F.eventually_all).2 fun j _ =>
      Metric.continuousAt_iff'.1 (t j).continuous.continuousAt _ (half_pos hε)
  have key : ∀ z' z'', z' ∈ W → (∀ j ∈ F, t j z' ≤ t j z'' + ε / 2) →
      outMax t S z' ≤ outMax t S z'' + ε / 2 := by
    intro z' z'' hz' hle
    refine Real.iSup_le (fun ⟨j, hj⟩ => ?_) (by linarith [outMax_nonneg t S z''])
    by_cases hjF : j ∈ F
    · linarith [hle j hjF, le_outMax t hj z'']
    · rw [hF z' hz' j hjF]
      linarith [outMax_nonneg t S z'']
  filter_upwards [hW, hev] with z hzW hz
  have h1 := key z z₀ hzW fun j hj => by
    have := hz j hj
    rw [Real.dist_eq, abs_lt] at this
    linarith
  have h2 := key z₀ z (mem_of_mem_nhds hW) fun j hj => by
    have := hz j hj
    rw [Real.dist_eq, abs_lt] at this
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The function `q_S = max(0, min_{i ∈ S} t_i - sup_{j ∉ S} t_j)` of tom Dieck,
*Transformation Groups*, p. 48 (zero for `S = ∅`). -/
def rankFun (S : Finset B) : C(Z, ℝ) where
  toFun z := if hS : S.Nonempty then max 0 (S.inf' hS (fun i => t i z) - outMax t S z) else 0
  continuous_toFun := by
    by_cases hS : S.Nonempty
    · simp only [hS, dite_true]
      refine continuous_const.max (Continuous.sub ?_ (continuous_outMax t S))
      exact continuous_iff_continuousAt.2 fun z =>
        ContinuousAt.finset_inf'_apply hS fun i _ => (t i).continuous.continuousAt
    · simp only [hS, dite_false]
      exact continuous_const

theorem rankFun_nonneg (S : Finset B) (z : Z) : 0 ≤ rankFun t S z := by
  simp only [rankFun, ContinuousMap.coe_mk]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- Where `q_S` is positive, `S` is nonempty, every `t_i`, `i ∈ S`, is positive, and the point
lies in `U(S)`. -/
theorem rankFun_pos_iff {S : Finset B} {z : Z} :
    0 < rankFun t S z ↔ ∃ hS : S.Nonempty, outMax t S z < S.inf' hS (fun i => t i z) := by
  simp only [rankFun, ContinuousMap.coe_mk]
  split_ifs with hS
  · simp [hS, sub_pos]
  · simp [hS]

theorem support_rankFun_subset (S : Finset B) : support (rankFun t S) ⊆ rankSet t S := by
  intro z hz
  obtain ⟨hS, h⟩ := (rankFun_pos_iff t).1
    (lt_of_le_of_ne (rankFun_nonneg t S z) (Ne.symm hz))
  intro i hi j hj
  exact (le_outMax t hj z).trans_lt (h.trans_le (Finset.inf'_le _ hi))

/-- Where `q_S` is nonzero, every `t_i`, `i ∈ S`, is positive. -/
theorem pos_of_rankFun_ne_zero {S : Finset B} {z : Z} (hz : rankFun t S z ≠ 0) {i : B}
    (hi : i ∈ S) : 0 < t i z := by
  obtain ⟨hS, h⟩ := (rankFun_pos_iff t).1 (lt_of_le_of_ne (rankFun_nonneg t S z) (Ne.symm hz))
  exact (outMax_nonneg t S z).trans_lt (h.trans_le (Finset.inf'_le _ hi))

/-- The finite set of indices `b` with `t_b(z) ≠ 0`. -/
def pointSupport (z : Z) : Finset B :=
  (t.locallyFinite.point_finite z).toFinset

theorem mem_pointSupport {z : Z} {b : B} : b ∈ pointSupport t z ↔ t b z ≠ 0 :=
  (t.locallyFinite.point_finite z).mem_toFinset

/-- `q_S(z) ≠ 0` implies `S ⊆ {b | t_b(z) ≠ 0}`. -/
theorem subset_pointSupport_of_rankFun_ne_zero {S : Finset B} {z : Z}
    (hz : rankFun t S z ≠ 0) : S ⊆ pointSupport t z := fun _ hi =>
  (mem_pointSupport t).2 (pos_of_rankFun_ne_zero t hz hi).ne'

/-- At `z`, the function `q_S` for `S = {b | t_b(z) ≠ 0}` is positive. -/
theorem rankFun_pointSupport_pos (z : Z) : 0 < rankFun t (pointSupport t z) z := by
  have hne : (pointSupport t z).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := t.sum_eq_one (mem_univ z)
    rw [finsum_eq_zero_of_forall_eq_zero fun b => by
      by_contra hb
      have := (mem_pointSupport t).2 hb
      rw [h] at this
      exact Finset.notMem_empty _ this] at h1
    exact zero_ne_one h1
  refine (rankFun_pos_iff t).2 ⟨hne, ?_⟩
  have hout : outMax t (pointSupport t z) z ≤ 0 := Real.iSup_le (fun ⟨j, hj⟩ => by
    rw [mem_pointSupport, not_not] at hj
    rw [hj]) le_rfl
  refine hout.trans_lt ((Finset.lt_inf'_iff hne).2 fun i hi => ?_)
  exact lt_of_le_of_ne (t.nonneg i z) (Ne.symm ((mem_pointSupport t).1 hi))

/-- Near `z₀`, `q_S` vanishes unless `S` is contained in a fixed finite set. -/
theorem exists_finset_rankFun_eq_zero (z₀ : Z) :
    ∃ W ∈ 𝓝 z₀, ∃ F : Finset B, ∀ z ∈ W, ∀ S : Finset B, ¬ S ⊆ F → rankFun t S z = 0 := by
  obtain ⟨W, hW, F, hF⟩ := exists_finset_eq_zero t z₀
  refine ⟨W, hW, F, fun z hz S hS => ?_⟩
  by_contra h
  refine hS fun i hi => ?_
  by_contra hiF
  exact (pos_of_rankFun_ne_zero t h hi).ne' (hF z hz i hiF)

theorem locallyFinite_support_rankFun :
    LocallyFinite fun S : Finset B => support (rankFun t S) := by
  intro z₀
  obtain ⟨W, hW, F, hF⟩ := exists_finset_rankFun_eq_zero t z₀
  refine ⟨W, hW, (F.powerset.finite_toSet).subset fun S ⟨z, hz, hzW⟩ => ?_⟩
  rw [Finset.coe_powerset, mem_preimage, mem_powerset_iff]
  by_contra hS
  exact hz (hF z hzW S fun h => hS (Finset.coe_subset.2 h))

/-- `q_n = Σ_{|S| = n} q_S`. -/
def rankLevelFun (n : ℕ) : C(Z, ℝ) where
  toFun z := ∑ᶠ S : Finset B, if S.card = n then rankFun t S z else 0
  continuous_toFun := continuous_finsum (fun S => by
      split_ifs
      · exact (rankFun t S).continuous
      · exact continuous_const)
    ((locallyFinite_support_rankFun t).subset fun S z hz => by
      by_contra h
      exact hz (by simp [show rankFun t S z = 0 from not_not.1 h]))

/-- `Q = Σ_S q_S`. -/
def rankTotal : C(Z, ℝ) where
  toFun z := ∑ᶠ S : Finset B, rankFun t S z
  continuous_toFun := continuous_finsum (fun S => (rankFun t S).continuous)
    (locallyFinite_support_rankFun t)

theorem support_rankFun_apply_subset (z : Z) :
    support (fun S : Finset B => rankFun t S z) ⊆ (pointSupport t z).powerset := by
  intro S hS
  exact Finset.mem_coe.2 (Finset.mem_powerset.2 (subset_pointSupport_of_rankFun_ne_zero t hS))

theorem rankTotal_pos (z : Z) : 0 < rankTotal t z :=
  (rankFun_pointSupport_pos t z).trans_le (single_le_finsum _
    ((pointSupport t z).powerset.finite_toSet.subset (support_rankFun_apply_subset t z))
    fun S => rankFun_nonneg t S z)

theorem rankLevelFun_apply (n : ℕ) (z : Z) :
    rankLevelFun t n z =
      ∑ S ∈ (pointSupport t z).powerset with S.card = n, rankFun t S z := by
  change ∑ᶠ S : Finset B, (if S.card = n then rankFun t S z else 0) = _
  rw [finsum_eq_sum_of_support_subset _ (s := (pointSupport t z).powerset) fun S hS => by
    by_contra h
    refine hS ?_
    have : rankFun t S z = 0 := by
      by_contra h'
      exact h (support_rankFun_apply_subset t z h')
    simp [this]]
  rw [Finset.sum_filter]

theorem rankTotal_apply (z : Z) :
    rankTotal t z = ∑ S ∈ (pointSupport t z).powerset, rankFun t S z :=
  finsum_eq_sum_of_support_subset _ (support_rankFun_apply_subset t z)

theorem rankLevelFun_eq_zero {n : ℕ} {z : Z} (hn : (pointSupport t z).card < n) :
    rankLevelFun t n z = 0 := by
  rw [rankLevelFun_apply]
  refine Finset.sum_eq_zero fun S hS => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  exact absurd (Finset.card_le_card hS.1) (by omega)

theorem rankLevelFun_nonneg (n : ℕ) (z : Z) : 0 ≤ rankLevelFun t n z := by
  rw [rankLevelFun_apply]
  exact Finset.sum_nonneg fun S _ => rankFun_nonneg t S z

theorem finsum_rankLevelFun (z : Z) : ∑ᶠ n : ℕ, rankLevelFun t n z = rankTotal t z := by
  rw [finsum_eq_sum_of_support_subset (fun n => rankLevelFun t n z)
    (s := Finset.range ((pointSupport t z).card + 1))
    fun n hn => by
      by_contra h
      rw [Finset.mem_coe, Finset.mem_range, not_lt] at h
      exact hn (rankLevelFun_eq_zero t (by omega))]
  simp only [rankLevelFun_apply, rankTotal_apply]
  refine Finset.sum_fiberwise_of_maps_to (g := Finset.card) (f := fun S => rankFun t S z)
    fun S hS => ?_
  rw [Finset.mem_range]
  exact Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.1 hS))

/-- **The numeration of `(U_n)`** (tom Dieck, *Transformation Groups*, (6.12)): the partition
of unity `v_n = q_n / Σ_m q_m`. -/
def rankPartition : PartitionOfUnity ℕ Z where
  toFun n := ⟨fun z => rankLevelFun t n z * (rankTotal t z)⁻¹,
    (rankLevelFun t n).continuous.mul ((rankTotal t).continuous.inv₀ fun z =>
      (rankTotal_pos t z).ne')⟩
  locallyFinite' := by
    intro z₀
    obtain ⟨W, hW, F, hF⟩ := exists_finset_rankFun_eq_zero t z₀
    refine ⟨W, hW, (Set.finite_Iic F.card).subset fun n ⟨z, hz, hzW⟩ => ?_⟩
    rw [mem_Iic]
    by_contra hn
    push Not at hn
    refine hz ?_
    change rankLevelFun t n z * (rankTotal t z)⁻¹ = 0
    rw [rankLevelFun_apply, Finset.sum_eq_zero fun S hS => ?_, zero_mul]
    rw [Finset.mem_filter] at hS
    refine hF z hzW S fun hSF => ?_
    have := Finset.card_le_card hSF
    omega
  nonneg' n z := mul_nonneg (rankLevelFun_nonneg t n z) (inv_nonneg.2 (rankTotal_pos t z).le)
  sum_eq_one' z _ := by
    change ∑ᶠ n, rankLevelFun t n z * (rankTotal t z)⁻¹ = 1
    rw [← finsum_mul, finsum_rankLevelFun, mul_inv_cancel₀ (rankTotal_pos t z).ne']
  sum_le_one' z := by
    change ∑ᶠ n, rankLevelFun t n z * (rankTotal t z)⁻¹ ≤ 1
    rw [← finsum_mul, finsum_rankLevelFun, mul_inv_cancel₀ (rankTotal_pos t z).ne']

theorem rankPartition_apply (n : ℕ) (z : Z) :
    rankPartition t n z = rankLevelFun t n z * (rankTotal t z)⁻¹ :=
  rfl

/-- `v_0 = 0`: the levels start at `n = 1`. -/
theorem rankPartition_zero (z : Z) : rankPartition t 0 z = 0 := by
  rw [rankPartition_apply, rankLevelFun_apply, Finset.sum_eq_zero fun S hS => ?_, zero_mul]
  rw [Finset.mem_filter, Finset.card_eq_zero] at hS
  rw [hS.2]
  simp [rankFun]

/-- `v_n(z) ≠ 0` implies `q_S(z) ≠ 0` for some `S` with `|S| = n`. -/
theorem exists_rankFun_ne_zero_of_rankPartition_ne_zero {n : ℕ} {z : Z}
    (h : rankPartition t n z ≠ 0) : ∃ S : Finset B, S.card = n ∧ rankFun t S z ≠ 0 := by
  rw [rankPartition_apply, rankLevelFun_apply] at h
  by_contra hS
  push Not at hS
  refine h ?_
  rw [Finset.sum_eq_zero fun S hS' => hS S (Finset.mem_filter.1 hS').2, zero_mul]

/-- **`U_n = ⋃_{|S| = n} U(S)` is a numerable cover** (tom Dieck, *Transformation Groups*,
(6.12)): the support of `v_n` lies in the union of the supports of the `q_S`, `|S| = n`, which lie
in the sets `U(S)`. -/
theorem support_rankPartition_subset (n : ℕ) :
    support (rankPartition t n) ⊆ ⋃ (S : Finset B) (_ : S.card = n), support (rankFun t S) := by
  intro z hz
  obtain ⟨S, hS, hSz⟩ := exists_rankFun_ne_zero_of_rankPartition_ne_zero t hz
  exact mem_iUnion₂.2 ⟨S, hS, hSz⟩

section Invariance

variable {t} {z z' : Z}

theorem outMax_eq (h : ∀ b, t b z = t b z') (S : Finset B) : outMax t S z = outMax t S z' := by
  simp only [outMax, h]

theorem rankFun_apply_eq (h : ∀ b, t b z = t b z') (S : Finset B) :
    rankFun t S z = rankFun t S z' := by
  simp only [rankFun, ContinuousMap.coe_mk, outMax_eq h, h]

/-- The partition `(v_n)` at a point depends only on the values of the `t_b` there; in
particular it is invariant if the `t_b` are. -/
theorem rankPartition_apply_eq (h : ∀ b, t b z = t b z') (n : ℕ) :
    rankPartition t n z = rankPartition t n z' := by
  simp only [rankPartition_apply, rankLevelFun, rankTotal, ContinuousMap.coe_mk,
    rankFun_apply_eq h]

end Invariance

end TopComb
