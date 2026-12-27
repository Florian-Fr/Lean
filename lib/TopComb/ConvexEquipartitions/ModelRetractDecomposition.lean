module

public import TopComb.ConvexEquipartitions.TopChainStrata

@[expose] public section

/-!
# The decomposition of a configuration along a chain of cells

Choose a configuration `v p` in every cell `p` of the configuration space of `n ≥ 2` points of
`ℝ^d`. Every configuration `x` is, in exactly one way, a sum `s + ∑ p, q p • v p`, where the
coefficients `q p ≥ 0` are positive only for the elements of a chain, and `s` is a tuple of points
that are not all different and that lies in the closures of the strata of the cells of the chain.
The term `s` collects the contributions of the arrangement of the diagonals and the translations;
the other terms are the coordinates of `x` in the complex of cells.

* `closedStratum p`: the closed convex cone of the tuples that the cell `p` separates only weakly.
* `IsCellSection v`: the configuration `v p` lies in the cell `p`.
* `cellCombination v q = ∑ p, q p • v p`.
* `IsSplitting q s`: the conditions on `q` and `s`.
* `IsSplitting.eq_of_add_eq`: **uniqueness**; `exists_isSplitting`: **existence**.

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77.
-/

open Finset

namespace TopComb.ConvexEquipartitions

variable {d n : ℕ}

/-! ### Closed strata -/

/-- The tuples that do not separate points in the opposite way as the cell `p` does. -/
def closedStratum (p : Cell d n) : Set (Fin n → Fin d → ℝ) :=
  {y | ∀ k a b, p.Before k a b → (∀ j < k, y a j = y b j) ∧ y a k ≤ y b k}

theorem mem_closedStratum_of_ofInjective_le {p : Cell d n} {x : Fin n → Fin d → ℝ}
    (h : ∃ hx, ConfigurationCell.ofInjective x hx ≤ p) : x ∈ closedStratum p :=
  fun _ _ _ hk => eq_and_le_of_ofInjective_le h.choose_spec hk

theorem zero_mem_closedStratum (p : Cell d n) : 0 ∈ closedStratum p :=
  fun _ _ _ _ => ⟨fun _ _ => rfl, le_rfl⟩

/-- The closed stratum of a smaller cell is contained in the closed stratum of a larger one. -/
theorem closedStratum_mono {p r : Cell d n} (h : r ≤ p) : closedStratum r ⊆ closedStratum p := by
  intro y hy k a b hk
  have hab : a ≠ b := by
    rintro rfl
    exact hk.1 ((p.total k a a).elim id id)
  obtain ⟨j, hj⟩ := r.exists_before hab
  have h2 : ∀ i < j, y a i = y b i := by
    rcases hj with hj | hj
    · exact (hy j a b hj).1
    · exact fun i hi => ((hy j b a hj).1 i hi).symm
  have key : r.Before k a b ∨ k < j := by
    rcases hj with hj | hj
    · rcases h j a b hj with h1 | ⟨i, hi, h1⟩
      · obtain ⟨rfl, -⟩ := hk.unique (Or.inl h1)
        exact Or.inl hj
      · obtain ⟨rfl, -⟩ := hk.unique h1
        exact Or.inr hi
    · rcases h j b a hj with h1 | ⟨i, hi, h1⟩
      · obtain ⟨rfl, h2⟩ := hk.unique (Or.inr h1)
        exact absurd (Or.resolve_left (p.total j a b) h1.1) h2.1
      · obtain ⟨rfl, -⟩ := hk.unique h1.symm
        exact Or.inr hi
  rcases key with h1 | h1
  · exact hy k a b h1
  · exact ⟨fun i hi => h2 i (hi.trans h1), (h2 k h1).le⟩

theorem isClosed_closedStratum (p : Cell d n) : IsClosed (closedStratum p) := by
  simp only [closedStratum, Set.ofPred_forall, Set.ofPred_and]
  refine isClosed_iInter fun k => isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_iInter fun _ => (isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))

theorem smul_mem_closedStratum {p : Cell d n} {y : Fin n → Fin d → ℝ} (hy : y ∈ closedStratum p)
    {t : ℝ} (ht : 0 ≤ t) : t • y ∈ closedStratum p := fun k a b hk =>
  ⟨fun j hj => by simp only [Pi.smul_apply, (hy k a b hk).1 j hj], by
    simpa only [Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left (hy k a b hk).2 ht⟩

theorem tupAct_mem_closedStratum {p : Cell d n} {y : Fin n → Fin d → ℝ} (hy : y ∈ closedStratum p)
    (σ : Equiv.Perm (Fin n)) : tupAct σ y ∈ closedStratum (σ • p) :=
  fun k a b hk => hy k (σ⁻¹ a) (σ⁻¹ b) hk

/-! ### Combinations of configurations from the cells -/

/-- A choice of a configuration in every cell. -/
def IsCellSection (v : Cell d n → Fin n → Fin d → ℝ) : Prop :=
  ∀ p, ∃ h, ConfigurationCell.ofInjective (v p) h = p

theorem isCellSection_rankPoint : IsCellSection (rankPoint (d := d) (n := n)) :=
  exists_ofInjective_rankPoint

/-- The linear combination of the configurations `v p` with the coefficients `q p`. -/
noncomputable def cellCombination (v : Cell d n → Fin n → Fin d → ℝ) (q : Cell d n → ℝ) :
    Fin n → Fin d → ℝ := ∑ p, q p • v p

variable {v : Cell d n → Fin n → Fin d → ℝ}

theorem cellCombination_rankPoint : cellCombination (rankPoint (d := d) (n := n)) = cellPoint := rfl

theorem continuous_cellCombination (v : Cell d n → Fin n → Fin d → ℝ) :
    Continuous (cellCombination v) :=
  continuous_finsetSum _ fun p _ => (continuous_apply p).smul continuous_const

@[simp] theorem cellCombination_zero : cellCombination v 0 = 0 := by simp [cellCombination]

theorem cellCombination_smul (t : ℝ) (q : Cell d n → ℝ) :
    cellCombination v (t • q) = t • cellCombination v q := by
  simp [cellCombination, smul_sum, mul_smul]

theorem cellCombination_update (q : Cell d n → ℝ) (m : Cell d n) (c : ℝ) :
    cellCombination v (Function.update q m c) = cellCombination v q + (c - q m) • v m := by
  rw [cellCombination, cellCombination, ← add_sum_erase _ _ (mem_univ m),
    ← add_sum_erase univ (fun p => q p • v p) (mem_univ m), Function.update_self]
  have h : ∑ p ∈ univ.erase m, Function.update q m c p • v p = ∑ p ∈ univ.erase m, q p • v p :=
    sum_congr rfl fun p hp => by rw [Function.update_of_ne (ne_of_mem_erase hp)]
  rw [h]
  module

theorem cellCombination_pAct (hv : ∀ (σ : Equiv.Perm (Fin n)) p, v (σ • p) = tupAct σ (v p))
    (σ : Equiv.Perm (Fin n)) (q : Cell d n → ℝ) :
    cellCombination v (AKS.pAct σ q) = tupAct σ (cellCombination v q) := by
  have h : cellCombination v (AKS.pAct σ q) = ∑ p, q p • v (σ • p) := by
    refine (Fintype.sum_equiv (MulAction.toPerm σ) _ _ fun p => ?_).symm
    simp [AKS.pAct]
  rw [h]
  funext a k
  simp only [hv, cellCombination, tupAct, Finset.sum_apply, Pi.smul_apply]

/-! ### Splittings -/

/-- The conditions on the coefficients `q` and the singular part `s` of a configuration
`s + cellCombination v q`: the support of `q ≥ 0` is a chain, the points of `s` are not all
different, and `s` lies in the closed strata of the cells of the support. -/
structure IsSplitting (q : Cell d n → ℝ) (s : Fin n → Fin d → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ q p
  chain : ∀ p r, q p ≠ 0 → q r ≠ 0 → p ≤ r ∨ r ≤ p
  not_injective : ¬Function.Injective s
  mem : ∀ p, q p ≠ 0 → s ∈ closedStratum p

namespace IsSplitting

variable {q q' : Cell d n → ℝ} {s s' : Fin n → Fin d → ℝ}

theorem exists_max (h : IsSplitting q s) (hq : q ≠ 0) :
    ∃ m, q m ≠ 0 ∧ ∀ p, q p ≠ 0 → p ≤ m := by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hq
  obtain ⟨m, hm⟩ := (univ.filter fun p => q p ≠ 0).exists_maximal ⟨p, by simpa using hp⟩
  have hm1 : q m ≠ 0 := (mem_filter.1 hm.1).2
  exact ⟨m, hm1, fun r hr => (h.chain r m hr hm1).elim id fun h1 => hm.2 (by simpa using hr) h1⟩

/-- The configuration lies in the largest cell of the chain. -/
theorem exists_ofInjective_add (h : IsSplitting q s) (hv : IsCellSection v) {m : Cell d n}
    (hm : q m ≠ 0) (hle : ∀ p, q p ≠ 0 → p ≤ m) :
    ∃ hx, ConfigurationCell.ofInjective (s + cellCombination v q) hx = m := by
  obtain ⟨hx, h1⟩ := exists_ofInjective_sum_eq (s := univ) (c := q) (z := v) (m := m)
    (fun p _ => h.nonneg p) (fun p _ hp => (hv p).imp fun _ h2 => h2.trans_le (hle p hp))
    ⟨m, mem_univ m, hm, hv m⟩
  refine exists_ofInjective_eq_of_before fun k a b hk => ?_
  have h2 := h.mem m hm k a b hk
  have h3 : (ConfigurationCell.ofInjective _ hx).Before k a b := h1.symm ▸ hk
  rw [ConfigurationCell.before_ofInjective] at h3
  exact ⟨fun j hj => congrArg₂ (· + ·) (h2.1 j hj) (h3.1 j hj), add_lt_add_of_le_of_lt h2.2 h3.2⟩

theorem injective_add_iff (h : IsSplitting q s) (hv : IsCellSection v) :
    Function.Injective (s + cellCombination v q) ↔ q ≠ 0 := by
  constructor
  · rintro h1 rfl
    exact h.not_injective (by simpa using h1)
  · intro hq
    obtain ⟨m, hm, hle⟩ := h.exists_max hq
    exact (h.exists_ofInjective_add hv hm hle).choose

/-- The coefficients of the chain can be decreased. -/
theorem update (h : IsSplitting q s) {m : Cell d n} {c : ℝ} (hm : q m ≠ 0) (hc : 0 ≤ c) :
    IsSplitting (Function.update q m c) s := by
  have h1 : ∀ p, Function.update q m c p ≠ 0 → q p ≠ 0 := by
    intro p hp
    by_cases hpm : p = m
    · exact hpm ▸ hm
    · rwa [Function.update_of_ne hpm] at hp
  refine ⟨fun p => ?_, fun p r hp hr => h.chain p r (h1 p hp) (h1 r hr), h.not_injective,
    fun p hp => h.mem p (h1 p hp)⟩
  by_cases hpm : p = m
  · rw [hpm, Function.update_self]
    exact hc
  · rw [Function.update_of_ne hpm]
    exact h.nonneg p

private theorem not_lt_of_add_eq (h : IsSplitting q s) (h' : IsSplitting q' s')
    (hv : IsCellSection v) (heq : s + cellCombination v q = s' + cellCombination v q')
    {m : Cell d n} (hm : q m ≠ 0) (hle' : ∀ p, q' p ≠ 0 → p ≤ m) : ¬q m < q' m := by
  intro hlt
  have hm' : q' m ≠ 0 := ((h.nonneg m).trans_lt hlt).ne'
  have h1 := h.update hm le_rfl
  have h2 := h'.update hm' (sub_nonneg.2 hlt.le)
  have heq' : s + cellCombination v (Function.update q m 0) =
      s' + cellCombination v (Function.update q' m (q' m - q m)) := by
    rw [cellCombination_update, cellCombination_update, ← add_assoc, ← add_assoc, heq]
    module
  obtain ⟨hx, h3⟩ := h2.exists_ofInjective_add hv (m := m)
    (by rw [Function.update_self]; exact (sub_pos.2 hlt).ne') fun p hp => by
      by_cases hpm : p = m
      · exact hpm.le
      · exact hle' p (by rwa [Function.update_of_ne hpm] at hp)
  obtain ⟨r, hr, hr'⟩ := h1.exists_max ((h1.injective_add_iff hv).1 (heq' ▸ hx))
  obtain ⟨hy, h4⟩ := h1.exists_ofInjective_add hv hr hr'
  simp only [heq', h3] at h4
  rw [← h4, Function.update_self] at hr
  exact hr rfl

/-- **The coefficients and the singular part are determined by the configuration.** -/
theorem eq_of_add_eq (h : IsSplitting q s) (h' : IsSplitting q' s') (hv : IsCellSection v)
    (heq : s + cellCombination v q = s' + cellCombination v q') : q = q' ∧ s = s' := by
  induction hN : (univ.filter fun p => q p ≠ 0).card using Nat.strong_induction_on
    generalizing q q' with
  | _ N ih =>
  by_cases hq : q = 0
  · have hq' : q' = 0 := by
      by_contra h1
      refine absurd ((h'.injective_add_iff hv).2 h1) ?_
      rw [← heq, hq, cellCombination_zero, add_zero]
      exact h.not_injective
    subst hq hq'
    exact ⟨rfl, by simpa using heq⟩
  · have hq' : q' ≠ 0 := (h'.injective_add_iff hv).1 (heq ▸ (h.injective_add_iff hv).2 hq)
    obtain ⟨m, hm, hle⟩ := h.exists_max hq
    obtain ⟨m', hm', hle'⟩ := h'.exists_max hq'
    obtain rfl : m = m' := by
      obtain ⟨hx, h1⟩ := h.exists_ofInjective_add hv hm hle
      obtain ⟨hy, h2⟩ := h'.exists_ofInjective_add hv hm' hle'
      simp only [heq] at h1
      exact h1.symm.trans h2
    have h1 : q m = q' m := le_antisymm (not_lt.1 (h'.not_lt_of_add_eq h hv heq.symm hm' hle))
      (not_lt.1 (h.not_lt_of_add_eq h' hv heq hm hle'))
    have hcard : (univ.filter fun p => Function.update q m 0 p ≠ 0).card < N := by
      rw [← hN]
      refine card_lt_card ⟨fun p hp => ?_, fun h2 => ?_⟩
      · rw [mem_filter] at hp ⊢
        refine ⟨mem_univ p, fun h2 => hp.2 ?_⟩
        by_cases hpm : p = m
        · rw [hpm, Function.update_self]
        · rw [Function.update_of_ne hpm, h2]
      · have h3 := (mem_filter.1 (h2 (mem_filter.2 ⟨mem_univ m, hm⟩))).2
        rw [Function.update_self] at h3
        exact h3 rfl
    obtain ⟨h2, h3⟩ := ih _ hcard (h.update hm le_rfl) (h'.update hm' le_rfl)
      (by rw [cellCombination_update, cellCombination_update, ← add_assoc, ← add_assoc, heq, h1])
      rfl
    refine ⟨funext fun p => ?_, h3⟩
    by_cases hpm : p = m
    · rw [hpm, h1]
    · simpa [Function.update_of_ne hpm] using congrFun h2 p

/-- The permutations act on the splittings. -/
theorem pAct (h : IsSplitting q s) (σ : Equiv.Perm (Fin n)) :
    IsSplitting (AKS.pAct σ q) (tupAct σ s) where
  nonneg _ := h.nonneg _
  chain p r hp hr := by
    have h1 := h.chain _ _ hp hr
    rwa [ConfigurationCell.smul_le_smul_iff, ConfigurationCell.smul_le_smul_iff] at h1
  not_injective h1 := h.not_injective (by
    simpa [Function.comp_def, tupAct] using h1.comp σ.injective)
  mem p hp := by
    have h1 := tupAct_mem_closedStratum (h.mem _ hp) σ
    rwa [smul_inv_smul] at h1

end IsSplitting

/-- The points of the realization of the complex of cells give splittings without singular part. -/
theorem isSplitting_of_mem_realization (hn : 2 ≤ n) {q : Cell d n → ℝ}
    (hq : q ∈ Realization (cellComplex d n)) : IsSplitting q 0 where
  nonneg := hq.1
  chain p r hp hr := hq.2.2.2.total (mem_coe.2 (mem_supp.2 hp)) (mem_coe.2 (mem_supp.2 hr))
  not_injective h := by
    have h1 : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := h rfl
    simp at h1
  mem p _ := zero_mem_closedStratum p

/-- **Every configuration has a splitting.** The largest multiple of `v p` that can be subtracted
from a configuration in the cell `p` within the closed stratum of `p` leads to a smaller cell or to
points that are not all different. -/
theorem exists_isSplitting (hn : 2 ≤ n) (hv : IsCellSection v) {x : Fin n → Fin d → ℝ}
    (hx : Function.Injective x) :
    ∃ q s, IsSplitting q s ∧ s + cellCombination v q = x := by
  suffices h : ∀ (p : Cell d n) (x : Fin n → Fin d → ℝ),
      (∃ hx, ConfigurationCell.ofInjective x hx = p) →
        ∃ q s, IsSplitting q s ∧ s + cellCombination v q = x ∧ ∀ r, q r ≠ 0 → r ≤ p by
    obtain ⟨q, s, h1, h2, -⟩ := h _ x ⟨hx, rfl⟩
    exact ⟨q, s, h1, h2⟩
  classical
  intro p
  induction p using WellFoundedLT.induction with
  | _ p ih =>
  rintro x ⟨hx, hxp⟩
  have hX : ∀ {k a b}, p.Before k a b → (∀ j < k, x a j = x b j) ∧ x a k < x b k := fun hk =>
    ConfigurationCell.before_ofInjective.1 (hxp.symm ▸ hk)
  obtain ⟨hvi, hvp⟩ := hv p
  have hV : ∀ {k a b}, p.Before k a b → (∀ j < k, v p a j = v p b j) ∧ v p a k < v p b k :=
    fun hk => ConfigurationCell.before_ofInjective.1 (hvp.symm ▸ hk)
  let T : Finset (Fin d × Fin n × Fin n) := univ.filter fun z => p.Before z.1 z.2.1 z.2.2
  have hT : T.Nonempty := by
    obtain ⟨k, hk | hk⟩ := p.exists_before
      (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (by simp)
    · exact ⟨(k, _, _), mem_filter.2 ⟨mem_univ _, hk⟩⟩
    · exact ⟨(k, _, _), mem_filter.2 ⟨mem_univ _, hk⟩⟩
  obtain ⟨⟨k₀, a₀, b₀⟩, hz, hmin⟩ := T.exists_min_image
    (fun z => (x z.2.2 z.1 - x z.2.1 z.1) / (v p z.2.2 z.1 - v p z.2.1 z.1)) hT
  have hz : p.Before k₀ a₀ b₀ := (mem_filter.1 hz).2
  set t := (x b₀ k₀ - x a₀ k₀) / (v p b₀ k₀ - v p a₀ k₀) with ht
  have ht0 : 0 ≤ t := (div_pos (sub_pos.2 (hX hz).2) (sub_pos.2 (hV hz).2)).le
  have ht1 : t * (v p b₀ k₀ - v p a₀ k₀) = x b₀ k₀ - x a₀ k₀ :=
    div_mul_cancel₀ _ (sub_pos.2 (hV hz).2).ne'
  have ht2 : ∀ {k a b}, p.Before k a b → t * (v p b k - v p a k) ≤ x b k - x a k := by
    intro k a b hk
    exact (le_div_iff₀ (sub_pos.2 (hV hk).2)).1 (hmin (k, a, b) (mem_filter.2 ⟨mem_univ _, hk⟩))
  set y : Fin n → Fin d → ℝ := x - t • v p with hy
  have hyp : y ∈ closedStratum p := by
    intro k a b hk
    simp only [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨fun j hj => by rw [(hX hk).1 j hj, (hV hk).1 j hj], ?_⟩
    linarith [ht2 hk]
  by_cases hyi : Function.Injective y
  · have hlt : ConfigurationCell.ofInjective y hyi < p := by
      refine (ofInjective_le_of_forall hyi hyp).lt_of_ne fun h => ?_
      have h1 := (ConfigurationCell.before_ofInjective.1 (h.symm ▸ hz)).2
      simp only [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
      linarith
    obtain ⟨q, s, h1, h2, h3⟩ := ih _ hlt y ⟨hyi, rfl⟩
    have hqp : q p = 0 := by
      by_contra h4
      exact (h3 p h4).not_gt hlt
    have hq : q ≠ 0 := (h1.injective_add_iff hv).1 (h2.symm ▸ hyi)
    obtain ⟨m, hm, -⟩ := h1.exists_max hq
    have hle : ∀ r, Function.update q p t r ≠ 0 → r ≠ p → q r ≠ 0 := fun r hr hrp => by
      rwa [Function.update_of_ne hrp] at hr
    have hle' : ∀ r, Function.update q p t r ≠ 0 → r ≤ p := fun r hr => by
      by_cases hrp : r = p
      · exact hrp.le
      · exact (h3 r (hle r hr hrp)).trans hlt.le
    refine ⟨Function.update q p t, s, ⟨fun r => ?_, fun r r' hr hr' => ?_, h1.not_injective,
      fun r hr => ?_⟩, ?_, hle'⟩
    · by_cases hrp : r = p
      · rw [hrp, Function.update_self]
        exact ht0
      · rw [Function.update_of_ne hrp]
        exact h1.nonneg r
    · by_cases hrp : r = p
      · exact Or.inr (hrp ▸ hle' r' hr')
      by_cases hrp' : r' = p
      · exact Or.inl (hrp' ▸ hle' r hr)
      exact h1.chain r r' (hle r hr hrp) (hle r' hr' hrp')
    · by_cases hrp : r = p
      · rw [hrp]
        exact closedStratum_mono ((h3 m hm).trans hlt.le) (h1.mem m hm)
      · exact h1.mem r (hle r hr hrp)
    · rw [cellCombination_update, ← add_assoc, h2, hqp, hy]
      module
  · have hle : ∀ r, Function.update (0 : Cell d n → ℝ) p t r ≠ 0 → r = p := fun r hr => by
      by_contra hrp
      rw [Function.update_of_ne hrp] at hr
      exact hr rfl
    refine ⟨Function.update 0 p t, y, ⟨fun r => ?_, fun r r' hr hr' => ?_, hyi, fun r hr => ?_⟩, ?_,
      fun r hr => (hle r hr).le⟩
    · by_cases hrp : r = p
      · rw [hrp, Function.update_self]
        exact ht0
      · rw [Function.update_of_ne hrp]
        exact le_rfl
    · rw [hle r hr, hle r' hr']
      exact Or.inl le_rfl
    · rw [hle r hr]
      exact hyp
    · rw [cellCombination_update, cellCombination_zero, hy, Pi.zero_apply]
      module

end TopComb.ConvexEquipartitions
