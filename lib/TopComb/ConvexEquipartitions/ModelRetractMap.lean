module

public import TopComb.ConvexEquipartitions.ModelRetractDecomposition
public import TopComb.TopObstruction.NecessityGeneric
public import TauCeti.Topology.Homotopy.DeformationRetract

@[expose] public section

/-!
# The equivariant deformation of the configuration space onto the complex of cells

Let `v p` be a configuration in the cell `p`, for every cell `p` of the configuration space of
`n ≥ 2` points of `ℝ^d`. The affine extension of `v` over the chains of cells embeds the complex of
cells into the configuration space. The coefficients `splitCoeff v x` of a configuration `x` in the
decomposition of `exists_isSplitting` are continuous in `x`. Omitting the singular part and
normalizing the coefficients gives a retraction `modelRetraction v` onto the image `cellModel v`, and
`x` and its image lie in the same cell, so the segment between them consists of configurations.

* `continuousAt_splitCoeff`: continuity of the coefficients;
* `cellModel v`: the image of the realization of `cellComplex d n`; it is compact
  (`isCompact_cellModel`), consists of configurations (`injective_of_mem_cellModel`), and
  `cellModelHomeomorph` is the homeomorphism with the realization;
* `modelDeformation v t x = (1 - t) • x + t • modelRetraction v x`: **the strong deformation
  retraction**; the properties are `continuousOn_modelDeformation`, `injective_modelDeformation`,
  `modelRetraction_mem`, `modelDeformation_of_mem` and `modelDeformation_tupAct`.
* `exists_homotopyRel_cellModel`: the same with bundled maps.

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77.
-/

open Finset Filter Topology

namespace TopComb.ConvexEquipartitions

variable {d n : ℕ} {v : Cell d n → Fin n → Fin d → ℝ}

theorem isOpen_setOf_injective : IsOpen {x : Fin n → Fin d → ℝ | Function.Injective x} := by
  have h : {x : Fin n → Fin d → ℝ | Function.Injective x} =
      ⋂ i, ⋂ j, {x | i ≠ j → x i ≠ x j} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Function.Injective]
    exact forall₂_congr fun i j => not_imp_not.symm
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)

/-! ### Continuity of the coefficients -/

/-- The splittings form a closed set. -/
theorem isClosed_setOf_isSplitting :
    IsClosed {z : (Cell d n → ℝ) × (Fin n → Fin d → ℝ) | IsSplitting z.1 z.2} := by
  have h : {z : (Cell d n → ℝ) × (Fin n → Fin d → ℝ) | IsSplitting z.1 z.2} =
      (⋂ p, {z | 0 ≤ z.1 p}) ∩ (⋂ p, ⋂ r, {z | z.1 p = 0 ∨ z.1 r = 0 ∨ (p ≤ r ∨ r ≤ p)}) ∩
        {z | Function.Injective z.2}ᶜ ∩ ⋂ p, {z | z.1 p = 0 ∨ z.2 ∈ closedStratum p} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor
    · refine fun h => ⟨⟨⟨h.nonneg, fun p r => ?_⟩, h.not_injective⟩, fun p => ?_⟩
      · by_cases hp : z.1 p = 0
        · exact Or.inl hp
        by_cases hr : z.1 r = 0
        · exact Or.inr (Or.inl hr)
        exact Or.inr (Or.inr (h.chain p r hp hr))
      · by_cases hp : z.1 p = 0
        · exact Or.inl hp
        exact Or.inr (h.mem p hp)
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, fun p r hp hr => ((h2 p r).resolve_left hp).resolve_left hr, h3,
        fun p hp => (h4 p).resolve_left hp⟩
  have hq : ∀ p, IsClosed {z : (Cell d n → ℝ) × (Fin n → Fin d → ℝ) | z.1 p = 0} :=
    fun p => isClosed_eq (by fun_prop) continuous_const
  rw [h]
  refine (((isClosed_iInter fun p => isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_iInter fun p => isClosed_iInter fun r => ?_)).inter ?_).inter
    (isClosed_iInter fun p => ?_)
  · exact (hq p).union ((hq r).union isClosed_const)
  · exact (isOpen_setOf_injective.preimage continuous_snd).isClosed_compl
  · exact (hq p).union ((isClosed_closedStratum p).preimage continuous_snd)

theorem IsSplitting.smul {q : Cell d n → ℝ} {s : Fin n → Fin d → ℝ} (h : IsSplitting q s) {t : ℝ}
    (ht : 0 < t) : IsSplitting (t • q) (t • s) where
  nonneg p := mul_nonneg ht.le (h.nonneg p)
  chain p r hp hr := h.chain p r (right_ne_zero_of_mul hp) (right_ne_zero_of_mul hr)
  not_injective h1 := h.not_injective fun a b hab => h1 (by simp only [Pi.smul_apply, hab])
  mem p hp := smul_mem_closedStratum (h.mem p (right_ne_zero_of_mul hp)) ht.le

theorem isSplitting_zero (hn : 2 ≤ n) :
    IsSplitting (0 : Cell d n → ℝ) (0 : Fin n → Fin d → ℝ) where
  nonneg _ := le_rfl
  chain _ _ hp := absurd rfl hp
  not_injective h := by
    have h1 : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := h rfl
    simp at h1
  mem _ hp := absurd rfl hp

/-- The coefficients and the singular part are bounded by the configuration. -/
theorem exists_bound_isSplitting (hn : 2 ≤ n) (hv : IsCellSection v) :
    ∃ C : ℝ, ∀ (q : Cell d n → ℝ) (s : Fin n → Fin d → ℝ), IsSplitting q s →
      ‖(q, s)‖ ≤ C * ‖s + cellCombination v q‖ := by
  let Φ : (Cell d n → ℝ) × (Fin n → Fin d → ℝ) → Fin n → Fin d → ℝ :=
    fun z => z.2 + cellCombination v z.1
  have hΦ : Continuous Φ :=
    continuous_snd.add ((continuous_cellCombination v).comp continuous_fst)
  let K : Set ((Cell d n → ℝ) × (Fin n → Fin d → ℝ)) :=
    Metric.sphere 0 1 ∩ {z | IsSplitting z.1 z.2}
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right isClosed_setOf_isSplitting
  have hpos : ∀ z ∈ K, 0 < ‖Φ z‖ := by
    rintro ⟨q, s⟩ ⟨hz, hs⟩
    refine norm_pos_iff.2 fun h => ?_
    obtain ⟨h1, h2⟩ := IsSplitting.eq_of_add_eq hs (isSplitting_zero hn) hv
      (by simpa [Φ] using h)
    have h3 : (q, s) = 0 := Prod.ext h1 h2
    simp [h3] at hz
  obtain ⟨ε, hε, hle⟩ : ∃ ε > 0, ∀ z ∈ K, ε ≤ ‖Φ z‖ := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn h hΦ.norm.continuousOn
      exact ⟨‖Φ z‖, hpos z hz, fun w hw => hmin hw⟩
  refine ⟨ε⁻¹, fun q s hs => ?_⟩
  by_cases h0 : (q, s) = 0
  · rw [h0, norm_zero]
    positivity
  have hN : 0 < ‖(q, s)‖ := norm_pos_iff.2 h0
  have h1 := hle (‖(q, s)‖⁻¹ • (q, s)) ⟨by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN.ne'],
    hs.smul (inv_pos.2 hN)⟩
  have h2 : Φ (‖(q, s)‖⁻¹ • (q, s)) = ‖(q, s)‖⁻¹ • (s + cellCombination v q) := by
    simp only [Φ, Prod.smul_fst, Prod.smul_snd, cellCombination_smul, smul_add]
  rw [h2, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ hN] at h1
  rwa [inv_mul_eq_div, le_div_iff₀ hε, mul_comm]

open Classical in
/-- The coefficients of a configuration in its decomposition along a chain of cells. -/
noncomputable def splitCoeff (v : Cell d n → Fin n → Fin d → ℝ) (x : Fin n → Fin d → ℝ) :
    Cell d n → ℝ :=
  if h : ∃ q s, IsSplitting q s ∧ s + cellCombination v q = x then h.choose else 0

theorem isSplitting_splitCoeff (hn : 2 ≤ n) (hv : IsCellSection v) {x : Fin n → Fin d → ℝ}
    (hx : Function.Injective x) :
    IsSplitting (splitCoeff v x) (x - cellCombination v (splitCoeff v x)) := by
  have h := exists_isSplitting hn hv hx
  obtain ⟨s, h1, h2⟩ := h.choose_spec
  rw [splitCoeff, dite_eq_left h, ← eq_sub_of_add_eq h2]
  exact h1

theorem splitCoeff_add (hv : IsCellSection v) {q : Cell d n → ℝ} {s : Fin n → Fin d → ℝ}
    (hs : IsSplitting q s) : splitCoeff v (s + cellCombination v q) = q := by
  have h : ∃ q' s', IsSplitting q' s' ∧ s' + cellCombination v q' = s + cellCombination v q :=
    ⟨q, s, hs, rfl⟩
  obtain ⟨s', h1, h2⟩ := h.choose_spec
  rw [splitCoeff, dite_eq_left h]
  exact (h1.eq_of_add_eq hs hv h2).1

/-- **The coefficients depend continuously on the configuration.** -/
theorem continuousAt_splitCoeff (hn : 2 ≤ n) (hv : IsCellSection v) {x : Fin n → Fin d → ℝ}
    (hx : Function.Injective x) : ContinuousAt (splitCoeff v) x := by
  obtain ⟨C, hC⟩ := exists_bound_isSplitting hn hv
  let g : (Fin n → Fin d → ℝ) → (Cell d n → ℝ) × (Fin n → Fin d → ℝ) := fun y =>
    (splitCoeff v y, y - cellCombination v (splitCoeff v y))
  have hinj : ∀ᶠ y in 𝓝 x, Function.Injective y := isOpen_setOf_injective.mem_nhds hx
  let K : Set ((Cell d n → ℝ) × (Fin n → Fin d → ℝ)) :=
    Metric.closedBall 0 (max C 0 * (‖x‖ + 1)) ∩ {z | IsSplitting z.1 z.2}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right isClosed_setOf_isSplitting
  have hgK : ∀ᶠ y in 𝓝 x, g y ∈ K := by
    have h1 : ∀ᶠ y in 𝓝 x, ‖y‖ < ‖x‖ + 1 :=
      continuous_norm.continuousAt.eventually_lt_const (lt_add_one _)
    filter_upwards [hinj, h1] with y hy hy1
    have h2 := isSplitting_splitCoeff hn hv hy
    refine ⟨mem_closedBall_zero_iff.2 ((hC _ _ h2).trans ?_), h2⟩
    rw [sub_add_cancel]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hy1.le (le_max_right _ _))
  have hg : Tendsto g (𝓝 x) (𝓝 (g x)) := by
    refine hK.tendsto_nhds_of_unique_mapClusterPt hgK fun z hz hcl => ?_
    have h1 : MapClusterPt (z.2 + cellCombination v z.1) (𝓝 x)
        ((fun z => z.2 + cellCombination v z.1) ∘ g) :=
      hcl.continuousAt_comp (f := fun z : (Cell d n → ℝ) × (Fin n → Fin d → ℝ) =>
        z.2 + cellCombination v z.1)
        (continuous_snd.add ((continuous_cellCombination v).comp continuous_fst)).continuousAt
    have h2 : (fun z : (Cell d n → ℝ) × (Fin n → Fin d → ℝ) => z.2 + cellCombination v z.1) ∘ g =
        id := funext fun y => sub_add_cancel _ _
    rw [h2, MapClusterPt, map_id] at h1
    have h3 : z.2 + cellCombination v z.1 = x := eq_of_nhds_neBot h1
    obtain ⟨h4, h5⟩ := hz.2.eq_of_add_eq (isSplitting_splitCoeff hn hv hx) hv
      (h3.trans (sub_add_cancel _ _).symm)
    exact Prod.ext h4 h5
  exact (continuous_fst.tendsto _).comp hg

theorem splitCoeff_tupAct (hn : 2 ≤ n) (hv : IsCellSection v)
    (hve : ∀ (σ : Equiv.Perm (Fin n)) p, v (σ • p) = tupAct σ (v p)) (σ : Equiv.Perm (Fin n))
    {x : Fin n → Fin d → ℝ} (hx : Function.Injective x) :
    splitCoeff v (tupAct σ x) = AKS.pAct σ (splitCoeff v x) := by
  rw [← splitCoeff_add hv ((isSplitting_splitCoeff hn hv hx).pAct σ), cellCombination_pAct hve]
  congr 1
  funext a k
  simp [tupAct]

theorem splitCoeff_ne_zero (hn : 2 ≤ n) (hv : IsCellSection v) {x : Fin n → Fin d → ℝ}
    (hx : Function.Injective x) : splitCoeff v x ≠ 0 :=
  ((isSplitting_splitCoeff hn hv hx).injective_add_iff hv).1 (by rwa [sub_add_cancel])

theorem sum_splitCoeff_pos (hn : 2 ≤ n) (hv : IsCellSection v) {x : Fin n → Fin d → ℝ}
    (hx : Function.Injective x) : 0 < ∑ p, splitCoeff v x p := by
  have h := isSplitting_splitCoeff hn hv hx
  obtain ⟨p, hp⟩ := Function.ne_iff.1 (splitCoeff_ne_zero hn hv hx)
  exact sum_pos' (fun p _ => h.nonneg p) ⟨p, mem_univ p, (h.nonneg p).lt_of_ne' hp⟩

/-! ### The model in the configuration space -/

/-- **The complex of cells as a subset of the space of configurations**: the image of the
realization under the affine extension of `v`. -/
noncomputable def cellModel (v : Cell d n → Fin n → Fin d → ℝ) : Set (Fin n → Fin d → ℝ) :=
  cellCombination v '' Realization (cellComplex d n)

theorem isCompact_cellModel (v : Cell d n → Fin n → Fin d → ℝ) : IsCompact (cellModel v) :=
  (TopObstruction.isCompact_realization freeCx_cellComplex.nonempty freeCx_cellComplex.down).image
    (continuous_cellCombination v)

/-- The affine extension of `v` is injective on the realization. -/
theorem injOn_cellCombination (hn : 2 ≤ n) (hv : IsCellSection v) :
    Set.InjOn (cellCombination v) (Realization (cellComplex d n)) := fun q hq q' hq' h =>
  ((isSplitting_of_mem_realization hn hq).eq_of_add_eq (isSplitting_of_mem_realization hn hq') hv
    (by rw [h])).1

theorem injective_of_mem_cellModel (hn : 2 ≤ n) (hv : IsCellSection v) {x : Fin n → Fin d → ℝ}
    (hx : x ∈ cellModel v) : Function.Injective x := by
  obtain ⟨q, hq, rfl⟩ := hx
  have h := ((isSplitting_of_mem_realization hn hq).injective_add_iff hv).2 (by
    rintro rfl
    simpa using hq.2.1)
  rwa [zero_add] at h

theorem tupAct_mem_cellModel (hve : ∀ (σ : Equiv.Perm (Fin n)) p, v (σ • p) = tupAct σ (v p))
    (σ : Equiv.Perm (Fin n)) {x : Fin n → Fin d → ℝ} (hx : x ∈ cellModel v) :
    tupAct σ x ∈ cellModel v := by
  obtain ⟨q, hq, rfl⟩ := hx
  exact ⟨AKS.pAct σ q, TopObstruction.pAct_mem_realization freeCx_cellComplex.inv σ hq,
    cellCombination_pAct hve σ q⟩

/-- **The model is homeomorphic to the order complex of the poset of cells.** -/
noncomputable def cellModelHomeomorph (hn : 2 ≤ n) (hv : IsCellSection v) :
    Realization (cellComplex d n) ≃ₜ cellModel v :=
  haveI : CompactSpace (Realization (cellComplex d n)) := isCompact_iff_compactSpace.1
    (TopObstruction.isCompact_realization freeCx_cellComplex.nonempty freeCx_cellComplex.down)
  Continuous.homeoOfEquivCompactToT2 (f := (injOn_cellCombination hn hv).bijOn_image.equiv _)
    (((continuous_cellCombination v).comp continuous_subtype_val).subtype_mk _)

@[simp] theorem coe_cellModelHomeomorph (hn : 2 ≤ n) (hv : IsCellSection v)
    (q : Realization (cellComplex d n)) :
    (cellModelHomeomorph hn hv q : Fin n → Fin d → ℝ) = cellCombination v q := rfl

/-! ### The deformation -/

/-- The retraction onto the model: the singular part is omitted and the coefficients are divided by
their sum. -/
noncomputable def modelRetraction (v : Cell d n → Fin n → Fin d → ℝ) (x : Fin n → Fin d → ℝ) :
    Fin n → Fin d → ℝ :=
  (∑ p, splitCoeff v x p)⁻¹ • cellCombination v (splitCoeff v x)

/-- The segment from a configuration to its image under the retraction. -/
noncomputable def modelDeformation (v : Cell d n → Fin n → Fin d → ℝ) (t : ℝ)
    (x : Fin n → Fin d → ℝ) : Fin n → Fin d → ℝ :=
  (1 - t) • x + t • modelRetraction v x

@[simp] theorem modelDeformation_zero (x : Fin n → Fin d → ℝ) : modelDeformation v 0 x = x := by
  simp [modelDeformation]

@[simp] theorem modelDeformation_one (x : Fin n → Fin d → ℝ) :
    modelDeformation v 1 x = modelRetraction v x := by simp [modelDeformation]

theorem modelRetraction_mem (hn : 2 ≤ n) (hv : IsCellSection v) {x : Fin n → Fin d → ℝ}
    (hx : Function.Injective x) : modelRetraction v x ∈ cellModel v := by
  have h := isSplitting_splitCoeff hn hv hx
  have hpos := sum_splitCoeff_pos hn hv hx
  refine ⟨(∑ p, splitCoeff v x p)⁻¹ • splitCoeff v x, ?_, cellCombination_smul _ _⟩
  have h1 : ∑ p, ((∑ p, splitCoeff v x p)⁻¹ • splitCoeff v x) p = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hpos.ne'
  have h2 : ∀ p, ((∑ p, splitCoeff v x p)⁻¹ • splitCoeff v x) p ≠ 0 → splitCoeff v x p ≠ 0 :=
    fun p hp hp0 => hp (by rw [Pi.smul_apply, hp0, smul_zero])
  exact ⟨fun p => mul_nonneg (inv_nonneg.2 hpos.le) (h.nonneg p), h1,
    AKS.supp_nonempty_of_sum h1, fun p hp r hr _ =>
      h.chain p r (h2 p (mem_supp.1 (mem_coe.1 hp))) (h2 r (mem_supp.1 (mem_coe.1 hr)))⟩

/-- The retraction fixes the points of the model. -/
theorem modelRetraction_of_mem (hn : 2 ≤ n) (hv : IsCellSection v) {x : Fin n → Fin d → ℝ}
    (hx : x ∈ cellModel v) : modelRetraction v x = x := by
  obtain ⟨q, hq, rfl⟩ := hx
  have h := splitCoeff_add hv (isSplitting_of_mem_realization hn hq)
  rw [zero_add] at h
  rw [modelRetraction, h, hq.2.1, inv_one, one_smul]

/-- The segments stay in the cell of the configuration. -/
theorem exists_ofInjective_modelDeformation (hn : 2 ≤ n) (hv : IsCellSection v)
    {x : Fin n → Fin d → ℝ} (hx : Function.Injective x) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∃ h, ConfigurationCell.ofInjective (modelDeformation v t x) h =
      ConfigurationCell.ofInjective x hx := by
  have h := isSplitting_splitCoeff hn hv hx
  have hpos := sum_splitCoeff_pos hn hv hx
  obtain ⟨m, hm, hle⟩ := h.exists_max (splitCoeff_ne_zero hn hv hx)
  have hxm : ConfigurationCell.ofInjective x hx = m := by
    obtain ⟨h1, h2⟩ := h.exists_ofInjective_add hv hm hle
    simpa only [sub_add_cancel] using h2
  have hrm : ∃ h, ConfigurationCell.ofInjective (modelRetraction v x) h = m := by
    have h1 := exists_ofInjective_sum_eq (s := univ)
      (c := (∑ p, splitCoeff v x p)⁻¹ • splitCoeff v x) (z := v) (m := m)
      (fun p _ => mul_nonneg (inv_nonneg.2 hpos.le) (h.nonneg p))
      (fun p _ hp => (hv p).imp fun _ h2 => h2.trans_le (hle p (right_ne_zero_of_mul hp)))
      ⟨m, mem_univ m, mul_ne_zero (inv_ne_zero hpos.ne') hm, hv m⟩
    rwa [← cellCombination, cellCombination_smul] at h1
  rw [hxm]
  have hz : ∀ i : Bool, ∃ h, ConfigurationCell.ofInjective
      (if i then x else modelRetraction v x) h = m := by
    rintro (_ | _)
    · simpa using hrm
    · simpa using (⟨hx, hxm⟩ : ∃ h, ConfigurationCell.ofInjective x h = m)
  have h2 := exists_ofInjective_sum_eq (s := univ) (c := fun i : Bool => if i then 1 - t else t)
    (z := fun i : Bool => if i then x else modelRetraction v x) (m := m) (by simp [ht.1, ht.2])
    (fun i _ _ => (hz i).imp fun _ h => h.le) (by
      rcases ht.1.eq_or_lt with rfl | h0
      · exact ⟨true, mem_univ _, by simp, hz true⟩
      · exact ⟨false, mem_univ _, by simpa using h0.ne', hz false⟩)
  simpa [modelDeformation] using h2

/-- The deformation stays in the configuration space. -/
theorem injective_modelDeformation (hn : 2 ≤ n) (hv : IsCellSection v) {x : Fin n → Fin d → ℝ}
    (hx : Function.Injective x) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    Function.Injective (modelDeformation v t x) :=
  (exists_ofInjective_modelDeformation hn hv hx ht).choose

/-- The deformation fixes the points of the model at all times. -/
theorem modelDeformation_of_mem (hn : 2 ≤ n) (hv : IsCellSection v) {x : Fin n → Fin d → ℝ}
    (hx : x ∈ cellModel v) (t : ℝ) : modelDeformation v t x = x := by
  rw [modelDeformation, modelRetraction_of_mem hn hv hx]
  module

theorem modelRetraction_tupAct (hn : 2 ≤ n) (hv : IsCellSection v)
    (hve : ∀ (σ : Equiv.Perm (Fin n)) p, v (σ • p) = tupAct σ (v p)) (σ : Equiv.Perm (Fin n))
    {x : Fin n → Fin d → ℝ} (hx : Function.Injective x) :
    modelRetraction v (tupAct σ x) = tupAct σ (modelRetraction v x) := by
  rw [modelRetraction, splitCoeff_tupAct hn hv hve σ hx, AKS.sum_pAct, cellCombination_pAct hve]
  rfl

/-- The deformation commutes with permutations. -/
theorem modelDeformation_tupAct (hn : 2 ≤ n) (hv : IsCellSection v)
    (hve : ∀ (σ : Equiv.Perm (Fin n)) p, v (σ • p) = tupAct σ (v p)) (σ : Equiv.Perm (Fin n))
    {x : Fin n → Fin d → ℝ} (hx : Function.Injective x) (t : ℝ) :
    modelDeformation v t (tupAct σ x) = tupAct σ (modelDeformation v t x) := by
  rw [modelDeformation, modelRetraction_tupAct hn hv hve σ hx]
  rfl

theorem continuousOn_modelRetraction (hn : 2 ≤ n) (hv : IsCellSection v) :
    ContinuousOn (modelRetraction v) {x | Function.Injective x} := by
  intro x hx
  have h := continuousAt_splitCoeff hn hv hx
  have h1 : ContinuousAt (fun y => ∑ p, splitCoeff v y p) x :=
    tendsto_finsetSum _ fun p _ => ((continuous_apply p).tendsto _).comp h
  have h2 : ContinuousAt (fun y => cellCombination v (splitCoeff v y)) x :=
    ((continuous_cellCombination v).tendsto _).comp h
  exact ((h1.inv₀ (sum_splitCoeff_pos hn hv hx).ne').smul h2).continuousWithinAt

/-- The deformation is continuous in the time and the configuration. -/
theorem continuousOn_modelDeformation (hn : 2 ≤ n) (hv : IsCellSection v) :
    ContinuousOn (fun z : ℝ × (Fin n → Fin d → ℝ) => modelDeformation v z.1 z.2)
      (Set.univ ×ˢ {x | Function.Injective x}) := by
  have h : ContinuousOn (fun z : ℝ × (Fin n → Fin d → ℝ) => modelRetraction v z.2)
      (Set.univ ×ˢ {x | Function.Injective x}) :=
    (continuousOn_modelRetraction hn hv).comp continuousOn_snd fun z hz => hz.2
  exact ((continuousOn_const.sub continuousOn_fst).smul continuousOn_snd).add
    (continuousOn_fst.smul h)

/-- **The model is an equivariant strong deformation retract of the configuration space**, with
bundled maps: there are a retraction `r` and a homotopy from the identity to `r` that fixes the
points of the model at all times, both commuting with the permutations. -/
theorem exists_homotopyRel_cellModel (hn : 2 ≤ n) (hv : IsCellSection v)
    (hve : ∀ (σ : Equiv.Perm (Fin n)) p, v (σ • p) = tupAct σ (v p)) :
    ∃ r : C({x : Fin n → Fin d → ℝ // Function.Injective x},
        {x : Fin n → Fin d → ℝ // Function.Injective x}),
      (∀ x, (r x).1 ∈ cellModel v) ∧ (∀ x, x.1 ∈ cellModel v → r x = x) ∧
      ∃ H : (ContinuousMap.id _).HomotopyRel r {x | x.1 ∈ cellModel v},
        ∀ (σ : Equiv.Perm (Fin n)) t x y, y.1 = tupAct σ x.1 →
          (H (t, y)).1 = tupAct σ (H (t, x)).1 := by
  let r : C({x : Fin n → Fin d → ℝ // Function.Injective x},
      {x : Fin n → Fin d → ℝ // Function.Injective x}) :=
    ⟨fun x => ⟨modelRetraction v x.1,
        injective_of_mem_cellModel hn hv (modelRetraction_mem hn hv x.2)⟩,
      (continuousOn_iff_continuous_domRestrict.1 (continuousOn_modelRetraction hn hv)).subtype_mk _⟩
  refine ⟨r, fun x => modelRetraction_mem hn hv x.2,
    fun x hx => Subtype.ext (modelRetraction_of_mem hn hv hx),
    { toFun := fun z => ⟨modelDeformation v z.1 z.2.1,
        injective_modelDeformation hn hv z.2.2 z.1.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuousOn_modelDeformation hn hv).comp_continuous
          (f := fun z : unitInterval × {x : Fin n → Fin d → ℝ // Function.Injective x} =>
            ((z.1 : ℝ), z.2.1)) (by fun_prop) fun z => ⟨Set.mem_univ _, z.2.2⟩
      map_zero_left := fun x => Subtype.ext (modelDeformation_zero x.1)
      map_one_left := fun x => Subtype.ext (modelDeformation_one x.1)
      prop' := fun t x hx => Subtype.ext (modelDeformation_of_mem hn hv hx t) },
    fun σ t x y h => ?_⟩
  change modelDeformation v t y.1 = tupAct σ (modelDeformation v t x.1)
  rw [h, modelDeformation_tupAct hn hv hve σ x.2]

end TopComb.ConvexEquipartitions
