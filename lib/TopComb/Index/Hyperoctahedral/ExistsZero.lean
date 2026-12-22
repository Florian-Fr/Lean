module

public import TopComb.Index.Hyperoctahedral.Count
public import TopComb.Index.Hyperoctahedral.Avoid
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

/-!
# Zeros of shielded `W_{k+1}`-maps from a reference on `θ_{k,ℓ}`

Let `φ` be a reference map on the cell `θ_{k,ℓ}` (`IsReferenceK`): a strictly shielded
`W_{k+1}`-map with no zeros on the boundary of the closed cell, whose zeros in `θ_{k,ℓ}` are
finitely many, odd in number and locally injective on the slice. If
`(k + 1) d = (2^{k+1} − 1) j + ℓ`, then every shielded `W_{k+1}`-map `F` has a zero
(`exists_zero_of_isReferenceK`; the cell evaluation in the proof of arXiv:1509.02959,
Theorem 1.4).

The proof runs in the chart `chartL ℓ` of the slice. If `F` has no zeros, the straight-line
homotopy of the joined maps (`joinHomY`) has no zeros on the top end, on the non-free part, on
the outer faces, and at time `0` on the walls `g i = 0` of the cell; it is first deformed, keeping
`W_{k+1}`-equivariance, off the strata where two walls meet or where a wall meets the
hyperplane of its pairing (`GrpAct.exists_avoid`). These strata are images of subspaces of
codimension `2`, so their images under differentiable maps on `ℝ × (ℝ^{d+1})^{k+1}` have
Hausdorff dimension less than the dimension of the target. The collar identity with the wall
pairings (`CollarHypN.even_brouwerDegree_cellN`) then shows that the degree on the cell at time
`0` is even, while it is odd by `odd_brouwerDegree_joinMapY`.
-/

noncomputable section

open Set Topology Module TauCeti TopComb.MassPartition
open scoped ENNReal

namespace TopComb.Hyperoctahedral

/-! ### Transport of a group action and its automorphisms -/

namespace GrpAct

variable {G X Y Y' : Type*} [Group G] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

/-- The action on the target transported along a linear equivalence `e : Y ≃L Y'`. -/
def conj (D : GrpAct G X Y) (e : Y ≃L[ℝ] Y') : GrpAct G X Y' where
  A := D.A
  T g := (e : Y →L[ℝ] Y').comp ((D.T g).comp (e.symm : Y' →L[ℝ] Y))
  A_one := D.A_one
  A_mul := D.A_mul
  T_one y := by simp [D.T_one]
  T_mul g h y := by simp [D.T_mul]

theorem conj_A (D : GrpAct G X Y) (e : Y ≃L[ℝ] Y') (g : G) (z : X) :
    (D.conj e).A g z = D.A g z := rfl

theorem conj_T (D : GrpAct G X Y) (e : Y ≃L[ℝ] Y') (g : G) (y : Y') :
    (D.conj e).T g y = e (D.T g (e.symm y)) := rfl

theorem equivariant_conj {D : GrpAct G X Y} {h : ℝ × X → Y} (he : D.Equivariant h)
    (e : Y ≃L[ℝ] Y') : (D.conj e).Equivariant fun p => e (h p) := fun g t z => by
  show e (h (t, D.A g z)) = e (D.T g (e.symm (e (h (t, z)))))
  rw [he g t z, ContinuousLinearEquiv.symm_apply_apply]

/-- The automorphism `T g` of the target, with inverse `T g⁻¹`. -/
def Tequiv (D : GrpAct G X Y) (g : G) : Y ≃L[ℝ] Y :=
  ContinuousLinearEquiv.equivOfInverse (D.T g) (D.T g⁻¹) (fun y => D.T_inv_T g y)
    fun y => by rw [← D.T_mul, mul_inv_cancel, D.T_one]

theorem Tequiv_apply (D : GrpAct G X Y) (g : G) (y : Y) : D.Tequiv g y = D.T g y := rfl

end GrpAct

variable {d j k : ℕ}

/-! ### Freeness off the non-free part -/

theorem neg_eq_self_amb {V : Type*} [AddCommGroup V] [Module ℝ V] {v : V} (h : -v = v) :
    v = 0 := by
  have h2 : (2 : ℝ) • v = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel v
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- `W_k` acts freely off the non-free part of `(ℝ^{d+1})^k`. -/
theorem eq_one_of_wkAct_eq {z : Amb d k} (hz : z ∉ joinNonFree d k) {g : Wk k}
    (h : wkAct g z = z) : g = 1 := by
  simp only [joinNonFree, mem_ofPred_eq, not_or, not_exists, not_and] at hz
  obtain ⟨hz0, hzrs⟩ := hz
  have h' : ∀ i, signFlip (Multiplicative.toAdd g.left i) (z (g.right.symm i)) = z i :=
    fun i => congrFun h i
  have hσ : ∀ i, g.right.symm i = i := fun i => by
    by_contra hne
    have := h' i
    rcases zmod2_cases (Multiplicative.toAdd g.left i) with hb | hb
    · rw [hb, signFlip_zero] at this
      exact (hzrs _ _ hne).1 this
    · rw [hb, signFlip_one] at this
      exact (hzrs _ _ hne).2 (by rw [← this, neg_neg])
  have hb : ∀ i, Multiplicative.toAdd g.left i = 0 := fun i => by
    have := h' i
    rw [hσ i] at this
    rcases zmod2_cases (Multiplicative.toAdd g.left i) with hb | hb
    · exact hb
    · rw [hb, signFlip_one] at this
      exact absurd (neg_eq_self_amb this) (hz0 i)
  refine SemidirectProduct.ext ?_ ?_
  · show g.left = 1
    exact Multiplicative.toAdd.injective (funext hb)
  · show g.right = 1
    exact Equiv.ext fun i => by
      have := hσ (g.right i)
      rw [Equiv.symm_apply_apply] at this
      exact this.symm

theorem isClosed_joinNonFree : IsClosed (joinNonFree d k) := by
  have : joinNonFree d k = (⋃ i, {z : Amb d k | z i = 0}) ∪
      ⋃ r, ⋃ s, ⋃ (_ : r ≠ s), ({z : Amb d k | z r = z s} ∪ {z | z r = -z s}) := by
    ext z
    simp [joinNonFree]
  rw [this]
  refine (isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i)
    continuous_const).union (isClosed_iUnion_of_finite fun r => isClosed_iUnion_of_finite
      fun s => isClosed_iUnion_of_finite fun _ => ?_)
  exact (isClosed_eq (continuous_apply r) (continuous_apply s)).union
    (isClosed_eq (continuous_apply r) (continuous_apply s).neg)

/-! ### Dimension of the chart domain -/

/-- The first `ℓ` coordinates of the first column. -/
def sliceCoordsK (ℓ : Fin d) : Amb d (k + 1) →ₗ[ℝ] (Fin ℓ → ℝ) where
  toFun z i := z 0 (Fin.castLE (by have := ℓ.isLt; omega) i)
  map_add' z z' := funext fun i => by simp
  map_smul' a z := funext fun i => by simp

theorem ker_sliceCoordsK (ℓ : Fin d) :
    LinearMap.ker (sliceCoordsK (k := k) ℓ) = LinearMap.range (chartL ℓ) := by
  ext z
  constructor
  · intro hz
    have hz' : z ∈ ambSlice ℓ := fun i hi => by
      have := congrFun (LinearMap.mem_ker.1 hz) ⟨i, by simpa [Fin.lt_def] using hi⟩
      simpa [sliceCoordsK] using this
    exact ⟨_, chartL_gap hz'⟩
  · rintro ⟨u, rfl⟩
    refine LinearMap.mem_ker.2 (funext fun i => ?_)
    exact chartL_mem_ambSlice ℓ u _ (by simp [Fin.lt_def])

theorem sliceCoordsK_surjective (ℓ : Fin d) :
    Function.Surjective (sliceCoordsK (k := k) ℓ) := fun c => by
  refine ⟨Pi.single 0 (WithLp.toLp 2 fun i : Fin (d + 1) =>
    if h : (i : ℕ) < ℓ then c ⟨i, h⟩ else 0), funext fun i => ?_⟩
  simp [sliceCoordsK]

theorem finrank_ambK : finrank ℝ (Amb d (k + 1)) = (k + 1) * (d + 1) := by
  rw [Module.finrank_pi_fintype]; simp

theorem finrank_EK (ℓ : Fin d) : finrank ℝ (EK d k ℓ) + ℓ = (k + 1) * (d + 1) := by
  have h := LinearMap.finrank_range_add_finrank_ker (sliceCoordsK (k := k) ℓ)
  rw [LinearMap.range_eq_top.2 (sliceCoordsK_surjective ℓ), finrank_top, ker_sliceCoordsK,
    LinearMap.finrank_range_of_inj (chartL_injective ℓ), finrank_ambK, finrank_fin_fun] at h
  omega

theorem finrank_YK_eq_EK {ℓ : Fin d} (hdim : (k + 1) * d = (2 ^ (k + 1) - 1) * j + ℓ) :
    finrank ℝ (YK j (k + 1)) = finrank ℝ (EK d k ℓ) := by
  have h := finrank_EK (k := k) ℓ
  rw [finrank_YK, mul_comm j]
  rw [Nat.mul_succ] at h
  omega

/-! ### Strata of codimension two -/

/-- The coordinate `g i` of the chart domain. -/
def gCoord (ℓ : Fin d) (i : Fin (k + 1)) : EK d k ℓ →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (LinearMap.fst ℝ _ _)

/-- The separating functional of the pairing of the wall `g i = 0`, on the chart domain. -/
def wSep (ℓ : Fin d) (i : Fin (k + 1)) : EK d k ℓ →ₗ[ℝ] ℝ :=
  ((sepAmb ℓ i).comp (KSub ℓ).subtype).comp (LinearMap.snd ℝ _ _)

/-- The second equation of a stratum: the coordinate `g i'` for `i' ≠ i`, the separating
functional of the wall `g i = 0` for `i' = i`. -/
def strat2 (ℓ : Fin d) (i i' : Fin (k + 1)) : EK d k ℓ →ₗ[ℝ] ℝ :=
  if i = i' then wSep ℓ i else gCoord ℓ i'

/-- The strata `{g i = g i' = 0}` (`i ≠ i'`) and `{g i = 0, sep_i = 0}` of the chart domain. -/
def stratL (ℓ : Fin d) (p : Fin (k + 1) × Fin (k + 1)) : Submodule ℝ (EK d k ℓ) :=
  LinearMap.ker ((gCoord ℓ p.1).prod (strat2 ℓ p.1 p.2))

theorem finrank_ker_prod_add_two {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (a b : V →ₗ[ℝ] ℝ) (v w : V) (hav : a v = 1) (hbv : b v = 0) (haw : a w = 0)
    (hbw : b w = 1) : finrank ℝ (LinearMap.ker (a.prod b)) + 2 = finrank ℝ V := by
  have hs : Function.Surjective (a.prod b) := fun c =>
    ⟨c.1 • v + c.2 • w, by ext <;> simp [hav, hbv, haw, hbw]⟩
  have h := LinearMap.finrank_range_add_finrank_ker (a.prod b)
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_prod, finrank_self] at h
  omega

theorem finrank_stratL (ℓ : Fin d) (p : Fin (k + 1) × Fin (k + 1)) :
    finrank ℝ (stratL ℓ p) + 2 = finrank ℝ (EK d k ℓ) := by
  obtain ⟨i, i'⟩ := p
  by_cases h : i = i'
  · subst h
    refine finrank_ker_prod_add_two _ _ (Pi.single i 1, 0) (0, ⟨sepVec ℓ i, sepVec_mem ℓ i⟩)
      ?_ ?_ ?_ ?_ <;> simp [strat2, gCoord, wSep, sepAmb_sepVec]
  · refine finrank_ker_prod_add_two _ _ (Pi.single i 1, 0) (Pi.single i' 1, 0) ?_ ?_ ?_ ?_ <;>
      simp [strat2, gCoord, h, Ne.symm h]

theorem mem_stratL_of_ne {ℓ : Fin d} {i i' : Fin (k + 1)} (h : i ≠ i') {u : EK d k ℓ}
    (hi : u.1 i = 0) (hi' : u.1 i' = 0) : u ∈ stratL ℓ (i, i') := by
  simp [stratL, strat2, gCoord, h, hi, hi']

theorem mem_stratL_self {ℓ : Fin d} {i : Fin (k + 1)} {u : EK d k ℓ}
    (hi : u.1 i = 0) (hs : sepAmb ℓ i (u.2 : Amb d (k + 1)) = 0) : u ∈ stratL ℓ (i, i) := by
  simp [stratL, strat2, gCoord, wSep, hi, hs]

theorem dimH_image_univ_prod_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (V : Submodule ℝ (Amb d k)) {g : ℝ × Amb d k → Y} (hg : Differentiable ℝ g) :
    dimH (g '' (univ ×ˢ (V : Set (Amb d k)))) ≤ (1 + finrank ℝ V : ℕ) := by
  let Γ : ℝ × V → ℝ × Amb d k := fun q => (q.1, (q.2 : Amb d k))
  have hsub : g '' (univ ×ˢ (V : Set (Amb d k))) ⊆ (g ∘ Γ) '' univ := by
    rintro _ ⟨⟨t, v⟩, ⟨-, hv⟩, rfl⟩
    exact ⟨(t, ⟨v, hv⟩), trivial, rfl⟩
  have hΓ : Differentiable ℝ Γ := differentiable_fst.prodMk
    (V.subtypeL.differentiable.comp differentiable_snd)
  have hd : DifferentiableOn ℝ (g ∘ Γ) univ := (hg.comp hΓ).differentiableOn
  calc _ ≤ dimH ((g ∘ Γ) '' univ) := dimH_mono hsub
    _ ≤ dimH (univ : Set (ℝ × V)) := hd.dimH_image_le
    _ = finrank ℝ (ℝ × V) := Real.dimH_univ_eq_finrank _
    _ = _ := by rw [Module.finrank_prod, finrank_self]

/-- The images of a stratum under differentiable maps have small Hausdorff dimension. -/
theorem dimH_image_stratL_le (ℓ : Fin d) (p : Fin (k + 1) × Fin (k + 1))
    {g : ℝ × Amb d (k + 1) → EK d k ℓ} (hg : Differentiable ℝ g) :
    dimH (g '' (univ ×ˢ (chartL ℓ '' (stratL ℓ p : Set (EK d k ℓ))))) ≤
      ((finrank ℝ (EK d k ℓ) - 1 : ℕ) : ℝ≥0∞) := by
  have hL := finrank_stratL ℓ p
  have hm := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective (chartL ℓ) (chartL_injective ℓ) (stratL ℓ p))
  rw [← Submodule.map_coe]
  refine (dimH_image_univ_prod_le _ hg).trans ?_
  exact_mod_cast (by omega :
    1 + finrank ℝ ((stratL ℓ p).map (chartL ℓ)) ≤ finrank ℝ (EK d k ℓ) - 1)

/-! ### The pairing of a wall on the chart -/

/-- The pairing involution of the wall `g i = 0` on `K`. -/
def sigmaK (ℓ : Fin d) (i : Fin (k + 1)) : ↥(KSub (k := k) ℓ) ≃L[ℝ] ↥(KSub (k := k) ℓ) :=
  LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofInvolutive
    ((ambAct (pairEl ℓ i)).restrict fun _ hw => pairEl_mem_KSub ℓ i hw)
    fun w => Subtype.ext (pairEl_involutive ℓ i w))

theorem sigmaK_coe (ℓ : Fin d) (i : Fin (k + 1)) (w : ↥(KSub (k := k) ℓ)) :
    ((sigmaK ℓ i w : ↥(KSub (k := k) ℓ)) : Amb d (k + 1)) =
      wkAct (pairEl ℓ i) (w : Amb d (k + 1)) :=
  rfl

/-- The separating functional of the pairing of the wall `g i = 0` on `K`. -/
def sepK (ℓ : Fin d) (i : Fin (k + 1)) : ↥(KSub (k := k) ℓ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((sepAmb ℓ i).comp (KSub (k := k) ℓ).subtype)

theorem sepK_apply (ℓ : Fin d) (i : Fin (k + 1)) (w : ↥(KSub (k := k) ℓ)) :
    sepK ℓ i w = sepAmb ℓ i (w : Amb d (k + 1)) := rfl

/-! ### The final theorem -/

theorem margin_of_ne_zero {P V : Type*} [TopologicalSpace P] [NormedAddCommGroup V] {f : P → V}
    (hf : Continuous f) {C : Set P} (hC : IsCompact C) (h : ∀ p ∈ C, f p ≠ 0) :
    ∃ μ > 0, ∀ p ∈ C, μ ≤ ‖f p‖ := by
  rcases C.eq_empty_or_nonempty with hC0 | hCne
  · exact ⟨1, one_pos, by simp [hC0]⟩
  · obtain ⟨q, hq, hqmin⟩ := hC.exists_isMinOn hCne (continuous_norm.comp hf).continuousOn
    exact ⟨‖f q‖, norm_pos_iff.2 (h q hq), fun p hp => hqmin hp⟩

theorem isCompact_jnK_le (ℓ : Fin d) :
    IsCompact {w : ↥(KSub (k := k) ℓ) | jnK (w : Amb d (k + 1)) ≤ 9} :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_le (continuous_jnK_K ℓ) continuous_const)
    ((Metric.isBounded_iff_subset_closedBall 0).2 ⟨3, fun w hw => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_of_jnK_le (z := (w : Amb d (k + 1))) hw⟩)

/-- The closed cell `[0, 3]^{k+1} × {w ∈ K | jnK w ≤ 9}` of the chart. -/
def cellC (ℓ : Fin d) : Set (EK d k ℓ) :=
  cellBoxC (k + 1) 3 ×ˢ {w : ↥(KSub (k := k) ℓ) | jnK (w : Amb d (k + 1)) ≤ 9}

theorem isCompact_cellC (ℓ : Fin d) : IsCompact (cellC (k := k) ℓ) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_jnK_le ℓ)

/-- The walls `g i = 0` of the closed cell. -/
def wallsC (ℓ : Fin d) : Set (EK d k ℓ) := cellC ℓ ∩ {u | ∃ i, u.1 i = 0}

/-- The outer faces `g i = 3` and `jnK w = 9` of the closed cell. -/
def outerC (ℓ : Fin d) : Set (EK d k ℓ) :=
  cellC ℓ ∩ {u | (∃ i, u.1 i = 3) ∨ jnK (u.2 : Amb d (k + 1)) = 9}

theorem isCompact_wallsC (ℓ : Fin d) : IsCompact (wallsC (k := k) ℓ) := by
  refine (isCompact_cellC ℓ).inter_right ?_
  have : {u : EK d k ℓ | ∃ i, u.1 i = 0} = ⋃ i, {u | u.1 i = 0} := by ext; simp
  rw [this]
  exact isClosed_iUnion_of_finite fun i =>
    isClosed_eq ((continuous_apply i).comp continuous_fst) continuous_const

theorem isCompact_outerC (ℓ : Fin d) : IsCompact (outerC (k := k) ℓ) := by
  refine (isCompact_cellC ℓ).inter_right ?_
  have : {u : EK d k ℓ | (∃ i, u.1 i = 3) ∨ jnK (u.2 : Amb d (k + 1)) = 9} =
      (⋃ i, {u | u.1 i = 3}) ∪ {u | jnK (u.2 : Amb d (k + 1)) = 9} := by ext; simp
  rw [this]
  exact (isClosed_iUnion_of_finite fun i =>
    isClosed_eq ((continuous_apply i).comp continuous_fst) continuous_const).union
    (isClosed_eq ((continuous_jnK_K ℓ).comp continuous_snd) continuous_const)

/-- The strata of the closed cell. -/
def strataC (ℓ : Fin d) : Set (Amb d (k + 1)) :=
  ⋃ p : Fin (k + 1) × Fin (k + 1), chartL ℓ '' (cellC ℓ ∩ (stratL ℓ p : Set (EK d k ℓ)))

theorem isCompact_strataC (ℓ : Fin d) : IsCompact (strataC (k := k) ℓ) :=
  isCompact_iUnion fun p => ((isCompact_cellC ℓ).inter_right
    (stratL ℓ p).isClosed_of_finiteDimensional).image (continuous_chartL ℓ)

theorem strataC_subset (ℓ : Fin d) : strataC (k := k) ℓ ⊆ chartL ℓ '' cellC ℓ := by
  intro z hz
  obtain ⟨p, u, hu, rfl⟩ := mem_iUnion.1 hz
  exact ⟨u, hu.1, rfl⟩

theorem mem_cellC {ℓ : Fin d} {g : Fin (k + 1) → ℝ} {w : ↥(KSub (k := k) ℓ)}
    (hg : g ∈ cellBoxC (k + 1) 3) (hw : w ∈ closure (BK ℓ)) : ((g, w) : EK d k ℓ) ∈ cellC ℓ :=
  ⟨hg, closure_BK_subset ℓ hw⟩

theorem nonneg_of_mem_cellC {ℓ : Fin d} {u : EK d k ℓ} (hu : u ∈ cellC ℓ) (i : Fin (k + 1)) :
    0 ≤ u.1 i :=
  (hu.1 i (mem_univ i)).1

/-- The boundary of the open cell lies on the walls and the outer faces. -/
theorem frontier_cellDomK_subset (ℓ : Fin d) :
    frontier (cellDomK (k := k) ℓ) ⊆ wallsC ℓ ∪ outerC ℓ := by
  intro u hu
  rw [(isOpen_cellDomK ℓ).frontier_eq] at hu
  obtain ⟨hcl, hnot⟩ := hu
  rw [cellDomK, closure_prod_eq] at hcl
  have hsub : cellBox (k + 1) 3 ⊆ cellBoxC (k + 1) 3 := fun g hg i _ =>
    Ioo_subset_Icc_self (hg i (mem_univ i))
  have hg : u.1 ∈ cellBoxC (k + 1) 3 := closure_minimal hsub (isClosed_cellBoxC 3) hcl.1
  have hC : u ∈ cellC ℓ := ⟨hg, closure_BK_subset ℓ hcl.2⟩
  by_cases hB : u.2 ∈ BK ℓ
  · have : ¬ u.1 ∈ cellBox (k + 1) 3 := fun h => hnot ⟨h, hB⟩
    simp only [cellBox, mem_univ_pi, not_forall] at this
    obtain ⟨i, hi⟩ := this
    have hi' := hg i (mem_univ i)
    rcases hi'.1.lt_or_eq with h1 | h1
    · rcases hi'.2.lt_or_eq with h2 | h2
      · exact absurd ⟨h1, h2⟩ hi
      · exact Or.inr ⟨hC, Or.inl ⟨i, h2⟩⟩
    · exact Or.inl ⟨hC, i, h1.symm⟩
  · refine Or.inr ⟨hC, Or.inr (frontier_BK_subset ℓ ?_)⟩
    rw [(isOpen_BK ℓ).frontier_eq]
    exact ⟨hcl.2, hB⟩

/-- **Zeros of shielded `W_{k+1}`-maps from a reference on `θ_{k,ℓ}`.** Let
`(k + 1) d = (2^{k+1} − 1) j + ℓ` with `j ≥ 1`, and let `φ` be a reference map on the cell
`θ_{k,ℓ}` (`IsReferenceK`). Then every shielded `W_{k+1}`-map
`F : (S^d)^{k+1} → (ℝ^{(ℤ/2)^{k+1}})^j` has a zero in the slice (the cell evaluation in
arXiv:1509.02959, Theorem 1.4). -/
theorem exists_zero_on_slice_of_isReferenceK {d j k : ℕ} {ℓ : Fin d} (hj : 0 < j)
    (hdim : (k + 1) * d = (2 ^ (k + 1) - 1) * j + ℓ)
    {φ F : (Fin (k + 1) → Examples.Sphere d) → WkTarget j (k + 1)}
    (href : IsReferenceK ℓ φ) (hF : IsWkMapOn univ F) (hFs : IsShieldedK F) :
    ∃ x ∈ sliceK ℓ, F x = 0 := by
  by_contra hcon
  have hF0 : ∀ z ∈ chartL ℓ '' cellC (k := k) ℓ, joinMapK F z ≠ 0 := by
    rintro _ ⟨u, _, rfl⟩ h
    obtain ⟨hn, hρ, hFz⟩ := norm_eq_of_joinMapK_eq_zero h
    exact hcon ⟨_, (ptOfK_chartL hn hρ).1, hFz⟩
  have hφc : Continuous φ := continuousOn_univ.mp href.isWkMap.continuousOn
  have hFc : Continuous F := continuousOn_univ.mp hF.continuousOn
  have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
  let ι : YK j (k + 1) ≃L[ℝ] EK d k ℓ := ContinuousLinearEquiv.ofFinrankEq (finrank_YK_eq_EK hdim)
  let D := (wkGrpAct d j (k + 1)).conj ι
  let H : ℝ × Amb d (k + 1) → EK d k ℓ := fun p => ι (joinHomY φ F p)
  have hHc : Continuous H := ι.continuous.comp (continuous_joinHomY hφc hFc)
  have hHe : D.Equivariant H := GrpAct.equivariant_conj (joinHomY_equivariant href.isWkMap hF) ι
  have hH0 : ∀ p, H p = 0 → joinHom φ F p = 0 := fun p h =>
    (joinHomY_eq_zero_iff href.isWkMap hF p).1 (ι.map_eq_zero_iff.1 h)
  -- the set where `H` has no zeros
  set J1 := chartL ℓ '' cellC (k := k) ℓ
  set NF := joinNonFree d (k + 1)
  set Q : Set (ℝ × Amb d (k + 1)) := ({(1 : ℝ)} ×ˢ J1 ∪ {(0 : ℝ)} ×ˢ (chartL ℓ '' wallsC ℓ)) ∪
    (Icc (0 : ℝ) 1 ×ˢ (chartL ℓ '' outerC ℓ) ∪ Icc (0 : ℝ) 1 ×ˢ (J1 ∩ NF))
  have hJ1 : IsCompact J1 := (isCompact_cellC ℓ).image (continuous_chartL ℓ)
  have hQc : IsCompact Q :=
    ((isCompact_singleton.prod hJ1).union (isCompact_singleton.prod
      ((isCompact_wallsC ℓ).image (continuous_chartL ℓ)))).union
    ((isCompact_Icc.prod ((isCompact_outerC ℓ).image (continuous_chartL ℓ))).union
      (isCompact_Icc.prod (hJ1.inter_right isClosed_joinNonFree)))
  have hQ : ∀ p ∈ Q, H p ≠ 0 := by
    rintro ⟨t, z⟩ ((⟨ht, hz⟩ | ⟨ht, u, ⟨hC, i, hi⟩, rfl⟩) | (⟨ht, u, ⟨hC, hu⟩, rfl⟩ | ⟨ht, hz, hn⟩))
      h0 <;> have h0' := hH0 _ h0
    · rw [show t = 1 from ht, joinHom_one] at h0'
      exact hF0 _ hz h0'
    · rw [show t = 0 from ht, joinHom_zero] at h0'
      obtain ⟨hn, hρ, hφ0⟩ := norm_eq_of_joinMapK_eq_zero h0'
      obtain ⟨hsl, h0c, hsc⟩ := ptOfK_chartL hn hρ
      have hg := nonneg_of_mem_cellC hC
      refine href.wall _ hsl (by rw [h0c]; exact mul_nonneg (inv_nonneg.2 hρ.le) (hg 0))
        (fun r => by
          have := hsc r
          have := mul_nonneg (inv_nonneg.2 hρ.le) (hg r.succ)
          linarith) ?_ hφ0
      induction i using Fin.cases with
      | zero => exact Or.inl (by rw [h0c, hi, mul_zero])
      | succ r =>
        refine Or.inr ⟨r, ?_⟩
        have := hsc r
        rw [hi, mul_zero] at this
        linarith
    · obtain ⟨h1, -⟩ := (joinHom_eq_zero_iff hk).1 h0'
      have hJ : jnK (chartL ℓ u) = 1 := by
        simp only [jnK, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      rw [jnK_chartL] at hJ
      have h2 := jnK_nonneg (cellSec ℓ u.1)
      have h3 := jnK_nonneg (u.2 : Amb d (k + 1))
      rcases hu with ⟨i, hi⟩ | hu
      · have := sq_le_jnK_cellSec (ℓ := ℓ) (nonneg_of_mem_cellC hC) i
        rw [hi] at this
        linarith
      · linarith
    · exact joinHom_ne_zero_of_nonfree_of_endpoint hj hk href.isWkMap hF href.isStrictShielded
        hFs ht hn (hF0 _ hz) h0'
  obtain ⟨μ, hμ, hμQ⟩ := margin_of_ne_zero hHc hQc hQ
  -- the avoidance set
  set St := strataC (k := k) ℓ
  set S : Set (Amb d (k + 1)) := Prod.snd '' (Icc (0 : ℝ) 1 ×ˢ St ∩ {p | ‖H p‖ ≤ μ / 2})
  have hS : IsCompact S := ((isCompact_Icc.prod (isCompact_strataC ℓ)).inter_right
    (isClosed_le (continuous_norm.comp hHc) continuous_const)).image continuous_snd
  have hfree : ∀ z ∈ S, D.Free z := by
    rintro _ ⟨p, ⟨⟨ht, hz⟩, hp⟩, rfl⟩ g hg hgz
    have hNF : p.2 ∉ NF := fun hn => by
      have := hμQ p (Or.inr (Or.inr ⟨ht, strataC_subset ℓ hz, hn⟩))
      have hp' : ‖H p‖ ≤ μ / 2 := hp
      linarith
    exact hg (eq_one_of_wkAct_eq hNF hgz)
  have hR : ∀ g : ℝ × Amb d (k + 1) → EK d k ℓ, Differentiable ℝ g →
      Dense (g '' (Icc (0 : ℝ) 1 ×ˢ S))ᶜ := fun g hg => by
    have hsub : g '' (Icc (0 : ℝ) 1 ×ˢ S) ⊆
        ⋃ p, g '' (univ ×ˢ (chartL ℓ '' (stratL (k := k) ℓ p : Set (EK d k ℓ)))) := by
      rintro _ ⟨⟨t, _⟩, ⟨-, ⟨⟨t', z'⟩, ⟨⟨-, hz'⟩, -⟩, rfl⟩⟩, rfl⟩
      obtain ⟨p, u, hu, rfl⟩ := mem_iUnion.1 hz'
      exact mem_iUnion.2 ⟨p, (t, chartL ℓ u), ⟨trivial, u, hu.2, rfl⟩, rfl⟩
    have h2 := finrank_stratL ℓ ((0 : Fin (k + 1)), (0 : Fin (k + 1)))
    refine Dense.mono (compl_subset_compl.2 hsub) (dense_compl_of_dimH_lt_finrank ?_)
    rw [dimH_iUnion]
    refine (iSup_le fun p => dimH_image_stratL_le ℓ p hg).trans_lt ?_
    exact_mod_cast (by omega : finrank ℝ (EK d k ℓ) - 1 < finrank ℝ (EK d k ℓ))
  obtain ⟨H', hH'c, hH'e, hH'η, hH'S⟩ := D.exists_avoid hHc hHe hS hfree hR (half_pos hμ)
  have hQ' : ∀ p ∈ Q, H' p ≠ 0 := fun p hp e => by
    have h1 := hμQ p hp
    have h2 := hH'η p
    rw [e, zero_sub, norm_neg] at h2
    linarith
  have hSt' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ St, H' (t, z) ≠ 0 := fun t ht z hz e => by
    by_cases hle : ‖H (t, z)‖ ≤ μ / 2
    · exact hH'S t ht z ⟨(t, z), ⟨⟨ht, hz⟩, hle⟩, rfl⟩ e
    · have h2 := hH'η (t, z)
      rw [e, zero_sub, norm_neg] at h2
      push Not at hle
      linarith
  -- the collar hypotheses and the wall pairings
  have hcol : CollarHypN (fun t x => H' (t, x)) (chartL ℓ) 3 (BK ℓ) :=
    { pos := by norm_num
      isOpen := isOpen_BK ℓ
      isBounded := isBounded_BK ℓ
      continuous := hH'c
      continuous_chart := continuous_chartL ℓ
      one := fun g hg w hw => hQ' _ (Or.inl (Or.inl ⟨rfl, _, mem_cellC hg hw, rfl⟩))
      outer := fun t ht g hg w hw h => hQ' _ (Or.inr (Or.inl ⟨ht, (g, w),
        ⟨mem_cellC hg hw, h.imp id fun hf => frontier_BK_subset ℓ hf⟩, rfl⟩))
      corner := fun t ht g hg w hw i i' hii' hi hi' => hSt' t ht _ (mem_iUnion.2 ⟨(i, i'),
        (g, w), ⟨mem_cellC hg hw, mem_stratL_of_ne hii' hi hi'⟩, rfl⟩)
      wall := fun g hg w hw i hi =>
        hQ' _ (Or.inl (Or.inr ⟨rfl, (g, w), ⟨mem_cellC hg hw, i, hi⟩, rfl⟩)) }
  have hP : ∀ i, WallPair (fun t x => H' (t, x)) (chartL ℓ) 3 (BK ℓ) i := fun i =>
    { σ := sigmaK ℓ i
      T := D.Tequiv (pairEl ℓ i)
      sep := sepK ℓ i
      σ_σ := fun w => Subtype.ext (pairEl_involutive ℓ i w)
      mapsTo := fun w hw => by
        show jnK ((sigmaK ℓ i w : ↥(KSub (k := k) ℓ)) : Amb d (k + 1)) < 9
        rw [sigmaK_coe, jnK_wkAct]
        exact hw
      sep_σ := fun w => by rw [sepK_apply, sepK_apply, sigmaK_coe, sepAmb_pairEl]
      equivariant := fun t g w hg => by
        have hz : chartL ℓ (g, sigmaK ℓ i w) = D.A (pairEl ℓ i) (chartL ℓ (g, w)) := by
          show cellSec ℓ g + wkAct (pairEl ℓ i) (w : Amb d (k + 1)) =
            ambAct (pairEl ℓ i) (cellSec ℓ g + (w : Amb d (k + 1)))
          rw [map_add, ambAct_apply, ambAct_apply, pairEl_cellSec ℓ hg]
        show H' (t, chartL ℓ (g, sigmaK ℓ i w)) = D.T (pairEl ℓ i) (H' (t, chartL ℓ (g, w)))
        rw [hz, hH'e]
      sep_ne := fun t ht g hg hgi w hw hs => hSt' t ht _ (mem_iUnion.2 ⟨(i, i),
        (g, w), ⟨mem_cellC hg hw, mem_stratL_self hgi hs⟩, rfl⟩) }
  have hev := hcol.even_brouwerDegree_cellN hP
  -- comparison with the joined map of the reference
  have hodd := odd_brouwerDegree_joinMapY href ι
  have hfH : (fun u => ι (joinMapY φ (chartL ℓ u))) = fun u => H (0, chartL ℓ u) :=
    funext fun u => by simp only [H, joinHomY_zero]
  rw [hfH] at hodd
  have heq : brouwerDegree (fun u => H (0, chartL ℓ u)) (cellDomK ℓ) 0 =
      brouwerDegree (fun u => H' (0, chartL ℓ u)) (cellDomK ℓ) 0 := by
    refine brouwerDegree_eq_of_norm_sub_lt (isOpen_cellDomK ℓ) (isBounded_cellDomK ℓ)
      (hHc.comp ((continuous_const.prodMk (continuous_chartL ℓ)))).continuousOn
      (hH'c.comp ((continuous_const.prodMk (continuous_chartL ℓ)))).continuousOn
      fun u hu => ?_
    have hQu : ((0 : ℝ), chartL ℓ u) ∈ Q := by
      rcases frontier_cellDomK_subset ℓ hu with hw | ho
      · exact Or.inl (Or.inr ⟨rfl, u, hw, rfl⟩)
      · exact Or.inr (Or.inl ⟨⟨le_rfl, zero_le_one⟩, u, ho, rfl⟩)
    have h1 := hμQ _ hQu
    have h2 := hH'η ((0 : ℝ), chartL ℓ u)
    rw [sub_zero]
    linarith
  rw [heq] at hodd
  exact (Int.not_even_iff_odd.2 hodd) hev

/-- **Zeros of shielded `W_{k+1}`-maps from a reference on `θ_{k,ℓ}`.** Let
`(k + 1) d = (2^{k+1} − 1) j + ℓ` with `j ≥ 1`, and let `φ` be a reference map on the cell
`θ_{k,ℓ}` (`IsReferenceK`). Then every shielded `W_{k+1}`-map
`F : (S^d)^{k+1} → (ℝ^{(ℤ/2)^{k+1}})^j` has a zero (the cell evaluation in the proof of
arXiv:1509.02959, Theorem 1.4). -/
theorem exists_zero_of_isReferenceK {d j k : ℕ} {ℓ : Fin d} (hj : 0 < j)
    (hdim : (k + 1) * d = (2 ^ (k + 1) - 1) * j + ℓ)
    {φ F : (Fin (k + 1) → Examples.Sphere d) → WkTarget j (k + 1)}
    (href : IsReferenceK ℓ φ) (hF : IsWkMapOn univ F) (hFs : IsShieldedK F) :
    ∃ x, F x = 0 := by
  obtain ⟨x, _, hx⟩ := exists_zero_on_slice_of_isReferenceK hj hdim href hF hFs
  exact ⟨x, hx⟩

end TopComb.Hyperoctahedral
